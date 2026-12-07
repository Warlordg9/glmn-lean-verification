import TensorPresentation
import SuperTensorTrace
import CanonicalTensor

/-! The parity automorphism of the presented enveloping algebra, defined by
its universal property. -/
namespace EnvelopingParity

open Lean.Grind TensorPresentation
open QuantumDefect

variable {K : Type} [CommRing K] {m n : Nat}

private abbrev relations (K : Type) [CommRing K] (m n : Nat) :=
  envelopingRelations (K := K) m n

private abbrev U (K : Type) [CommRing K] (m n : Nat) := Enveloping K m n

private def parityGenerator (a : Root m n) : U K m n :=
  QuantumDefect.signed (rootParity a) (gen a)

private theorem signed_add {R : Type} [Ring R] (p : Bool) (x y : R) :
    QuantumDefect.signed p (x+y) = QuantumDefect.signed p x + QuantumDefect.signed p y := by
  cases p <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem signed_mul {R : Type} [Ring R] (p q : Bool) (x y : R) :
    QuantumDefect.signed p x * QuantumDefect.signed q y = QuantumDefect.signed (xor p q) (x*y) := by
  rw [← SuperTensorTrace.sign_product, SuperTensorTrace.sign_composition]

private theorem signs_commute {R : Type} [Ring R] (p q : Bool) (x : R) :
    QuantumDefect.signed p (QuantumDefect.signed q x) = QuantumDefect.signed q (QuantumDefect.signed p x) := by
  rw [SuperTensorTrace.sign_composition, SuperTensorTrace.sign_composition, Bool.xor_comm]

private theorem degree_path (p q r : Bool) : (xor (xor p q) (xor q r)) = xor p r := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem degree_return (p q r : Bool) : (xor (xor p q) (xor r p)) = xor r q := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem bracket_left_degree (a b : Root m n) (h : a.2 = b.1) :
    (xor (rootParity a) (rootParity b)) = rootParity ((a.1,b.2) : Root m n) := by
  simp only [rootParity]
  rw [← h]
  exact degree_path _ _ _

private theorem bracket_right_degree (a b : Root m n) (h : b.2 = a.1) :
    (xor (rootParity a) (rootParity b)) = rootParity ((b.1,a.2) : Root m n) := by
  simp only [rootParity]
  rw [h]
  exact degree_return _ _ _

private theorem evaluate_sign (x : Expr K (Root m n)) (p : Bool) :
    evaluate (coeff (S := relations K m n)) parityGenerator (TensorPresentation.signed p x) =
      QuantumDefect.signed p (evaluate (coeff (S := relations K m n)) parityGenerator x) := by
  cases p <;> rfl

private theorem mk_sign (x : Expr K (Root m n)) (p : Bool) :
    mk (S := relations K m n) (TensorPresentation.signed p x) =
      QuantumDefect.signed p (mk (S := relations K m n) x) := by
  cases p <;> rfl

private theorem evaluate_delta (condition : Prop) [Decidable condition] (a : Root m n)
    (degree : Bool) (h : condition → degree = rootParity a) :
    evaluate (coeff (S := relations K m n)) parityGenerator
      (if condition then .generator a else .scalar (0 : K)) =
      QuantumDefect.signed degree (mk (S := relations K m n)
        (if condition then .generator a else .scalar (0 : K))) := by
  by_cases hit : condition
  · simp only [hit, ite_true, evaluate, parityGenerator, h hit]
    rfl
  · simp only [hit, ite_false, evaluate, mk_scalar, coeff_zero, SuperTensorTrace.signed_zero]

private theorem evaluate_bracket (a b : Root m n) :
    evaluate (coeff (S := relations K m n)) parityGenerator (bracketOfUnits m n a b) =
      QuantumDefect.signed (xor (rootParity a) (rootParity b))
        (mk (S := relations K m n) (bracketOfUnits m n a b)) := by
  simp only [bracketOfUnits, evaluate, evaluate_sign, mk_add, mk_sign, signed_add]
  rw [evaluate_delta (a.2 = b.1) (a.1,b.2) _ (bracket_left_degree a b)]
  rw [evaluate_delta (b.2 = a.1) (b.1,a.2) _ (bracket_right_degree a b)]
  rw [signs_commute (!(rootParity a && rootParity b))]

/-- The images of generators under parity satisfy the same defining relations. -/
def parityModel (K : Type) [CommRing K] (m n : Nat) :
    Model (relations K m n) (U K m n) where
  c := coeff
  g := parityGenerator
  map_zero := coeff_zero _
  map_one := coeff_one _
  map_add := coeff_add _
  map_neg := coeff_neg _
  map_mul := coeff_mul _
  central := coeff_central _
  equations a b := by
    change parityGenerator (K := K) a * parityGenerator b =
      QuantumDefect.signed (rootParity a && rootParity b) (parityGenerator b * parityGenerator a) +
        evaluate (coeff (S := relations K m n)) parityGenerator (bracketOfUnits m n a b)
    rw [evaluate_bracket]
    unfold parityGenerator
    rw [signed_mul, signed_mul, Bool.xor_comm (rootParity b) (rootParity a),
      signs_commute (rootParity a && rootParity b), ← signed_add]
    apply congrArg
    exact defining_relation _ a b

/-- The parity automorphism `γ` defined in the actual quotient algebra. -/
def parityAutomorphism (x : U K m n) : U K m n := realize _ (parityModel K m n) x

theorem parity_add (x y : U K m n) :
    parityAutomorphism (x+y) = parityAutomorphism x + parityAutomorphism y :=
  realize_add _ _ x y

theorem parity_mul (x y : U K m n) :
    parityAutomorphism (x*y) = parityAutomorphism x * parityAutomorphism y :=
  realize_mul _ _ x y

theorem parity_neg (x : U K m n) : parityAutomorphism (-x) = -parityAutomorphism x :=
  realize_neg _ _ x

theorem parity_coeff (c : K) : parityAutomorphism (coeff (S := relations K m n) c) = coeff c := rfl

theorem parity_gen (a : Root m n) : parityAutomorphism (gen (S := relations K m n) a) =
    QuantumDefect.signed (rootParity a) (gen a) := rfl

private theorem parity_signed (p : Bool) (x : U K m n) :
    parityAutomorphism (QuantumDefect.signed p x) = QuantumDefect.signed p (parityAutomorphism x) := by
  cases p with
  | false => rfl
  | true => exact parity_neg x

/-- Applying the parity automorphism twice fixes every element of the quotient. -/
theorem parity_involution (x : U K m n) : parityAutomorphism (parityAutomorphism x) = x := by
  refine Quot.inductionOn x ?_
  intro t
  change parityAutomorphism (parityAutomorphism (mk t)) = mk t
  induction t with
  | scalar c => exact rfl
  | generator a =>
    change parityAutomorphism (parityAutomorphism (gen a)) = gen a
    rw [parity_gen, parity_signed, parity_gen, SuperTensorTrace.sign_involution]
  | add a b ha hb => rw [mk_add, parity_add, parity_add, ha, hb]
  | neg a ha => rw [mk_neg, parity_neg, parity_neg, ha]
  | mul a b ha hb => rw [mk_mul, parity_mul, parity_mul, ha, hb]

section SignedMatrices

abbrev Mat (K : Type) [CommRing K] (m n : Nat) := MatrixSuperalgebra.Matrix m n (U K m n)

private abbrev p (i : Fin (m+n)) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

/-- Apply the parity involution according to a parity bit. -/
def parityPower (bit : Bool) (x : U K m n) : U K m n := if bit then parityAutomorphism x else x

private theorem parityPower_composition (a b : Bool) (x : U K m n) :
    parityPower a (parityPower b x) = parityPower (xor a b) x := by
  cases a <;> cases b <;> first | rfl | exact parity_involution x

private theorem parityPower_add (a : Bool) (x y : U K m n) :
    parityPower a (x+y) = parityPower a x + parityPower a y := by
  cases a <;> simp only [parityPower, Bool.false_eq_true, ↓reduceIte, parity_add]

private theorem parityPower_mul (a : Bool) (x y : U K m n) :
    parityPower a (x*y) = parityPower a x * parityPower a y := by
  cases a <;> simp only [parityPower, Bool.false_eq_true, ↓reduceIte, parity_mul]

private theorem parityPower_sum {I : Type} (a : Bool) (l : List I) (f : I → U K m n) :
    parityPower a (SuperTensorTrace.summation l f) =
      SuperTensorTrace.summation l (fun i => parityPower a (f i)) := by
  induction l with
  | nil =>
    cases a <;> rfl
  | cons i l ih =>
    change parityPower a (f i + SuperTensorTrace.summation l f) =
      parityPower a (f i) + SuperTensorTrace.summation l (fun j => parityPower a (f j))
    rw [parityPower_add, ih]

/-- The supertensor product in raw matrix coefficients for arbitrary inputs.
Crossing the matrix unit applies the actual parity automorphism of `U`. -/
def arbitraryProduct (X Y : Mat K m n) : Mat K m n := fun i k =>
  SuperTensorTrace.summation (List.finRange (m+n))
    (fun j => parityPower (xor (p j) (p k)) (X i j) * Y j k)

/-- Columnwise parity removes the Koszul twist. -/
def untwistAll (X : Mat K m n) : Mat K m n := fun i j => parityPower (p j) (X i j)

private theorem column_exponent (a b : Bool) : (xor b (xor a b)) = a := by
  cases a <;> cases b <;> rfl

/-- The untwisting map exhibits arbitrary signed supermatrix products as ordinary matrix products. -/
theorem untwistAll_product (X Y : Mat K m n) :
    untwistAll (arbitraryProduct X Y) = MatrixSuperalgebra.mMul (untwistAll X) (untwistAll Y) := by
  funext i k
  simp only [untwistAll, arbitraryProduct]
  rw [parityPower_sum]
  simp only [parityPower_mul, parityPower_composition, column_exponent]
  rfl

/-- Untwisting twice fixes every matrix coefficient. -/
theorem untwistAll_involution (X : Mat K m n) : untwistAll (untwistAll X) = X := by
  funext i j
  change parityPower (p j) (parityPower (p j) (X i j)) = X i j
  rw [parityPower_composition, Bool.xor_self]
  rfl

/-- The signed product on arbitrary coefficients is associative. -/
theorem arbitraryProduct_assoc (X Y Z : Mat K m n) :
    arbitraryProduct (arbitraryProduct X Y) Z = arbitraryProduct X (arbitraryProduct Y Z) := by
  have h : untwistAll (arbitraryProduct (arbitraryProduct X Y) Z) =
      untwistAll (arbitraryProduct X (arbitraryProduct Y Z)) := by
    simp only [untwistAll_product, MatrixSuperalgebra.mMul_assoc]
  simpa only [untwistAll_involution] using congrArg untwistAll h

/-- A homogeneous matrix for the tensor grading has its coefficient parities
shifted by the parities of the two numerical matrix-unit indices. -/
def HasDegree (degree : Bool) (X : Mat K m n) : Prop :=
  ∀ i j, parityAutomorphism (X i j) = QuantumDefect.signed
    (SuperTensorTrace.coefficientParity degree (p i) (p j)) (X i j)

private theorem parityPower_on_eigen (s t : Bool) (x : U K m n)
    (hx : parityAutomorphism x = QuantumDefect.signed t x) :
    parityPower s x = QuantumDefect.signed (s && t) x := by
  cases s <;> simp only [parityPower, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    Bool.true_and, QuantumDefect.signed] at hx ⊢ <;> exact hx

/-- The unrestricted product agrees with the earlier explicit homogeneous product. -/
theorem arbitraryProduct_homogeneous (degree : Bool) (X Y : Mat K m n) (hX : HasDegree degree X) :
    arbitraryProduct X Y = SuperTensorTrace.tensorProduct degree X Y := by
  funext i k
  unfold arbitraryProduct SuperTensorTrace.tensorProduct SuperTensorTrace.summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [parityPower_on_eigen _ _ _ (hX i j), Bool.and_comm]
  cases (SuperTensorTrace.coefficientParity degree (p i) (p j) && xor (p j) (p k)) <;>
    simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte, Ring.neg_mul]

private theorem parity_zero : parityAutomorphism (0 : U K m n) = 0 := rfl
private theorem parity_one : parityAutomorphism (1 : U K m n) = 1 := rfl

private theorem parity_sub (x y : U K m n) :
    parityAutomorphism (x-y) = parityAutomorphism x - parityAutomorphism y :=
  (Additive.mk _ parity_add).map_sub _ _

private theorem sign_sub (bit : Bool) (x y : U K m n) :
    QuantumDefect.signed bit (x-y) = QuantumDefect.signed bit x - QuantumDefect.signed bit y := by
  cases bit <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem diag_same_degree (i j : Fin (m+n)) :
    HasDegree (xor (p i) (p j)) (SuperTensorTrace.diagonalEmbedding (CanonicalTensor.envelopingUnits K i j)) := by
  intro r s
  by_cases h : r = s
  · subst s
    simp only [SuperTensorTrace.diagonalEmbedding, ite_true, eq_self,
      SuperTensorTrace.coefficientParity, Bool.xor_self, Bool.xor_false,
      CanonicalTensor.envelopingUnits, parity_gen, rootParity, p]
  · simp only [SuperTensorTrace.diagonalEmbedding, h, ite_false, parity_zero, SuperTensorTrace.signed_zero]

private theorem unit_same_degree (i j : Fin (m+n)) :
    HasDegree (K := K) (xor (p i) (p j)) (MatrixSuperalgebra.matrixUnit i j) := by
  intro r s
  by_cases h : i = r ∧ j = s
  · obtain ⟨rfl,rfl⟩ := h
    simp only [MatrixSuperalgebra.matrixUnit, eq_self, and_self,
      parity_one, SuperTensorTrace.coefficientParity, Bool.xor_self, QuantumDefect.signed,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [MatrixSuperalgebra.matrixUnit, h, ite_false, parity_zero, SuperTensorTrace.signed_zero]

/-- The canonical tensor is even for the actual parity involution. -/
theorem canonical_tensor_even :
    HasDegree false (CanonicalTensor.invariantTensor (CanonicalTensor.envelopingUnits K (m := m) (n := n))) := by
  intro i j
  simp only [CanonicalTensor.invariantTensor, CanonicalTensor.envelopingUnits,
    parity_signed, parity_gen, SuperTensorTrace.coefficientParity, Bool.false_xor, rootParity]
  exact signs_commute _ _ _

/-- The genuine shifted generators are homogeneous for the actual parity involution. -/
theorem shifted_generator_degree (i j : Fin (m+n)) :
    HasDegree (xor (p i) (p j)) (CanonicalTensor.shiftedGenerator (CanonicalTensor.envelopingUnits K) i j) := by
  intro r s
  have num := unit_same_degree (K := K) j i r s
  rw [Bool.xor_comm (p j) (p i)] at num
  simp only [CanonicalTensor.shiftedGenerator, parity_sub, parity_signed, diag_same_degree i j r s,
    num, sign_sub]
  congr 1
  exact signs_commute _ _ _

/-- The canonical tensor commutes with the shifted generators using the
unrestricted associative signed matrix product. -/
theorem canonical_commutes_in_full_product (i j : Fin (m+n)) :
    let E := CanonicalTensor.envelopingUnits K (m := m) (n := n)
    arbitraryProduct (CanonicalTensor.shiftedGenerator E i j) (CanonicalTensor.invariantTensor E) =
      arbitraryProduct (CanonicalTensor.invariantTensor E) (CanonicalTensor.shiftedGenerator E i j) := by
  dsimp only
  rw [arbitraryProduct_homogeneous _ _ _ (shifted_generator_degree i j),
    arbitraryProduct_homogeneous _ _ _ canonical_tensor_even]
  exact CanonicalTensor.enveloping_shifted_generator_commutes i j

/-- The unrestricted product satisfies the enveloping defining relations at `Θ₋(Eᵢⱼ)`. -/
theorem theta_relation_in_full_product (i j k l r s : Fin (m+n)) :
    let E := CanonicalTensor.envelopingUnits K (m := m) (n := n)
    let sign := xor (p i) (p j) && xor (p k) (p l)
    arbitraryProduct (CanonicalTensor.shiftedGenerator E i j) (CanonicalTensor.shiftedGenerator E k l) r s -
      QuantumDefect.signed sign (arbitraryProduct (CanonicalTensor.shiftedGenerator E k l)
        (CanonicalTensor.shiftedGenerator E i j) r s) =
    (if j = k then CanonicalTensor.shiftedGenerator E i l r s else 0) -
      QuantumDefect.signed sign (if l = i then CanonicalTensor.shiftedGenerator E k j r s else 0) := by
  dsimp only
  rw [arbitraryProduct_homogeneous _ _ _ (shifted_generator_degree i j),
    arbitraryProduct_homogeneous _ _ _ (shifted_generator_degree k l)]
  exact CanonicalTensor.enveloping_shifted_generator_relation i j k l r s

private theorem sumAdd {I : Type} (l : List I) (f g : I → U K m n) :
    SuperTensorTrace.summation l (fun i => f i + g i) =
      SuperTensorTrace.summation l f + SuperTensorTrace.summation l g := by
  induction l with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i l ih =>
    change (f i + g i) + SuperTensorTrace.summation l (fun j => f j + g j) =
      (f i + SuperTensorTrace.summation l f) + (g i + SuperTensorTrace.summation l g)
    rw [ih]
    grind

private theorem sumNeg {I : Type} (l : List I) (f : I → U K m n) :
    SuperTensorTrace.summation l (fun i => -f i) = -(SuperTensorTrace.summation l f) := by
  induction l with
  | nil => exact (AddCommGroup.neg_zero).symm
  | cons i l ih =>
    change -f i + SuperTensorTrace.summation l (fun j => -f j) =
      -(f i + SuperTensorTrace.summation l f)
    rw [ih]
    grind

private theorem arbitrary_leftDistrib (x y z : Mat K m n) :
    arbitraryProduct x (MatrixSuperalgebra.mAdd y z) =
      MatrixSuperalgebra.mAdd (arbitraryProduct x y) (arbitraryProduct x z) := by
  funext i j
  simp only [arbitraryProduct, MatrixSuperalgebra.mAdd, Semiring.left_distrib, sumAdd]

private theorem arbitrary_rightDistrib (x y z : Mat K m n) :
    arbitraryProduct (MatrixSuperalgebra.mAdd x y) z =
      MatrixSuperalgebra.mAdd (arbitraryProduct x z) (arbitraryProduct y z) := by
  funext i j
  simp only [arbitraryProduct, MatrixSuperalgebra.mAdd, parityPower_add,
    Semiring.right_distrib, sumAdd]

private theorem arbitrary_negMul (x y : Mat K m n) :
    arbitraryProduct (MatrixSuperalgebra.mNeg x) y = MatrixSuperalgebra.mNeg (arbitraryProduct x y) := by
  have h : ∀ (b : Bool) (x : U K m n), parityPower b (-x) = -parityPower b x := by
    intro b x
    cases b <;> first | rfl | exact parity_neg x
  funext i j
  simp only [arbitraryProduct, MatrixSuperalgebra.mNeg, h, Ring.neg_mul, sumNeg]

private theorem sumZeros {I : Type} (l : List I) :
    SuperTensorTrace.summation l (fun _ => (0 : U K m n)) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 0 + SuperTensorTrace.summation l (fun _ => (0 : U K m n)) = 0
    rw [AddCommMonoid.zero_add, ih]

private theorem sumPoint {I : Type} [DecidableEq I] (l : List I) (a : I) (v : U K m n)
    (nodup : l.Nodup) (mem : a ∈ l) :
    SuperTensorTrace.summation l (fun t => if t = a then v else 0) = v := by
  induction l with
  | nil => simp at mem
  | cons i l ih =>
    obtain ⟨avoid, unique⟩ := List.nodup_cons.mp nodup
    by_cases h : i = a
    · subst i
      have zero : SuperTensorTrace.summation l (fun t => if t = a then v else 0) = 0 := by
        unfold SuperTensorTrace.summation
        rw [List.map_congr_left (g := fun _ => 0)]
        · exact sumZeros _
        · intro t ht
          have neq : t ≠ a := fun e => avoid (e ▸ ht)
          simp only [neq, ite_false]
      change (if a = a then v else 0) + SuperTensorTrace.summation l (fun t => if t = a then v else 0) = v
      simp only [ite_true, zero, Semiring.add_zero]
    · have tail : a ∈ l := by simpa [List.mem_cons, Ne.symm h] using mem
      change (if i = a then v else 0) + SuperTensorTrace.summation l (fun t => if t = a then v else 0) = v
      simp only [h, ite_false, AddCommMonoid.zero_add, ih unique tail]

private theorem arbitrary_right_diag (x : Mat K m n) (a : U K m n) (i j : Fin (m+n)) :
    arbitraryProduct x (SuperTensorTrace.diagonalEmbedding a) i j = x i j * a := by
  rw [arbitraryProduct, ← sumPoint (List.finRange (m+n)) j (x i j * a)
    (List.nodup_finRange _) (List.mem_finRange j)]
  unfold SuperTensorTrace.summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases h : t = j
  · subst t
    simp only [SuperTensorTrace.diagonalEmbedding, eq_self, Bool.xor_self,
      parityPower, Bool.false_eq_true, ↓reduceIte]
  · simp only [SuperTensorTrace.diagonalEmbedding, h, ite_false, Semiring.mul_zero]

private abbrev scalarMat (a : K) : Mat K m n := SuperTensorTrace.diagonalEmbedding (coeff a)

private theorem arbitrary_left_scalar (x : Mat K m n) (a : K) (i j : Fin (m+n)) :
    arbitraryProduct (scalarMat a) x i j = coeff a * x i j := by
  have degree : HasDegree false (scalarMat (m := m) (n := n) a) := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [SuperTensorTrace.diagonalEmbedding, eq_self, parity_coeff,
        SuperTensorTrace.coefficientParity, Bool.xor_self, QuantumDefect.signed,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [SuperTensorTrace.diagonalEmbedding, h, ite_false, parity_zero,
        SuperTensorTrace.signed_zero]
  rw [arbitraryProduct_homogeneous _ _ _ degree, SuperTensorTrace.tensor_left_embedded]
  rfl

/-- Evaluate expressions by the raw signed matrix prescription for `Θ₋`. -/
def thetaExpr : Expr K (Root m n) → Mat K m n
  | .scalar a => scalarMat a
  | .generator a => CanonicalTensor.shiftedGenerator (CanonicalTensor.envelopingUnits K) a.1 a.2
  | .add a b => MatrixSuperalgebra.mAdd (thetaExpr a) (thetaExpr b)
  | .neg a => MatrixSuperalgebra.mNeg (thetaExpr a)
  | .mul a b => arbitraryProduct (thetaExpr a) (thetaExpr b)

private theorem thetaExpr_sign (bit : Bool) (e : Expr K (Root m n)) (i j : Fin (m+n)) :
    thetaExpr (TensorPresentation.signed bit e) i j = QuantumDefect.signed bit (thetaExpr e i j) := by
  cases bit <;> rfl

private theorem thetaExpr_delta (P : Prop) [Decidable P] (a : Root m n) (i j : Fin (m+n)) :
    thetaExpr (if P then .generator a else .scalar (0 : K)) i j =
      (if P then thetaExpr (.generator a) i j else 0) := by
  by_cases h : P <;> simp only [h, ite_true, ite_false]
  simp only [thetaExpr, coeff_zero, SuperTensorTrace.diagonalEmbedding, ite_self]

private theorem additive_from_signed_sub {R : Type} [Ring R] (q : Bool) (a b c d : R)
    (h : a - QuantumDefect.signed q b = c - QuantumDefect.signed q d) :
    a = QuantumDefect.signed q b + (c + QuantumDefect.signed (!q) d) := by
  cases q <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, Bool.not_false] at h ⊢ <;> grind

/-- The shifted matrix evaluation respects the associative presentation.
The target product is the associative product `arbitraryProduct`. -/
theorem thetaExpr_respects {a b : Expr K (Root m n)}
    (h : Rel (relations K m n) a b) : thetaExpr a = thetaExpr b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | addCongr _ _ ha hb => simp only [thetaExpr, ha, hb]
  | negCongr _ ha => simp only [thetaExpr, ha]
  | mulCongr _ _ ha hb => simp only [thetaExpr, ha, hb]
  | addZero =>
    funext i j
    simp only [thetaExpr, MatrixSuperalgebra.mAdd, SuperTensorTrace.diagonalEmbedding,
      coeff_zero, ite_self, Semiring.add_zero]
  | addComm => funext i j; exact Semiring.add_comm _ _
  | addAssoc => funext i j; exact Semiring.add_assoc _ _ _
  | negAdd =>
    funext i j
    simp only [thetaExpr, MatrixSuperalgebra.mAdd, MatrixSuperalgebra.mNeg,
      Ring.neg_add_cancel, SuperTensorTrace.diagonalEmbedding, coeff_zero, ite_self]
  | mulAssoc => apply arbitraryProduct_assoc
  | negMul => apply arbitrary_negMul
  | mulOne => funext i j; exact (arbitrary_right_diag _ _ i j).trans (Semiring.mul_one _)
  | oneMul => funext i j; exact (arbitrary_left_scalar _ _ i j).trans (Semiring.one_mul _)
  | mulZero =>
    funext i j
    simp only [thetaExpr, arbitrary_right_diag, coeff_zero, Semiring.mul_zero,
      SuperTensorTrace.diagonalEmbedding, ite_self]
  | zeroMul =>
    funext i j
    simp only [thetaExpr, arbitrary_left_scalar, coeff_zero, Semiring.zero_mul,
      SuperTensorTrace.diagonalEmbedding, ite_self]
  | leftDistrib => apply arbitrary_leftDistrib
  | rightDistrib => apply arbitrary_rightDistrib
  | scalarAdd a b =>
    funext i j
    by_cases h : i = j <;> simp only [thetaExpr, SuperTensorTrace.diagonalEmbedding, h,
      ite_true, ite_false, MatrixSuperalgebra.mAdd, coeff_add, Semiring.add_zero]
  | scalarNeg a =>
    funext i j
    by_cases h : i = j <;> simp only [thetaExpr, SuperTensorTrace.diagonalEmbedding, h,
      ite_true, ite_false, MatrixSuperalgebra.mNeg, coeff_neg, AddCommGroup.neg_zero]
  | scalarMul a b =>
    funext i j
    simp only [thetaExpr, arbitrary_left_scalar]
    by_cases h : i = j <;> simp only [SuperTensorTrace.diagonalEmbedding, h,
      ite_true, ite_false, Semiring.mul_zero]
    exact coeff_mul _ a b
  | scalarCentral c a =>
    funext i j
    simp only [thetaExpr, arbitrary_left_scalar, arbitrary_right_diag, coeff_central]
  | defining a b =>
    funext i j
    change arbitraryProduct (thetaExpr (.generator a)) (thetaExpr (.generator b)) i j =
      thetaExpr (TensorPresentation.signed (rootParity a && rootParity b)
        (.mul (.generator b) (.generator a))) i j + thetaExpr (bracketOfUnits m n a b) i j
    simp only [thetaExpr_sign, thetaExpr, MatrixSuperalgebra.mAdd,
      thetaExpr_delta]
    apply additive_from_signed_sub
    exact theta_relation_in_full_product a.1 a.2 b.1 b.2 i j

/-- The contragredient coproduct evaluation on the actual enveloping algebra. -/
def theta (x : U K m n) : Mat K m n := Quot.lift thetaExpr (fun _ _ h => thetaExpr_respects h) x

theorem theta_add (x y : U K m n) : theta (x+y) = MatrixSuperalgebra.mAdd (theta x) (theta y) :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

theorem theta_mul (x y : U K m n) : theta (x*y) = arbitraryProduct (theta x) (theta y) :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

end SignedMatrices

end EnvelopingParity

#print axioms EnvelopingParity.parityModel
#print axioms EnvelopingParity.parity_involution
#print axioms EnvelopingParity.untwistAll_product
#print axioms EnvelopingParity.arbitraryProduct_assoc
#print axioms EnvelopingParity.arbitraryProduct_homogeneous
#print axioms EnvelopingParity.canonical_tensor_even
#print axioms EnvelopingParity.shifted_generator_degree
#print axioms EnvelopingParity.canonical_commutes_in_full_product
#print axioms EnvelopingParity.theta_relation_in_full_product
#print axioms EnvelopingParity.thetaExpr_respects
#print axioms EnvelopingParity.theta_mul
