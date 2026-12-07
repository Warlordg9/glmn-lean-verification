import QuadraticShiftSymbols

/-! Ring realization of the signed matrix target of the concrete coproduct
shift. All operations use the raw graded tensor coordinates. -/
namespace ConcreteShiftMatrices
open Lean.Grind TensorPresentation EnvelopingParity
open SuperTensorTrace (diagonalEmbedding summation)

variable {K : Type} [CommRing K] {m n : Nat}

abbrev U (K : Type) [CommRing K] (m n : Nat) := Enveloping K m n
abbrev I (m n : Nat) := Fin (m+n)

structure Tensor (K : Type) [CommRing K] (m n : Nat) where
  entries : Mat K m n

private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev δ (a : U K m n) : Tensor K m n := ⟨diagonalEmbedding a⟩

@[ext] theorem ext {x y : Tensor K m n} (h : ∀ i j, x.entries i j = y.entries i j) : x = y := by
  cases x; cases y
  congr
  funext i j
  exact h i j

private theorem sumAdd (ls : List (I m n)) (f g : I m n → U K m n) :
    summation ls (fun i => f i + g i) = summation ls f + summation ls g := by
  induction ls with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i ls ih =>
    change (f i+g i)+summation ls (fun j => f j+g j) = (f i+summation ls f)+(g i+summation ls g)
    rw [ih]
    grind

private theorem sumZero (ls : List (I m n)) : summation ls (fun _ => (0 : U K m n)) = 0 := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    change 0+summation ls (fun _ => (0 : U K m n)) = 0
    rw [ih, AddCommMonoid.zero_add]

private theorem sumPoint (ls : List (I m n)) (i : I m n) (x : U K m n)
    (unique : ls.Nodup) (inList : i ∈ ls) : summation ls (fun j => if j=i then x else 0) = x := by
  induction ls with
  | nil => simp at inList
  | cons j ls ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp unique
    by_cases h : j=i
    · subst j
      have hz : summation ls (fun j => if j=i then x else 0) = 0 := by
        unfold summation
        rw [List.map_congr_left (g := fun _ => 0)]
        · exact sumZero _
        · intro j hj
          have ne : j ≠ i := fun e => hn (e ▸ hj)
          simp only [ne, ite_false]
      change (if i=i then x else 0) + summation ls (fun j => if j=i then x else 0) = x
      simp only [ite_true, hz, Semiring.add_zero]
    · have htail : i ∈ ls := by simpa [List.mem_cons, Ne.symm h] using inList
      change (if j=i then x else 0) + summation ls (fun j => if j=i then x else 0) = x
      simp only [h, ite_false, AddCommMonoid.zero_add, ih hu htail]

private theorem power_add (t : Bool) (x y : U K m n) :
    parityPower t (x+y) = parityPower t x + parityPower t y := by
  cases t <;> first | rfl | exact parity_add x y

private theorem power_zero (t : Bool) : parityPower t (0 : U K m n) = 0 := by cases t <;> rfl

private theorem power_coeff (t : Bool) (c : K) : parityPower t (coeff (S := envelopingRelations m n) c) = coeff c := by
  cases t <;> rfl

/-- Exact right multiplication by an embedded coefficient. -/
theorem right_diag (x : Mat K m n) (a : U K m n) (i j : I m n) :
    arbitraryProduct x (diagonalEmbedding a) i j = x i j * a := by
  rw [arbitraryProduct, ← sumPoint (List.finRange (m+n)) j (x i j*a)
    (List.nodup_finRange _) (List.mem_finRange j)]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  by_cases h : k=j
  · subst k
    simp only [diagonalEmbedding, eq_self, Bool.xor_self, parityPower, Bool.false_eq_true, ↓reduceIte]
  · simp only [diagonalEmbedding, h, ite_false, Semiring.mul_zero]

/-- Left embedded multiplication crosses the numerical unit associated with
that matrix entry. -/
theorem left_diag (x : Mat K m n) (a : U K m n) (i j : I m n) :
    arbitraryProduct (diagonalEmbedding a) x i j = parityPower (xor (p i) (p j)) a * x i j := by
  rw [arbitraryProduct, ← sumPoint (List.finRange (m+n)) i (parityPower (xor (p i) (p j)) a * x i j)
    (List.nodup_finRange _) (List.mem_finRange i)]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  by_cases h : k=i
  · subst k
    simp only [diagonalEmbedding, eq_self, ite_true]
  · simp only [diagonalEmbedding, h, Ne.symm h, ite_false, power_zero, Semiring.zero_mul]

private def prod (x y : Tensor K m n) : Tensor K m n := ⟨arbitraryProduct x.entries y.entries⟩
private def add (x y : Tensor K m n) : Tensor K m n := ⟨fun i j => x.entries i j + y.entries i j⟩
private def neg (x : Tensor K m n) : Tensor K m n := ⟨fun i j => -x.entries i j⟩
private abbrev scalar (c : K) : Tensor K m n := δ (coeff c)

private def ppow (x : Tensor K m n) : Nat → Tensor K m n
  | 0 => scalar 1
  | n+1 => prod (ppow x n) x

attribute [local instance] Semiring.natCast Ring.intCast

instance : Ring (Tensor K m n) where
  add := add
  mul := prod
  neg := neg
  sub a b := add a (neg b)
  natCast := ⟨fun k => scalar (Nat.cast (R := K) k)⟩
  ofNat k := ⟨scalar (OfNat.ofNat (α := K) k)⟩
  nsmul := ⟨fun n a => prod (scalar (Nat.cast (R := K) n)) a⟩
  npow := ⟨ppow⟩
  intCast := ⟨fun k => scalar (Int.cast (R := K) k)⟩
  zsmul := ⟨fun n a => prod (scalar (Int.cast (R := K) n)) a⟩
  add_zero := by
    intro a; ext i j
    change a.entries i j + diagonalEmbedding (coeff (S := envelopingRelations m n) (0 : K)) i j = a.entries i j
    by_cases h : i=j <;> simp only [diagonalEmbedding, h, ite_true, ite_false,
      coeff_zero, Semiring.add_zero]
  add_comm := fun a b => ext fun i j => Semiring.add_comm _ _
  add_assoc := fun a b c => ext fun i j => Semiring.add_assoc _ _ _
  mul_assoc := by intro a b c; exact congrArg Tensor.mk (arbitraryProduct_assoc _ _ _)
  mul_one := by
    intro a; ext i j
    change arbitraryProduct a.entries (diagonalEmbedding (coeff (1 : K))) i j = a.entries i j
    rw [right_diag, coeff_one, Semiring.mul_one]
  one_mul := by
    intro a; ext i j
    change arbitraryProduct (diagonalEmbedding (coeff (1 : K))) a.entries i j = a.entries i j
    rw [left_diag, power_coeff, coeff_one, Semiring.one_mul]
  mul_zero := by
    intro a; ext i j
    change arbitraryProduct a.entries (diagonalEmbedding (coeff (0 : K))) i j =
      diagonalEmbedding (coeff (0 : K)) i j
    simp only [right_diag, coeff_zero, Semiring.mul_zero, diagonalEmbedding, ite_self]
  zero_mul := by
    intro a; ext i j
    change arbitraryProduct (diagonalEmbedding (coeff (0 : K))) a.entries i j =
      diagonalEmbedding (coeff (0 : K)) i j
    rw [left_diag, power_coeff, coeff_zero, Semiring.zero_mul]
    simp only [diagonalEmbedding, ite_self]
  left_distrib := by
    intro a b c; ext i j
    change (prod a (add b c)).entries i j = (add (prod a b) (prod a c)).entries i j
    simp only [prod, add, arbitraryProduct, Semiring.left_distrib, sumAdd]
  right_distrib := by
    intro a b c; ext i j
    change (prod (add a b) c).entries i j = (add (prod a c) (prod b c)).entries i j
    simp only [prod, add, arbitraryProduct, power_add, Semiring.right_distrib, sumAdd]
  neg_add_cancel := by
    intro a; ext i j
    change -a.entries i j + a.entries i j = diagonalEmbedding (coeff (0 : K)) i j
    simp only [Ring.neg_add_cancel, coeff_zero, diagonalEmbedding, ite_self]
  sub_eq_add_neg := fun _ _ => rfl
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := by
    intro k; ext i j
    change (scalar (K := K) (m := m) (n := n) (OfNat.ofNat (k+1))).entries i j =
      (scalar (OfNat.ofNat k)).entries i j + (scalar 1).entries i j
    by_cases h : i=j <;> simp only [diagonalEmbedding, h, ite_true, ite_false,
      Semiring.add_zero, Semiring.ofNat_succ (α := K) k, coeff_add]
  ofNat_eq_natCast := fun k => congrArg scalar (Semiring.ofNat_eq_natCast (α := K) k)
  neg_zsmul := by
    intro k a; ext i j
    change arbitraryProduct (diagonalEmbedding (coeff (Int.cast (R := K) (-k)))) a.entries i j =
      -arbitraryProduct (diagonalEmbedding (coeff (Int.cast (R := K) k))) a.entries i j
    simp only [left_diag, power_coeff]
    simp only [Ring.intCast_neg, coeff_neg, Ring.neg_mul]
  zsmul_natCast_eq_nsmul := by
    intro k a
    exact congrArg (fun c : K => prod (scalar c) a)
      ((Ring.intCast_ofNat (α := K) k).trans (Semiring.ofNat_eq_natCast k))
  intCast_ofNat := fun k => congrArg scalar (Ring.intCast_ofNat (α := K) k)
  intCast_neg := by
    intro k; ext i j
    change (scalar (K := K) (m := m) (n := n) (Int.cast (-k))).entries i j =
      -(scalar (Int.cast (R := K) k)).entries i j
    by_cases h : i=j <;> simp only [diagonalEmbedding, h, ite_true, ite_false,
      Ring.intCast_neg, coeff_neg, AddCommGroup.neg_zero]

@[simp] theorem entry_add (x y : Tensor K m n) (i j : I m n) :
    (x+y).entries i j = x.entries i j + y.entries i j := rfl
@[simp] theorem entry_neg (x : Tensor K m n) (i j : I m n) : (-x).entries i j = -x.entries i j := rfl
@[simp] theorem entry_sub (x y : Tensor K m n) (i j : I m n) :
    (x-y).entries i j = x.entries i j - y.entries i j := rfl
@[simp] theorem entry_mul (x y : Tensor K m n) : (x*y).entries = arbitraryProduct x.entries y.entries := rfl

/-- The diagonal embedding of the retained enveloping-algebra copy. -/
def embedding : QuantumDefect.Evaluation (U K m n) (Tensor K m n) where
  apply := δ
  map_add a b := by
    ext i j
    by_cases h : i=j <;> simp [h, diagonalEmbedding, Semiring.add_zero]
  map_mul a b := by
    ext i j
    change diagonalEmbedding (a*b) i j = arbitraryProduct (diagonalEmbedding a) (diagonalEmbedding b) i j
    rw [right_diag]
    by_cases h : i=j <;> simp [h, diagonalEmbedding, Semiring.zero_mul]
  map_one := rfl

/-- The contragredient coproduct evaluation as an actual ring evaluation. -/
def shifted : QuantumDefect.Evaluation (U K m n) (Tensor K m n) where
  apply := fun x => ⟨theta x⟩
  map_add a b := congrArg Tensor.mk (theta_add a b)
  map_mul a b := congrArg Tensor.mk (theta_mul a b)
  map_one := rfl

private theorem sign_add {R : Type} [Ring R] (q : Bool) (x y : R) :
    QuantumDefect.signed q (x+y) = QuantumDefect.signed q x + QuantumDefect.signed q y := by
  cases q <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem sign_mul_left {R : Type} [Ring R] (q : Bool) (a b : R) :
    QuantumDefect.signed q (a*b) = a * QuantumDefect.signed q b := by
  cases q <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte, Ring.mul_neg]

private theorem sign_mul_right {R : Type} [Ring R] (q : Bool) (a b : R) :
    QuantumDefect.signed q (a*b) = QuantumDefect.signed q a * b := by
  cases q <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte, Ring.neg_mul]

private theorem sumLeft (ls : List (I m n)) (a : U K m n) (f : I m n → U K m n) :
    summation ls (fun i => a*f i) = a * summation ls f := by
  induction ls with
  | nil => exact (Semiring.mul_zero _).symm
  | cons i ls ih =>
    change a*f i+summation ls (fun j => a*f j) = a*(f i+summation ls f)
    rw [ih, Semiring.left_distrib]

private theorem sumRight (ls : List (I m n)) (a : U K m n) (f : I m n → U K m n) :
    summation ls (fun i => f i*a) = summation ls f * a := by
  induction ls with
  | nil => exact (Semiring.zero_mul _).symm
  | cons i ls ih =>
    change f i*a+summation ls (fun j => f j*a) = (f i+summation ls f)*a
    rw [ih, Semiring.right_distrib]

/-- The diagonal weighted partial supertrace on the concrete tensor ring. -/
def partialTrace (mu : I m n → K) : QuantumDefect.BimoduleTrace (embedding (K := K) (m := m) (n := n)) where
  additive := ⟨fun x => SuperTensorTrace.weightedTrace (fun i => coeff (mu i)) x.entries, by
    intro a b
    simp only [SuperTensorTrace.weightedTrace, entry_add, Semiring.left_distrib, sign_add, sumAdd]⟩
  map_left a b := by
    unfold SuperTensorTrace.weightedTrace
    rw [← sumLeft]
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change QuantumDefect.signed (p i) (coeff (mu i) * arbitraryProduct (diagonalEmbedding a) b.entries i i) = _
    rw [left_diag, Bool.xor_self]
    have power_false : parityPower false a = a := rfl
    rw [power_false, ← Semiring.mul_assoc, coeff_central, Semiring.mul_assoc, sign_mul_left]
  map_right b a := by
    unfold SuperTensorTrace.weightedTrace
    rw [← sumRight]
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change QuantumDefect.signed (p i) (coeff (mu i) * arbitraryProduct b.entries (diagonalEmbedding a) i i) = _
    rw [right_diag, ← Semiring.mul_assoc, sign_mul_right]

/-- The actual weighted derivative obtained when applying the abstract
trace identities to the concrete algebra. -/
theorem directional_matches {F : Type} [Field F] (mu : I m n → F) (x : U F m n) :
    QuantumDefect.directional shifted (partialTrace mu) x = QuadraticShiftSymbols.directional mu x := by
  rw [QuadraticShiftSymbols.directional_eq_trace]
  rfl

/-- Weighted commutator defect for the manuscript's actual diagonal parameter and `Tᵢ`. -/
def defect {F : Type} [Field F] (mu : I m n → F) (i : I m n) (a : U F m n) : U F m n :=
  QuantumDefect.defect shifted (partialTrace mu) (QuadraticShiftSymbols.T mu i) a

/-- The commutator identity of Appendix A in the actual enveloping algebra. -/
theorem directional_bracket_T {F : Type} [Field F] (mu : I m n → F) (i : I m n) (a : U F m n) :
    QuadraticShiftSymbols.directional mu (QuantumDefect.bracket (QuadraticShiftSymbols.T mu i) a) =
      QuantumDefect.bracket (QuadraticShiftSymbols.T mu i) (QuadraticShiftSymbols.directional mu a) -
      defect mu i a := by
  simp only [← directional_matches, defect]
  apply QuantumDefect.directional_bracket
  rw [directional_matches]
  obtain ⟨c, hc⟩ := QuadraticShiftSymbols.directional_T_scalar mu i
  rw [hc, QuantumDefect.bracket, coeff_central, AddCommGroup.sub_self]

/-- The canonical tensor in the concrete two-factor ring. -/
def invariant : Tensor K m n := ⟨CanonicalTensor.invariantTensor (CanonicalTensor.envelopingUnits K)⟩

private theorem scalar_commutes (c : K) (x : Tensor K m n) : scalar c * x = x * scalar c := by
  ext i j
  change arbitraryProduct (diagonalEmbedding (coeff c)) x.entries i j =
    arbitraryProduct x.entries (diagonalEmbedding (coeff c)) i j
  rw [left_diag, power_coeff, right_diag, coeff_central]

/-- The actual image of the whole contragredient coproduct evaluation
commutes with `E₀`. This uses induction on representative expressions. -/
theorem shifted_commutes_invariant (x : U K m n) : shifted.apply x * invariant = invariant * shifted.apply x := by
  refine Quot.inductionOn x ?_
  intro t
  change (Tensor.mk (thetaExpr t)) * invariant = invariant * (Tensor.mk (thetaExpr t))
  induction t with
  | scalar c => exact scalar_commutes c _
  | generator a =>
    exact congrArg Tensor.mk (canonical_commutes_in_full_product a.1 a.2)
  | add a b ha hb =>
    change (Tensor.mk (thetaExpr a) + Tensor.mk (thetaExpr b)) * invariant =
      invariant * (Tensor.mk (thetaExpr a) + Tensor.mk (thetaExpr b))
    rw [Semiring.left_distrib, Semiring.right_distrib, ha, hb]
  | neg a ha =>
    change (-Tensor.mk (thetaExpr a)) * invariant = invariant * (-Tensor.mk (thetaExpr a))
    rw [Ring.neg_mul, Ring.mul_neg, ha]
  | mul a b ha hb =>
    change (Tensor.mk (thetaExpr a) * Tensor.mk (thetaExpr b)) * invariant =
      invariant * (Tensor.mk (thetaExpr a) * Tensor.mk (thetaExpr b))
    rw [Semiring.mul_assoc, hb, ← Semiring.mul_assoc, ha, Semiring.mul_assoc]

/-- An even central element commutes with every tensor after embedding it
into the retained enveloping-algebra factor. -/
theorem embedded_even_central (z : U K m n) (x : Tensor K m n)
    (even : parityAutomorphism z = z) (central : ∀ a : U K m n, z*a = a*z) :
    embedding.apply z * x = x * embedding.apply z := by
  ext i j
  change arbitraryProduct (diagonalEmbedding z) x.entries i j =
    arbitraryProduct x.entries (diagonalEmbedding z) i j
  rw [left_diag, right_diag]
  have fix (q : Bool) : parityPower q z = z := by cases q <;> first | rfl | exact even
  rw [fix, central]

/-- The initial difference tensor for an even central `z` commutes with `E₀`,
a concrete premise in the seed calculation of the Appendix. -/
theorem central_difference_commutes_invariant (z : U K m n)
    (even : parityAutomorphism z = z) (central : ∀ a : U K m n, z*a = a*z) :
    QuantumDefect.diff embedding shifted z * invariant = invariant * QuantumDefect.diff embedding shifted z := by
  unfold QuantumDefect.diff
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg]
  rw [embedded_even_central z _ even central, shifted_commutes_invariant]

/-- The shifted generators commute with the initial difference tensor. -/
theorem central_difference_commutes_shifted (z x : U K m n)
    (even : parityAutomorphism z = z) (central : ∀ a : U K m n, z*a = a*z) :
    shifted.apply x * QuantumDefect.diff embedding shifted z =
      QuantumDefect.diff embedding shifted z * shifted.apply x := by
  unfold QuantumDefect.diff
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg]
  rw [← embedded_even_central z _ even central, ← shifted.map_mul, ← shifted.map_mul, central]

private theorem parity_sign (b : Bool) (x : U K m n) :
    parityAutomorphism (QuantumDefect.signed b x) = QuantumDefect.signed b (parityAutomorphism x) := by
  cases b <;> first | rfl | exact parity_neg x

private theorem power_sign (a b : Bool) (x : U K m n) :
    parityPower a (QuantumDefect.signed b x) = QuantumDefect.signed b (parityPower a x) := by
  cases a <;> first | rfl | exact parity_sign b x

private theorem parity_power (a : Bool) (x : U K m n) :
    parityAutomorphism (parityPower a x) = parityPower a (parityAutomorphism x) := by
  cases a <;> rfl

private theorem parity_sum (ls : List (I m n)) (f : I m n → U K m n) :
    parityAutomorphism (summation ls f) = summation ls (fun i => parityAutomorphism (f i)) := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    change parityAutomorphism (f i+summation ls f) =
      parityAutomorphism (f i) + summation ls (fun j => parityAutomorphism (f j))
    rw [parity_add, ih]

private theorem sign_sum (ls : List (I m n)) (f : I m n → U K m n) (b : Bool) :
    QuantumDefect.signed b (summation ls f) = summation ls (fun i => QuantumDefect.signed b (f i)) := by
  induction ls with
  | nil => exact SuperTensorTrace.signed_zero b
  | cons i ls ih =>
    change QuantumDefect.signed b (f i+summation ls f) =
      QuantumDefect.signed b (f i) + summation ls (fun j => QuantumDefect.signed b (f j))
    rw [sign_add, ih]

/-- The parity automorphism of the numerical tensor factor and the retained algebra together. -/
def tensorParity (x : Tensor K m n) : Tensor K m n :=
  ⟨fun i j => QuantumDefect.signed (xor (p i) (p j)) (parityAutomorphism (x.entries i j))⟩

@[simp] theorem tensorParity_add (x y : Tensor K m n) : tensorParity (x+y) = tensorParity x+tensorParity y := by
  ext i j
  simp only [tensorParity, entry_add, parity_add, sign_add]

@[simp] theorem tensorParity_neg (x : Tensor K m n) : tensorParity (-x) = -tensorParity x := by
  ext i j
  unfold tensorParity
  simp only [entry_neg, parity_neg]
  cases (xor (p i) (p j)) <;> rfl

private theorem xor_path (a b c : Bool) : (xor (xor a b) (xor b c)) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] theorem tensorParity_mul (x y : Tensor K m n) : tensorParity (x*y) = tensorParity x*tensorParity y := by
  ext i j
  simp only [tensorParity, entry_mul, arbitraryProduct, parity_sum, sign_sum]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [parity_mul, parity_power, power_sign, ← SuperTensorTrace.sign_product,
    SuperTensorTrace.sign_composition, xor_path]

private theorem tensorParity_sub (x y : Tensor K m n) : tensorParity (x-y) = tensorParity x-tensorParity y := by
  simp only [Ring.sub_eq_add_neg, tensorParity_add, tensorParity_neg]

private theorem parity_fixed_diagonal (a : U K m n) :
    tensorParity (embedding.apply a) = embedding.apply (parityAutomorphism a) := by
  ext i j
  by_cases h : i = j
  · subst j
    change QuantumDefect.signed (xor (p i) (p i)) (parityAutomorphism (if i=i then a else 0)) =
      if i=i then parityAutomorphism a else 0
    simp only [Bool.xor_self, QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte]
  · change QuantumDefect.signed (xor (p i) (p j)) (parityAutomorphism
       (if i=j then a else 0)) = if i=j then parityAutomorphism a else 0
    have z : parityAutomorphism (0 : U K m n) = 0 := rfl
    simp only [h, ite_false, z, SuperTensorTrace.signed_zero]

private theorem signed_entries (b : Bool) (x : Tensor K m n) (i j : I m n) :
    (QuantumDefect.signed b x).entries i j = QuantumDefect.signed b (x.entries i j) := by
  cases b <;> rfl

/-- Parity commutes with the concrete contragredient coproduct evaluation. -/
theorem tensorParity_shifted (a : U K m n) :
    tensorParity (shifted.apply a) = shifted.apply (parityAutomorphism a) := by
  refine Quot.inductionOn a ?_
  intro t
  change tensorParity (shifted.apply (mk t)) = shifted.apply (parityAutomorphism (mk t))
  induction t with
  | scalar c =>
    change tensorParity (embedding.apply (coeff c)) = embedding.apply (coeff c)
    exact parity_fixed_diagonal (coeff c)
  | generator a =>
    change tensorParity (shifted.apply (gen a)) = shifted.apply (parityAutomorphism (gen a))
    rw [parity_gen]
    have shiftSign (b : Bool) (x : U K m n) : shifted.apply (QuantumDefect.signed b x) =
        QuantumDefect.signed b (shifted.apply x) := by
      cases b
      · rfl
      · exact Quot.inductionOn x (fun _ => rfl)
    rw [shiftSign]
    ext i j
    have deg := shifted_generator_degree (K := K) a.1 a.2 i j
    change parityAutomorphism ((shifted.apply (gen a)).entries i j) = _ at deg
    rw [signed_entries]
    change QuantumDefect.signed (xor (p i) (p j))
      (parityAutomorphism ((shifted.apply (gen a)).entries i j)) = _
    rw [deg, SuperTensorTrace.sign_composition]
    congr 1
    change (xor (xor (p i) (p j)) (xor (rootParity a) (xor (p i) (p j)))) = rootParity a
    cases (xor (p i) (p j)) <;> cases rootParity a <;> rfl
  | add a b ha hb => rw [mk_add, parity_add, shifted.map_add, shifted.map_add, tensorParity_add, ha, hb]
  | mul a b ha hb => rw [mk_mul, parity_mul, shifted.map_mul, shifted.map_mul, tensorParity_mul, ha, hb]
  | neg a ha =>
    have shiftNeg (x : U K m n) : shifted.apply (-x) = -shifted.apply x :=
      Quot.inductionOn x (fun _ => rfl)
    rw [mk_neg, parity_neg, shiftNeg, shiftNeg, tensorParity_neg, ha]

/-- The concrete matrix difference is compatible with the total tensor grading. -/
theorem tensorParity_difference (a : U K m n) :
    tensorParity (QuantumDefect.diff embedding shifted a) =
      QuantumDefect.diff embedding shifted (parityAutomorphism a) := by
  unfold QuantumDefect.diff
  rw [tensorParity_sub, parity_fixed_diagonal, tensorParity_shifted]

/-- Homogeneity of the difference for an even input. This makes the
supertrace cyclicity formula applicable to `D₀z`. -/
theorem difference_even (a : U K m n) (even : parityAutomorphism a = a) :
    HasDegree false (QuantumDefect.diff embedding shifted a).entries := by
  intro i j
  have h := tensorParity_difference a
  rw [even] at h
  have e := congrArg (fun x : Tensor K m n => x.entries i j) h
  change QuantumDefect.signed (xor (p i) (p j))
    (parityAutomorphism ((QuantumDefect.diff embedding shifted a).entries i j)) =
    (QuantumDefect.diff embedding shifted a).entries i j at e
  have e' := congrArg (QuantumDefect.signed (xor (p i) (p j))) e
  simpa only [SuperTensorTrace.sign_involution, SuperTensorTrace.coefficientParity, Bool.false_xor] using e'

end ConcreteShiftMatrices

#print axioms ConcreteShiftMatrices.embedding
#print axioms ConcreteShiftMatrices.shifted
#print axioms ConcreteShiftMatrices.partialTrace
#print axioms ConcreteShiftMatrices.directional_bracket_T
#print axioms ConcreteShiftMatrices.shifted_commutes_invariant
#print axioms ConcreteShiftMatrices.central_difference_commutes_invariant
#print axioms ConcreteShiftMatrices.central_difference_commutes_shifted
#print axioms ConcreteShiftMatrices.tensorParity_shifted
#print axioms ConcreteShiftMatrices.tensorParity_difference
#print axioms ConcreteShiftMatrices.difference_even
