import PBWSpanning
import SymmetricCartan

/-! Hamiltonian superderivations associated with linear functions on
the actual symmetric superalgebra of matrix units. -/
namespace SymmetricHamiltonian

open Lean.Grind TensorPresentation
open TensorPresentation.Expr

variable {K : Type} [CommRing K] {m n : Nat}

local notation "𝒮" => symmetricRelations (K := K) m n

local notation "sgn" => PBWSpanning.signed

private theorem signed_add {R : Type} [Ring R] (p : Bool) (x y : R) :
    sgn p (x+y) = sgn p x + sgn p y := by
  cases p <;> simp [PBWSpanning.signed, AddCommGroup.neg_add]

private theorem signed_mul {R : Type} [Ring R] (p q : Bool) (x y : R) :
    sgn p x * sgn q y = sgn (xor p q) (x*y) := by
  cases p <;> cases q <;> simp [PBWSpanning.signed, Ring.neg_mul, Ring.mul_neg,
    AddCommGroup.neg_neg]

private theorem signed_comp {R : Type} [Ring R] (p q : Bool) (x : R) :
    sgn p (sgn q x) = sgn (xor p q) x := by
  cases p <;> cases q <;> simp [PBWSpanning.signed, AddCommGroup.neg_neg]

private theorem signed_mul_left {R : Type} [Ring R] (p : Bool) (x y : R) :
    sgn p x * y = sgn p (x*y) := by
  cases p <;> simp [PBWSpanning.signed, Ring.neg_mul]

private theorem signed_mul_right {R : Type} [Ring R] (p : Bool) (x y : R) :
    x * sgn p y = sgn p (x*y) := by
  cases p <;> simp [PBWSpanning.signed, Ring.mul_neg]

private theorem generator_swap (b c : Root m n) :
    gen (S := 𝒮) b * gen c = sgn (rootParity b && rootParity c) (gen c * gen b) := by
  have h := defining_relation 𝒮 b c
  change _ = (sgn (rootParity b && rootParity c) (gen (S := 𝒮) c * gen b)) + 0 at h
  exact h.trans (AddCommMonoid.add_zero _)

private def twistedGenerator (p : Bool) (x : Root m n) : Symmetric K m n :=
  sgn (p && rootParity x) (gen x)

private def twistModel (p : Bool) : Model 𝒮 (Symmetric K m n) where
  c := coeff
  g := twistedGenerator p
  map_zero := coeff_zero _
  map_one := coeff_one _
  map_add := coeff_add _
  map_neg := coeff_neg _
  map_mul := coeff_mul _
  central := coeff_central _
  equations b c := by
    change twistedGenerator p b * twistedGenerator p c =
      sgn (rootParity b && rootParity c) (twistedGenerator p c * twistedGenerator p b) + 0
    rw [AddCommMonoid.add_zero]
    unfold twistedGenerator
    rw [signed_mul, signed_mul, generator_swap b c, signed_comp, signed_comp]
    congr 1
    cases p <;> cases rootParity b <;> cases rootParity c <;> rfl

/-- Twist by the parity automorphism in odd degree, and by the
identity in even degree. -/
def twist (p : Bool) (x : Symmetric K m n) : Symmetric K m n := realize _ (twistModel p) x

theorem twist_add (p : Bool) (x y : Symmetric K m n) :
    twist p (x+y) = twist p x + twist p y :=
  realize_add _ _ x y

theorem twist_mul (p : Bool) (x y : Symmetric K m n) :
    twist p (x*y) = twist p x * twist p y :=
  realize_mul _ _ x y

theorem twist_neg (p : Bool) (x : Symmetric K m n) :
    twist p (-x) = -twist p x :=
  realize_neg _ _ x

theorem twist_coeff (p : Bool) (c : K) :
    twist p (coeff (S := 𝒮) c) = coeff c := rfl

theorem twist_zero (p : Bool) : twist p (0 : Symmetric K m n) = 0 := rfl

theorem twist_gen (p : Bool) (x : Root m n) :
    twist p (gen (S := 𝒮) x) = sgn (p && rootParity x) (gen x) := rfl

theorem twist_even (x : Symmetric K m n) : twist false x = x := by
  refine Quot.inductionOn x ?_
  intro e
  change twist false (mk (S := 𝒮) e) = mk e
  induction e with
  | scalar c => exact twist_coeff false c
  | generator a => rfl
  | add x y hx hy => rw [mk_add, twist_add, hx, hy]
  | neg x hx => rw [mk_neg, twist_neg, hx]
  | mul x y hx hy => rw [mk_mul, twist_mul, hx, hy]

/-- The matrix-unit Lie bracket embedded in the symmetric
presentation as a linear element. -/
def linearBracket (a b : Root m n) : Symmetric K m n := mk (bracketOfUnits m n a b)

private theorem parity_path (a b : Root m n) (h : a.2 = b.1) :
    rootParity ((a.1,b.2) : Root m n) = xor (rootParity a) (rootParity b) := by
  simp only [rootParity, h]
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.1 <;>
    cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) b.1 <;>
    cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) b.2 <;> rfl

private theorem parity_return (a b : Root m n) (h : b.2 = a.1) :
    rootParity ((b.1,a.2) : Root m n) = xor (rootParity a) (rootParity b) := by
  rw [Bool.xor_comm]
  exact parity_path b a h

private theorem delta_swap (b c : Root m n) (P : Prop) [Decidable P]
    (p : Bool) (h : P → rootParity b = p) :
    mk (S := 𝒮) (if P then .generator b else .scalar 0) * gen c =
      sgn (p && rootParity c) (gen c * mk (if P then .generator b else .scalar 0)) := by
  by_cases hp : P
  · simp only [hp, ite_true]
    exact (generator_swap (K := K) b c).trans (by rw [← h hp]; rfl)
  · simp only [hp, ite_false, mk_scalar, coeff_zero, Semiring.zero_mul, Semiring.mul_zero,
      PBWSpanning.signed]
    split <;> simp [AddCommGroup.neg_zero]

private theorem expr_sign (p : Bool) (e : Expr K (Root m n)) :
    mk (S := 𝒮) (TensorPresentation.signed p e) = sgn p (mk e) := by
  cases p <;> rfl

theorem linear_bracket_swap (a b c : Root m n) :
    linearBracket (K := K) a b * gen c =
      sgn (xor (rootParity a) (rootParity b) && rootParity c) (gen c * linearBracket a b) := by
  let L : Expr K (Root m n) := if a.2 = b.1 then .generator (a.1,b.2) else .scalar 0
  let R : Expr K (Root m n) := if b.2 = a.1 then .generator (b.1,a.2) else .scalar 0
  let p := !(rootParity a && rootParity b)
  change mk (S := 𝒮) (.add L (TensorPresentation.signed p R)) * gen c = _
  unfold linearBracket
  change mk (S := 𝒮) (.add L (TensorPresentation.signed p R)) * gen c =
    sgn (xor (rootParity a) (rootParity b) && rootParity c)
      (gen c * mk (.add L (TensorPresentation.signed p R)))
  rw [mk_add, expr_sign, Semiring.right_distrib, Semiring.left_distrib, signed_add]
  rw [signed_mul_left, delta_swap _ _ _ _ (parity_path a b),
       delta_swap _ _ _ _ (parity_return a b), signed_mul_right, signed_comp, signed_comp,
       Bool.xor_comm p]

def derivationExpr (a : Root m n) : Expr K (Root m n) → Symmetric K m n
  | .scalar _ => 0
  | .generator b => linearBracket a b
  | .add x y => derivationExpr a x + derivationExpr a y
  | .neg x => -derivationExpr a x
  | .mul x y => derivationExpr a x * mk y + twist (rootParity a) (mk x) * derivationExpr a y

private theorem derivation_pair (a b c : Root m n) :
    derivationExpr (K := K) a (.mul (.generator b) (.generator c)) =
      linearBracket a b * gen c + sgn (rootParity a && rootParity b) (gen b) * linearBracket a c :=
  rfl

private theorem derivation_sign (a : Root m n) (p : Bool) (e : Expr K (Root m n)) :
    derivationExpr a (TensorPresentation.signed p e) = sgn p (derivationExpr a e) := by
  cases p <;> rfl

private theorem derivation_pair_swap (a b c : Root m n) :
    derivationExpr (K := K) a (.mul (.generator b) (.generator c)) =
      sgn (rootParity b && rootParity c)
        (derivationExpr a (.mul (.generator c) (.generator b))) := by
  rw [derivation_pair, derivation_pair, signed_add, signed_mul_left, signed_mul_left, signed_comp]
  rw [linear_bracket_swap a b c]
  rw [linear_bracket_swap a c b, signed_comp, AddCommMonoid.add_comm]
  congr 1
  · congr 1
    cases rootParity a <;> cases rootParity b <;> cases rootParity c <;> rfl
  · congr 1
    cases rootParity a <;> cases rootParity b <;> cases rootParity c <;> rfl

theorem derivationExpr_respects (a : Root m n) {x y : Expr K (Root m n)}
    (h : Rel 𝒮 x y) : derivationExpr a x = derivationExpr a y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | addCongr _ _ ha hb => simp only [derivationExpr, ha, hb]
  | negCongr _ ih => exact congrArg Neg.neg ih
  | @mulCongr x y u v h₁ h₂ hx hu =>
    have h₁' : mk (S := 𝒮) x = mk y := Quot.sound h₁
    have h₂' : mk (S := 𝒮) u = mk v := Quot.sound h₂
    simp only [derivationExpr, hx, hu, h₁', h₂']
  | addZero => simp only [derivationExpr, Semiring.add_zero]
  | addComm => exact Semiring.add_comm _ _
  | addAssoc => exact Semiring.add_assoc _ _ _
  | negAdd => exact Ring.neg_add_cancel _
  | mulAssoc =>
    simp [derivationExpr, mk_mul, twist_mul, Semiring.right_distrib, Semiring.left_distrib,
      Semiring.mul_assoc]
    grind
  | negMul =>
    simp [derivationExpr, mk_neg, twist_neg, Ring.neg_mul]
    grind
  | mulOne =>
    simp [derivationExpr, mk_scalar, coeff_one, Semiring.mul_one, Semiring.mul_zero,
      AddCommMonoid.add_zero]
  | oneMul =>
    rw [derivationExpr, derivationExpr, Semiring.zero_mul, AddCommMonoid.zero_add,
      mk_scalar, twist_coeff, coeff_one, Semiring.one_mul]
  | mulZero =>
    simp [derivationExpr, mk_scalar, coeff_zero, Semiring.mul_zero, AddCommMonoid.add_zero]
  | zeroMul =>
    simp [derivationExpr, mk_scalar, coeff_zero, twist_zero, Semiring.zero_mul,
      AddCommMonoid.zero_add]
  | leftDistrib =>
    simp [derivationExpr, mk_add, Semiring.left_distrib]
    grind
  | rightDistrib =>
    simp [derivationExpr, mk_add, twist_add, Semiring.right_distrib]
    grind
  | scalarAdd => simp [derivationExpr, Semiring.add_zero]
  | scalarNeg => simp [derivationExpr, AddCommGroup.neg_zero]
  | scalarMul => simp [derivationExpr, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero]
  | scalarCentral c x =>
    simp [derivationExpr, mk_scalar, twist_coeff, Semiring.zero_mul, Semiring.mul_zero,
      AddCommMonoid.add_zero, AddCommMonoid.zero_add, coeff_central]
  | defining b c =>
    change _ = derivationExpr a
      (TensorPresentation.signed (rootParity b && rootParity c) (.mul (.generator c) (.generator b))) + 0
    rw [AddCommMonoid.add_zero, derivation_sign]
    exact derivation_pair_swap a b c

/-- The Hamiltonian action of a matrix unit on the symmetric
superalgebra. This descends from the free expression algebra. -/
def hamiltonian (a : Root m n) (x : Symmetric K m n) : Symmetric K m n :=
  Quot.lift (derivationExpr a) (fun _ _ h => derivationExpr_respects a h) x

theorem hamiltonian_generator (a b : Root m n) :
    hamiltonian (K := K) a (gen b) = linearBracket a b := rfl

theorem hamiltonian_coeff (a : Root m n) (c : K) :
    hamiltonian a (coeff c) = 0 := rfl

theorem hamiltonian_add (a : Root m n) (x y : Symmetric K m n) :
    hamiltonian a (x+y) = hamiltonian a x + hamiltonian a y :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

theorem hamiltonian_leibniz (a : Root m n) (x y : Symmetric K m n) :
    hamiltonian a (x*y) = hamiltonian a x * y + twist (rootParity a) x * hamiltonian a y :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

private theorem linear_bracket_cartan (i : Fin (m+n)) (a : Root m n) :
    linearBracket (K := K) (i,i) a = coeff (SymmetricCartan.diagonalWeight i a) * gen a := by
  rcases a with ⟨u,v⟩
  have p : rootParity ((i,i) : Root m n) = false := Bool.xor_self _
  by_cases hu : i = u <;> by_cases hv : i = v
  · subst u
    subst v
    simp [linearBracket, TensorPresentation.signed, p, SymmetricCartan.diagonalWeight, mk_neg, AddCommGroup.sub_self,
      Semiring.zero_mul, AddCommGroup.add_neg_cancel, gen]
  · subst u
    simp [linearBracket, TensorPresentation.signed, p, SymmetricCartan.diagonalWeight, Ne.symm hv, hv,
      AddCommGroup.neg_zero, AddCommMonoid.add_zero, AddCommGroup.sub_eq_add_neg, Semiring.one_mul, gen]
  · subst v
    simp [linearBracket, TensorPresentation.signed, p, SymmetricCartan.diagonalWeight, hu, mk_neg,
      AddCommGroup.sub_eq_add_neg, AddCommMonoid.zero_add, Ring.neg_mul, Semiring.one_mul, gen]
  · simp [linearBracket, TensorPresentation.signed, p, SymmetricCartan.diagonalWeight, hu, Ne.symm hv, hv,
      AddCommGroup.neg_zero, AddCommMonoid.zero_add, AddCommGroup.sub_self, Semiring.zero_mul]

/-- On diagonal units, the Hamiltonian derivation is exactly the
Cartan weight operator already defined on the quotient. -/
theorem hamiltonian_diagonal_eq_cartan (i : Fin (m+n)) (x : Symmetric K m n) :
    hamiltonian (i,i) x = SymmetricCartan.cartan i x := by
  refine Quot.inductionOn x ?_
  intro e
  change derivationExpr (i,i) e = SymmetricCartan.weightedExpr (SymmetricCartan.diagonalWeight i) e
  have p : rootParity ((i,i) : Root m n) = false := Bool.xor_self _
  induction e with
  | scalar _ => rfl
  | generator a => exact linear_bracket_cartan i a
  | add x y hx hy => simp only [derivationExpr, SymmetricCartan.weightedExpr, hx, hy]
  | neg x hx => simp only [derivationExpr, SymmetricCartan.weightedExpr, hx]
  | mul x y hx hy => simp only [derivationExpr, SymmetricCartan.weightedExpr, hx, hy, p, twist_even]

theorem generator_twist_commutes (a : Root m n) (x : Symmetric K m n) :
    gen (S := 𝒮) a * twist (rootParity a) x = x * gen a := by
  refine Quot.inductionOn x ?_
  intro e
  change gen (S := 𝒮) a * twist (rootParity a) (mk e) = mk e * gen a
  induction e with
  | scalar c => exact (coeff_central _ c (gen a)).symm
  | generator b =>
    change gen (S := 𝒮) a * twist (rootParity a) (gen b) = gen b * gen a
    rw [twist_gen, signed_mul_right, generator_swap a b, signed_comp, Bool.xor_self]
    rfl
  | add x y hx hy =>
    rw [mk_add, twist_add, Semiring.left_distrib, hx, hy, Semiring.right_distrib]
  | neg x hx =>
    rw [mk_neg, twist_neg, Ring.mul_neg, hx, Ring.neg_mul]
  | mul x y hx hy =>
    rw [mk_mul, twist_mul, ← Semiring.mul_assoc, hx, Semiring.mul_assoc, hy, ← Semiring.mul_assoc]

/-- Multiplying an adjoint derivation by a generator of its parity
removes the twist in Leibniz's rule. -/
theorem multiplied_hamiltonian_leibniz (a b : Root m n) (h : rootParity a = rootParity b)
    (x y : Symmetric K m n) :
    gen (S := 𝒮) a * hamiltonian b (x*y) =
      (gen a * hamiltonian b x) * y + x * (gen a * hamiltonian b y) := by
  rw [hamiltonian_leibniz, Semiring.left_distrib, ← Semiring.mul_assoc, ← Semiring.mul_assoc,
    ← h, generator_twist_commutes, Semiring.mul_assoc x]

/-- The Hamiltonian action of the even quadratic element
`E_{ij} E_{ji}` on the symmetric presentation. -/
def quadraticHamiltonian (i j : Fin (m+n)) (x : Symmetric K m n) : Symmetric K m n :=
  gen (i,j) * hamiltonian (j,i) x +
    sgn (rootParity ((i,j) : Root m n)) (gen (j,i) * hamiltonian (i,j) x)

private theorem transpose_parity (i j : Fin (m+n)) :
    rootParity ((i,j) : Root m n) = rootParity ((j,i) : Root m n) :=
  Bool.xor_comm _ _

theorem quadraticHamiltonian_leibniz (i j : Fin (m+n)) (x y : Symmetric K m n) :
    quadraticHamiltonian i j (x*y) =
      quadraticHamiltonian i j x * y + x * quadraticHamiltonian i j y := by
  unfold quadraticHamiltonian
  rw [multiplied_hamiltonian_leibniz (i,j) (j,i) (transpose_parity i j),
    multiplied_hamiltonian_leibniz (j,i) (i,j) (transpose_parity j i)]
  simp only [signed_add, Semiring.right_distrib, Semiring.left_distrib,
    signed_mul_right, signed_mul_left]
  grind

theorem quadraticHamiltonian_add (i j : Fin (m+n)) (x y : Symmetric K m n) :
    quadraticHamiltonian i j (x+y) = quadraticHamiltonian i j x + quadraticHamiltonian i j y := by
  simp only [quadraticHamiltonian, hamiltonian_add, Semiring.left_distrib, signed_add]
  grind

theorem quadraticHamiltonian_generator (i j : Fin (m+n)) (a : Root m n) :
    quadraticHamiltonian (K := K) i j (gen a) =
      gen (i,j) * linearBracket (j,i) a +
        sgn (rootParity ((i,j) : Root m n)) (gen (j,i) * linearBracket (i,j) a) := rfl

theorem quadraticHamiltonian_coeff (i j : Fin (m+n)) (c : K) :
    quadraticHamiltonian i j (coeff c) = 0 := by
  cases h : rootParity ((i,j) : Root m n) <;>
    simp [quadraticHamiltonian, hamiltonian_coeff, Semiring.mul_zero, h,
      PBWSpanning.signed, AddCommGroup.neg_zero, AddCommMonoid.zero_add]

/-- The diagonal coordinate `xᵢᵢ = (-1)^(pᵢ) Eᵢᵢ`. -/
def diagonalCoordinate (i : Fin (m+n)) : Symmetric K m n :=
  sgn (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (gen (i,i))

/-- The Hamiltonian action of `wᵢⱼ = (-1)^(pⱼ) Eᵢⱼ Eⱼᵢ`. -/
def signedQuadraticHamiltonian (i j : Fin (m+n)) (x : Symmetric K m n) : Symmetric K m n :=
  sgn (MatrixSuperalgebra.coordinateParity (m := m) (n := n) j) (quadraticHamiltonian i j x)

private theorem linear_bracket_self_zero (i j : Fin (m+n)) (h : i ≠ j) :
    linearBracket (K := K) (i,j) (i,j) = 0 := by
  simp only [linearBracket, Ne.symm h, ite_false, mk_add, expr_sign, mk_scalar, coeff_zero,
    AddCommMonoid.zero_add]
  cases rootParity ((i,j) : Root m n) <;> simp [PBWSpanning.signed, AddCommGroup.neg_zero]

private theorem linear_bracket_opposite (i j : Fin (m+n)) :
    linearBracket (K := K) (i,j) (j,i) =
      gen (i,i) - sgn (rootParity ((i,j) : Root m n)) (gen (j,j)) := by
  simp only [linearBracket, eq_self, ite_true, mk_add, expr_sign, AddCommGroup.sub_eq_add_neg]
  change gen (S := 𝒮) (i,i) +
    sgn (!(rootParity ((i,j) : Root m n) && rootParity ((j,i) : Root m n))) (gen (j,j)) = _
  rw [← transpose_parity i j]
  cases rootParity ((i,j) : Root m n) <;> simp [PBWSpanning.signed, AddCommGroup.neg_neg]

theorem signedQuadraticHamiltonian_forward (i j : Fin (m+n)) (h : i ≠ j) :
    signedQuadraticHamiltonian (K := K) i j (gen (i,j)) =
      gen (i,j) * (diagonalCoordinate j - diagonalCoordinate i) := by
  simp only [signedQuadraticHamiltonian, quadraticHamiltonian_generator, linear_bracket_self_zero i j h,
    linear_bracket_opposite, Semiring.mul_zero]
  unfold diagonalCoordinate
  simp only [rootParity, AddCommGroup.sub_eq_add_neg]
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) i <;>
    cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) j <;>
    simp [PBWSpanning.signed, AddCommGroup.neg_zero, AddCommGroup.neg_neg, AddCommMonoid.add_zero,
      AddCommGroup.neg_add, Semiring.left_distrib, Ring.mul_neg]

theorem signedQuadraticHamiltonian_reverse (i j : Fin (m+n)) (h : i ≠ j) :
    signedQuadraticHamiltonian (K := K) i j (gen (j,i)) =
      gen (j,i) * (diagonalCoordinate i - diagonalCoordinate j) := by
  simp only [signedQuadraticHamiltonian, quadraticHamiltonian_generator,
    linear_bracket_self_zero j i (Ne.symm h), linear_bracket_opposite, Semiring.mul_zero,
    AddCommMonoid.zero_add]
  unfold diagonalCoordinate
  simp only [rootParity, AddCommGroup.sub_eq_add_neg]
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) i <;>
    cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) j <;>
    simp [PBWSpanning.signed, AddCommGroup.neg_neg, AddCommGroup.neg_add, Semiring.left_distrib,
      Ring.mul_neg]

/-- Weighted sums of paired Hamiltonian derivations. The coefficients
can be specialized to those of the argument-shift quadratic Hamiltonians. -/
def weightedQuadraticHamiltonian (weights : Fin (m+n) → K) (i : Fin (m+n))
    (x : Symmetric K m n) : Symmetric K m n :=
  (((List.finRange (m+n)).filter fun j => j ≠ i).map
    fun j => coeff (weights j) * quadraticHamiltonian i j x).sum

theorem weightedQuadraticHamiltonian_leibniz (weights : Fin (m+n) → K) (i : Fin (m+n))
    (x y : Symmetric K m n) :
    weightedQuadraticHamiltonian weights i (x*y) =
      weightedQuadraticHamiltonian weights i x * y + x * weightedQuadraticHamiltonian weights i y := by
  unfold weightedQuadraticHamiltonian
  generalize ((List.finRange (m+n)).filter fun j => j ≠ i) = indices
  induction indices with
  | nil => simp [Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero]
  | cons j rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, quadraticHamiltonian_leibniz]
    simp only [Semiring.left_distrib, Semiring.right_distrib, ← Semiring.mul_assoc]
    rw [coeff_central _ (weights j) x]
    grind

section Shift

variable {F : Type} [Field F]

/-- The Hamiltonian derivation for the quadratic argument-shift
element `G_i = ∑_{j≠i} wᵢⱼ/(μ_i-μ_j)`. -/
def shiftedHamiltonian (mu : Fin (m+n) → F) (i : Fin (m+n)) :
    Symmetric F m n → Symmetric F m n :=
  weightedQuadraticHamiltonian
    (fun j => sgn (MatrixSuperalgebra.coordinateParity (m := m) (n := n) j) ((mu i - mu j)⁻¹)) i

theorem shiftedHamiltonian_leibniz (mu : Fin (m+n) → F) (i : Fin (m+n))
    (x y : Symmetric F m n) :
    shiftedHamiltonian mu i (x*y) =
      shiftedHamiltonian mu i x * y + x * shiftedHamiltonian mu i y :=
  weightedQuadraticHamiltonian_leibniz _ _ _ _

end Shift

end SymmetricHamiltonian

#print axioms SymmetricHamiltonian.derivationExpr_respects
#print axioms SymmetricHamiltonian.hamiltonian_generator
#print axioms SymmetricHamiltonian.hamiltonian_leibniz

#print axioms SymmetricHamiltonian.quadraticHamiltonian_leibniz
#print axioms SymmetricHamiltonian.weightedQuadraticHamiltonian_leibniz

#print axioms SymmetricHamiltonian.signedQuadraticHamiltonian_forward
#print axioms SymmetricHamiltonian.signedQuadraticHamiltonian_reverse

#print axioms SymmetricHamiltonian.hamiltonian_diagonal_eq_cartan
#print axioms SymmetricHamiltonian.shiftedHamiltonian_leibniz
