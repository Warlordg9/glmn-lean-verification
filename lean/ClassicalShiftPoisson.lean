import TraceMomentsAssembly
import TraceCoefficientEvaluation

/-! The concrete classical quasiderivative subalgebra is even and
Poisson-commutative for both brackets. It belongs to the actual
quadratic Hamiltonian kernel at a regular diagonal shift. -/
namespace ClassicalShiftPoisson

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonLaws SymmetricPoissonParity
open QuasiderivativeShiftAlgebra ShiftCentralizerAssembly
open SymmetricDirectionalDerivative (differentiate differentiate_add differentiate_mul differentiate_coeff differentiate_gen)
open SymmetricHamiltonian (twist twist_add twist_neg twist_mul twist_coeff twist_gen)
open SymmetricTranslation (Offset evenOffset diagonalOffset)

attribute [local instance] Semiring.natCast
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n

private theorem differentiate_neg (c : Offset K m n) (x : S K m n) :
    differentiate c (-x) = -differentiate c x := by
  have h := differentiate_add c x (-x)
  rw [AddCommGroup.add_neg_cancel] at h
  change differentiate c (coeff (0 : K)) = _ at h
  rw [differentiate_coeff] at h
  grind

/-- Differentiation along an even offset respects super parity. -/
theorem differentiate_twist (c : Offset K m n) (x : S K m n) :
    differentiate c (twist true x) = twist true (differentiate c x) := by
  refine Quot.inductionOn x ?_
  intro e
  change differentiate c (twist true (mk (S := 𝒮) e)) =
    twist true (differentiate c (mk (S := 𝒮) e))
  induction e with
  | scalar k =>
    simp only [mk_scalar, twist_coeff, differentiate_coeff, SymmetricHamiltonian.twist_zero]
  | generator a =>
    change differentiate c (twist true (sGen a)) = twist true (differentiate c (sGen a))
    have hg : twist true (sGen (K := K) a) = Signed (rootParity a) (sGen a) :=
      twist_gen true a
    have dg : differentiate c (sGen (K := K) a) = coeff (evenOffset c a) :=
      differentiate_gen c a
    rw [hg]
    cases h : rootParity a with
    | false =>
      change differentiate c (sGen a) = twist true (differentiate c (sGen a))
      rw [dg, twist_coeff]
    | true =>
      change differentiate c (-sGen a) = twist true (differentiate c (sGen a))
      rw [differentiate_neg, dg, twist_coeff]
      simp only [evenOffset, h, ite_true, coeff_zero, AddCommGroup.neg_zero]
  | add e f he hf => simp only [mk_add, twist_add, differentiate_add, he, hf]
  | neg e he => simp only [mk_neg, twist_neg, differentiate_neg, he]
  | mul e f he hf =>
    simp only [mk_mul, twist_mul, differentiate_mul, he, hf, twist_add]

variable [IsCharP K 0]
local notation "I" => Fin (m+n)

omit [IsCharP K 0] in
private theorem iterate_even (mu : I → K) (x : S K m n) (r : Nat)
    (hx : twist true x = x) :
    twist true (QuantumDefect.iterate (differentiate (diagonalOffset mu)) x r) =
      QuantumDefect.iterate (differentiate (diagonalOffset mu)) x r := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    let Dx := QuantumDefect.iterate (differentiate (diagonalOffset mu)) x r
    change twist true (differentiate (diagonalOffset mu) Dx) =
      differentiate (diagonalOffset mu) Dx
    rw [← differentiate_twist]
    exact congrArg (differentiate (diagonalOffset mu)) ih

theorem classical_generated_even (mu : I → K) {d : Nat} {x : S K m n}
    (hx : ClassicalGenerated mu d x) : Homogeneous false x := by
  apply homogeneous_of_twist
  change twist true x = x
  induction hx with
  | scalar c => exact twist_coeff true c
  | differentiate d r =>
    exact iterate_even mu _ r
      (twist_homogeneous true false (PoissonShiftCommutation.classical_supertrace_homogeneous (d+r)))
  | add hx hy ix iy => rw [twist_add, ix, iy]
  | mul hx hy ix iy => rw [twist_mul, ix, iy]

private theorem ordinary_zero_product {x y z : S K m n}
    (px : Homogeneous false x) (py : Homogeneous false y)
    (hy : poisson x y = 0) (hz : poisson x z = 0) : poisson x (y*z) = 0 := by
  rw [poisson_super_leibniz false false z px py, hy, hz, Semiring.zero_mul, Semiring.mul_zero]
  exact AddCommMonoid.zero_add _

private theorem frozen_zero_product (c : Offset K m n) {x y z : S K m n}
    (px : Homogeneous false x) (py : Homogeneous false y)
    (hy : frozen c x y = 0) (hz : frozen c x z = 0) : frozen c x (y*z) = 0 := by
  rw [AffinePoissonPencil.frozen_super_leibniz c false false z px py, hy, hz,
    Semiring.zero_mul, Semiring.mul_zero]
  exact AddCommMonoid.zero_add _

private theorem ordinary_flip_zero {x y : S K m n}
    (px : Homogeneous false x) (py : Homogeneous false y)
    (h : poisson x y = 0) : poisson y x = 0 := by
  rw [poisson_super_skew false false py px, h]
  exact AddCommGroup.neg_zero

private theorem frozen_flip_zero (c : Offset K m n) {x y : S K m n}
    (px : Homogeneous false x) (py : Homogeneous false y)
    (h : frozen c x y = 0) : frozen c y x = 0 := by
  rw [AffinePoissonPencil.frozen_super_skew c false false py px, h]
  exact AddCommGroup.neg_zero

private theorem generated_pairwise_zero (mu : I → K)
    (B : S K m n → S K m n → S K m n)
    (coeff_left : ∀ (c : K) y, B (coeff c) y = 0)
    (coeff_right : ∀ (c : K) x, B x (coeff c) = 0)
    (add_left : ∀ x y z, B (x+y) z = B x z+B y z)
    (add_right : ∀ x y z, B x (y+z) = B x y+B x z)
    (zero_product : ∀ {x y z}, Homogeneous false x → Homogeneous false y →
      B x y = 0 → B x z = 0 → B x (y*z) = 0)
    (flip_zero : ∀ {x y}, Homogeneous false x → Homogeneous false y → B x y = 0 → B y x = 0)
    (base : ∀ d e r s, B (classicalIterate mu d r) (classicalIterate mu e s) = 0)
    {d e : Nat} {x y : S K m n} (hx : ClassicalGenerated mu d x) (hy : ClassicalGenerated mu e y) :
    B x y = 0 := by
  have iterate_all (d r : Nat) {e : Nat} {y : S K m n} (hy : ClassicalGenerated mu e y) :
      B (classicalIterate mu d r) y = 0 := by
    have px := classical_generated_even mu (ClassicalGenerated.differentiate (mu := mu) d r)
    induction hy with
    | scalar c => exact coeff_right c _
    | differentiate e s => exact base d e r s
    | add h₁ h₂ ih₁ ih₂ => rw [add_right, ih₁, ih₂, AddCommMonoid.zero_add]
    | mul h₁ h₂ ih₁ ih₂ => exact zero_product px (classical_generated_even mu h₁) ih₁ ih₂
  have py := classical_generated_even mu hy
  induction hx with
  | scalar c => exact coeff_left c _
  | differentiate d r => exact iterate_all d r hy
  | add h₁ h₂ ih₁ ih₂ => rw [add_left, ih₁, ih₂, AddCommMonoid.zero_add]
  | mul h₁ h₂ ih₁ ih₂ =>
    have p₁ := classical_generated_even mu h₁
    have p₂ := classical_generated_even mu h₂
    exact flip_zero py (homogeneous_product false false p₁ p₂)
      (zero_product py p₁ (flip_zero p₁ py ih₁) (flip_zero p₂ py ih₂))

private theorem frozen_coeffs (c : Offset K m n) (a : K) (x : S K m n) :
    frozen c (coeff a) x = 0 ∧ frozen c x (coeff a) = 0 := by
  unfold frozen translated
  have sz : SymmetricTranslation.shift c (0 : S K m n) = 0 := SymmetricTranslation.shift_coeff c (0 : K)
  simp only [SymmetricTranslation.shift_coeff, poisson_coeff_left, poisson_coeff_right, sz, AddCommGroup.sub_self,
    and_self]

private theorem iterate_pair (mu : I → K) (d e r s : Nat) :
    poisson (classicalIterate mu d r) (classicalIterate mu e s) = 0 ∧
    frozen (diagonalOffset mu) (classicalIterate mu d r) (classicalIterate mu e s) = 0 := by
  rw [SupertraceTaylor.derivative_taylor mu d r, SupertraceTaylor.derivative_taylor mu e s]
  let a : K := Nat.cast (PBWDeletion.factorial r)
  let b : K := Nat.cast (PBWDeletion.factorial s)
  let X := SugawaraLeadingSymbol.classicalTraceCoefficient mu (d+r) d
  let Y := SugawaraLeadingSymbol.classicalTraceCoefficient mu (e+s) e
  change poisson ((coeff a : S K m n)*X) ((coeff b : S K m n)*Y) = 0 ∧
    frozen (diagonalOffset mu) ((coeff a : S K m n)*X) ((coeff b : S K m n)*Y) = 0
  have h := TraceCoefficientEvaluation.coefficients_commute mu (d+r) (e+s) d e (by omega) (by omega)
  change poisson X Y = 0 ∧ frozen (diagonalOffset mu) X Y = 0 at h
  rw [poisson_scale_left, poisson_scale_right, frozen_scale_left, frozen_scale_right,
    h.1, h.2, Semiring.mul_zero, Semiring.mul_zero]
  exact ⟨rfl,rfl⟩

/-- Every pair in the actual classical quasiderivative algebra commutes
for both ordinary and frozen Poisson brackets. -/
theorem generated_poisson_commute (mu : I → K) {d e : Nat} {x y : S K m n}
    (hx : ClassicalGenerated mu d x) (hy : ClassicalGenerated mu e y) :
    poisson x y = 0 ∧ frozen (diagonalOffset mu) x y = 0 := by
  constructor
  · exact generated_pairwise_zero mu poisson poisson_coeff_left poisson_coeff_right
      poisson_add_left poisson_add_right ordinary_zero_product ordinary_flip_zero
      (fun d e r s => (iterate_pair mu d e r s).1) hx hy
  · let c := diagonalOffset mu
    exact generated_pairwise_zero mu (frozen c) (fun a z => (frozen_coeffs c a z).1)
      (fun a z => (frozen_coeffs c a z).2) (frozen_add_left c) (frozen_add_right c)
      (frozen_zero_product c) (frozen_flip_zero c) (fun d e r s => (iterate_pair mu d e r s).2) hx hy

/-- The generated algebra is contained in the common kernel of the actual
quadratic shift Hamiltonians. -/
theorem inside_classical_kernel (mu : I → K) (simple : Function.Injective mu)
    {d : Nat} {x : S K m n} (hx : ClassicalGenerated mu d x) :
    ClassicalKernel mu x := by
  intro i
  have G := TraceMomentsAssembly.quadratic_generated mu simple i
  have h := (generated_poisson_commute mu G hx).1
  rwa [QuadraticPoissonComparison.poisson_G] at h

end ClassicalShiftPoisson

#print axioms ClassicalShiftPoisson.classical_generated_even
#print axioms ClassicalShiftPoisson.generated_poisson_commute
#print axioms ClassicalShiftPoisson.inside_classical_kernel
