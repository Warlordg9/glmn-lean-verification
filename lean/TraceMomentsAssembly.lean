import QuadraticTraceMoment
import SupertraceTaylor

/-! Regular diagonal shifts recover the diagonal generators and each
quadratic Hamiltonian from the concrete linear and quadratic trace
coefficients. The expressions admit their checked quasiderivative
lifts by the Taylor theorem. -/
namespace TraceMomentsAssembly

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open QuadraticMomentSpan QuadraticDividedDifference QuadraticTraceMoment
open SugawaraLeadingSymbol (classicalTraceCoefficient signedUnit)
open QuasiderivativeShiftAlgebra
open SuperTensorTrace (summation)

attribute [local instance] Semiring.natCast
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "𝒮" => symmetricRelations (K := K) m n

private abbrev p (i : I) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev scale (a : K) (x : S K m n) : S K m n := coeff a*x

private theorem scale_sum (a : K) (xs : List I) (f : I → S K m n) :
    scale a (summation xs f) = summation xs (fun i => scale a (f i)) := by
  induction xs with
  | nil => exact Semiring.mul_zero _
  | cons i xs ih =>
    change scale a (f i+summation xs f) = scale a (f i)+summation xs (fun j => scale a (f j))
    unfold scale at ih ⊢
    rw [Semiring.left_distrib, ih]

theorem trace_linear_eq_moment (mu : I → K) (k : Nat) :
    classicalTraceCoefficient mu (k+1) 1 =
      scale (((k+1 : Nat) : K)) (moment mu (fun i => sGen (i,i)) k) := by
  change summation (List.finRange (m+n)) (fun i =>
    usigned (p i) (SugawaraLeadingSymbol.classicalCoefficient mu (k+1) 1 i i)) = _
  unfold moment weighted
  rw [scale_sum]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have h : SugawaraLeadingSymbol.classicalCoefficient mu (k+1) 1 i i =
      scale (geometric (mu i) (mu i) (k+1)) (signedUnit (P := 𝒮) i i) := entry_linear mu (k+1) i i
  rw [h, geometric_diagonal_succ]
  change usigned (p i) ((coeff ((((k+1 : Nat) : K)) * mu i^k) : S K m n)*
      usigned (p i) (sGen (i,i))) =
    (coeff (((k+1 : Nat) : K)) : S K m n)*((coeff (mu i^k) : S K m n)*sGen (i,i))
  rw [coeff_mul, Semiring.mul_assoc]
  cases p i <;> simp [PBWSupercommutator.signed, Ring.mul_neg, AddCommGroup.neg_neg]

variable [IsCharP K 0]

omit [IsCharP K 0] in
private theorem generated_scale (mu : I → K) {d : Nat} {x : S K m n}
    (c : K) (h : ClassicalGenerated mu d x) : ClassicalGenerated mu d (scale c x) := by
  have h' := ClassicalGenerated.mul (.scalar (mu := mu) c) h
  rwa [Nat.zero_add] at h'

omit [IsCharP K 0] in
private theorem generated_zero (mu : I → K) (d : Nat) : ClassicalGenerated mu d (0 : S K m n) := by
  have h := generated_scale mu 0 (ClassicalGenerated.differentiate (mu := mu) d 0)
  change ClassicalGenerated mu d ((coeff (0 : K) : S K m n)*classicalIterate mu d 0) at h
  rwa [coeff_zero, Semiring.zero_mul] at h

omit [IsCharP K 0] in
private theorem generated_sub (mu : I → K) {d : Nat} {x y : S K m n}
    (hx : ClassicalGenerated mu d x) (hy : ClassicalGenerated mu d y) :
    ClassicalGenerated mu d (x-y) := by
  have h := ClassicalGenerated.add hx (generated_scale mu (-1) hy)
  change ClassicalGenerated mu d (x + (coeff (-1 : K) : S K m n)*y) at h
  rw [coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul, ← AddCommGroup.sub_eq_add_neg] at h
  exact h

omit [IsCharP K 0] in
private theorem generated_unscale (mu : I → K) {d : Nat} {x : S K m n}
    (c : K) (nonzero : c ≠ 0) (h : ClassicalGenerated mu d (scale c x)) : ClassicalGenerated mu d x := by
  have h' := generated_scale mu c⁻¹ h
  change ClassicalGenerated mu d ((coeff c⁻¹ : S K m n)*((coeff c : S K m n)*x)) at h'
  rwa [← Semiring.mul_assoc, ← coeff_mul, Field.inv_mul_cancel nonzero, coeff_one, Semiring.one_mul] at h'

private theorem factorial_nonzero (r : Nat) : PBWDeletion.factorial r ≠ 0 := by
  induction r with
  | zero => decide
  | succ r ih => exact Nat.mul_ne_zero (Nat.succ_ne_zero r) ih

theorem trace_coefficient_generated (mu : I → K) (d r : Nat) :
    ClassicalGenerated mu d (classicalTraceCoefficient mu (d+r) d) := by
  let c : K := Nat.cast (PBWDeletion.factorial r)
  apply generated_unscale mu c (Field.natCast_ne_zero (factorial_nonzero r))
  have h := ClassicalGenerated.differentiate (mu := mu) d r
  rw [SupertraceTaylor.derivative_taylor] at h
  exact h

omit [IsCharP K 0] in
private theorem generated_momentCombination (mu : I → K) (f : I → S K m n)
    (d r : Nat) (cs : List K)
    (mom : ∀ j, ClassicalGenerated mu d (moment mu f j)) :
    ClassicalGenerated mu d (momentCombination mu f r cs) := by
  induction cs generalizing r with
  | nil => exact generated_zero mu d
  | cons c cs ih => exact .add (generated_scale mu c (mom r)) (ih (r+1))

private theorem linear_moments_generated (mu : I → K) (r : Nat) :
    ClassicalGenerated mu 1 (moment mu (fun i => sGen (i,i)) r) := by
  apply generated_unscale mu (((r+1 : Nat) : K)) (Field.natCast_ne_zero (Nat.succ_ne_zero r))
  rw [← trace_linear_eq_moment]
  have h := trace_coefficient_generated mu 1 r
  simpa only [Nat.add_comm 1 r] using h

/-- At distinct diagonal entries every individual Cartan generator belongs
to the degree-one part of the classical quasiderivative algebra. -/
theorem diagonal_generated (mu : I → K) (simple : Function.Injective mu) (i : I) :
    ClassicalGenerated mu 1 (sGen (i,i)) := by
  obtain ⟨cs, _, eq⟩ := component_as_moments mu simple (fun j => sGen (j,j)) i
  rw [← eq]
  exact generated_momentCombination mu _ 1 0 cs (linear_moments_generated mu)

omit [IsCharP K 0] in
private theorem generated_sum (mu : I → K) (d : Nat) (xs : List I) (f : I → S K m n)
    (terms : ∀ i ∈ xs, ClassicalGenerated mu d (f i)) :
    ClassicalGenerated mu d (summation xs f) := by
  induction xs with
  | nil => exact generated_zero mu d
  | cons i xs ih =>
    exact .add (terms i (by simp)) (ih (fun j hj => terms j (by simp [hj])))

theorem diagonal_correction_generated (mu : I → K) (simple : Function.Injective mu) (k : Nat) :
    ClassicalGenerated mu 2 (diagonalCorrection mu k) := by
  unfold diagonalCorrection
  apply generated_sum
  intro i _
  have g := diagonal_generated mu simple i
  exact generated_scale mu _ (generated_scale mu _ (ClassicalGenerated.mul g g))

theorem quadratic_moments_generated (mu : I → K) (simple : Function.Injective mu) (r : Nat) :
    ClassicalGenerated mu 2 (moment mu (QuadraticShiftSymbols.G mu) r) := by
  cases r with
  | zero =>
    rw [QuadraticMomentPairing.zeroth_moment_zero]
    exact generated_zero mu 2
  | succ r =>
    let k := r+1
    change ClassicalGenerated mu 2 (moment mu (QuadraticShiftSymbols.G mu) k)
    apply generated_unscale mu (((k+1 : Nat) : K)) (Field.natCast_ne_zero (Nat.succ_ne_zero k))
    have trace : ClassicalGenerated mu 2 (classicalTraceCoefficient mu (k+1) 2) := by
      have h := trace_coefficient_generated mu 2 r
      simpa only [k, show 2+r=r+1+1 by omega] using h
    have eq := trace_quadratic_eq_moment mu simple k
    change classicalTraceCoefficient mu (k+1) 2 = scale (((k+1 : Nat) : K))
      (moment mu (QuadraticShiftSymbols.G mu) k) + diagonalCorrection mu (k+1) at eq
    have h := generated_sub mu trace (diagonal_correction_generated mu simple (k+1))
    rw [eq, AddCommGroup.add_sub_cancel] at h
    exact h

/-- Each classical quadratic shift Hamiltonian is generated by actual
classical quasiderivatives of the finite supertraces. -/
theorem quadratic_generated (mu : I → K) (simple : Function.Injective mu) (i : I) :
    ClassicalGenerated mu 2 (QuadraticShiftSymbols.G mu i) := by
  obtain ⟨cs, _, eq⟩ := component_as_moments mu simple (QuadraticShiftSymbols.G mu) i
  rw [← eq]
  exact generated_momentCombination mu _ 2 0 cs (quadratic_moments_generated mu simple)

end TraceMomentsAssembly

#print axioms TraceMomentsAssembly.trace_linear_eq_moment
#print axioms TraceMomentsAssembly.diagonal_generated
#print axioms TraceMomentsAssembly.quadratic_generated
