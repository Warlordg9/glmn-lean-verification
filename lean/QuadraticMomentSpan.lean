import QuadraticPoissonComparison
import SpectralLifting

/-! Vandermonde recovery of the individual quadratic Hamiltonians
from their diagonal spectral moments. -/
namespace QuadraticMomentSpan

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open SymmetricPoissonPencil QuadraticPoissonComparison
open SuperTensorTrace (summation)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

abbrev Index (m n : Nat) := Fin (m+n)

def weighted (f : Index m n → S K m n) (w : Index m n → K) : S K m n :=
  summation (List.finRange (m+n)) (fun i => (coeff (w i) : S K m n)*f i)

def moment (mu : Index m n → K) (f : Index m n → S K m n) (r : Nat) : S K m n :=
  weighted f (fun i => mu i ^ r)

def momentCombination (mu : Index m n → K) (f : Index m n → S K m n) :
    Nat → List K → S K m n
  | _, [] => 0
  | r, c :: cs => (coeff c : S K m n)*moment mu f r + momentCombination mu f (r+1) cs

omit [IsCharP K 0] in
private theorem sum_zero (xs : List (Index m n)) :
    summation xs (fun _ => (0 : S K m n)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [summation, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem sum_add (xs : List (Index m n)) (f g : Index m n → S K m n) :
    summation xs (fun i => f i+g i) = summation xs f + summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a xs ih =>
    simp only [summation, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind

omit [IsCharP K 0] in
private theorem sum_mul (a : S K m n) (xs : List (Index m n)) (f : Index m n → S K m n) :
    a * summation xs f = summation xs (fun i => a*f i) := by
  induction xs with
  | nil => exact Semiring.mul_zero _
  | cons i xs ih =>
    simp only [summation, List.map_cons, List.sum_cons] at ih ⊢
    rw [Semiring.left_distrib, ih]

omit [IsCharP K 0] in
private theorem sum_point (xs : List (Index m n)) (i : Index m n) (v : S K m n)
    (nodup : xs.Nodup) :
    summation xs (fun j => if j=i then v else 0) = if i ∈ xs then v else 0 := by
  induction xs with
  | nil => simp [summation]
  | cons j xs ih =>
    obtain ⟨noj, rest⟩ := List.nodup_cons.1 nodup
    change (if j=i then v else 0) + summation xs (fun j => if j=i then v else 0) =
      if i ∈ j::xs then v else 0
    rw [ih rest]
    by_cases h : j=i
    · subst j
      simp [noj, AddCommMonoid.add_zero]
    · have h' : i ≠ j := Ne.symm h
      simp [h, h', AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem combination_weighted (mu : Index m n → K) (f : Index m n → S K m n)
    (cs : List K) (r : Nat) :
    momentCombination mu f r cs =
      weighted f (fun i => mu i ^ r * SpectralCoefficients.evaluate (mu i) cs) := by
  induction cs generalizing r with
  | nil =>
    simp only [momentCombination, SpectralCoefficients.evaluate, Semiring.mul_zero, weighted,
      coeff_zero, Semiring.zero_mul, sum_zero]
  | cons c cs ih =>
    rw [momentCombination, ih (r+1)]
    unfold moment weighted
    rw [sum_mul, ← sum_add]
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp only [SpectralCoefficients.evaluate, Semiring.pow_succ, Semiring.left_distrib,
      coeff_add, Semiring.right_distrib, ← Semiring.mul_assoc, ← coeff_mul]
    rw [CommSemiring.mul_comm c (mu i ^ r)]

private theorem finRange_distinct (d : Nat) : (List.finRange d).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj h
  have h := congrArg Fin.val h
  simpa only [List.getElem_finRange, Fin.val_cast] using h

omit [IsCharP K 0] in
/-- Each component is an explicit linear combination of the moments of
orders (0,dots,m+n-1). The coefficients are the checked interpolant of
the delta function on the distinct diagonal values. -/
theorem component_as_moments (mu : Index m n → K)
    (injective : Function.Injective mu) (f : Index m n → S K m n) (i : Index m n) :
    ∃ cs : List K, cs.length ≤ m+n ∧ momentCombination mu f 0 cs = f i := by
  classical
  let nodes := (List.finRange (m+n)).map mu
  let values (v : K) := if v=mu i then (1 : K) else 0
  let cs := SpectralLifting.interpolate nodes values
  have distinct : nodes.Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun nea same => nea (injective same))
  have fits (j : Index m n) :
      SpectralCoefficients.evaluate (mu j) cs = if j=i then (1 : K) else 0 := by
    have hm : mu j ∈ nodes := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    rw [SpectralLifting.interpolate_agrees nodes values distinct _ hm]
    unfold values
    by_cases h : j=i
    · simp [h]
    · have ne : mu j ≠ mu i := fun e => h (injective e)
      simp [h, ne]
  refine ⟨cs, ?_, ?_⟩
  · have size := SpectralLifting.interpolate_length nodes values
    simpa [nodes] using size
  · rw [combination_weighted]
    have h : (fun j => (coeff (mu j ^ 0 * SpectralCoefficients.evaluate (mu j) cs) : S K m n)*f j) =
        (fun j => if j=i then f i else 0) := by
      funext j
      rw [Semiring.pow_zero, Semiring.one_mul, fits]
      by_cases e : j=i
      · simp [e, coeff_one, Semiring.one_mul]
      · simp [e, coeff_zero, Semiring.zero_mul]
    unfold weighted
    rw [h, sum_point _ i (f i) (finRange_distinct _), ite_eq_left (List.mem_finRange i)]

private theorem vanishes_on_momentCombination (mu : Index m n → K)
    (f : Index m n → S K m n) (x : S K m n) (cs : List K) (r : Nat)
    (bound : r+cs.length ≤ m+n)
    (h : ∀ j, j < m+n → poisson (moment mu f j) x = 0) :
    poisson (momentCombination mu f r cs) x = 0 := by
  induction cs generalizing r with
  | nil =>
    change poisson (coeff (0 : K)) x = 0
    exact poisson_coeff_left 0 x
  | cons c cs ih =>
    simp only [List.length_cons] at bound
    rw [momentCombination, poisson_add_left, poisson_scale_left, h r (by omega),
      ih (r+1) (by omega), Semiring.mul_zero, AddCommMonoid.zero_add]

/-- Bracketing with all quadratic moments through order (m+n-1)
is equivalent to satisfying all of the individual checked quadratic
Hamiltonian equations. -/
theorem all_quadratics_of_moments (mu : Index m n → K) (injective : Function.Injective mu)
    (x : S K m n)
    (h : ∀ j, j < m+n → poisson (moment mu (QuadraticShiftSymbols.G mu) j) x = 0) :
    ∀ i, SymmetricHamiltonian.shiftedHamiltonian mu i x = 0 := by
  intro i
  obtain ⟨cs, len, eq⟩ := component_as_moments mu injective (QuadraticShiftSymbols.G mu) i
  have vanish := vanishes_on_momentCombination mu (QuadraticShiftSymbols.G mu) x cs 0 (by omega) h
  rwa [eq, poisson_G] at vanish

end QuadraticMomentSpan

#print axioms QuadraticMomentSpan.component_as_moments
#print axioms QuadraticMomentSpan.all_quadratics_of_moments
