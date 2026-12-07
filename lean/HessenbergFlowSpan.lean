import HessenbergFirstVariation
import HessenbergTangent

/-!
# Transversality for the Hessenberg spectral gradients

The trace gradient in width k is the transpose of the explicitly
verified interval-product differential. Triangular elimination shows
the gradients span the upper triangular matrices. Their commutators
with the regular nilpotent shift give the transverse complement.
-/
namespace HessenbergFlowSpan
open Lean.Grind
open SpectralCoefficients (prefixSum intervalCoefficient)
open HessenbergSlice (sum_congr sum_zero sum_point)

variable {K : Type} [Field K]

private theorem lower_triangular_rows_span (n : Nat) (a : Nat → Nat → K)
    (triangular : ∀ i j, i < j → j < n → a i j = 0)
    (diagonal : ∀ j, j < n → a j j ≠ 0) (target : Nat → K) :
    ∃ coefficients : Nat → K, ∀ j, j < n →
      prefixSum (fun i => coefficients i * a i j) n = target j := by
  induction n generalizing target with
  | zero =>
    exact ⟨fun _ => 0, fun j h => (by omega : False).elim⟩
  | succ n ih =>
    let c := target n / a n n
    let remaining := fun j => target j - c * a n j
    obtain ⟨smaller, solved⟩ := ih (fun i j hi hj => triangular i j hi (by omega))
      (fun j hj => diagonal j (by omega)) remaining
    let coefficients := fun i => if i = n then c else smaller i
    refine ⟨coefficients, ?_⟩
    intro j hj
    change prefixSum (fun i => coefficients i * a i j) n + coefficients n * a n j = _
    have invariant : prefixSum (fun i => coefficients i * a i j) n =
        prefixSum (fun i => smaller i * a i j) n := by
      apply sum_congr
      intro i hi
      simp [coefficients, show i ≠ n by omega]
    rw [invariant]
    simp only [coefficients, ite_true]
    by_cases same : j = n
    · subst j
      have noEarlier : prefixSum (fun i => smaller i * a i n) n = 0 := by
        apply sum_zero
        intro i hi
        simp only [triangular i n hi (by omega), Semiring.mul_zero]
      rw [noEarlier, AddCommMonoid.zero_add]
      exact Field.div_mul_cancel (diagonal n (by omega))
    · rw [solved j (by omega)]
      change (target j - c * a n j) + c * a n j = target j
      grind only

/-- Entries of a trace gradient for one evaluation point and degree. -/
def gradient (ν : Nat → K) (n k point i j : Nat) : K :=
  if i ≤ j ∧ j+1-i = k then intervalCoefficient n k ν i (ν point) else 0

def tracePairing (n : Nat) (g v : Nat → Nat → K) : K :=
  prefixSum (fun i => prefixSum (fun j => g i j * v j i) n) n

private theorem truncate_sum (f : Nat → K) {n bound : Nat} (fits : bound ≤ n)
    (zero : ∀ i, bound ≤ i → i < n → f i = 0) : prefixSum f n = prefixSum f bound := by
  induction n with
  | zero =>
    have h : bound = 0 := by omega
    rw [h]
  | succ n ih =>
    by_cases final : bound = n+1
    · rw [final]
    · have h : bound ≤ n := by omega
      simp only [prefixSum, ih h (fun i hi hn => zero i hi (by omega)),
        zero n h (by omega), AddCommMonoid.add_zero]

/-- The explicit interval matrix is the trace gradient of the actual
spectral coordinate differential. -/
theorem trace_gradient (ν : Nat → K) (v : Nat → Nat → K) (n k point : Nat)
    (positive : 0 < k) (bounded : k ≤ n) :
    tracePairing n (gradient ν n k point) v =
      HessenbergFirstVariation.coordinateDifferential ν v n k point := by
  rw [HessenbergFirstVariation.coordinate_differential_formula ν v n k point positive]
  unfold tracePairing
  let widthCount := n+1-k
  let f := fun i => prefixSum (fun j => gradient ν n k point i j * v j i) n
  change prefixSum f n = _
  have fits : widthCount ≤ n := by dsimp [widthCount]; omega
  rw [truncate_sum f fits (by
    intro i hi hn
    unfold f
    apply sum_zero
    intro j hj
    have cannot : ¬(i≤j ∧ j+1-i=k) := by dsimp [widthCount] at hi; omega
    simp [gradient, cannot, Semiring.zero_mul])]
  apply sum_congr
  intro i hi
  let row := i+k-1
  have rowBound : row < n := by dsimp [widthCount] at hi; dsimp [row]; omega
  have range : i ≤ row := by dsimp [row]; omega
  have width : row+1-i = k := by dsimp [row]; omega
  unfold f
  rw [sum_point _ row rowBound (by
    intro j hj different
    have cannot : ¬(i≤j ∧ j+1-i=k) := by dsimp [row] at different; omega
    simp [gradient, cannot, Semiring.zero_mul])]
  simp [gradient, range, width, row]

def gradientCombination (ν : Nat → K) (n : Nat) (coefficients : Nat → Nat → K)
    (i j : Nat) : K :=
  prefixSum (fun k => prefixSum (fun pt => coefficients (k+1) pt *
    gradient ν n (k+1) pt i j) (n+1-(k+1))) n

/-- The trace gradients span the entire upper triangular subspace. -/
theorem gradients_span_upper (ν : Nat → K) (n : Nat) (upper : Nat → Nat → K)
    (zero : ∀ i j, i < n → j < n → j < i → upper i j = 0)
    (simple : ∀ i j, i < n → j < n → ν i = ν j → i = j) :
    ∃ coefficients : Nat → Nat → K, ∀ i j, i < n → j < n →
      gradientCombination ν n coefficients i j = upper i j := by
  have solve (k : Nat) (valid : 0 < k ∧ k ≤ n) :
      ∃ multiplier : Nat → K, ∀ j, j < n+1-k →
        prefixSum (fun pt => multiplier pt * intervalCoefficient n k ν j (ν pt)) (n+1-k) =
          upper j (j+k-1) := by
    apply lower_triangular_rows_span (n+1-k) (fun pt j => intervalCoefficient n k ν j (ν pt))
    · intro pt j above fit
      exact SpectralCoefficients.intervalCoefficient_above_diagonal n k ν (by omega) above
    · intro j fit
      exact SpectralCoefficients.intervalCoefficient_diagonal_ne_zero n k ν simple (by omega) valid.1
  let multipliers (k : Nat) : Nat → K :=
    if h : 0 < k ∧ k ≤ n then Classical.choose (solve k h) else fun _ => 0
  refine ⟨multipliers, ?_⟩
  intro i j hi hj
  by_cases upperPosition : i ≤ j
  · let k := j-i
    have valid : 0 < k+1 ∧ k+1 ≤ n := by dsimp [k]; omega
    have width : j+1-i = k+1 := by dsimp [k]; omega
    have iRange : i < n+1-(k+1) := by dsimp [k]; omega
    unfold gradientCombination
    rw [sum_point _ k (by omega) (by
      intro d hd different
      apply sum_zero
      intro pt hpt
      have cannot : ¬(i≤j ∧ j+1-i=d+1) := by omega
      simp [gradient, cannot, Semiring.mul_zero])]
    simp only [gradient, upperPosition, width, and_self, ite_true, multipliers, dite_eq_left valid]
    have eq := Classical.choose_spec (solve (k+1) valid) i iRange
    have column : i+(k+1)-1 = j := by dsimp [k]; omega
    rw [column] at eq
    exact eq
  · rw [zero i j hi hj (by omega)]
    unfold gradientCombination
    apply sum_zero
    intro k hk
    apply sum_zero
    intro pt hpt
    simp [gradient, upperPosition, Semiring.mul_zero]

/-- Concrete transversality at the regular nilpotent point: every matrix
is a slice tangent plus a commutator with a combination of actual
spectral trace gradients. -/
theorem spectral_transversality (ν : Nat → K) (n : Nat)
    (simple : ∀ i j, i < n → j < n → ν i = ν j → i = j) (x : HessenbergTangent.Mat n K) :
    ∃ lower : HessenbergTangent.Mat n K, ∃ coefficients : Nat → Nat → K,
      HessenbergTangent.Lower lower ∧
      x = MatrixSuperalgebra.mAdd lower (HessenbergTangent.bracketWithShift
        (fun i j => gradientCombination ν n coefficients i.val j.val)) := by
  obtain ⟨lower, upper, isLower, isUpper, add⟩ := HessenbergTangent.decompose_tangent x
  let extend (i j : Nat) : K := if hi : i < n then if hj : j < n then
    upper ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have vanishes (i j : Nat) (hi : i < n) (hj : j < n) (below : j < i) : extend i j = 0 := by
    simp only [extend, dite_eq_left hi, dite_eq_left hj]
    exact isUpper _ _ below
  obtain ⟨coefficients, express⟩ := gradients_span_upper ν n extend vanishes simple
  refine ⟨lower, coefficients, isLower, ?_⟩
  have eq : (fun i j : Fin (n+0) => gradientCombination ν n coefficients i.val j.val) = upper := by
    funext i j
    have iFit : i.val < n := i.isLt
    have jFit : j.val < n := j.isLt
    have h := express i.val j.val iFit jFit
    simpa only [extend, dite_eq_left iFit, dite_eq_left jFit, Fin.eta] using h
  exact add.trans (congrArg (fun a => MatrixSuperalgebra.mAdd lower
    (HessenbergTangent.bracketWithShift a)) eq.symm)

end HessenbergFlowSpan

#print axioms HessenbergFlowSpan.trace_gradient
#print axioms HessenbergFlowSpan.gradients_span_upper
#print axioms HessenbergFlowSpan.spectral_transversality
