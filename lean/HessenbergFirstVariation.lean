import HessenbergPencil
import DeterminantDifferential

/-!
# First variation of Hessenberg spectral coordinates

Use the literal determinant over dual numbers. A tangent direction on
a single lower subdiagonal affects only its corresponding auxiliary
degree. Its coefficient is the verified interval-product map.
-/
namespace HessenbergFirstVariation

open Lean.Grind
open DualNumbers (Dual constant infinitesimal)
open SpectralCoefficients (prefixSum)
open HessenbergSlice (coefficient coefficient_zero coefficient_succ lowerTerm sum_congr
  sum_range sum_point sum_sub sum_scale)

variable {K : Type} [Field K]

private def dualLower (ν : Nat → K) (direction : Nat → Nat → K) (x u : K)
    (i j : Nat) : Dual K :=
  HessenbergPencil.normalizedLowerEntry (constant ∘ ν) (fun i j => infinitesimal (direction i j))
    (constant x) (constant u) i j

private theorem lower_value (ν : Nat → K) (direction : Nat → Nat → K)
    (x u : K) (i j : Nat) :
    (dualLower ν direction x u i j).value = if i = j then x - ν i else 0 := by
  unfold dualLower HessenbergPencil.normalizedLowerEntry
  rw [DualNumbers.value_sub, DualNumbers.value_mul]
  by_cases same : i = j <;> simp [constant, infinitesimal, same, Semiring.zero_mul] <;> grind only

private theorem lower_tangent (ν : Nat → K) (direction : Nat → Nat → K)
    (x u : K) (i j : Nat) :
    (dualLower ν direction x u i j).tangent = -(direction i j * u^(i+1-j)) := by
  unfold dualLower HessenbergPencil.normalizedLowerEntry
  rw [DualNumbers.constant_pow, DualNumbers.tangent_sub, DualNumbers.tangent_mul]
  by_cases same : i = j <;>
    simp [constant, infinitesimal, same, Semiring.zero_mul, AddCommMonoid.zero_add] <;> grind only

def variation (ν : Nat → K) (direction : Nat → Nat → K) (x u : K) (n : Nat) : K :=
  (SpectralBezoutian.continuant (dualLower ν direction x u) n).tangent

private theorem diagonal_sum (c : K) (f : Nat → K) (row : Nat) :
    prefixSum (fun j => (if row=j then c else 0)*f j) (row+1) = c*f row := by
  rw [sum_point _ row (by omega) (by
    intro j hj ne
    simp only [ite_eq_right (Ne.symm ne), Semiring.zero_mul])]
  simp

private theorem continuant_value (ν : Nat → K) (direction : Nat → Nat → K) (x u : K)
    (n : Nat) :
    (SpectralBezoutian.continuant (dualLower ν direction x u) n).value =
      coefficient ν direction x n 0 := by
  induction n with
  | zero => simp [SpectralBezoutian.continuant_zero, coefficient_zero]
  | succ n ih =>
    rw [SpectralBezoutian.continuant_succ]
    change (((List.range (n+1)).map fun j => dualLower ν direction x u n j *
      SpectralBezoutian.continuant (dualLower ν direction x u) j).sum).value = _
    rw [DualNumbers.value_list_sum, List.map_map]
    simp only [Function.comp_def, DualNumbers.value_mul, lower_value]
    rw [sum_range, diagonal_sum, ih, coefficient_zero, coefficient_zero, List.range_succ, List.map_append]
    have last (l : List K) : (l ++ [x - ν n]).prod = l.prod * (x - ν n) := by
      induction l with
      | nil => simp [Semiring.one_mul, Semiring.mul_one]
      | cons h l ih =>
        simp only [List.cons_append, List.prod_cons, ih, Semiring.mul_assoc]
    change (x - ν n) * ((List.range n).map (fun i => x - ν i)).prod =
      (((List.range n).map (fun i => x - ν i)) ++ [x - ν n]).prod
    rw [last, CommSemiring.mul_comm]

/-- First variations satisfy the exact first-order continuant recurrence. -/
theorem variation_succ (ν : Nat → K) (direction : Nat → Nat → K) (x u : K)
    (r : Nat) :
    variation ν direction x u (r+1) = (x - ν r) * variation ν direction x u r -
      prefixSum (fun j => (direction r j * u^(r+1-j)) * coefficient ν direction x j 0)
        (r+1) := by
  unfold variation
  rw [SpectralBezoutian.continuant_succ]
  change (((List.range (r+1)).map fun j => dualLower ν direction x u r j *
    SpectralBezoutian.continuant (dualLower ν direction x u) j).sum).tangent = _
  rw [DualNumbers.tangent_list_sum, List.map_map]
  simp only [Function.comp_def, DualNumbers.tangent_mul, lower_value, lower_tangent, continuant_value]
  rw [sum_range]
  have split :
      prefixSum (fun j => (if r=j then x-ν r else 0) *
          (SpectralBezoutian.continuant (dualLower ν direction x u) j).tangent +
        -(direction r j * u^(r+1-j)) * coefficient ν direction x j 0) (r+1) =
      prefixSum (fun j => (if r=j then x-ν r else 0) *
          (SpectralBezoutian.continuant (dualLower ν direction x u) j).tangent) (r+1) -
        prefixSum (fun j => (direction r j * u^(r+1-j)) * coefficient ν direction x j 0) (r+1) := by
    rw [sum_sub]
    apply sum_congr
    intro j _
    simp only [Ring.neg_mul, Ring.sub_eq_add_neg]
  rw [split, diagonal_sum]

/-- For a variation supported on width k the whole first-order
auxiliary polynomial consists of the single kth term. -/
theorem variation_single_width (ν : Nat → K) (direction : Nat → Nat → K) (x u : K)
    (r k : Nat) (positive : 0 < k)
    (support : ∀ i j, i < r → j ≤ i → i+1-j ≠ k → direction i j = 0) :
    variation ν direction x u r = coefficient ν direction x r k * u^k := by
  induction r with
  | zero =>
    simp [variation, SpectralBezoutian.continuant_zero, coefficient,
      show k ≠ 0 by omega, Semiring.zero_mul]
  | succ r ih =>
    rw [variation_succ, coefficient_succ, ih (fun i j hi hj ne => support i j (by omega) hj ne)]
    have sumFactor :
        prefixSum (fun j => (direction r j * u^(r+1-j)) * coefficient ν direction x j 0) (r+1) =
          u^k * prefixSum (lowerTerm ν direction x r k) (r+1) := by
      rw [sum_scale]
      apply sum_congr
      intro j hj
      by_cases width : r+1-j = k
      · simp only [lowerTerm, width, Nat.sub_self, Nat.le_refl, ite_true]
        grind only
      · have zero := support r j (by omega) (by omega) width
        by_cases fit : r+1-j ≤ k <;>
          simp [lowerTerm, fit, zero, Semiring.zero_mul, Semiring.mul_zero]
    rw [sumFactor]
    grind only

private def originalBase (ν : Nat → K) (x u : K) (i j : Nat) : K :=
  if i=j then x-ν i else if j=i+1 then -u else 0

private def originalDirection (entries : Nat → Nat → K) (u : K) (i j : Nat) : K :=
  if j≤i then -(entries i j * u) else 0

private theorem actual_dual_entry (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    (i j : Nat) :
    HessenbergPencil.pencilEntry (constant ∘ ν) (fun i j => infinitesimal (entries i j))
      (constant x) (constant u) i j =
      ⟨originalBase ν x u i j, originalDirection entries u i j⟩ := by
  by_cases eq : i=j
  · subst j
    apply DualNumbers.extensional <;>
      simp [HessenbergPencil.pencilEntry, HessenbergPencil.sliceEntry, originalBase,
        originalDirection, constant, infinitesimal, Semiring.zero_mul, AddCommMonoid.zero_add] <;>
      grind only
  · by_cases lower : j≤i
    · have noSuper : j ≠ i+1 := by omega
      apply DualNumbers.extensional <;>
        simp [HessenbergPencil.pencilEntry, HessenbergPencil.sliceEntry, originalBase,
          originalDirection, constant, infinitesimal, eq, lower, noSuper,
          Semiring.zero_mul, AddCommMonoid.zero_add] <;> grind only
    · by_cases super : j=i+1
      · apply DualNumbers.extensional <;>
          simp only [HessenbergPencil.pencilEntry, HessenbergPencil.sliceEntry, originalBase,
            originalDirection, super, ite_true, constant,
            DualNumbers.tangent_sub, DualNumbers.tangent_mul, DualNumbers.value_sub,
            DualNumbers.value_mul] <;>
          simp [show ¬i+1≤i by omega] <;> grind only
      · apply DualNumbers.extensional <;>
          simp [HessenbergPencil.pencilEntry, HessenbergPencil.sliceEntry, originalBase,
            originalDirection, constant, eq, lower, super, Semiring.zero_mul,
            AddCommGroup.sub_self]

/-- The first variation of the actual uniformly scaled Leibniz
determinant equals the infinitesimal continuant computed above. -/
theorem actual_tangent_eq_variation (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    (n : Nat) :
    DeterminantDifferential.tangent
        (fun i j : Fin n => originalBase ν x u i.val j.val)
        (fun i j : Fin n => originalDirection entries u i.val j.val) =
      variation ν entries x u n := by
  unfold variation
  rw [← HessenbergDeterminant.determinant_eq_continuant]
  change _ = (HessenbergDeterminant.determinant (HessenbergPencil.normalizedLowerEntry
    (constant ∘ ν) (fun i j => infinitesimal (entries i j)) (constant x) (constant u)) n).tangent
  rw [HessenbergPencil.normalized_weight_determinant]
  unfold DeterminantDifferential.tangent
  congr 2
  funext i j
  exact (actual_dual_entry ν entries x u i.val j.val).symm

def onlyWidth (entries : Nat → Nat → K) (width : Nat) (i j : Nat) : K :=
  if i+1-j = width then entries i j else 0

private theorem tangent_sum {n : Nat} (a : Fin n → Fin n → K)
    (directions : Nat → Fin n → Fin n → K) (count : Nat) :
    DeterminantDifferential.tangent a (fun i j => prefixSum (fun k => directions k i j) count) =
      prefixSum (fun k => DeterminantDifferential.tangent a (directions k)) count := by
  induction count with
  | zero =>
    change DeterminantDifferential.tangent a (fun _ _ => 0) = 0
    have h := DeterminantDifferential.tangent_scale a (fun _ _ => (0 : K)) 0
    simpa only [Semiring.zero_mul] using h
  | succ count ih =>
    simp only [prefixSum, DeterminantDifferential.tangent_add, ih]

/-- Every first-order coefficient of the concrete uniformly scaled
determinant is the corresponding pure-width variation. -/
theorem actual_tangent_all_widths (ν : Nat → K) (entries : Nat → Nat → K)
    (x u : K) (n : Nat) :
    DeterminantDifferential.tangent
        (fun i j : Fin n => originalBase ν x u i.val j.val)
        (fun i j : Fin n => originalDirection entries u i.val j.val) =
      prefixSum (fun k => coefficient ν (onlyWidth entries (k+1)) x n (k+1) * u^(k+1)) n := by
  have split :
      (fun i j : Fin n => originalDirection entries u i.val j.val) =
      fun i j : Fin n => prefixSum
        (fun k => originalDirection (onlyWidth entries (k+1)) u i.val j.val) n := by
    funext i j
    by_cases lower : j.val ≤ i.val
    · let k := i.val - j.val
      have inRange : k < n := by dsimp [k]; have b := i.isLt; omega
      have width : i.val+1-j.val = k+1 := by dsimp [k]; omega
      rw [sum_point _ k inRange]
      · simp [originalDirection, lower, onlyWidth, width]
      · intro w hw unequal
        simp [originalDirection, lower, onlyWidth, width, Ne.symm unequal,
          Semiring.zero_mul, AddCommGroup.neg_zero]
    · symm
      rw [show originalDirection entries u i.val j.val = 0 by simp [originalDirection, lower]]
      apply HessenbergSlice.sum_zero
      intro k _
      simp [originalDirection, lower]
  rw [split, tangent_sum]
  apply sum_congr
  intro k hk
  rw [actual_tangent_eq_variation]
  apply variation_single_width
  · omega
  · intro i j hi hj off
    simp [onlyWidth, off]

def coordinateDifferential (ν : Nat → K) (entries : Nat → Nat → K)
    (n width point : Nat) : K :=
  coefficient ν (onlyWidth entries width) (ν point) n width

private theorem coefficient_at_zero_entries (ν : Nat → K) (x : K) (n k : Nat) (positive : 0 < k) :
    coefficient ν (fun _ _ => 0) x n k = 0 := by
  induction n with
  | zero => simp [coefficient, show k ≠ 0 by omega]
  | succ r ih =>
    rw [coefficient_succ, ih, Semiring.mul_zero]
    have zeros :
        prefixSum (lowerTerm ν (fun _ _ => (0 : K)) x r k) (r+1) = 0 := by
      apply HessenbergSlice.sum_zero
      intro j _
      simp [lowerTerm, Semiring.zero_mul]
    rw [zeros, AddCommGroup.sub_self]

/-- The derivative coordinate has the actual interval-product matrix. -/
theorem coordinate_differential_formula (ν : Nat → K) (entries : Nat → Nat → K)
    (n width point : Nat) (positive : 0 < width) :
    coordinateDifferential ν entries n width point =
      prefixSum (fun i => SpectralCoefficients.intervalCoefficient n width ν i (ν point) *
        entries (i+width-1) i) (n+1-width) := by
  have formula := HessenbergSlice.first_new_subdiagonal ν (ν point) (onlyWidth entries width)
    (fun _ _ => 0) n width positive (by
      intro i j hi hj lt
      simp [onlyWidth, show i+1-j ≠ width by omega])
  rw [coefficient_at_zero_entries ν (ν point) n width positive] at formula
  unfold coordinateDifferential
  have comp :
      prefixSum (fun i => HessenbergSlice.newWidthDifference (onlyWidth entries width)
          (fun _ _ => 0) width i * SpectralCoefficients.intervalCoefficient n width ν i (ν point))
        (n+1-width) =
      prefixSum (fun i => SpectralCoefficients.intervalCoefficient n width ν i (ν point) *
        entries (i+width-1) i) (n+1-width) := by
    apply sum_congr
    intro i hi
    simp only [HessenbergSlice.newWidthDifference, onlyWidth, show i+width-1+1-i=width by omega,
      ite_true]
    grind only
  rw [comp] at formula
  grind only

/-- Every family of simple-spectrum coordinate tangent data is attained
by an explicit lower triangular perturbation assembled by widths. -/
theorem coordinate_differential_surjective (n : Nat) (ν : Nat → K) (target : Nat → Nat → K)
    (simple : ∀ i j, i < n → j < n → ν i = ν j → i = j) :
    ∃ entries : Nat → Nat → K, ∀ k, 0 < k → k ≤ n → ∀ i, i < n+1-k →
      coordinateDifferential ν entries n k i = target k i := by
  have choose (k : Nat) (valid : 0 < k ∧ k ≤ n) :
      ∃ output : Nat → K, ∀ i, i < n+1-k →
        prefixSum (fun j => SpectralCoefficients.intervalCoefficient n k ν j (ν i) * output j)
          (n+1-k) = target k i := by
    obtain ⟨sol, solve, _⟩ :=
      SpectralCoefficients.interval_evaluations_unique_solution n k ν (target k)
        valid.1 valid.2 simple
    exact ⟨sol, solve⟩
  let directions (k : Nat) : Nat → K :=
    if h : 0 < k ∧ k ≤ n then Classical.choose (choose k h) else fun _ => 0
  let entries := fun i j => directions (i+1-j) j
  refine ⟨entries, ?_⟩
  intro k positive max i inGrid
  rw [coordinate_differential_formula ν entries n k i positive]
  have change :
      prefixSum (fun j => SpectralCoefficients.intervalCoefficient n k ν j (ν i) *
          entries (j+k-1) j) (n+1-k) =
      prefixSum (fun j => SpectralCoefficients.intervalCoefficient n k ν j (ν i) *
          directions k j) (n+1-k) := by
    apply sum_congr
    intro j hj
    simp only [entries, show j+k-1+1-j=k by omega]
  rw [change]
  simp only [directions, dite_eq_left (And.intro positive max)]
  exact Classical.choose_spec (choose k ⟨positive,max⟩) i inGrid

end HessenbergFirstVariation

#print axioms HessenbergFirstVariation.variation_succ
#print axioms HessenbergFirstVariation.variation_single_width
#print axioms HessenbergFirstVariation.actual_tangent_eq_variation
#print axioms HessenbergFirstVariation.actual_tangent_all_widths
#print axioms HessenbergFirstVariation.coordinate_differential_formula
#print axioms HessenbergFirstVariation.coordinate_differential_surjective
