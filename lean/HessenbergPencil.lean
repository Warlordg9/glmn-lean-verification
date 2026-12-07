import HessenbergSlice
import HessenbergDeterminant

/-!
# The actual Hessenberg pencil and the graded coefficient recurrence

In the Leibniz expansion, redistributing auxiliary powers from each
superdiagonal step to its downward jump leaves every supported term's
power unchanged. This works also at auxiliary parameter zero.
-/
namespace HessenbergPencil

open Lean.Grind
variable {K : Type} [CommRing K]

def sliceEntry (entries : Nat → Nat → K) (i j : Nat) : K :=
  if j ≤ i then entries i j else if j = i+1 then 1 else 0

/-- Entries of `x I - diag(ν) - u X` on the Hessenberg slice. -/
def pencilEntry (ν : Nat → K) (entries : Nat → Nat → K) (x u : K) (i j : Nat) : K :=
  (if i = j then x - ν i else 0) - sliceEntry entries i j * u

def normalizedLowerEntry (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    (row col : Nat) : K :=
  (if row = col then x - ν row else 0) - entries row col * u^(row + 1 - col)

private def weightedMatrix (ν : Nat → K) (entries : Nat → Nat → K) (x u : K) (i j : Nat) : K :=
  SpectralBezoutian.hessenberg (normalizedLowerEntry ν entries x u) i j

/-- The diagonal factors are kept intact in each permutation term. -/
private def baseEntry (ν : Nat → K) (entries : Nat → Nat → K) (x u : K) (i j : Nat) : K :=
  if i = j then pencilEntry ν entries x u i j else -sliceEntry entries i j

private def uniformPower (i j : Nat) : Nat := if i = j then 0 else 1
private def shiftedPower (i j : Nat) : Nat := if i = j then 0 else i + 1 - j

private theorem actual_entry_factor (ν : Nat → K) (entries : Nat → Nat → K)
    (x u : K) (i j : Nat) :
    pencilEntry ν entries x u i j =
      baseEntry ν entries x u i j * u ^ uniformPower i j := by
  by_cases same : i = j
  · simp [baseEntry, uniformPower, same, Semiring.pow_zero, Semiring.mul_one]
  · simp only [baseEntry, uniformPower, pencilEntry, same, ite_false, Semiring.pow_one, Ring.neg_mul]
    grind only

private theorem weighted_entry_factor (ν : Nat → K) (entries : Nat → Nat → K)
    (x u : K) (i j : Nat) :
    weightedMatrix ν entries x u i j =
      baseEntry ν entries x u i j * u ^ shiftedPower i j := by
  by_cases diagonal : i = j
  · subst j
    simp [weightedMatrix, normalizedLowerEntry, SpectralBezoutian.hessenberg,
      pencilEntry, sliceEntry, baseEntry, shiftedPower, Semiring.pow_zero, Semiring.mul_one,
      Semiring.pow_one, show i+1-i=1 by omega]
  · by_cases below : j ≤ i
    · simp [weightedMatrix, normalizedLowerEntry, SpectralBezoutian.hessenberg,
        sliceEntry, baseEntry, shiftedPower, diagonal, below, Ring.neg_mul]
      grind only
    · by_cases above : j = i+1
      · subst j
        simp [weightedMatrix, SpectralBezoutian.hessenberg,
          sliceEntry, baseEntry, shiftedPower, show ¬i+1 ≤ i by omega,
          Semiring.pow_zero, Semiring.mul_one]
      · simp [weightedMatrix, SpectralBezoutian.hessenberg,
          sliceEntry, baseEntry, shiftedPower, diagonal, below, above, AddCommGroup.neg_zero,
          Semiring.zero_mul]

private theorem prod_weight {A : Type} (l : List A) (f : A → K) (weights : A → Nat) (u : K) :
    (l.map (fun x => f x * u^(weights x))).prod =
      (l.map f).prod * u^((l.map weights).sum) := by
  induction l with
  | nil => simp [Semiring.pow_zero, Semiring.one_mul]
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Semiring.pow_add, ih]
    grind only

private theorem list_sum_add_nat {A : Type} (l : List A) (f g : A → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem perm_reorders_indices {n : Nat} {σ : Fin n → Fin n} (inj : Function.Injective σ) :
    ((List.finRange n).map σ).Perm (List.finRange n) := by
  classical
  have hit := SquareZeroDeterminant.finite_injective_surjective inj
  have unique : ((List.finRange n).map σ).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp fun different same => different (inj same)
  have covers (i : Fin n) : i ∈ (List.finRange n).map σ := by
    obtain ⟨j, rfl⟩ := hit i
    exact List.mem_map_of_mem (List.mem_finRange j)
  apply List.perm_iff_count.2
  intro i
  simp only [List.nodup_iff_count_eq_ite.1 unique,
    List.nodup_iff_count_eq_ite.1 (List.nodup_finRange n), covers, List.mem_finRange, ite_true]

/-- The exponent total is unchanged by the redistribution of powers. -/
theorem permutation_power_conservation {n : Nat} (σ : Fin n → Fin n)
    (inj : Function.Injective σ) (support : HessenbergDeterminant.Supported σ) :
    ((List.finRange n).map (fun i => shiftedPower i.val (σ i).val)).sum =
      ((List.finRange n).map (fun i => uniformPower i.val (σ i).val)).sum := by
  have total : ((List.finRange n).map (fun i => (σ i).val)).sum =
      ((List.finRange n).map Fin.val).sum := by
    have h := ((perm_reorders_indices inj).map Fin.val).sum_nat
    simpa only [List.map_map, Function.comp_def] using h
  have each (i : Fin n) :
      shiftedPower i.val (σ i).val + (σ i).val =
        uniformPower i.val (σ i).val + i.val := by
    by_cases same : i.val = (σ i).val
    · simp [shiftedPower, uniformPower, same]
    · have h := support i
      simp only [shiftedPower, uniformPower, same, ite_false]
      omega
  have all := congrArg List.sum
    (List.map_congr_left (l := List.finRange n) (fun i (_ : i ∈ List.finRange n) => each i))
  rw [list_sum_add_nat, list_sum_add_nat, total] at all
  exact Nat.add_right_cancel all

private theorem zero_product (l : List K) (entry : 0 ∈ l) : l.prod = 0 := by
  induction l with
  | nil => simp at entry
  | cons x l ih =>
    rcases List.mem_cons.1 entry with hx | tail
    · rw [← hx, List.prod_cons, Semiring.zero_mul]
    · rw [List.prod_cons, ih tail, Semiring.mul_zero]

private theorem same_row_products (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    {n : Nat} (σ : Fin n → Fin n) (inj : Function.Injective σ) :
    ((List.finRange n).map (fun i => weightedMatrix ν entries x u i.val (σ i).val)).prod =
      ((List.finRange n).map (fun i => pencilEntry ν entries x u i.val (σ i).val)).prod := by
  by_cases support : HessenbergDeterminant.Supported σ
  · have wMap :
        (List.finRange n).map (fun i => weightedMatrix ν entries x u i.val (σ i).val) =
        (List.finRange n).map (fun i => baseEntry ν entries x u i.val (σ i).val *
          u^(shiftedPower i.val (σ i).val)) :=
      List.map_congr_left (fun i _ => weighted_entry_factor ν entries x u _ _)
    have uMap :
        (List.finRange n).map (fun i => pencilEntry ν entries x u i.val (σ i).val) =
        (List.finRange n).map (fun i => baseEntry ν entries x u i.val (σ i).val *
          u^(uniformPower i.val (σ i).val)) :=
      List.map_congr_left (fun i _ => actual_entry_factor ν entries x u _ _)
    rw [wMap, uMap, prod_weight, prod_weight, permutation_power_conservation σ inj support]
  · obtain ⟨i, bad⟩ : ∃ i, i.val+1 < (σ i).val := by
      apply Classical.byContradiction
      intro notBad
      apply support
      intro i
      apply Classical.byContradiction
      intro tooFar
      exact notBad ⟨i, by omega⟩
    have noLower : ¬(σ i).val ≤ i.val := by omega
    have noSuper : (σ i).val ≠ i.val + 1 := by omega
    have noDiag : i.val ≠ (σ i).val := by omega
    have leftZero : weightedMatrix ν entries x u i.val (σ i).val = 0 := by
      simp [weightedMatrix, SpectralBezoutian.hessenberg, noLower, noSuper]
    have rightZero : pencilEntry ν entries x u i.val (σ i).val = 0 := by
      simp [pencilEntry, sliceEntry, noDiag, noLower, noSuper, Semiring.zero_mul,
        AddCommGroup.sub_self]
    rw [zero_product _ (List.mem_map.2 ⟨i, List.mem_finRange _, leftZero⟩),
      zero_product _ (List.mem_map.2 ⟨i, List.mem_finRange _, rightZero⟩)]

/-- Weighting lower entries by jump lengths preserves the concrete
Hessenberg determinant over any commutative coefficient ring. -/
theorem normalized_weight_determinant (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    (rank : Nat) :
    HessenbergDeterminant.determinant (normalizedLowerEntry ν entries x u) rank =
      SquareZeroDeterminant.determinant
        (fun i j : Fin rank => pencilEntry ν entries x u i.val j.val) := by
  change SquareZeroDeterminant.determinant (fun i j : Fin rank =>
      weightedMatrix ν entries x u i.val j.val) = _
  simp only [SquareZeroDeterminant.determinant]
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ present
  rw [same_row_products ν entries x u σ ((SquareZeroDeterminant.mem_permutations σ).1 present)]

/-- The coefficients used for the slice coordinates evaluate to the
literal Leibniz determinant of the actual uniformly scaled pencil. -/
theorem evaluated_eq_pencil_determinant {F : Type} [Field F] (ν : Nat → F)
    (entries : Nat → Nat → F) (x u : F) (rank : Nat) :
    HessenbergSlice.evaluated ν entries x u rank =
      SquareZeroDeterminant.determinant
        (fun i j : Fin rank => pencilEntry ν entries x u i.val j.val) := by
  rw [HessenbergSlice.evaluated_eq_continuant, ← HessenbergDeterminant.determinant_eq_continuant]
  exact normalized_weight_determinant ν entries x u rank

end HessenbergPencil

#print axioms HessenbergPencil.permutation_power_conservation
#print axioms HessenbergPencil.normalized_weight_determinant
#print axioms HessenbergPencil.evaluated_eq_pencil_determinant
