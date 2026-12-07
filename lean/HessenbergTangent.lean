import MatrixSuperalgebra

/-!
# A concrete transverse complement at the regular nilpotent matrix

The commutator with the shift matrix maps upper triangular matrices
onto strictly upper triangular matrices. A right inverse is given by
prefix sums along each diagonal. This avoids a dimension argument.
-/
namespace HessenbergTangent

open Lean.Grind
open MatrixSuperalgebra (mMul mAdd mNeg)

variable {R : Type} [Ring R]

abbrev Mat (n : Nat) (R : Type) := MatrixSuperalgebra.Matrix n 0 R

def shift (n : Nat) : Mat n R :=
  fun i j => if j.val = i.val+1 then 1 else 0

def Upper {n : Nat} (a : Mat n R) : Prop :=
  ∀ i j, j.val < i.val → a i j = 0

def StrictlyUpper {n : Nat} (a : Mat n R) : Prop :=
  ∀ i j, j.val ≤ i.val → a i j = 0

def Lower {n : Nat} (a : Mat n R) : Prop :=
  ∀ i j, i.val < j.val → a i j = 0

private theorem sumZero {A : Type} (l : List A) :
    (l.map (Function.const A (0 : R))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Function.const, ih, AddCommMonoid.zero_add]

private theorem sumSingleton {A : Type} [DecidableEq A] (l : List A) (a : A) (x : R)
    (nodup : l.Nodup) (present : a ∈ l) :
    (l.map (fun b => if b = a then x else 0)).sum = x := by
  induction l with
  | nil => simp at present
  | cons b l ih =>
    by_cases same : b = a
    · subst b
      have tail : (l.map (fun b => if b = a then x else 0)).sum = 0 := by
        have eq : l.map (fun b => if b = a then x else 0) = l.map (Function.const A 0) := by
          apply List.map_congr_left
          intro b hb
          have different : b ≠ a := by
            intro same
            subst b
            exact (List.nodup_cons.1 nodup).1 hb
          exact ite_eq_right different
        rw [eq, sumZero]
      simp [tail, AddCommMonoid.add_zero]
    · have htail : a ∈ l := by simpa [List.mem_cons, Ne.symm same] using present
      simp [same, ih (List.nodup_cons.1 nodup).2 htail, AddCommMonoid.zero_add]

/-- Left multiplication by the shift reads the next row. -/
theorem shift_mul_entry {n : Nat} (a : Mat n R) (i j : Fin n) :
    mMul (shift n) a i j =
      if next : i.val+1 < n then a ⟨i.val+1, next⟩ j else 0 := by
  by_cases next : i.val+1 < n
  · let row : Fin n := ⟨i.val+1, next⟩
    rw [dite_eq_left next]
    change ((List.finRange n).map (fun h => shift n i h * a h j)).sum = _
    have eq : (List.finRange n).map (fun h => shift n i h * a h j) =
        (List.finRange n).map (fun h => if h = row then a row j else 0) := by
      apply List.map_congr_left
      intro h _
      by_cases same : h = row
      · subst h
        simp [shift, row, Semiring.one_mul]
      · have valNe : h.val ≠ i.val+1 := fun hv => same (Fin.ext hv)
        simp [shift, valNe, same, Semiring.zero_mul]
    rw [eq]
    exact sumSingleton _ row _ (List.nodup_finRange _) (List.mem_finRange row)
  · rw [dite_eq_right next]
    change ((List.finRange n).map (fun h => shift n i h * a h j)).sum = _
    have eq : (List.finRange n).map (fun h => shift n i h * a h j) =
        (List.finRange n).map (Function.const (Fin n) 0) := by
      apply List.map_congr_left
      intro h _
      have bound := h.isLt
      simp [shift, Function.const, show h.val ≠ i.val+1 by omega, Semiring.zero_mul]
    rw [eq, sumZero]

/-- Right multiplication by the shift reads the preceding column. -/
theorem mul_shift_entry {n : Nat} (a : Mat n R) (i j : Fin n) :
    mMul a (shift n) i j =
      if previous : 0 < j.val then a i ⟨j.val-1, by
        have _bound := j.isLt
        omega⟩ else 0 := by
  by_cases previous : 0 < j.val
  · let col : Fin n := ⟨j.val-1, by have bound := j.isLt; omega⟩
    rw [dite_eq_left previous]
    change ((List.finRange n).map (fun h => a i h * shift n h j)).sum = _
    have eq : (List.finRange n).map (fun h => a i h * shift n h j) =
        (List.finRange n).map (fun h => if h = col then a i col else 0) := by
      apply List.map_congr_left
      intro h _
      by_cases same : h = col
      · subst h
        have forward : j.val = col.val+1 := by dsimp [col]; omega
        simp [shift, forward, Semiring.mul_one]
      · have ne : j.val ≠ h.val+1 := by
          intro eq
          apply same
          apply Fin.ext
          change h.val = j.val-1
          omega
        simp [shift, ne, same, Semiring.mul_zero]
    rw [eq]
    exact sumSingleton _ col _ (List.nodup_finRange _) (List.mem_finRange col)
  · rw [dite_eq_right previous]
    change ((List.finRange n).map (fun h => a i h * shift n h j)).sum = _
    have eq : (List.finRange n).map (fun h => a i h * shift n h j) =
        (List.finRange n).map (Function.const (Fin n) 0) := by
      apply List.map_congr_left
      intro h _
      simp [shift, Function.const, show j.val ≠ h.val+1 by omega, Semiring.mul_zero]
    rw [eq, sumZero]

private def sumPrefix (f : Nat → R) : Nat → R
  | 0 => 0
  | r+1 => sumPrefix f r + f r

private def extended {n : Nat} (b : Mat n R) (i j : Nat) : R :=
  if inRow : i < n then
    if inCol : j < n then b ⟨i, inRow⟩ ⟨j, inCol⟩ else 0
  else 0

def upperLift {n : Nat} (b : Mat n R) : Mat n R :=
  fun i j => if i.val ≤ j.val then
    sumPrefix (fun k => extended b k (k + (j.val-i.val) + 1)) i.val
    else 0

theorem upper_lift_upper {n : Nat} (b : Mat n R) : Upper (upperLift b) := by
  intro i j below
  simp [upperLift, show ¬i.val ≤ j.val by omega]

def bracketWithShift {n : Nat} (a : Mat n R) : Mat n R :=
  mAdd (mMul (shift n) a) (mNeg (mMul a (shift n)))

theorem bracket_upper_strict {n : Nat} {a : Mat n R} (upper : Upper a) :
    StrictlyUpper (bracketWithShift a) := by
  intro i j notAbove
  unfold bracketWithShift mAdd mNeg
  rw [shift_mul_entry, mul_shift_entry]
  split
  · rw [upper _ _ (by dsimp; omega)]
    split
    · rw [upper _ _ (by dsimp; omega), AddCommGroup.neg_zero]
      exact AddCommMonoid.add_zero _
    · rw [AddCommGroup.neg_zero]
      exact AddCommMonoid.add_zero _
  · split
    · rw [upper _ _ (by dsimp; omega), AddCommGroup.neg_zero]
      exact AddCommMonoid.add_zero _
    · rw [AddCommGroup.neg_zero]
      exact AddCommMonoid.add_zero _

/-- A concrete right inverse on the strictly upper triangular complement. -/
theorem bracket_upper_lift {n : Nat} (b : Mat n R) (strict : StrictlyUpper b) :
    bracketWithShift (upperLift b) = b := by
  funext i j
  by_cases above : i.val < j.val
  · have rowNext : i.val+1 < n := by have bound := j.isLt; omega
    have colPrev : 0 < j.val := by omega
    have later : i.val+1 ≤ j.val := by omega
    have earlier : i.val ≤ j.val-1 := by omega
    have residual : j.val - (i.val+1) = j.val-1-i.val := by omega
    have index : i.val + (j.val-1-i.val) + 1 = j.val := by omega
    unfold bracketWithShift mAdd mNeg
    rw [shift_mul_entry, mul_shift_entry, dite_eq_left rowNext, dite_eq_left colPrev]
    change (if i.val+1 ≤ j.val then
        sumPrefix (fun k => extended b k (k + (j.val-(i.val+1)) + 1)) (i.val+1) else 0) +
      -(if i.val ≤ j.val-1 then
        sumPrefix (fun k => extended b k (k + (j.val-1-i.val) + 1)) i.val else 0) = b i j
    simp only [later, earlier, ite_true, residual, sumPrefix, index,
      extended, Fin.eta]
    grind only
  · have bound : j.val ≤ i.val := by omega
    rw [bracket_upper_strict (upper_lift_upper b) i j bound, strict i j bound]

/-- The lower triangular tangent to the Hessenberg slice and the
commutator image of the upper triangular subspace span all matrices. -/
theorem decompose_tangent {n : Nat} (x : Mat n R) :
    ∃ lower upper : Mat n R, Lower lower ∧ Upper upper ∧
      x = mAdd lower (bracketWithShift upper) := by
  let lower : Mat n R := fun i j => if j.val ≤ i.val then x i j else 0
  let higher : Mat n R := fun i j => if i.val < j.val then x i j else 0
  have strict : StrictlyUpper higher := by
    intro i j h
    simp [higher, show ¬i.val < j.val by omega]
  refine ⟨lower, upperLift higher, ?_, upper_lift_upper higher, ?_⟩
  · intro i j h
    simp [lower, show ¬j.val ≤ i.val by omega]
  · rw [bracket_upper_lift higher strict]
    funext i j
    by_cases above : i.val < j.val
    · simp [mAdd, lower, higher, above, show ¬ j.val ≤ i.val by omega, AddCommMonoid.zero_add]
    · simp [mAdd, lower, higher, above, show j.val ≤ i.val by omega, AddCommMonoid.add_zero]

end HessenbergTangent

#print axioms HessenbergTangent.shift_mul_entry
#print axioms HessenbergTangent.mul_shift_entry
#print axioms HessenbergTangent.bracket_upper_lift
#print axioms HessenbergTangent.decompose_tangent
