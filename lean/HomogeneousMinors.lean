import SquareZeroDeterminant

/-! A determinant homogeneous for row and column weights is constant
when its specialization at the graded origin is nonzero. -/
namespace HomogeneousMinors

open Lean.Grind SquareZeroDeterminant

variable {R : Type} [CommRing R] {k : Nat}

def entryDegree (row col : Fin k → Int) (target : Int) (i j : Fin k) : Int :=
  row i + col j - target

private theorem sum_congr_perm {I : Type} {xs ys : List I} (h : xs.Perm ys) (f : I → Int) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y xs =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | trans _ _ left right => exact left.trans right

private theorem perm_sum (col : Fin k → Int) (σ : Fin k → Fin k) (p : σ ∈ permutations k) :
    ((List.finRange k).map fun i => col (σ i)).sum = ((List.finRange k).map col).sum := by
  have inj := (mem_permutations σ).1 p
  have surj := finite_injective_surjective inj
  have unique : ((List.finRange k).map σ).Nodup := by
    apply List.pairwise_map.2
    exact (List.nodup_finRange k).imp (fun ne eq => ne (inj eq))
  have same := (List.perm_ext_iff_of_nodup unique (List.nodup_finRange k)).2 (by
    intro i
    obtain ⟨j,hj⟩ := surj i
    exact ⟨fun _ => List.mem_finRange i, fun _ => List.mem_map.2 ⟨j,List.mem_finRange j,hj⟩⟩)
  simpa only [List.map_map, Function.comp_def] using sum_congr_perm same col

private theorem sum_degree (row col : Fin k → Int) (target : Int)
    (indices : List (Fin k)) (σ : Fin k → Fin k) :
    (indices.map fun i => entryDegree row col target i (σ i)).sum =
      (indices.map fun i => row i-target).sum + (indices.map fun i => col (σ i)).sum := by
  induction indices with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, entryDegree] at ih ⊢
    rw [ih]
    omega

private theorem sum_nonnegative {I : Type} (f : I → Int) (xs : List I)
    (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have head := h i (by simp)
    have tail := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem zero_of_nonnegative_sum {I : Type} (f : I → Int) (xs : List I)
    (h : ∀ i ∈ xs, 0 ≤ f i) (sum : (xs.map f).sum = 0) : ∀ i ∈ xs, f i = 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have head := h i (by simp)
    have tail : ∀ j ∈ xs, 0 ≤ f j := fun j hj => h j (by simp [hj])
    have positive := sum_nonnegative f xs tail
    simp only [List.map_cons,List.sum_cons] at sum
    intro j hmem
    rcases List.mem_cons.1 hmem with eq | ht
    · subst j
      omega
    · exact ih tail (by omega) j ht

private theorem prod_zero_from_entry {I : Type} (f : I → R) (l : List I)
    {i : I} (h : i ∈ l) (zero : f i = 0) : (l.map f).prod = 0 := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 h with e | this
    · subst j
      rw [zero, Semiring.zero_mul]
    · rw [ih this, Semiring.mul_zero]

private theorem sum_const_zero {I A : Type} [Ring A] (l : List I) :
    (l.map fun _ => (0 : A)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, AddCommMonoid.zero_add]

/-- The origin is a matrix of specialized coefficients embedded back
into the coefficient ring. The three entrywise hypotheses follow from
homogeneity for the indicated row, column, and target degrees. -/
theorem determinant_eq_origin
    (row col : Fin k → Int) (target : Int) (A origin : Fin k → Fin k → R)
    (negative : ∀ i j, entryDegree row col target i j < 0 → A i j = 0)
    (constant : ∀ i j, entryDegree row col target i j = 0 → A i j = origin i j)
    (origin_zero : ∀ i j, entryDegree row col target i j ≠ 0 → origin i j = 0)
    (nonzero : determinant origin ≠ 0) :
    determinant A = determinant origin := by
  classical
  have witness : ∃ σ ∈ permutations k, ∀ i, entryDegree row col target i (σ i) = 0 := by
    apply Classical.byContradiction
    intro impossible
    apply nonzero
    unfold determinant
    have hz : ∀ σ ∈ permutations k,
        sign (R := R) σ * ((List.finRange k).map fun i => origin i (σ i)).prod = 0 := by
      intro σ hp
      have some : ∃ i, entryDegree row col target i (σ i) ≠ 0 := by
        apply Classical.byContradiction
        intro none
        exact impossible ⟨σ, hp, fun i => Classical.byContradiction (fun h => none ⟨i,h⟩)⟩
      obtain ⟨i,h⟩ := some
      rw [prod_zero_from_entry (fun i => origin i (σ i)) (List.finRange k)
        (List.mem_finRange i) (origin_zero i (σ i) h), Semiring.mul_zero]
    rw [List.map_congr_left (g := fun _ => 0) hz]
    exact sum_const_zero _
  obtain ⟨ip, hi, hzero⟩ := witness
  have deg (σ : Fin k → Fin k) (hp : σ ∈ permutations k) :
      ((List.finRange k).map fun i => entryDegree row col target i (σ i)).sum = 0 := by
    rw [sum_degree, perm_sum col σ hp, ← perm_sum col ip hi, ← sum_degree row col target]
    simp only [hzero]
    exact sum_const_zero _
  unfold determinant
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ hp
  by_cases bad : ∃ i, entryDegree row col target i (σ i) < 0
  · obtain ⟨i,h⟩ := bad
    rw [prod_zero_from_entry (fun i => A i (σ i)) (List.finRange k)
      (List.mem_finRange i) (negative i (σ i) h),
      prod_zero_from_entry (fun i => origin i (σ i)) (List.finRange k)
      (List.mem_finRange i) (origin_zero i (σ i) (by omega))]
  · have eq := zero_of_nonnegative_sum (fun i => entryDegree row col target i (σ i)) _
      (fun i _ => Int.le_of_not_gt (fun h => bad ⟨i,h⟩)) (deg σ hp)
    rw [List.map_congr_left (g := fun i => origin i (σ i))
      (fun i hm => constant i (σ i) (eq i hm))]

end HomogeneousMinors

#print axioms HomogeneousMinors.determinant_eq_origin
