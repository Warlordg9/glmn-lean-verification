import PBWFiltration

/-!
Collect repeated ordered words in finite coefficient lists. This gives
an intrinsic coefficient function in each presentation with independent
ordered words. The PBW filtration is then read directly from the
degrees of its nonzero coefficients.
-/

namespace PBWBasisCoordinates
open Lean.Grind

section Lists

variable {K W : Type} [Ring K] [DecidableEq W]

def sumAt (xs : List (K × W)) (w : W) : K :=
  (xs.map (fun x => if x.2 = w then x.1 else 0)).sum

@[simp] theorem sumAt_nil (w : W) : sumAt ([] : List (K × W)) w = 0 := rfl

theorem sumAt_cons (x : K × W) (xs : List (K × W)) (w : W) :
    sumAt (x :: xs) w = (if x.2 = w then x.1 else 0) + sumAt xs w := rfl

theorem sumAt_append (xs ys : List (K × W)) (w : W) :
    sumAt (xs ++ ys) w = sumAt xs w + sumAt ys w := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, sumAt_cons, ih, AddCommMonoid.add_assoc]

theorem sumAt_neg (xs : List (K × W)) (w : W) :
    sumAt (xs.map (fun x => (-x.1, x.2))) w = -sumAt xs w := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons x xs ih =>
    by_cases h : x.2 = w <;>
      simp [sumAt_cons, ih, h, AddCommGroup.neg_add, AddCommGroup.neg_zero]

theorem sumAt_eq_zero_of_absent (xs : List (K × W)) (w : W)
    (absent : w ∉ xs.map Prod.snd) : sumAt xs w = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hn : x.2 ≠ w := fun eq => absent (by simp [eq])
    have ht : w ∉ xs.map Prod.snd := fun hm => absent (by simp [hm])
    simp [sumAt_cons, hn, ih ht, AddCommMonoid.zero_add]

theorem sumAt_filter (xs : List (K × W)) (keep : W → Bool) (w : W) :
    sumAt (xs.filter (fun x => keep x.2)) w =
      if keep w then sumAt xs w else 0 := by
  induction xs with
  | nil => cases keep w <;> rfl
  | cons x xs ih =>
    by_cases h : x.2 = w
    · cases hw : keep w <;>
        simp [sumAt_cons, h, hw, ih]
    · cases hx : keep x.2 <;> cases hw : keep w <;>
        simp [sumAt_cons, h, hx, hw, ih, AddCommMonoid.zero_add]

theorem sumAt_distinct_entry (xs : List (K × W)) (x : K × W)
    (distinct : (xs.map Prod.snd).Nodup) (mem : x ∈ xs) :
    sumAt xs x.2 = x.1 := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨avoid, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.1 mem with same | member
    · subst y
      simp [sumAt_cons, sumAt_eq_zero_of_absent _ _ avoid, AddCommMonoid.add_zero]
    · have h : y.2 ≠ x.2 := fun eq =>
        avoid (List.mem_map.2 ⟨x, member, eq.symm⟩)
      simp [sumAt_cons, h, ih tail member, AddCommMonoid.zero_add]

/-- Add an entry to the matching word, or put it at the end if this is
the first occurrence of that word. -/
def insert (x : K × W) : List (K × W) → List (K × W)
  | [] => [x]
  | y :: ys =>
    if x.2 = y.2 then (x.1+y.1, y.2) :: ys else y :: insert x ys

theorem sumAt_insert (x : K × W) (ys : List (K × W)) (w : W) :
    sumAt (insert x ys) w = (if x.2 = w then x.1 else 0) + sumAt ys w := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x.2 = y.2
    · by_cases hw : y.2 = w <;>
        simp [insert, sumAt_cons, h, hw, AddCommMonoid.add_assoc, AddCommMonoid.zero_add]
    · simp [insert, h, sumAt_cons, ih]
      grind

theorem mem_insert_words (x : K × W) (ys : List (K × W)) (w : W) :
    w ∈ (insert x ys).map Prod.snd ↔ w = x.2 ∨ w ∈ ys.map Prod.snd := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih =>
    by_cases h : x.2 = y.2
    · simp [insert, h, List.mem_cons]
    · simp only [insert, h, ite_false, List.map_cons, List.mem_cons, ih]
      grind

theorem insert_distinct (x : K × W) (ys : List (K × W))
    (distinct : (ys.map Prod.snd).Nodup) : ((insert x ys).map Prod.snd).Nodup := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.1 distinct
    by_cases h : x.2 = y.2
    · simpa [insert, h] using distinct
    · simp only [insert, h, ite_false, List.map_cons, List.nodup_cons]
      exact ⟨fun hmem => ((mem_insert_words x ys y.2).1 hmem).elim
          (fun e => h e.symm) absent, ih tail⟩

def collect : List (K × W) → List (K × W)
  | [] => []
  | x :: xs => insert x (collect xs)

theorem collect_distinct (xs : List (K × W)) : ((collect xs).map Prod.snd).Nodup := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih => exact insert_distinct x _ ih

theorem sumAt_collect (xs : List (K × W)) (w : W) : sumAt (collect xs) w = sumAt xs w := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collect, sumAt_insert, sumAt_cons, ih]

end Lists

section Presentations

open TensorPresentation MatrixPBWSpanning PBWFiltration

variable {K : Type} [Field K] {m n : Nat}

abbrev Words (m n : Nat) := RootWord m n

/-- Independence is used only after collecting repeated terms. -/
abbrev Independent (q : Bool) : Prop :=
  ∀ xs : List (K × Words m n), (xs.map Prod.snd).Nodup →
    combination q xs = 0 → ∀ x ∈ xs, x.1 = 0

theorem combination_insert (q : Bool) (x : K × Words m n) (ys : List (K × Words m n)) :
    combination q (insert x ys) = coeff x.1 * wordValue q x.2.val + combination q ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x.2 = y.2
    · simp only [insert, h, ite_true, combination, List.map_cons, List.sum_cons, coeff_add,
        Semiring.right_distrib, AddCommMonoid.add_assoc]
    · simp only [insert, h, ite_false, combination, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      grind

theorem combination_collect (q : Bool) (xs : List (K × Words m n)) :
    combination q (collect xs) = combination q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, combination_insert, ih]
    rfl

private theorem combination_zero_of_term_zero (q : Bool) (xs : List (K × Words m n))
    (zero : ∀ x ∈ xs, x.1 = 0) : combination q xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := zero x (by simp)
    have hxs := ih (fun y hy => zero y (by simp [hy]))
    change coeff x.1 * wordValue q x.2.val + combination q xs = _
    rw [hx, coeff_zero, Semiring.zero_mul, hxs, AddCommMonoid.zero_add]

theorem combination_eq_zero_iff_sumAt (q : Bool) (independent : Independent (K := K) (m := m) (n := n) q)
    (xs : List (K × Words m n)) : combination q xs = 0 ↔ ∀ w, sumAt xs w = 0 := by
  constructor
  · intro zero w
    rw [← sumAt_collect]
    by_cases mem : w ∈ (collect xs).map Prod.snd
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
      rw [sumAt_distinct_entry _ _ (collect_distinct xs) hx]
      exact independent _ (collect_distinct xs) (by rwa [combination_collect]) _ hx
    · exact sumAt_eq_zero_of_absent _ _ mem
  · intro sums
    rw [← combination_collect]
    apply combination_zero_of_term_zero
    intro x hx
    rw [← sumAt_distinct_entry _ _ (collect_distinct xs) hx, sumAt_collect, sums]

theorem combination_eq_iff_sumAt (q : Bool) (independent : Independent (K := K) (m := m) (n := n) q)
    (xs ys : List (K × Words m n)) :
    combination q xs = combination q ys ↔ ∀ w, sumAt xs w = sumAt ys w := by
  let diff := xs ++ ys.map (fun y => (-y.1, y.2))
  have eqC : combination q diff = combination q xs + -combination q ys := by
    simp only [diff, combination_append, combination_neg]
  have eqS (w : Words m n) : sumAt diff w = sumAt xs w + -sumAt ys w := by
    simp only [diff, sumAt_append, sumAt_neg]
  constructor
  · intro eq w
    have zero := (combination_eq_zero_iff_sumAt q independent diff).1 (by rw [eqC, eq]; grind) w
    rw [eqS] at zero
    grind
  · intro eq
    have zero := (combination_eq_zero_iff_sumAt q independent diff).2 (by
      intro w
      rw [eqS, eq w]
      grind)
    rw [eqC] at zero
    grind

theorem below_combination_iff_sumAt (q : Bool)
    (independent : Independent (K := K) (m := m) (n := n) q)
    (d : Nat) (xs : List (K × Words m n)) :
    Below q d (combination q xs) ↔ ∀ w, d ≤ w.val.length → sumAt xs w = 0 := by
  constructor
  · intro below w long
    obtain ⟨ys, lengths, equal⟩ := (below_iff_combination q d _).1 below
    rw [(combination_eq_iff_sumAt q independent ys xs).1 equal w |>.symm]
    apply sumAt_eq_zero_of_absent
    intro h
    obtain ⟨y, mem, eq⟩ := List.mem_map.1 h
    have short := lengths y mem
    rw [eq] at short
    exact (Nat.not_lt_of_ge long) short
  · intro highZero
    let keep (w : Words m n) := decide (w.val.length < d)
    let ys := xs.filter (fun x => keep x.2)
    refine (below_iff_combination q d _).2 ⟨ys, ?_, ?_⟩
    · intro y mem
      exact of_decide_eq_true (List.mem_filter.1 mem).2
    · apply (combination_eq_iff_sumAt q independent ys xs).2
      intro w
      change sumAt (xs.filter (fun x => keep x.2)) w = _
      rw [sumAt_filter]
      by_cases short : w.val.length < d
      · simp [keep, short]
      · simp [keep, short, highZero w (Nat.le_of_not_gt short)]

variable [IsCharP K 0]

theorem finite_combination (q : Bool) (x : MatAlgebra K m n q) :
    ∃ xs : List (K × Words m n), (xs.map Prod.snd).Nodup ∧ combination q xs = x := by
  obtain ⟨d, bound⟩ := MatrixPBWSpanning.exhaustive q x
  obtain ⟨xs, _, eq⟩ := (span_iff_combination q d x).1 bound
  exact ⟨collect xs, collect_distinct xs, (combination_collect q xs).trans eq⟩

/-- The distinct list is a representative. Its coefficient function
is canonical by the independence theorem, regardless of its order. -/
noncomputable def representative (q : Bool) (x : MatAlgebra K m n q) : List (K × Words m n) :=
  Classical.choose (finite_combination q x)

theorem representative_distinct (q : Bool) (x : MatAlgebra K m n q) :
    ((representative q x).map Prod.snd).Nodup :=
  (Classical.choose_spec (finite_combination q x)).1

theorem representative_combination (q : Bool) (x : MatAlgebra K m n q) :
    combination q (representative q x) = x :=
  (Classical.choose_spec (finite_combination q x)).2

noncomputable def coefficient (q : Bool) (x : MatAlgebra K m n q) (w : Words m n) : K :=
  sumAt (representative q x) w

theorem coefficient_eq_sumAt (q : Bool)
    (independent : Independent (K := K) (m := m) (n := n) q)
    (x : MatAlgebra K m n q) (xs : List (K × Words m n)) (hx : combination q xs = x)
    (w : Words m n) : coefficient q x w = sumAt xs w :=
  (combination_eq_iff_sumAt q independent _ _).1
    ((representative_combination q x).trans hx.symm) w

theorem coefficient_finite_support (q : Bool) (x : MatAlgebra K m n q) :
    ∃ support : List (Words m n), support.Nodup ∧ ∀ w, w ∉ support → coefficient q x w = 0 :=
  ⟨(representative q x).map Prod.snd, representative_distinct q x,
    fun _ absent => sumAt_eq_zero_of_absent _ _ absent⟩

theorem coefficient_support (q : Bool) (x : MatAlgebra K m n q) :
    ∃ support : List (Words m n), support.Nodup ∧
      ∀ w, w ∈ support ↔ coefficient q x w ≠ 0 := by
  classical
  let entries := representative q x
  let nonzero := entries.filter (fun t => decide (t.1 ≠ 0))
  refine ⟨nonzero.map Prod.snd, (List.filter_sublist.map Prod.snd).nodup
    (representative_distinct q x), ?_⟩
  intro w
  constructor
  · intro hm
    obtain ⟨t, ht, eq⟩ := List.mem_map.1 hm
    obtain ⟨mem, nz⟩ := List.mem_filter.1 ht
    change sumAt entries w ≠ 0
    rw [← eq, sumAt_distinct_entry _ _ (representative_distinct q x) mem]
    exact of_decide_eq_true nz
  · intro nz
    have mem : w ∈ entries.map Prod.snd := by
      by_cases h : w ∈ entries.map Prod.snd
      · exact h
      · exact (nz (sumAt_eq_zero_of_absent entries w h)).elim
    obtain ⟨t, ht, eq⟩ := List.mem_map.1 mem
    have hnz : t.1 ≠ 0 := by
      change sumAt entries w ≠ 0 at nz
      rwa [← eq, sumAt_distinct_entry _ _ (representative_distinct q x) ht] at nz
    exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, decide_eq_true hnz⟩, eq⟩

theorem below_iff_coefficient (q : Bool)
    (independent : Independent (K := K) (m := m) (n := n) q) (d : Nat)
    (x : MatAlgebra K m n q) :
    Below q d x ↔ ∀ w, d ≤ w.val.length → coefficient q x w = 0 := by
  simpa only [coefficient, representative_combination] using
    (below_combination_iff_sumAt q independent d (representative q x))

end Presentations
end PBWBasisCoordinates

#print axioms PBWBasisCoordinates.combination_collect
#print axioms PBWBasisCoordinates.combination_eq_iff_sumAt
#print axioms PBWBasisCoordinates.below_combination_iff_sumAt
#print axioms PBWBasisCoordinates.coefficient_eq_sumAt
#print axioms PBWBasisCoordinates.coefficient_finite_support
#print axioms PBWBasisCoordinates.coefficient_support
#print axioms PBWBasisCoordinates.below_iff_coefficient
