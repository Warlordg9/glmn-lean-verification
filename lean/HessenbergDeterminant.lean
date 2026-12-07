import SquareZeroDeterminant
import SpectralBezoutian

/-!
# Permutation structure of a Hessenberg determinant

For an upper Hessenberg matrix, a supported permutation has a final
contiguous cycle. Its last-row column determines the cycle, leaving an
arbitrary supported permutation on the preceding rows.
-/
namespace HessenbergDeterminant

open Lean.Grind

def Supported {n : Nat} (σ : Fin n → Fin n) : Prop :=
  ∀ i, (σ i).val ≤ i.val + 1

/-- In a supported permutation every row between the last-row column
and the last row itself is sent to its superdiagonal neighbor. -/
theorem final_cycle_steps {r : Nat} (σ : Fin (r+1) → Fin (r+1))
    (perm : Function.Injective σ) (support : Supported σ)
    (i : Fin (r+1)) (inCycle : (σ (Fin.last r)).val ≤ i.val) (notLast : i.val < r) :
    (σ i).val = i.val + 1 := by
  have hit := SquareZeroDeterminant.finite_injective_surjective perm
  have steps : ∀ distance (j : Fin (r+1)), r - j.val = distance →
      (σ (Fin.last r)).val ≤ j.val → j.val < r → (σ j).val = j.val + 1 := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
      intro j measure starts ends
      let next : Fin (r+1) := ⟨j.val+1, by omega⟩
      obtain ⟨l, hl⟩ := hit next
      have hval : (σ l).val = j.val + 1 := congrArg Fin.val hl
      have range := support l
      by_cases same : l = j
      · simpa only [same] using hval
      have towardEnd : j.val < l.val := by
        have different : l.val ≠ j.val := fun h => same (Fin.ext h)
        omega
      by_cases atEnd : l = Fin.last r
      · rw [atEnd] at hval
        omega
      · have beforeEnd : l.val < r := by
          have lr := l.isLt
          have ne : l.val ≠ r := fun eq => atEnd (Fin.ext eq)
          omega
        have bound : r-l.val < distance := by omega
        have further := ih (r-l.val) bound l rfl (by omega) beforeEnd
        omega
  exact steps (r-i.val) i rfl inCycle notLast

/-- Rows before the final cycle have all their images before the cycle. -/
theorem before_final_cycle {r : Nat} (σ : Fin (r+1) → Fin (r+1))
    (perm : Function.Injective σ) (support : Supported σ)
    (i : Fin (r+1)) (before : i.val < (σ (Fin.last r)).val) :
    (σ i).val < (σ (Fin.last r)).val := by
  have le := support i
  by_cases same : (σ i).val = (σ (Fin.last r)).val
  · have eq := perm (Fin.ext same)
    have last := congrArg Fin.val eq
    have cutoff := (σ (Fin.last r)).isLt
    dsimp at last
    omega
  · omega

def joinCycle {r : Nat} (k : Fin (r+1)) (headPerm : Fin k.val → Fin k.val)
    (i : Fin (r+1)) : Fin (r+1) :=
  if h : i.val < k.val then
    ⟨(headPerm ⟨i.val, h⟩).val, by
      have lt := (headPerm ⟨i.val, h⟩).isLt
      have bound := k.isLt
      omega⟩
  else if h : i.val < r then ⟨i.val+1, by omega⟩
  else k

theorem join_before {r : Nat} (k : Fin (r+1)) (headPerm : Fin k.val → Fin k.val)
    {i : Fin (r+1)} (before : i.val < k.val) :
    (joinCycle k headPerm i).val = (headPerm ⟨i.val, before⟩).val := by
  simp [joinCycle, before]

theorem join_step {r : Nat} (k : Fin (r+1)) (headPerm : Fin k.val → Fin k.val)
    {i : Fin (r+1)} (after : k.val ≤ i.val) (notLast : i.val < r) :
    (joinCycle k headPerm i).val = i.val + 1 := by
  simp [joinCycle, show ¬i.val < k.val by omega, notLast]

theorem join_last {r : Nat} (k : Fin (r+1)) (headPerm : Fin k.val → Fin k.val) :
    joinCycle k headPerm (Fin.last r) = k := by
  have bound := k.isLt
  simp [joinCycle, show ¬r < k.val by omega]

theorem join_supported {r : Nat} (k : Fin (r+1)) (headPerm : Fin k.val → Fin k.val)
    (support : Supported headPerm) : Supported (joinCycle k headPerm) := by
  intro i
  by_cases before : i.val < k.val
  · rw [join_before k headPerm before]
    exact support ⟨i.val, before⟩
  · by_cases notLast : i.val < r
    · rw [join_step k headPerm (by omega) notLast]
      exact Nat.le_refl _
    · have eq : i = Fin.last r := by
        have bound := i.isLt
        exact Fin.ext (by dsimp; omega)
      subst i
      rw [join_last]
      exact Nat.le_of_lt k.isLt

theorem join_injective {r : Nat} (k : Fin (r+1)) (headPerm : Fin k.val → Fin k.val)
    (perm : Function.Injective headPerm) : Function.Injective (joinCycle k headPerm) := by
  intro i j same
  have values := congrArg Fin.val same
  by_cases pi : i.val < k.val <;> by_cases pj : j.val < k.val
  · rw [join_before k headPerm pi, join_before k headPerm pj] at values
    have eq := congrArg Fin.val (perm (Fin.ext values))
    exact Fin.ext eq
  · rw [join_before k headPerm pi] at values
    have low := (headPerm ⟨i.val, pi⟩).isLt
    by_cases h : j.val < r
    · rw [join_step k headPerm (by omega) h] at values
      omega
    · have eq : j = Fin.last r := by
        have limit := j.isLt
        exact Fin.ext (by dsimp; omega)
      rw [eq, join_last] at values
      omega
  · rw [join_before k headPerm pj] at values
    have low := (headPerm ⟨j.val, pj⟩).isLt
    by_cases h : i.val < r
    · rw [join_step k headPerm (by omega) h] at values
      omega
    · have eq : i = Fin.last r := by
        have limit := i.isLt
        exact Fin.ext (by dsimp; omega)
      rw [eq, join_last] at values
      omega
  · by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · rw [join_step k headPerm (by omega) hi, join_step k headPerm (by omega) hj] at values
      exact Fin.ext (by omega)
    · have eq : j = Fin.last r := by
        have limit := j.isLt
        exact Fin.ext (by dsimp; omega)
      rw [eq, join_step k headPerm (by omega) hi, join_last] at values
      omega
    · have eq : i = Fin.last r := by
        have limit := i.isLt
        exact Fin.ext (by dsimp; omega)
      rw [eq, join_last, join_step k headPerm (by omega) hj] at values
      omega
    · apply Fin.ext
      have ilt := i.isLt
      have jlt := j.isLt
      omega

/-- The final cycle gives a bijective description of the supported
permutation by its last-row column and its restriction to the prefix. -/
theorem split_supported {r : Nat} (σ : Fin (r+1) → Fin (r+1))
    (perm : Function.Injective σ) (support : Supported σ) :
    ∃ headPerm : Fin (σ (Fin.last r)).val → Fin (σ (Fin.last r)).val,
      Function.Injective headPerm ∧ Supported headPerm ∧ σ = joinCycle (σ (Fin.last r)) headPerm := by
  let k := σ (Fin.last r)
  let liftFin (j : Fin k.val) : Fin (r+1) := ⟨j.val, by
    have below := j.isLt
    have limit := k.isLt
    omega⟩
  let headPerm : Fin k.val → Fin k.val :=
    fun j => ⟨(σ (liftFin j)).val, before_final_cycle σ perm support (liftFin j) j.isLt⟩
  refine ⟨headPerm, ?_, ?_, ?_⟩
  · intro j l same
    have eq : σ (liftFin j) = σ (liftFin l) :=
      Fin.ext (congrArg (fun t : Fin k.val => t.val) same)
    exact Fin.ext (congrArg (fun t : Fin (r+1) => t.val) (perm eq))
  · intro j
    exact support (liftFin j)
  · funext i
    apply Fin.ext
    change (σ i).val = (joinCycle k headPerm i).val
    by_cases before : i.val < k.val
    · rw [join_before k headPerm before]
    · by_cases notLast : i.val < r
      · rw [join_step k headPerm (by omega) notLast]
        exact final_cycle_steps σ perm support i (by omega) notLast
      · have eq : i = Fin.last r := by
          have limit := i.isLt
          exact Fin.ext (by dsimp; omega)
        rw [eq, join_last]

def liftBefore {r : Nat} (k : Fin (r+1)) (j : Fin k.val) : Fin (r+1) :=
  ⟨j.val, by
    have jBound := j.isLt
    have kBound := k.isLt
    omega⟩

def liftMiddle {r : Nat} (k : Fin (r+1)) (j : Fin (r-k.val)) : Fin (r+1) :=
  ⟨k.val+j.val, by
    have jBound := j.isLt
    omega⟩

private theorem split_range {r : Nat} (k : Fin (r+1)) :
    List.finRange (r+1) = ((List.finRange k.val).map (liftBefore k)) ++
      ((List.finRange (r-k.val)).map (liftMiddle k) ++ [Fin.last r]) := by
  have kBound := k.isLt
  apply List.ext_getElem
  · simp only [List.length_finRange, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    omega
  · intro j hj₁ hj₂
    apply Fin.ext
    simp only [List.getElem_finRange, List.getElem_append, List.length_finRange, List.length_map,
      Fin.val_cast]
    by_cases inBefore : j < k.val
    · simp [inBefore, List.getElem_map, List.getElem_finRange, liftBefore]
    · by_cases inMiddle : j-k.val < r-k.val
      · simp [inBefore, inMiddle, List.getElem_map, List.getElem_finRange, liftMiddle]
        omega
      · simp [inBefore, inMiddle, List.getElem_singleton]
        have jBound : j < r+1 := by simpa only [List.length_finRange] using hj₁
        omega

private def inversionPredicate {n : Nat} (σ : Fin n → Fin n) (i j : Fin n) : Bool :=
  decide (i < j ∧ σ j < σ i)

private def rowInversions {n : Nat} (σ : Fin n → Fin n) (i : Fin n) : Nat :=
  ((List.finRange n).filter (inversionPredicate σ i)).length

private theorem join_before_image {r : Nat} (k : Fin (r+1)) (ρ : Fin k.val → Fin k.val)
    (j : Fin k.val) : joinCycle k ρ (liftBefore k j) = liftBefore k (ρ j) :=
  Fin.ext (by rw [join_before k ρ j.isLt]; rfl)

private theorem join_not_before {r : Nat} (k : Fin (r+1)) (ρ : Fin k.val → Fin k.val)
    (j : Fin (r+1)) (after : k.val ≤ j.val) :
    k.val ≤ (joinCycle k ρ j).val := by
  by_cases before : j.val < r
  · rw [join_step k ρ after before]
    omega
  · have eq : j = Fin.last r := by
      have jBound := j.isLt
      exact Fin.ext (by dsimp; omega)
    rw [eq, join_last]
    exact Nat.le_refl _

private theorem inversions_before {r : Nat} (k : Fin (r+1)) (ρ : Fin k.val → Fin k.val)
    (i : Fin k.val) :
    rowInversions (joinCycle k ρ) (liftBefore k i) = rowInversions ρ i := by
  have middleEmpty :
     (((List.finRange (r-k.val)).map (liftMiddle k)).filter
       (inversionPredicate (joinCycle k ρ) (liftBefore k i))) = [] := by
    apply List.filter_eq_nil_iff.2
    intro j jMem invert
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 jMem
    have comparable := (_root_.of_decide_eq_true invert).2
    have upper := join_not_before k ρ (liftMiddle k l) (by change k.val ≤ k.val+l.val; omega)
    rw [join_before_image k ρ i] at comparable
    have limit := (ρ i).isLt
    change (joinCycle k ρ (liftMiddle k l)).val < (ρ i).val at comparable
    omega
  have lastEmpty : [Fin.last r].filter (inversionPredicate (joinCycle k ρ) (liftBefore k i)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro j hj invert
    have same := List.mem_singleton.1 hj
    subst j
    have compare := (_root_.of_decide_eq_true invert).2
    rw [join_before_image k ρ i, join_last] at compare
    have limit := (ρ i).isLt
    change k.val < (ρ i).val at compare
    omega
  unfold rowInversions
  conv => lhs; rw [split_range k, List.filter_append, List.filter_append, middleEmpty, lastEmpty,
    List.nil_append, List.append_nil, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  change decide (liftBefore k i < liftBefore k j ∧
      joinCycle k ρ (liftBefore k j) < joinCycle k ρ (liftBefore k i)) = _
  rw [join_before_image, join_before_image]
  rfl

private theorem inversions_middle {r : Nat} (k : Fin (r+1)) (ρ : Fin k.val → Fin k.val)
    (i : Fin (r-k.val)) : rowInversions (joinCycle k ρ) (liftMiddle k i) = 1 := by
  let m := liftMiddle k i
  have positive : k.val ≤ m.val := by change k.val ≤ k.val+i.val; omega
  have beforeLast : m.val < r := by
    have iBound := i.isLt
    change k.val + i.val < r
    omega
  have hm := join_step k ρ positive beforeLast
  have matchLast (j : Fin (r+1)) :
      inversionPredicate (joinCycle k ρ) m j = (j == Fin.last r) := by
    by_cases eq : j = Fin.last r
    · subst j
      have same : m < Fin.last r ∧ joinCycle k ρ (Fin.last r) < joinCycle k ρ m := by
        rw [join_last]
        constructor
        · exact beforeLast
        · change k.val < (joinCycle k ρ m).val
          rw [hm]
          omega
      simp [inversionPredicate, same]
    · have invalid : ¬ (m < j ∧ joinCycle k ρ j < joinCycle k ρ m) := by
        intro h
        have lower : m.val < j.val := h.1
        have lastBound : j.val < r := by
          have jBound := j.isLt
          have unequal : j.val ≠ r := fun hv => eq (Fin.ext hv)
          omega
        have higher := join_step k ρ (by omega : k.val ≤ j.val) lastBound
        have reverse : (joinCycle k ρ j).val < (joinCycle k ρ m).val := h.2
        omega
      simp [inversionPredicate, invalid, eq]
  unfold rowInversions
  have filt := List.filter_congr (l := List.finRange (r+1)) (fun j _ => matchLast j)
  change ((List.finRange (r+1)).filter (inversionPredicate (joinCycle k ρ) m)).length = 1
  rw [filt, ← List.count_eq_length_filter]
  exact ((List.nodup_iff_count_eq_ite.1 (List.nodup_finRange _)) (Fin.last r)).trans (by simp)

private theorem inversions_last {r : Nat} (σ : Fin (r+1) → Fin (r+1)) :
    rowInversions σ (Fin.last r) = 0 := by
  unfold rowInversions
  have empty : ((List.finRange (r+1)).filter (inversionPredicate σ (Fin.last r))) = [] := by
    apply List.filter_eq_nil_iff.2
    intro j _ invert
    have positive : r < j.val := (_root_.of_decide_eq_true invert).1
    have bound := j.isLt
    omega
  rw [empty, List.length_nil]

/-- Inversions of the terminal cycle account for exactly `r-k` changes
of sign, with no cross inversions across the cut. -/
theorem join_inversion_count {r : Nat} (k : Fin (r+1)) (ρ : Fin k.val → Fin k.val) :
    SquareZeroDeterminant.inversionCount (joinCycle k ρ) =
      SquareZeroDeterminant.inversionCount ρ + (r-k.val) := by
  change ((List.finRange (r+1)).map (rowInversions (joinCycle k ρ))).sum =
    ((List.finRange k.val).map (rowInversions ρ)).sum + (r-k.val)
  rw [split_range k, List.map_append, List.map_append, List.sum_append_nat, List.sum_append_nat,
    List.map_map, List.map_map]
  have before :
      (((List.finRange k.val).map (rowInversions (joinCycle k ρ) ∘ liftBefore k))).sum =
        ((List.finRange k.val).map (rowInversions ρ)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact inversions_before k ρ i
  have middle :
      (((List.finRange (r-k.val)).map (rowInversions (joinCycle k ρ) ∘ liftMiddle k))).sum =
        r-k.val := by
    have same := List.map_congr_left
      (f := rowInversions (joinCycle k ρ) ∘ liftMiddle k)
      (g := Function.const _ 1)
      (l := List.finRange (r-k.val)) (fun i _ => inversions_middle k ρ i)
    rw [same, List.map_const]
    simp [List.sum_replicate_nat]
  rw [before, middle]
  simp [inversions_last]

def supportedFlag {n : Nat} (σ : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => decide ((σ i).val ≤ i.val+1)

theorem supportedFlag_correct {n : Nat} (σ : Fin n → Fin n) :
    supportedFlag σ = true ↔ Supported σ := by
  simp only [supportedFlag, List.all_eq_true, decide_eq_true_eq, Supported]
  exact ⟨fun h i => h i (List.mem_finRange _), fun h i _ => h i⟩

def supportedPermutations (n : Nat) : List (Fin n → Fin n) :=
  (SquareZeroDeterminant.permutations n).filter supportedFlag

private theorem mem_supported {n : Nat} (σ : Fin n → Fin n) :
    σ ∈ supportedPermutations n ↔ Function.Injective σ ∧ Supported σ := by
  simp [supportedPermutations, SquareZeroDeterminant.mem_permutations, supportedFlag_correct]

private def joinedPermutations (r : Nat) : List (Fin (r+1) → Fin (r+1)) :=
  (List.finRange (r+1)).flatMap fun k => (supportedPermutations k.val).map (joinCycle k)

private theorem join_reflects {r : Nat} (k : Fin (r+1)) (ρ τ : Fin k.val → Fin k.val)
    (same : joinCycle k ρ = joinCycle k τ) : ρ = τ := by
  funext i
  have point := congrFun same (liftBefore k i)
  rw [join_before_image, join_before_image] at point
  exact Fin.ext (congrArg (fun x : Fin (r+1) => x.val) point)

private theorem joined_nodup (r : Nat) : (joinedPermutations r).Nodup := by
  unfold joinedPermutations
  change ((List.finRange (r+1)).flatMap fun k =>
    (supportedPermutations k.val).map (joinCycle k)).Pairwise (· ≠ ·)
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_map]
    have unique : (supportedPermutations k.val).Nodup :=
      (SquareZeroDeterminant.nodup_permutations _).filter _
    exact unique.imp (fun ne same => ne (join_reflects k _ _ same))
  · apply (List.nodup_finRange (r+1)).imp
    intro p q ne x hx y hy same
    obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨τ, _, rfl⟩ := List.mem_map.1 hy
    have point := congrFun same (Fin.last r)
    rw [join_last, join_last] at point
    exact ne point

private theorem joined_mem {r : Nat} (σ : Fin (r+1) → Fin (r+1)) :
    σ ∈ joinedPermutations r ↔ σ ∈ supportedPermutations (r+1) := by
  unfold joinedPermutations
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, mem_supported]
  constructor
  · rintro ⟨k, ρ, ⟨inj, support⟩, rfl⟩
    exact ⟨join_injective k ρ inj, join_supported k ρ support⟩
  · intro hs
    obtain ⟨ρ, inj, support, same⟩ := split_supported σ hs.1 hs.2
    exact ⟨σ (Fin.last r), ρ, ⟨inj, support⟩, same.symm⟩

private theorem joined_perm (r : Nat) :
    (supportedPermutations (r+1)).Perm (joinedPermutations r) := by
  classical
  have unique : (supportedPermutations (r+1)).Nodup :=
    (SquareZeroDeterminant.nodup_permutations _).filter _
  apply List.perm_iff_count.2
  intro σ
  simp only [List.nodup_iff_count_eq_ite.1 unique, List.nodup_iff_count_eq_ite.1 (joined_nodup r),
    joined_mem]

section DeterminantTerms
variable {R : Type} [CommRing R]

def rowProduct {n : Nat} (lower : Nat → Nat → R) (σ : Fin n → Fin n) : R :=
  ((List.finRange n).map fun i => SpectralBezoutian.hessenberg lower i.val (σ i).val).prod

def signedTerm {n : Nat} (lower : Nat → Nat → R) (σ : Fin n → Fin n) : R :=
  SquareZeroDeterminant.sign σ * rowProduct lower σ

private theorem prod_append (a b : List R) : (a ++ b).prod = a.prod * b.prod := by
  induction a with
  | nil => simp [Semiring.one_mul]
  | cons x a ih => simp only [List.cons_append, List.prod_cons, ih, Semiring.mul_assoc]

private theorem prod_constant {A : Type} (l : List A) (a : R) :
    (l.map (Function.const A a)).prod = a ^ l.length := by
  induction l with
  | nil => simp [Semiring.pow_zero]
  | cons x l ih =>
    simp only [List.map_cons, Function.const, List.prod_cons, ih,
      List.length_cons, Semiring.pow_succ]
    exact CommSemiring.mul_comm _ _

private theorem prod_zero_of_entry (as : List R) (zero : 0 ∈ as) : as.prod = 0 := by
  induction as with
  | nil => simp at zero
  | cons x xs ih =>
    rcases List.mem_cons.1 zero with atHead | atTail
    · rw [← atHead, List.prod_cons, Semiring.zero_mul]
    · rw [List.prod_cons, ih atTail, Semiring.mul_zero]

private theorem unsupported_term_zero {n : Nat} (lower : Nat → Nat → R)
    (σ : Fin n → Fin n) (no : ¬Supported σ) : signedTerm lower σ = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬(σ i).val ≤ i.val+1 := by
    apply Classical.byContradiction
    intro all
    apply no
    intro i
    apply Classical.byContradiction
    intro reject
    exact all ⟨i, reject⟩
  have bad : SpectralBezoutian.hessenberg lower i.val (σ i).val = 0 := by
    have gt : i.val+1 < (σ i).val := by omega
    simp [SpectralBezoutian.hessenberg, show ¬(σ i).val ≤ i.val by omega,
      show (σ i).val ≠ i.val+1 by omega]
  have zero : 0 ∈ (List.finRange n).map (fun i => SpectralBezoutian.hessenberg lower i.val (σ i).val) :=
    List.mem_map.2 ⟨i, List.mem_finRange _, bad⟩
  rw [signedTerm, rowProduct, prod_zero_of_entry _ zero, Semiring.mul_zero]

private theorem join_row_product {r : Nat} (lower : Nat → Nat → R) (k : Fin (r+1))
    (ρ : Fin k.val → Fin k.val) :
    rowProduct lower (joinCycle k ρ) =
      rowProduct lower ρ * (((-1 : R) ^ (r-k.val)) * lower r k.val) := by
  unfold rowProduct
  conv => lhs; rw [split_range k, List.map_append, List.map_append, prod_append,
    prod_append, List.map_map, List.map_map]
  have before :
      ((List.finRange k.val).map
        ((fun i => SpectralBezoutian.hessenberg lower i.val ((joinCycle k ρ) i).val)
          ∘ liftBefore k)).prod = rowProduct lower ρ := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_def, join_before_image]
    rfl
  have mid :
      ((List.finRange (r-k.val)).map
        ((fun i => SpectralBezoutian.hessenberg lower i.val ((joinCycle k ρ) i).val)
          ∘ liftMiddle k)).prod = (-1 : R) ^ (r-k.val) := by
    have constant :
        (List.finRange (r-k.val)).map
          ((fun i => SpectralBezoutian.hessenberg lower i.val ((joinCycle k ρ) i).val)
            ∘ liftMiddle k) = (List.finRange (r-k.val)).map (Function.const _ (-1)) := by
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def, Function.const]
      have after : k.val ≤ (liftMiddle k j).val := by change k.val ≤ k.val+j.val; omega
      have inMiddle : (liftMiddle k j).val < r := by
        have h := j.isLt
        change k.val+j.val < r
        omega
      rw [join_step k ρ after inMiddle]
      simp [SpectralBezoutian.hessenberg,
        show ¬(liftMiddle k j).val + 1 ≤ (liftMiddle k j).val by omega]
    rw [constant, prod_constant, List.length_finRange]
  rw [before, mid]
  have limit : k.val ≤ r := by have h := k.isLt; omega
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Semiring.mul_one,
    join_last, Fin.val_last, SpectralBezoutian.hessenberg, limit, ite_true]
  rfl

private theorem neg_one_power (n : Nat) :
    (-1 : R) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.pow_succ, ih]
    by_cases even : n % 2 = 0
    · have oddAfter : (n+1) % 2 ≠ 0 := by omega
      simp [even, oddAfter, Semiring.one_mul]
    · have evenAfter : (n+1) % 2 = 0 := by omega
      simp [even, evenAfter, Ring.neg_mul, Semiring.one_mul, AddCommGroup.neg_neg]

private theorem neg_one_power_squared (n : Nat) :
    (-1 : R)^n * (-1 : R)^n = 1 := by
  rw [neg_one_power]
  by_cases h : n % 2 = 0 <;>
    simp [h, Ring.neg_mul, Semiring.one_mul, AddCommGroup.neg_neg]

private theorem join_sign {r : Nat} (k : Fin (r+1)) (ρ : Fin k.val → Fin k.val) :
    (SquareZeroDeterminant.sign (joinCycle k ρ) : R) =
      SquareZeroDeterminant.sign ρ * (-1 : R)^(r-k.val) := by
  unfold SquareZeroDeterminant.sign
  rw [join_inversion_count, ← neg_one_power, ← neg_one_power, Semiring.pow_add]

/-- Every joined permutation contributes the lower entry in the final row
times exactly the earlier determinant term. The signs cancel in its cycle. -/
theorem joined_signed_term {r : Nat} (lower : Nat → Nat → R) (k : Fin (r+1))
    (ρ : Fin k.val → Fin k.val) :
    signedTerm lower (joinCycle k ρ) = lower r k.val * signedTerm lower ρ := by
  rw [signedTerm, join_sign, join_row_product, signedTerm]
  have order (a b c d : R) : (a * c) * (b * (c * d)) = d * (a*b) * (c*c) := by grind only
  rw [order, neg_one_power_squared, Semiring.mul_one]

private theorem sum_scalar {A : Type} (l : List A) (f : A → R) (c : R) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => exact (Semiring.mul_zero c).symm
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Semiring.left_distrib, ih]

private theorem sum_append (a b : List R) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp [AddCommMonoid.zero_add]
  | cons x a ih => simp only [List.cons_append, List.sum_cons, ih, AddCommMonoid.add_assoc]

private theorem sum_flat_map {A B : Type} (l : List A) (g : A → List B) (f : B → R) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, sum_append, ih, List.map_cons, List.sum_cons]

private theorem sum_perm {A : Type} {a b : List A} (p : a.Perm b) (f : A → R) :
    (a.map f).sum = (b.map f).sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; grind only
  | trans p q hp hq => exact hp.trans hq

private theorem filter_sum_of_zero {A : Type} (l : List A) (keep : A → Bool) (f : A → R)
    (zero : ∀ a ∈ l, keep a = false → f a = 0) :
    ((l.filter keep).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have tail := ih (fun x hx h => zero x (by simp [hx]) h)
    cases h : keep a
    · have aZero := zero a (by simp) h
      simp [h, tail, aZero, AddCommMonoid.zero_add]
    · simp [h, tail]

/-- The literal Leibniz determinant of the Hessenberg matrix. -/
def determinant (lower : Nat → Nat → R) (r : Nat) : R :=
  SquareZeroDeterminant.determinant
    (fun i j : Fin r => SpectralBezoutian.hessenberg lower i.val j.val)

private theorem supported_sum_eq_determinant (lower : Nat → Nat → R) (r : Nat) :
    ((supportedPermutations r).map (signedTerm lower)).sum = determinant lower r := by
  unfold supportedPermutations
  apply filter_sum_of_zero
  intro σ _ absent
  exact unsupported_term_zero lower σ (fun p => by
    have yes := (supportedFlag_correct σ).2 p
    rw [absent] at yes
    contradiction)

/-- Verified last-row expansion for the concrete Hessenberg determinant. -/
theorem determinant_succ (lower : Nat → Nat → R) (r : Nat) :
    determinant lower (r+1) =
      ((List.finRange (r+1)).map fun k => lower r k.val * determinant lower k.val).sum := by
  calc
    determinant lower (r+1) =
        ((supportedPermutations (r+1)).map (signedTerm lower)).sum :=
      (supported_sum_eq_determinant lower (r+1)).symm
    _ = ((joinedPermutations r).map (signedTerm lower)).sum :=
      sum_perm (joined_perm r) _
    _ = ((List.finRange (r+1)).map fun k => lower r k.val * determinant lower k.val).sum := by
      unfold joinedPermutations
      rw [sum_flat_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      rw [List.map_map]
      have products :
          ((supportedPermutations k.val).map (signedTerm lower ∘ joinCycle k)) =
            ((supportedPermutations k.val).map fun ρ => lower r k.val * signedTerm lower ρ) := by
        apply List.map_congr_left
        intro ρ _
        exact joined_signed_term lower k ρ
      rw [products, sum_scalar, supported_sum_eq_determinant]

private theorem finRange_values (r : Nat) : (List.finRange r).map Fin.val = List.range r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.finRange_succ, List.range_succ_eq_map, ← ih]
    simp only [List.map_cons, List.map_map, Function.comp_def, Fin.val_zero, Fin.val_succ]

/-- The continuant used to compute the spectral coordinates and
Hessenberg null vectors is the actual Leibniz determinant. -/
theorem determinant_eq_continuant (lower : Nat → Nat → R) (rank : Nat) :
    determinant lower rank = SpectralBezoutian.continuant lower rank := by
  induction rank using Nat.strongRecOn with
  | ind rank ih =>
    cases rank with
    | zero =>
      simp [determinant, SpectralBezoutian.continuant_zero, SquareZeroDeterminant.determinant,
        SquareZeroDeterminant.permutations, SquareZeroDeterminant.tuples,
        SquareZeroDeterminant.injectiveFlag, SquareZeroDeterminant.sign,
        SquareZeroDeterminant.inversionCount, Semiring.one_mul, AddCommMonoid.add_zero]
    | succ r =>
      rw [determinant_succ, SpectralBezoutian.continuant_succ]
      change ((List.finRange (r+1)).map fun k => lower r k.val * determinant lower k.val).sum =
        ((List.range (r+1)).map fun k => lower r k * SpectralBezoutian.continuant lower k).sum
      rw [← finRange_values, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      exact congrArg (lower r k.val * ·) (ih k.val k.isLt)

end DeterminantTerms

end HessenbergDeterminant

#print axioms HessenbergDeterminant.final_cycle_steps
#print axioms HessenbergDeterminant.join_injective
#print axioms HessenbergDeterminant.split_supported
#print axioms HessenbergDeterminant.join_inversion_count
#print axioms HessenbergDeterminant.joined_signed_term
#print axioms HessenbergDeterminant.determinant_eq_continuant
