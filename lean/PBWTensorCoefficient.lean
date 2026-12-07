import SquareZeroDeterminant

/-!
# Tensor coefficient for an ordered PBW word

The finite combinatorics here separates words of different lengths.
Projection kills any assignment leaving a tensor slot empty. At the top
degree the surviving assignments are permutations, and a permutation
preserving a word with no repeated odd letter has positive Koszul sign.
-/
namespace PBWTensorCoefficient

open Lean.Grind

theorem surjective_assignment_enough_letters {k d : Nat} (assign : Fin k → Fin d)
    (hit : Function.Surjective assign) : d ≤ k := by
  have covered : List.finRange d ⊆ (List.finRange k).map assign := by
    intro slot _
    obtain ⟨i, rfl⟩ := hit slot
    exact List.mem_map_of_mem (List.mem_finRange i)
  have count := (List.nodup_finRange d).length_le_of_subset covered
  simpa only [List.length_finRange, List.length_map] using count

theorem empty_slot_of_short_assignment {k d : Nat} (assign : Fin k → Fin d) (short : k < d) :
    ∃ slot, ∀ letter, assign letter ≠ slot := by
  apply Classical.byContradiction
  intro no
  have hits : Function.Surjective assign := by
    intro slot
    apply Classical.byContradiction
    intro miss
    exact no ⟨slot, fun letter same => miss ⟨letter, same⟩⟩
  exact (Nat.not_le_of_lt short) (surjective_assignment_enough_letters assign hits)

theorem top_surjective_is_permutation {d : Nat} (assign : Fin d → Fin d)
    (hits : Function.Surjective assign) :
    assign ∈ SquareZeroDeterminant.permutations d := by
  let back := fun slot => Classical.choose (hits slot)
  have right (slot : Fin d) : assign (back slot) = slot := Classical.choose_spec (hits slot)
  have injective : Function.Injective back := fun {i j} h =>
    (right i).symm.trans ((congrArg assign h).trans (right j))
  have surjective := SquareZeroDeterminant.finite_injective_surjective injective
  apply (SquareZeroDeterminant.mem_permutations assign).2
  intro i j same
  obtain ⟨slotI, rfl⟩ := surjective i
  obtain ⟨slotJ, rfl⟩ := surjective j
  rw [right, right] at same
  rw [same]

private theorem injective_index_bound {r s : Nat} (f : Fin r → Fin s)
    (inj : Function.Injective f) : r ≤ s := by
  have unique : ((List.finRange r).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange r).imp (fun ne same => ne (inj same))
  have count := unique.length_le_of_subset (l₂ := List.finRange s)
    (fun i _ => List.mem_finRange i)
  simpa only [List.length_map, List.length_finRange] using count

private theorem monotone_assignment_le {d : Nat} (left right : Fin d → Nat)
    (leftSorted : ∀ i j, i ≤ j → left i ≤ left j)
    (rightSorted : ∀ i j, i ≤ j → right i ≤ right j) (σ : Fin d → Fin d)
    (inj : Function.Injective σ) (matching : ∀ i, right (σ i) = left i) :
    ∀ i, right i ≤ left i := by
  intro i
  apply Classical.byContradiction
  intro fails
  have small : left i < right i := by omega
  let embed : Fin (i.val + 1) → Fin d := fun j => ⟨j.val, by
    have less := j.isLt
    have bound := i.isLt
    omega⟩
  have imageSmall (j : Fin (i.val + 1)) : (σ (embed j)).val < i.val := by
    apply Classical.byContradiction
    intro outside
    have ij : i ≤ σ (embed j) := by
      change i.val ≤ (σ (embed j)).val
      omega
    have ji : embed j ≤ i := by
      have h := j.isLt
      change j.val ≤ i.val
      omega
    have cast := matching (embed j)
    have upper := leftSorted (embed j) i ji
    have lower := rightSorted i (σ (embed j)) ij
    omega
  let restrict : Fin (i.val + 1) → Fin i.val :=
    fun j => ⟨(σ (embed j)).val, imageSmall j⟩
  have injective : Function.Injective restrict := by
    intro j k same
    have sameVal : (σ (embed j)).val = (σ (embed k)).val :=
      congrArg (fun t : Fin i.val => t.val) same
    have sameEmbed := inj (Fin.ext sameVal)
    apply Fin.ext
    exact congrArg (fun t : Fin d => t.val) sameEmbed
  exact (by omega : ¬ i.val + 1 ≤ i.val) (injective_index_bound restrict injective)

/-- Distinct sorted words cannot contribute to each other's top
coordinate. A matching permutation would identify both ordered words. -/
theorem sorted_words_agree_of_matching_permutation {A : Type} {d : Nat}
    (index : A → Nat) (indexInjective : Function.Injective index)
    (left right : Fin d → A)
    (leftSorted : ∀ i j, i ≤ j → index (left i) ≤ index (left j))
    (rightSorted : ∀ i j, i ≤ j → index (right i) ≤ index (right j))
    (σ : Fin d → Fin d) (perm : σ ∈ SquareZeroDeterminant.permutations d)
    (matching : ∀ i, right (σ i) = left i) :
    left = right := by
  have injective := (SquareZeroDeterminant.mem_permutations σ).1 perm
  have surjective := SquareZeroDeterminant.finite_injective_surjective injective
  let back := fun j => Classical.choose (surjective j)
  have backRight (j : Fin d) : σ (back j) = j := Classical.choose_spec (surjective j)
  have backInjective : Function.Injective back := fun {i j} h =>
    (backRight i).symm.trans ((congrArg σ h).trans (backRight j))
  have backMatches (j : Fin d) : left (back j) = right j := by
    rw [← matching (back j), backRight]
  have first := monotone_assignment_le (index ∘ left) (index ∘ right)
    leftSorted rightSorted σ injective (fun i => congrArg index (matching i))
  have second := monotone_assignment_le (index ∘ right) (index ∘ left)
    rightSorted leftSorted back backInjective (fun i => congrArg index (backMatches i))
  funext i
  exact indexInjective (Nat.le_antisymm (second i) (first i))

private theorem product_zero_of_mem {R : Type} [Ring R] (l : List R) (zero : 0 ∈ l) :
    l.prod = 0 := by
  induction l with
  | nil => simp at zero
  | cons a l ih =>
    rcases List.mem_cons.1 zero with h | h
    · rw [← h, List.prod_cons, Semiring.zero_mul]
    · rw [List.prod_cons, ih h, Semiring.mul_zero]

/-- In scalar coordinate extraction from the projected tensor contribution,
the coefficient of an unoccupied slot is zero. Every short word vanishes. -/
theorem projected_short_assignment_zero {R : Type} [Ring R] {k d : Nat}
    (assign : Fin k → Fin d) (projected : Fin d → R)
    (empty : ∀ slot, (∀ letter, assign letter ≠ slot) → projected slot = 0)
    (short : k < d) :
    ((List.finRange d).map projected).prod = 0 := by
  obtain ⟨slot, missing⟩ := empty_slot_of_short_assignment assign short
  apply product_zero_of_mem
  exact List.mem_map.2 ⟨slot, List.mem_finRange _, empty slot missing⟩

section Sign
variable {A : Type} {d : Nat}

def oddInversions (word : Fin d → A) (odd : A → Bool) (assign : Fin d → Fin d) : Nat :=
  ((List.finRange d).map fun i =>
    ((List.finRange d).filter fun j =>
      decide (i < j ∧ assign j < assign i ∧ odd (word i) = true ∧ odd (word j) = true)).length).sum

def koszulSign (word : Fin d → A) (odd : A → Bool) (assign : Fin d → Fin d) : Int :=
  if oddInversions word odd assign % 2 = 0 then 1 else -1

theorem odd_inversions_zero_of_word_preserving (word : Fin d → A) (odd : A → Bool)
    (assign : Fin d → Fin d) (preserves : ∀ i, word (assign i) = word i)
    (noRepeat : ∀ i j, odd (word i) = true → word i = word j → i = j) :
    oddInversions word odd assign = 0 := by
  have fixed (i : Fin d) (hi : odd (word i) = true) : assign i = i :=
    (noRepeat i (assign i) hi (preserves i).symm).symm
  have empty (i : Fin d) :
      (List.finRange d).filter (fun j => decide
        (i < j ∧ assign j < assign i ∧ odd (word i) = true ∧ odd (word j) = true)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro j _ test
    obtain ⟨lt, reverse, hi, hj⟩ := _root_.of_decide_eq_true test
    rw [fixed i hi, fixed j hj] at reverse
    exact Fin.lt_asymm lt reverse
  unfold oddInversions
  rw [List.map_congr_left (g := fun _ => 0)]
  · change ((List.finRange d).map (Function.const (Fin d) 0)).sum = 0
    rw [List.map_const]
    simp [List.sum_replicate_nat]
  · intro i _
    rw [empty i, List.length_nil]

theorem koszul_sign_of_word_preserving (word : Fin d → A) (odd : A → Bool)
    (assign : Fin d → Fin d) (preserves : ∀ i, word (assign i) = word i)
    (noRepeat : ∀ i j, odd (word i) = true → word i = word j → i = j) :
    koszulSign word odd assign = 1 := by
  simp [koszulSign, odd_inversions_zero_of_word_preserving word odd assign preserves noRepeat]

variable [DecidableEq A]

def preservesFlag (word : Fin d → A) (assign : Fin d → Fin d) : Bool :=
  (List.finRange d).all fun i => decide (word (assign i) = word i)

theorem preservesFlag_correct (word : Fin d → A) (assign : Fin d → Fin d) :
    preservesFlag word assign = true ↔ ∀ i, word (assign i) = word i := by
  simp only [preservesFlag, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i => h i (List.mem_finRange _), fun h i _ => h i⟩

def stabilizers (word : Fin d → A) : List (Fin d → Fin d) :=
  (SquareZeroDeterminant.permutations d).filter (preservesFlag word)

def topCoefficient (word : Fin d → A) (odd : A → Bool) : Int :=
  ((SquareZeroDeterminant.permutations d).map fun assign =>
    if preservesFlag word assign then koszulSign word odd assign else 0).sum

/-- The diagonal coefficient counts stabilizing permutations with sign +1.
This identifies the coefficient without postulating cancellation properties. -/
theorem top_coefficient_eq_cardinal (word : Fin d → A) (odd : A → Bool)
    (noRepeat : ∀ i j, odd (word i) = true → word i = word j → i = j) :
    topCoefficient word odd = Int.ofNat (stabilizers word).length := by
  unfold topCoefficient stabilizers
  generalize SquareZeroDeterminant.permutations d = assignments
  induction assignments with
  | nil => rfl
  | cons f assignments ih =>
    by_cases preserves : preservesFlag word f = true
    · have signed := koszul_sign_of_word_preserving word odd f
        ((preservesFlag_correct _ _).1 preserves) noRepeat
      simp [preserves, signed, ih, Int.natCast_succ]
      omega
    · have falseFlag : preservesFlag word f = false := Bool.eq_false_iff.2 preserves
      simp [falseFlag, ih]

theorem top_coefficient_positive (word : Fin d → A) (odd : A → Bool)
    (noRepeat : ∀ i j, odd (word i) = true → word i = word j → i = j) :
    0 < topCoefficient word odd := by
  have idMem : id ∈ stabilizers word := by
    unfold stabilizers
    exact List.mem_filter.2 ⟨(SquareZeroDeterminant.mem_permutations id).2
        (by intro i j h; exact h),
      (preservesFlag_correct word id).2 (fun _ => rfl)⟩
  have countPositive : 0 < (stabilizers word).length :=
    List.length_pos_iff_exists_mem.2 ⟨id, idMem⟩
  rw [top_coefficient_eq_cardinal word odd noRepeat]
  change (0 : Int) < ((stabilizers word).length : Int)
  omega

end Sign

section Counting
variable {A B : Type} [DecidableEq A] [DecidableEq B]

private def wordLetters {k : Nat} (word : Fin k → A) : List A :=
  (List.finRange k).map word

omit [DecidableEq A] in
private theorem wordLetters_succ {k : Nat} (word : Fin (k + 1) → A) :
    wordLetters word = word 0 :: wordLetters (fun i => word i.succ) := by
  simp [wordLetters, List.finRange_succ, List.map_map, Function.comp_def]

/-- Product of the successive numbers of unused occurrences of each
letter. For each distinct letter of multiplicity r the factors are
r, r-1, ..., 1, so this is the product of those multiplicity factorials. -/
def fallingMultiplicity : (k : Nat) → (Fin k → A) → Nat
  | 0, _ => 1
  | k + 1, word =>
    ((wordLetters word).countP fun a => decide (a = word 0)) *
      fallingMultiplicity k (fun i => word i.succ)

/-- Enumerate injections matching a word to labeled slots. A chosen slot
is erased before continuing with the tail. -/
def matchingAssignments (label : B → A) :
    (k : Nat) → (Fin k → A) → List B → List (Fin k → B)
  | 0, _, _ => [Fin.elim0]
  | k + 1, word, slots =>
    (slots.filter fun slot => decide (label slot = word 0)).flatMap fun slot =>
      (matchingAssignments label k (fun i => word i.succ) (slots.erase slot)).map
        fun tail => Fin.cases slot tail

private theorem matching_mem (label : B → A) (k : Nat) (word : Fin k → A) (slots : List B)
    (distinct : slots.Nodup) (f : Fin k → B) :
    f ∈ matchingAssignments label k word slots ↔
      (∀ i, f i ∈ slots ∧ label (f i) = word i) ∧ Function.Injective f := by
  induction k generalizing slots with
  | zero =>
    have same : f = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    subst f
    simp only [matchingAssignments, List.mem_singleton, true_iff]
    exact ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | succ k ih =>
    simp only [matchingAssignments, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨s, ⟨sMem, sLabel⟩, tail, tailMem, rfl⟩
      obtain ⟨correct, unique⟩ := (ih _ _ (distinct.erase s) tail).1 tailMem
      have noHead (i : Fin k) : tail i ≠ s :=
        (distinct.mem_erase_iff.1 (correct i).1).1
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cases_zero] using ⟨sMem, sLabel⟩
        · simpa only [Fin.cases_succ] using
            ⟨(distinct.mem_erase_iff.1 (correct j).1).2, (correct j).2⟩
      · intro i j h
        refine Fin.cases ?_ (fun i' => ?_) i h
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro _; rfl
          · intro h
            exact False.elim (noHead j' h.symm)
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro h
            exact False.elim (noHead i' h)
          · intro h
            have same : i' = j' := unique h
            rw [same]
    · intro ⟨correct, unique⟩
      let head := f 0
      let tail := fun i : Fin k => f i.succ
      refine ⟨head, correct 0, tail, ?_, ?_⟩
      · apply (ih _ _ (distinct.erase head) tail).2
        refine ⟨?_, ?_⟩
        · intro i
          have no : tail i ≠ head := by
            intro same
            exact Fin.succ_ne_zero i (unique same)
          exact ⟨distinct.mem_erase_iff.2 ⟨no, (correct i.succ).1⟩, (correct i.succ).2⟩
        · intro i j same
          exact Fin.succ_inj.1 (unique same)
      · funext i
        exact Fin.cases Fin.cases_zero Fin.cases_succ i

private theorem matching_nodup (label : B → A) (k : Nat) (word : Fin k → A)
    (slots : List B) (distinct : slots.Nodup) :
    (matchingAssignments label k word slots).Nodup := by
  induction k generalizing slots with
  | zero => simp [matchingAssignments]
  | succ k ih =>
    simp only [matchingAssignments, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro head _
      rw [List.pairwise_map]
      apply (ih _ _ (distinct.erase head)).imp
      intro f g different same
      apply different
      funext i
      have h := congrFun same i.succ
      simpa only [Fin.cases_succ] using h
    · apply (distinct.filter _).imp
      intro a b different f hf g hg same
      obtain ⟨fs, _, rfl⟩ := List.mem_map.1 hf
      obtain ⟨gs, _, rfl⟩ := List.mem_map.1 hg
      apply different
      have h := congrFun same 0
      simpa only [Fin.cases_zero] using h

private def countLetter (a : A) (letters : List A) : Nat :=
  letters.countP fun l => decide (l = a)

private theorem matching_length (label : B → A) (k : Nat) (word : Fin k → A) (slots : List B)
    (counts : ∀ a, countLetter a (slots.map label) = countLetter a (wordLetters word)) :
    (matchingAssignments label k word slots).length = fallingMultiplicity k word := by
  induction k generalizing slots with
  | zero => rfl
  | succ k ih =>
    let choices := slots.filter fun s => decide (label s = word 0)
    let tail := fun i : Fin k => word i.succ
    let restCount := fallingMultiplicity k tail
    have oneChoice (s : B) (present : s ∈ choices) :
        (matchingAssignments label k tail (slots.erase s)).length = restCount := by
      have present := List.mem_filter.1 present
      have slabel := _root_.of_decide_eq_true present.2
      apply ih tail (slots.erase s)
      intro a
      have perm := ((List.perm_cons_erase present.1).map label).countP_eq
        (fun l => decide (l = a))
      change countLetter a (slots.map label) =
        countLetter a ((s :: slots.erase s).map label) at perm
      have whole := counts a
      rw [wordLetters_succ] at whole
      rw [List.map_cons, slabel] at perm
      simp only [tail, countLetter, List.countP_cons] at perm whole ⊢
      omega
    have numberOfChoices : choices.length = countLetter (word 0) (wordLetters word) := by
      change (slots.filter _).length = _
      rw [← List.countP_eq_length_filter]
      have count := counts (word 0)
      simp only [countLetter, List.countP_map, Function.comp_def] at count
      exact count
    change (choices.flatMap (fun s =>
      (matchingAssignments label k tail (slots.erase s)).map
        (fun t => (Fin.cases s t : Fin (k + 1) → B)))).length =
        countLetter (word 0) (wordLetters word) * restCount
    rw [List.length_flatMap, ← numberOfChoices]
    rw [List.map_congr_left (g := fun _ => restCount)]
    · change (choices.map (Function.const B restCount)).sum = _
      rw [List.map_const, List.sum_replicate_nat]
    · intro s hs
      rw [List.length_map, oneChoice s hs]

/-- The stabilizer cardinal is the falling-multiplicity product. -/
theorem stabilizer_cardinal_eq_multiplicities {d : Nat} (word : Fin d → A) :
    (stabilizers word).length = fallingMultiplicity d word := by
  let enumeration := matchingAssignments word d word (List.finRange d)
  have equivalent (f : Fin d → Fin d) : f ∈ stabilizers word ↔ f ∈ enumeration := by
    simp only [stabilizers, List.mem_filter, SquareZeroDeterminant.mem_permutations,
      preservesFlag_correct]
    change _ ↔ f ∈ matchingAssignments word d word (List.finRange d)
    rw [matching_mem word d word (List.finRange d) (List.nodup_finRange _) f]
    simp only [List.mem_finRange, true_and, and_comm]
  have stabUnique : (stabilizers word).Nodup :=
    (SquareZeroDeterminant.nodup_permutations d).filter _
  have matchUnique : enumeration.Nodup := matching_nodup word d word _ (List.nodup_finRange _)
  have le := stabUnique.length_le_of_subset (fun f hf => (equivalent f).1 hf)
  have ge := matchUnique.length_le_of_subset (fun f hf => (equivalent f).2 hf)
  have size := matching_length word d word (List.finRange d) (fun _ => rfl)
  exact (Nat.le_antisymm le ge).trans size

theorem top_coefficient_eq_multiplicities {d : Nat} (word : Fin d → A) (odd : A → Bool)
    (noRepeat : ∀ i j, odd (word i) = true → word i = word j → i = j) :
    topCoefficient word odd = Int.ofNat (fallingMultiplicity d word) := by
  rw [top_coefficient_eq_cardinal word odd noRepeat, stabilizer_cardinal_eq_multiplicities]

def factorial : Nat → Nat
  | 0 => 1
  | r + 1 => (r + 1) * factorial r

/-- Product of factorials of the letter multiplicities. Zero
multiplicities contribute one. -/
def factorialMultiplicity {d : Nat} (labels : List A) (word : Fin d → A) : Nat :=
  (labels.map fun a => factorial (countLetter a (wordLetters word))).prod

theorem falling_multiplicity_eq_factorials {d : Nat} (labels : List A) (word : Fin d → A)
    (distinct : labels.Nodup) (covered : ∀ i, word i ∈ labels) :
    fallingMultiplicity d word = factorialMultiplicity labels word := by
  induction d with
  | zero =>
    change 1 = (labels.map (Function.const A 1)).prod
    rw [List.map_const, List.prod_replicate_nat, Nat.one_pow]
  | succ d ih =>
    let tail := fun i : Fin d => word i.succ
    let a := word 0
    let fullCount := fun b => countLetter b (wordLetters word)
    let tailCount := fun b => countLetter b (wordLetters tail)
    have headCount : fullCount a = tailCount a + 1 := by
      simp [fullCount, tailCount, a, tail, wordLetters_succ, countLetter, List.countP_cons]
    have erasedCount : ∀ b ∈ labels.erase a, fullCount b = tailCount b := by
      intro b hb
      have ne : a ≠ b := Ne.symm (distinct.mem_erase_iff.1 hb).1
      simp [fullCount, tailCount, a, tail, wordLetters_succ, countLetter, List.countP_cons,
        ne]
    have fullProd := ((List.perm_cons_erase (covered 0)).map (fun b =>
      factorial (fullCount b))).prod_nat
    have tailProd := ((List.perm_cons_erase (covered 0)).map (fun b =>
      factorial (tailCount b))).prod_nat
    have restProd :
        ((labels.erase a).map fun b => factorial (fullCount b)).prod =
          ((labels.erase a).map fun b => factorial (tailCount b)).prod := by
      rw [List.map_congr_left]
      intro b hb
      rw [erasedCount b hb]
    have tailEq := ih tail (fun i => covered i.succ)
    change fullCount a * fallingMultiplicity d tail = _
    rw [tailEq]
    change fullCount a * (labels.map (fun b => factorial (tailCount b))).prod =
      (labels.map (fun b => factorial (fullCount b))).prod
    rw [fullProd, tailProd, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      restProd, headCount, factorial, Nat.mul_assoc]

/-- The stabilizer coefficient for an ordered word is the product of
multiplicity factorials, with all odd multiplicities at most one. -/
theorem top_coefficient_eq_factorials {d : Nat} (labels : List A) (word : Fin d → A)
    (odd : A → Bool) (distinct : labels.Nodup) (covered : ∀ i, word i ∈ labels)
    (noRepeat : ∀ i j, odd (word i) = true → word i = word j → i = j) :
    topCoefficient word odd = Int.ofNat (factorialMultiplicity labels word) := by
  rw [top_coefficient_eq_multiplicities word odd noRepeat,
    falling_multiplicity_eq_factorials labels word distinct covered]

end Counting
end PBWTensorCoefficient

#print axioms PBWTensorCoefficient.projected_short_assignment_zero
#print axioms PBWTensorCoefficient.top_surjective_is_permutation
#print axioms PBWTensorCoefficient.sorted_words_agree_of_matching_permutation
#print axioms PBWTensorCoefficient.koszul_sign_of_word_preserving
#print axioms PBWTensorCoefficient.top_coefficient_eq_cardinal
#print axioms PBWTensorCoefficient.top_coefficient_positive
#print axioms PBWTensorCoefficient.top_coefficient_eq_multiplicities
#print axioms PBWTensorCoefficient.top_coefficient_eq_factorials
