import Lean

/-!
# First-order determinant in a square-zero ideal

The determinant here is the Leibniz sum, with permutations enumerated as
injective self-maps of a finite interval. The sign counts inversions.
-/
namespace SquareZeroDeterminant

open Lean.Grind

/-- Every list of `n` choices from the alphabet, in function form. -/
def tuples {A : Type} (alphabet : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n + 1 => alphabet.flatMap fun head =>
      (tuples alphabet n).map fun tail => Fin.cases head tail

theorem mem_tuples {A : Type} (alphabet : List A) (n : Nat) (f : Fin n → A) :
    f ∈ tuples alphabet n ↔ ∀ i, f i ∈ alphabet := by
  induction n with
  | zero =>
    have same : f = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    subst f
    simp [tuples, Fin.elim0]
  | succ n ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨head, headMem, tail, tailMem, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cases_zero] using headMem
      · simpa only [Fin.cases_succ] using (ih tail).mp tailMem j
    · intro h
      refine ⟨f 0, h 0, fun j => f j.succ, (ih _).mpr (fun j => h j.succ), ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Fin.cases_zero
      · exact Fin.cases_succ j

theorem nodup_tuples {A : Type} (alphabet : List A) (unique : alphabet.Nodup) (n : Nat) :
    (tuples alphabet n).Nodup := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    change (alphabet.flatMap fun head =>
      (tuples alphabet n).map fun tail => (Fin.cases head tail : Fin (n + 1) → A)).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    constructor
    · intro head _
      rw [List.pairwise_map]
      apply ih.imp
      intro f g different same
      apply different
      funext i
      have h := congrFun same i.succ
      simpa only [Fin.cases_succ] using h
    · apply unique.imp
      intro a b different f hf g hg same
      obtain ⟨fs, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨gs, _, rfl⟩ := List.mem_map.mp hg
      apply different
      have h := congrFun same (0 : Fin (n + 1))
      simpa only [Fin.cases_zero] using h

/-- Membership in the list of permutations is decided by comparing every
pair of images. -/
def injectiveFlag {n : Nat} (σ : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j => decide (σ i = σ j → i = j)

theorem injectiveFlag_correct {n : Nat} (σ : Fin n → Fin n) :
    injectiveFlag σ = true ↔ Function.Injective σ := by
  unfold injectiveFlag
  constructor
  · intro test i j same
    have row := List.all_eq_true.mp test i (List.mem_finRange _)
    have entry := List.all_eq_true.mp row j (List.mem_finRange _)
    exact _root_.of_decide_eq_true entry same
  · intro injective
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro j _
    exact decide_eq_true (fun h => injective h)

def permutations (n : Nat) : List (Fin n → Fin n) :=
  (tuples (List.finRange n) n).filter injectiveFlag

theorem mem_permutations {n : Nat} (σ : Fin n → Fin n) :
    σ ∈ permutations n ↔ Function.Injective σ := by
  simp [permutations, List.mem_filter, mem_tuples, List.mem_finRange, injectiveFlag_correct]

theorem nodup_permutations (n : Nat) : (permutations n).Nodup := by
  exact (nodup_tuples _ (List.nodup_finRange _) _).filter _

/-- An injective self-map of the finite index interval is a permutation. -/
theorem finite_injective_surjective {n : Nat} {σ : Fin n → Fin n}
    (injective : Function.Injective σ) : Function.Surjective σ := by
  intro j
  apply Classical.byContradiction
  intro omitted
  let indices := List.finRange n
  have unique : (indices.map σ).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp fun different same => different (injective same)
  have subset : indices.map σ ⊆ indices.erase j := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (List.mem_erase_of_ne (fun h => omitted ⟨i, h⟩)).mpr (List.mem_finRange _)
  have bound := unique.length_le_of_subset subset
  have sizes : indices.length = (indices.erase j).length + 1 := by
    exact (List.perm_cons_erase (List.mem_finRange j)).length_eq
  rw [List.length_map] at bound
  omega

def inversionCount {n : Nat} (σ : Fin n → Fin n) : Nat :=
  ((List.finRange n).map fun i =>
    ((List.finRange n).filter fun j => decide (i < j ∧ σ j < σ i)).length).sum

theorem inversionCount_id (n : Nat) : inversionCount (id : Fin n → Fin n) = 0 := by
  unfold inversionCount
  have empty : ∀ i : Fin n,
      (List.finRange n).filter (fun j => decide (i < j ∧ id j < id i)) = [] := by
    intro i
    apply List.filter_eq_nil_iff.mpr
    intro j _ h
    have impossible := _root_.of_decide_eq_true h
    exact Fin.lt_asymm impossible.1 impossible.2
  have lengths : ∀ i : Fin n,
      ((List.finRange n).filter fun j => decide (i < j ∧ id j < id i)).length = 0 := by
    intro i
    rw [empty i, List.length_nil]
  rw [List.map_congr_left (g := fun _ => 0) (fun i _ => lengths i)]
  change ((List.finRange n).map (Function.const (Fin n) 0)).sum = 0
  rw [List.map_const]
  simp [List.sum_replicate_nat]

section RingDefinitions
variable {R : Type} [CommRing R]

def sign {n : Nat} (σ : Fin n → Fin n) : R :=
  if inversionCount σ % 2 = 0 then 1 else -1

def determinant {n : Nat} (a : Fin n → Fin n → R) : R :=
  ((permutations n).map fun σ => sign σ *
    ((List.finRange n).map (fun i => a i (σ i))).prod).sum

def perturbation {n : Nat} (a : Fin n → Fin n → R) (i j : Fin n) : R :=
  if i = j then 1 + a i j else a i j

def trace {n : Nat} (a : Fin n → Fin n → R) : R :=
  ((List.finRange n).map fun i => a i i).sum

private theorem sum_zero_of {A : Type} (l : List A) (f : A → R)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    exact AddCommMonoid.zero_add 0

private theorem sum_single_of {A : Type} (l : List A) (f : A → R) (a : A)
    (unique : l.Nodup) (present : a ∈ l)
    (zero : ∀ b ∈ l, b ≠ a → f b = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => simp at present
  | cons b l ih =>
    have conditions := List.nodup_cons.mp unique
    rw [List.map_cons, List.sum_cons]
    by_cases same : b = a
    · subst b
      have tail := sum_zero_of l f fun c hc => zero c (by simp [hc])
        (fun same => conditions.1 (same ▸ hc))
      rw [tail, AddCommMonoid.add_zero]
    · have hp : a ∈ l := by simpa [List.mem_cons, Ne.symm same] using present
      have ht := ih conditions.2 hp (fun c hc => zero c (by simp [hc]))
      rw [zero b (by simp) same, ht, AddCommMonoid.zero_add]

private theorem prod_perm {A : Type} {l₁ l₂ : List A} (p : l₁.Perm l₂) (f : A → R) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap a b l =>
    simp only [List.map_cons, List.prod_cons]
    grind only
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem prod_zero_of_pair {A : Type} [BEq A] [LawfulBEq A] (l : List A)
    (f : A → R) {a b : A} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b)
    (zero : f a * f b = 0) : (l.map f).prod = 0 := by
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  rw [prod_perm (List.perm_cons_erase ha) f, List.map_cons, List.prod_cons,
    prod_perm (List.perm_cons_erase hb') f, List.map_cons, List.prod_cons,
    ← Semiring.mul_assoc, zero, Semiring.zero_mul]

private theorem mul_list_sum_zero (a : R) (l : List R) (h : ∀ b ∈ l, a * b = 0) :
    a * l.sum = 0 := by
  induction l with
  | nil => exact Semiring.mul_zero a
  | cons b l ih =>
    rw [List.sum_cons, Semiring.left_distrib, h b (by simp),
      ih (fun c hc => h c (by simp [hc]))]
    exact AddCommMonoid.zero_add 0

private theorem diagonal_product (l : List R) (nilpotent : ∀ a ∈ l, ∀ b ∈ l, a * b = 0) :
    (l.map (fun x => 1 + x)).prod = 1 + l.sum := by
  induction l with
  | nil => exact (AddCommMonoid.add_zero 1).symm
  | cons a l ih =>
    have tail : ∀ b ∈ l, ∀ c ∈ l, b * c = 0 :=
      fun b hb c hc => nilpotent b (by simp [hb]) c (by simp [hc])
    have annihilate := mul_list_sum_zero a l (fun b hb => nilpotent a (by simp) b (by simp [hb]))
    rw [List.map_cons, List.prod_cons, ih tail, List.sum_cons]
    grind only

private theorem moved_pair {n : Nat} {σ : Fin n → Fin n}
    (injective : Function.Injective σ) (nonidentity : σ ≠ id) :
    ∃ i j, i ≠ j ∧ σ i ≠ i ∧ σ j ≠ j := by
  have moved : ∃ i, σ i ≠ i := by
    apply Classical.byContradiction
    intro none
    apply nonidentity
    funext i
    apply Classical.byContradiction
    intro different
    exact none ⟨i, different⟩
  obtain ⟨i, different⟩ := moved
  refine ⟨i, σ i, Ne.symm different, different, ?_⟩
  intro h
  exact different (injective h)

/-- If all entries of `a` belong to a square-zero ideal, the Leibniz
determinant of `I + a` is exactly `1 + trace a`. -/
theorem determinant_one_add_square_zero {n : Nat} (a : Fin n → Fin n → R)
    (nilpotent : ∀ i j k l, a i j * a k l = 0) :
    determinant (perturbation a) = 1 + trace a := by
  let indices := List.finRange n
  let term := fun (σ : Fin n → Fin n) =>
    (sign σ : R) * (indices.map fun i => perturbation a i (σ i)).prod
  have off : ∀ σ ∈ permutations n, σ ≠ id → term σ = 0 := by
    intro σ hσ different
    obtain ⟨i, j, hne, hi, hj⟩ := moved_pair ((mem_permutations σ).mp hσ) different
    have vanishes : (indices.map fun k => perturbation a k (σ k)).prod = 0 := by
      apply prod_zero_of_pair indices (fun k => perturbation a k (σ k))
        (List.mem_finRange i) (List.mem_finRange j) hne
      simpa only [perturbation, ite_eq_right (Ne.symm hi), ite_eq_right (Ne.symm hj)] using
        nilpotent i (σ i) j (σ j)
    simp [term, vanishes, Semiring.mul_zero]
  have identityMem : id ∈ permutations n :=
    (mem_permutations id).mpr (by intro i j h; exact h)
  have identityTerm : term id = 1 + trace a := by
    simp only [term, sign, inversionCount_id, Nat.zero_mod, ite_true, Semiring.one_mul]
    have entries : ∀ x ∈ indices.map (fun i => a i i), ∀ y ∈ indices.map (fun i => a i i),
        x * y = 0 := by
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact nilpotent i i j j
    simpa [perturbation, List.map_map, Function.comp_def, trace] using
      diagonal_product _ entries
  change ((permutations n).map term).sum = _
  rw [sum_single_of _ term id (nodup_permutations n) identityMem off, identityTerm]

theorem trace_neg {n : Nat} (a : Fin n → Fin n → R) :
    trace (fun i j => -(a i j)) = -(trace a) := by
  unfold trace
  generalize List.finRange n = indices
  induction indices with
  | nil => simp only [List.map_nil, List.sum_nil, AddCommGroup.neg_zero]
  | cons i indices ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind only

/-- The sign convention of the determinant factor in the Berezinian
formula for odd off-diagonal blocks. -/
theorem determinant_one_sub_square_zero {n : Nat} (a : Fin n → Fin n → R)
    (nilpotent : ∀ i j k l, a i j * a k l = 0) :
    determinant (perturbation (fun i j => -(a i j))) = 1 - trace a := by
  have negNilpotent : ∀ i j k l, -(a i j) * -(a k l) = 0 := by
    intro i j k l
    rw [Ring.neg_mul, Ring.mul_neg, nilpotent i j k l, AddCommGroup.neg_zero,
      AddCommGroup.neg_zero]
  rw [determinant_one_add_square_zero _ negNilpotent, trace_neg, Ring.sub_eq_add_neg]

end RingDefinitions
end SquareZeroDeterminant

#print axioms SquareZeroDeterminant.mem_permutations
#print axioms SquareZeroDeterminant.determinant_one_add_square_zero
#print axioms SquareZeroDeterminant.determinant_one_sub_square_zero
