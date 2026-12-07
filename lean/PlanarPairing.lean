import Lean

/-! Ordered configurations at a split reduced fiber. Permutation words
are enumerated without repetitions. The coefficient-space pairing is a
weighted coordinate pairing, and pure tensors of point indicators
give its coordinate vectors. -/

namespace PlanarPairing
open Lean.Grind

section Enumeration
variable {I : Type}

def insertEverywhere (a : I) : List I → List (List I)
  | [] => [[a]]
  | b :: rest => (a :: b :: rest) :: (insertEverywhere a rest).map (b :: ·)

theorem length_insertEverywhere (a : I) (l : List I) :
    (insertEverywhere a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b rest ih => simp only [insertEverywhere, List.length_cons, List.length_map, ih]

private theorem mem_insert_front (a : I) (l : List I) : a :: l ∈ insertEverywhere a l := by
  cases l <;> simp [insertEverywhere]

theorem perm_of_mem_insertEverywhere (a : I) (l : List I) {w : List I}
    (hw : w ∈ insertEverywhere a l) : w.Perm (a :: l) := by
  induction l generalizing w with
  | nil =>
    have eq : w = [a] := by simpa [insertEverywhere] using hw
    rw [eq]
  | cons b rest ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hw
    rcases hw with eq | ⟨v, hv, eq⟩
    · rw [eq]
    · rw [← eq]
      exact ((ih hv).cons b).trans (List.Perm.swap a b rest)

variable [DecidableEq I]

theorem mem_insertEverywhere_of_erase (a : I) {w : List I} (hw : a ∈ w) :
    w ∈ insertEverywhere a (w.erase a) := by
  induction w with
  | nil => cases hw
  | cons b rest ih =>
    by_cases hab : b = a
    · subst b
      rw [List.erase_cons_head]
      exact mem_insert_front _ _
    · have hnot : ¬(b == a) := by simpa using hab
      have hmem : a ∈ rest := List.mem_of_ne_of_mem (Ne.symm hab) hw
      rw [List.erase_cons_tail hnot]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rest, ih hmem, rfl⟩)

theorem erase_eq_of_mem_insertEverywhere (a : I) (l : List I) (ha : a ∉ l)
    {w : List I} (hw : w ∈ insertEverywhere a l) : w.erase a = l := by
  induction l generalizing w with
  | nil =>
    have eq : w = [a] := by simpa [insertEverywhere] using hw
    simp [eq]
  | cons b rest ih =>
    have hne : a ≠ b := fun heq => ha (heq ▸ List.mem_cons_self (a := b) (l := rest))
    have htail : a ∉ rest := fun hm => ha (List.mem_cons_of_mem _ hm)
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hw
    rcases hw with eq | ⟨v, hv, eq⟩
    · simp [eq]
    · have hnot : ¬(b == a) := by simpa using hne.symm
      rw [← eq, List.erase_cons_tail hnot, ih htail hv]

omit [DecidableEq I] in
private theorem nodup_map_cons (a : I) (l : List (List I)) (hn : l.Nodup) :
    (l.map (a :: ·)).Nodup := by
  induction l with
  | nil => simp
  | cons w rest ih =>
    obtain ⟨hw, hr⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by
      obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
      exact hw ((List.cons.inj heq).2 ▸ hv), ih hr⟩

omit [DecidableEq I] in
theorem nodup_insertEverywhere (a : I) (l : List I) (ha : a ∉ l) :
    (insertEverywhere a l).Nodup := by
  induction l with
  | nil => simp [insertEverywhere]
  | cons b rest ih =>
    have htail : a ∉ rest := fun hm => ha (List.mem_cons_of_mem _ hm)
    rw [insertEverywhere, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨v, _, heq⟩ := List.mem_map.mp hm
      have hab := (List.cons.inj heq).1
      exact ha (hab ▸ List.mem_cons_self (a := b) (l := rest))
    · exact nodup_map_cons _ _ (ih htail)

/-- Insertion recursively generates every permutation word. -/
def permutationWords : List I → List (List I)
  | [] => [[]]
  | a :: rest => (permutationWords rest).flatMap (insertEverywhere a)

omit [DecidableEq I] in
private theorem perm_of_mem_permutationWords {l w : List I}
    (hw : w ∈ permutationWords l) : w.Perm l := by
  induction l generalizing w with
  | nil =>
    have eq : w = [] := by simpa [permutationWords] using hw
    rw [eq]
  | cons a rest ih =>
    rw [permutationWords, List.mem_flatMap] at hw
    obtain ⟨v, hv, hi⟩ := hw
    exact (perm_of_mem_insertEverywhere a v hi).trans ((ih hv).cons a)

private theorem mem_permutationWords_of_perm {l w : List I}
    (hw : w.Perm l) : w ∈ permutationWords l := by
  induction l generalizing w with
  | nil => rw [hw.eq_nil]; simp [permutationWords]
  | cons a rest ih =>
    have hmem : a ∈ w := hw.symm.subset List.mem_cons_self
    have erased := hw.erase a
    rw [List.erase_cons_head] at erased
    exact List.mem_flatMap.mpr ⟨w.erase a, ih erased, mem_insertEverywhere_of_erase a hmem⟩

theorem mem_permutationWords_iff {l w : List I} :
    w ∈ permutationWords l ↔ w.Perm l :=
  ⟨perm_of_mem_permutationWords, mem_permutationWords_of_perm⟩

private theorem nodup_flatMap_of_distinct {A B : Type} (l : List A) (f : A → List B)
    (hl : l.Nodup) (hn : ∀ a ∈ l, (f a).Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ f a, x ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ⟨ha, href⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hn _ (by simp), ih href (fun b hb => hn b (by simp [hb]))
      (fun a ha b hb x hx hy => hd a (by simp [ha]) b (by simp [hb]) x hx hy), ?_⟩
    intro x hx y hy heq
    subst y
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    have eq := hd a (by simp) b (by simp [hb]) x hx hxb
    exact ha (eq.symm ▸ hb)

theorem nodup_permutationWords (l : List I) (hl : l.Nodup) :
    (permutationWords l).Nodup := by
  induction l with
  | nil => simp [permutationWords]
  | cons a rest ih =>
    have ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    have noA : ∀ v ∈ permutationWords rest, a ∉ v :=
      fun v hv h => ha ((perm_of_mem_permutationWords hv).subset h)
    rw [permutationWords]
    apply nodup_flatMap_of_distinct _ _ (ih hrest)
    · exact fun v hv => nodup_insertEverywhere _ _ (noA v hv)
    · intro v hv w hw x hx hy
      exact (erase_eq_of_mem_insertEverywhere _ _ (noA v hv) hx).symm.trans
        (erase_eq_of_mem_insertEverywhere _ _ (noA w hw) hy)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)

private theorem length_flatMap_constant {A B : Type} (l : List A) (f : A → List B)
    (d : Nat) (h : ∀ a ∈ l, (f a).length = d) : (l.flatMap f).length = l.length * d := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp), ih (fun b hb => h b (by simp [hb])),
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

omit [DecidableEq I] in
/-- The complete list of orders of d distinct points has length d!. -/
theorem length_permutationWords (l : List I) : (permutationWords l).length = factorial l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [permutationWords, length_flatMap_constant _ _ (rest.length + 1), ih, List.length_cons,
      factorial]
    intro v hv
    rw [length_insertEverywhere, (perm_of_mem_permutationWords hv).length_eq]

end Enumeration

section CoordinateAlgebra
variable {I R : Type} [DecidableEq I] [CommRing R]

abbrev Ordering (base : List I) := {w : List I // w.Perm base}

def orderings (base : List I) : List (Ordering base) :=
  (permutationWords base).attach.map
    (fun x => ⟨x.val, mem_permutationWords_iff.mp x.property⟩)

theorem orderings_complete (base : List I) (w : Ordering base) : w ∈ orderings base :=
  List.mem_map.mpr ⟨⟨w.val, mem_permutationWords_iff.mpr w.property⟩, List.mem_attach _ _, rfl⟩

theorem orderings_nodup (base : List I) (distinct : base.Nodup) : (orderings base).Nodup := by
  have h : ((orderings base).map (fun x => x.val)).Nodup := by
    unfold orderings
    rw [List.map_map]
    change ((permutationWords base).attach.map Subtype.val).Nodup
    rw [List.attach_map_subtype_val]
    exact nodup_permutationWords _ distinct
  apply List.Pairwise.of_map (fun x : Ordering base => x.val) _ h
  intro a b hab heq
  exact hab (congrArg Subtype.val heq)

theorem orderings_length (base : List I) : (orderings base).length = factorial base.length := by
  unfold orderings
  rw [List.length_map, List.length_attach, length_permutationWords]

private theorem sum_single_hit {X : Type} [DecidableEq X] (indices : List X)
    (distinct : indices.Nodup) (i : X) (c : R) :
    (indices.map fun j => if i = j then c else 0).sum =
      if i ∈ indices then c else 0 := by
  induction indices with
  | nil => simp
  | cons j rest ih =>
    have ⟨hnot, hrest⟩ := List.nodup_cons.mp distinct
    by_cases h : i = j
    · subst j
      simp [ih hrest, hnot, Semiring.add_zero]
    · simp [h, ih hrest, AddCommMonoid.zero_add]

/-- The point idempotent on a coordinate function algebra. -/
def point {X : Type} [DecidableEq X] (p q : X) : R :=
  if p = q then 1 else 0

def expansion {base : List I} (coefficients : Ordering base → R) (q : Ordering base) : R :=
  ((orderings base).map fun w => coefficients w * point w q).sum

/-- Coefficients in the coordinate basis are recovered by evaluation.
This proves both spanning and linear independence for the enumerated
point idempotents. -/
theorem expansion_eval {base : List I} (distinct : base.Nodup)
    (coefficients : Ordering base → R) (q : Ordering base) :
    expansion coefficients q = coefficients q := by
  have heq : ∀ w : Ordering base,
      coefficients w * point w q = if q = w then coefficients q else 0 := by
    intro w
    by_cases h : q = w
    · subst w
      simp [point, Semiring.mul_one]
    · simp [point, h, Ne.symm h, Semiring.mul_zero]
  unfold expansion
  simp only [heq, sum_single_hit _ (orderings_nodup base distinct),
    orderings_complete base q, ite_true]

/-- A tensor of coordinate functions acts by multiplying its values
along the entries of an ordered tuple. -/
def tensorEval : List (I → R) → List I → R
  | [], [] => 1
  | a :: rest, b :: tail => a b * tensorEval rest tail
  | _, _ => 0

/-- The point indicator of any tuple is a pure tensor of point
indicators of entries. -/
theorem tensorEval_points (p q : List I) :
    tensorEval (p.map (point (R := R))) q = point p q := by
  induction p generalizing q with
  | nil =>
    cases q <;> simp [tensorEval, point]
  | cons a rest ih =>
    cases q with
    | nil => simp [tensorEval, point]
    | cons b tail =>
      simp only [List.map_cons, tensorEval, ih, point, List.cons.injEq]
      by_cases h : a = b
      · simp [h, Semiring.one_mul]
      · simp [h, Semiring.zero_mul]

/-- Any function on orderings extends to the full tuple space as a
linear combination of pure tensors. Restriction therefore gives a
surjection on the concrete split coordinate algebras. -/
theorem pure_tensors_restrict_onto {base : List I} (distinct : base.Nodup)
    (f : Ordering base → R) (q : Ordering base) :
    ((orderings base).map
      (fun p => f p * tensorEval (p.val.map point) q.val)).sum = f q := by
  have heq (p : Ordering base) :
      tensorEval (p.val.map (point (R := R))) q.val = point p q := by
    rw [tensorEval_points]
    unfold point
    by_cases h : p = q
    · subst p
      simp
    · have hval : p.val ≠ q.val := fun e => h (Subtype.ext e)
      simp [h, hval]
  simp only [heq]
  exact expansion_eval distinct f q

def weightedPairing {base : List I} (weight f g : Ordering base → R) : R :=
  ((orderings base).map fun i => weight i * f i * g i).sum

theorem weightedPairing_point {base : List I} (distinct : base.Nodup)
    (weight f : Ordering base → R) (p : Ordering base) :
    weightedPairing weight f (point p) = weight p * f p := by
  have hs : ∀ i : Ordering base, point (R := R) p i = point i p := by
    intro i
    by_cases h : i = p
    · subst i; rfl
    · simp [point, h, Ne.symm h]
  unfold weightedPairing
  simp only [hs]
  exact expansion_eval distinct (fun i => weight i * f i) p

/-- Over a split fiber each point coefficient can be recovered
from the pairing against a point idempotent. In particular signs,
whose squares are one, give a nondegenerate pairing. -/
theorem pairing_nondegenerate {base : List I} (distinct : base.Nodup)
    (weight : Ordering base → R) (involutive : ∀ i, weight i * weight i = 1)
    (f : Ordering base → R) (vanishes : ∀ g, weightedPairing weight f g = 0) :
    f = fun _ => 0 := by
  funext p
  have h := vanishes (point p)
  rw [weightedPairing_point distinct] at h
  have e := congrArg (weight p * ·) h
  rwa [← Semiring.mul_assoc, involutive, Semiring.one_mul, Semiring.mul_zero] at e

/-- The diagonal pairing also realizes arbitrary dual coordinates. -/
theorem pairing_dual_coordinates {base : List I} (distinct : base.Nodup)
    (weight : Ordering base → R) (involutive : ∀ i, weight i * weight i = 1)
    (values : Ordering base → R) (p : Ordering base) :
    weightedPairing weight (fun i => weight i * values i) (point p) = values p := by
  rw [weightedPairing_point distinct, ← Semiring.mul_assoc, involutive, Semiring.one_mul]

end CoordinateAlgebra

section Sign

/-- Inversions of a word in labels ordered by their natural numbers. -/
def inversions : List Nat → Nat
  | [] => 0
  | a :: rest => (rest.countP (fun b => decide (b < a))) + inversions rest

theorem inversions_adjacent_of_lt (left right : List Nat) (a b : Nat) (h : a < b) :
    inversions (left ++ b :: a :: right) =
      inversions (left ++ a :: b :: right) + 1 := by
  induction left with
  | nil =>
    have hb : ¬b < a := by omega
    simp only [List.nil_append, inversions, List.countP_cons, decide_eq_true_eq, h, hb,
      ite_true, ite_false, Nat.add_zero]
    omega
  | cons c rest ih =>
    simp only [List.cons_append, inversions, List.countP_append, List.countP_cons, ih]
    omega

variable {R : Type} [CommRing R]

def wordSign (word : List Nat) : R :=
  if inversions word % 2 = 0 then 1 else -1

theorem wordSign_square (word : List Nat) : wordSign (R := R) word * wordSign word = 1 := by
  by_cases h : inversions word % 2 = 0
  · simp [wordSign, h, Semiring.one_mul]
  · simp only [wordSign, h, ite_false]
    grind

/-- A swap of neighboring labels changes the sign, independent of
the other positions in the ordering. -/
theorem wordSign_adjacent (left right : List Nat) (a b : Nat) (hne : a ≠ b) :
    wordSign (R := R) (left ++ b :: a :: right) =
      -wordSign (left ++ a :: b :: right) := by
  have parityFlip (n : Nat) : (n + 1) % 2 = 0 ↔ ¬n % 2 = 0 := by omega
  unfold wordSign
  by_cases hlt : a < b
  · rw [inversions_adjacent_of_lt left right a b hlt]
    simp only [parityFlip]
    by_cases h : inversions (left ++ a :: b :: right) % 2 = 0
    · simp [h]
    · simp only [h, not_false_eq_true, ite_true, ite_false]
      grind
  · have h : b < a := by omega
    rw [inversions_adjacent_of_lt left right b a h]
    simp only [parityFlip]
    by_cases h' : inversions (left ++ b :: a :: right) % 2 = 0
    · simp only [h', not_true_eq_false, ite_true, ite_false]
      grind
    · simp [h']

/-- Multiplication followed by the alternating sum on a split fiber
has zero radical. The signs are concrete inversion signs. -/
theorem alternatingPairing_nondegenerate {base : List Nat} (distinct : base.Nodup)
    (f : Ordering base → R)
    (vanishes : ∀ g, weightedPairing (fun i => wordSign i.val) f g = 0) :
    f = fun _ => 0 :=
  pairing_nondegenerate distinct (fun i => wordSign i.val) (fun i => wordSign_square i.val)
    f vanishes

end Sign

end PlanarPairing

#print axioms PlanarPairing.mem_permutationWords_iff
#print axioms PlanarPairing.nodup_permutationWords
#print axioms PlanarPairing.length_permutationWords
#print axioms PlanarPairing.orderings_nodup
#print axioms PlanarPairing.orderings_length
#print axioms PlanarPairing.expansion_eval
#print axioms PlanarPairing.pure_tensors_restrict_onto
#print axioms PlanarPairing.pairing_nondegenerate
#print axioms PlanarPairing.pairing_dual_coordinates
#print axioms PlanarPairing.wordSign_adjacent
#print axioms PlanarPairing.alternatingPairing_nondegenerate
