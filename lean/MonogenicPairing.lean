import TruncatedTensorEvaluation

/-! Staircase minor for an arbitrary monic equation of degree `d`.
Replacing `t^d` by a linear combination of smaller powers lowers the
total degree of every affected term. Order the staircase first by
nonincreasing total degree, then lexicographically within a degree. -/
namespace MonogenicPairing
open Lean.Grind CurvilinearPairing

variable {R : Type} [CommRing R]

/-- `c i` is the coefficient of `t^i` in the replacement for `t^d`. -/
def reducePower {d : Nat} (c : Fin d → R) (n : Nat) : List (Nat × R) :=
  if _h : n < d then [(n, 1)] else
    (List.finRange d).flatMap (fun i =>
      (reducePower c (n - d + i.val)).map (fun p => (p.1, c i * p.2)))
termination_by n
decreasing_by have := i.isLt; omega

private theorem reducePower_small {d n : Nat} (c : Fin d → R) (h : n < d) :
    reducePower c n = [(n, 1)] := by
  rw [reducePower, dite_eq_left h]

private theorem reducePower_bound {d : Nat} (c : Fin d → R) (n : Nat) (p : Nat × R)
    (mem : p ∈ reducePower c n) : p.1 < d ∧ p.1 ≤ n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    rw [reducePower] at mem
    by_cases small : n < d
    · rw [dite_eq_left small] at mem
      have eq := List.mem_singleton.1 mem
      subst p
      exact ⟨small, Nat.le_refl _⟩
    · rw [dite_eq_right small] at mem
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 mem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
      have decreases : n - d + i.val < n := by have := i.isLt; omega
      have qr := ih _ decreases q hq
      exact ⟨qr.1, Nat.le_trans qr.2 (Nat.le_of_lt decreases)⟩

def normalize {d : Nat} (c : Fin d → R) : List Nat → List (List Nat × R)
  | [] => [([], 1)]
  | a :: tail => (reducePower c a).flatMap (fun p =>
      (normalize c tail).map (fun q => (p.1 :: q.1, p.2 * q.2)))

private theorem normalize_small {d : Nat} (c : Fin d → R) (word : List Nat)
    (small : ∀ a ∈ word, a < d) : normalize c word = [(word, 1)] := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
    rw [normalize, reducePower_small c (small a List.mem_cons_self),
      ih (fun a ha => small a (List.mem_cons_of_mem _ ha))]
    simp [Semiring.one_mul]

/-- Every surviving tensor term has weakly lower total degree. One
input exponent at least `d` forces a strict drop in every term. -/
theorem normalize_degree {d : Nat} (c : Fin d → R) (word : List Nat) (p : List Nat × R)
    (mem : p ∈ normalize c word) :
    (∀ a ∈ p.1, a < d) ∧ p.1.sum ≤ word.sum ∧
      ((∃ a ∈ word, d ≤ a) → p.1.sum < word.sum) := by
  induction word generalizing p with
  | nil =>
    have eq := List.mem_singleton.1 mem
    subst p
    simp
  | cons a tail ih =>
    rw [normalize] at mem
    obtain ⟨h, hm, rest⟩ := List.mem_flatMap.1 mem
    obtain ⟨q, qm, rfl⟩ := List.mem_map.1 rest
    obtain ⟨hd, ha⟩ := reducePower_bound c a h hm
    obtain ⟨qbound, qle, qlt⟩ := ih q qm
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | inTail
      · exact hd
      · exact qbound k inTail
    · simp only [List.sum_cons]
      omega
    · rintro ⟨k, hk, hl⟩
      simp only [List.sum_cons]
      rcases List.mem_cons.1 hk with rfl | inTail
      · omega
      · have := qlt ⟨k, inTail, hl⟩
        omega

private theorem perm_sum {u v : List Nat} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y rest => simp only [List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

def topAlt (d : Nat) (word : List Nat) : R :=
  if word.Perm (descending d) then
    PlanarPairing.wordSign (descending d) * PlanarPairing.wordSign word else 0

def pairing {d : Nat} (c : Fin d → R) (a b : List Nat) : R :=
  ((normalize c (List.zipWith Nat.add a b)).map (fun p => p.2 * topAlt d p.1)).sum

private theorem sum_zero_of_terms {X : Type} (ls : List X) (f : X → R)
    (zero : ∀ x ∈ ls, f x = 0) : (ls.map f).sum = 0 := by
  induction ls with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, zero x List.mem_cons_self,
      ih (fun y hy => zero y (List.mem_cons_of_mem _ hy)), AddCommMonoid.zero_add]

/-- On products of total degree no greater than the top alternant,
the deformed and truncated pairing entries coincide. -/
theorem pairing_agrees_below_top {d : Nat} (c : Fin d → R) (a b : List Nat)
    (bound : (List.zipWith Nat.add a b).sum ≤ (descending d).sum) :
    pairing c a b = pairingEntry d a b := by
  let word := List.zipWith Nat.add a b
  change ((normalize c word).map (fun p => p.2 * topAlt d p.1)).sum = topAlt d word
  by_cases small : ∀ k ∈ word, k < d
  · rw [normalize_small c word small]
    simp [Semiring.one_mul, Semiring.add_zero]
  · have large : ∃ k ∈ word, d ≤ k := by
      classical
      apply Classical.byContradiction
      intro noLarge
      apply small
      intro k hk
      exact Nat.lt_of_not_ge (fun ge => noLarge ⟨k, hk, ge⟩)
    have notPerm : ¬ word.Perm (descending d) := by
      intro eq
      obtain ⟨k, hk, hge⟩ := large
      exact Nat.not_lt_of_ge hge (descending_member_lt (eq.subset hk))
    simp only [topAlt, ite_eq_right notPerm]
    apply sum_zero_of_terms
    intro p hp
    have drop := (normalize_degree c word p hp).2.2 large
    have noEqual : ¬ p.1.Perm (descending d) := by
      intro h
      have eq := perm_sum h
      change word.sum ≤ (descending d).sum at bound
      omega
    rw [ite_eq_right noEqual, Semiring.mul_zero]

private theorem sum_zip_add (a b : List Nat) (n : a.length = b.length) :
    (List.zipWith Nat.add a b).sum = a.sum + b.sum := by
  induction a generalizing b with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero (by simpa using n.symm)
    subst b
    rfl
  | cons x xs ih =>
    cases b with
    | nil => cases n
    | cons y ys =>
      have len : xs.length = ys.length := by simpa using n
      simp only [List.zipWith_cons_cons, List.sum_cons, ih ys len]
      change (x + y) + (xs.sum + ys.sum) = (x + xs.sum) + (y + ys.sum)
      omega

/-- Descending total degree, then ascending lexicographic order. -/
def DegreeLex (a b : List Nat) : Prop :=
  b.sum < a.sum ∨ (a.sum = b.sum ∧ List.Lex Nat.lt a b)

private theorem degreeLex_trans {a b c : List Nat} (ab : DegreeLex a b)
    (bc : DegreeLex b c) : DegreeLex a c := by
  rcases ab with hab | ⟨eab, lab⟩ <;> rcases bc with hbc | ⟨ebc, lbc⟩
  · exact Or.inl (Nat.lt_trans hbc hab)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨eab.trans ebc, List.lex_trans Nat.lt_trans lab lbc⟩

private theorem lex_total_or_equal (a b : List Nat) :
    a = b ∨ List.Lex Nat.lt a b ∨ List.Lex Nat.lt b a := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr (Or.inl List.Lex.nil)
  | cons a as ih =>
    cases b with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b bs =>
      rcases Nat.lt_trichotomy a b with h | rfl | h
      · exact Or.inr (Or.inl (List.Lex.rel h))
      · rcases ih bs with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.Lex.cons h))
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel h))

private noncomputable def degreeCompare (a b : List Nat) : Bool :=
  by classical exact decide (DegreeLex a b ∨ a = b)

private theorem compare_iff (a b : List Nat) : degreeCompare a b = true ↔ DegreeLex a b ∨ a = b := by
  classical
  simp [degreeCompare]

noncomputable def orderedWords (d : Nat) : List (List Nat) := (staircaseWords d).mergeSort degreeCompare

theorem orderedWords_length (d : Nat) : (orderedWords d).length = PlanarPairing.factorial d := by
  rw [orderedWords, List.length_mergeSort, staircaseWords_length]

theorem orderedWords_nodup (d : Nat) : (orderedWords d).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (staircaseWords_nodup d)

theorem orderedWords_sorted (d : Nat) : (orderedWords d).Pairwise DegreeLex := by
  have trans : ∀ a b c, degreeCompare a b → degreeCompare b c → degreeCompare a c := by
    intro a b c hab hbc
    apply (compare_iff a c).2
    rcases (compare_iff a b).1 hab with h | rfl
    · rcases (compare_iff b c).1 hbc with k | rfl
      · exact Or.inl (degreeLex_trans h k)
      · exact Or.inl h
    · exact (compare_iff _ _).1 hbc
  have total : ∀ a b, degreeCompare a b || degreeCompare b a := by
    intro a b
    rw [Bool.or_eq_true]
    rcases Nat.lt_trichotomy a.sum b.sum with lt | eq | gt
    · exact Or.inr ((compare_iff b a).2 (Or.inl (Or.inl lt)))
    · rcases lex_total_or_equal a b with same | left | right
      · exact Or.inl ((compare_iff a b).2 (Or.inr same))
      · exact Or.inl ((compare_iff a b).2 (Or.inl (Or.inr ⟨eq, left⟩)))
      · exact Or.inr ((compare_iff b a).2 (Or.inl (Or.inr ⟨eq.symm, right⟩)))
    · exact Or.inl ((compare_iff a b).2 (Or.inl (Or.inl gt)))
  have sorted : (orderedWords d).Pairwise (fun a b => degreeCompare a b = true) :=
    List.pairwise_mergeSort trans total _
  exact (sorted.and (orderedWords_nodup d)).imp (fun {a b} h =>
    ((compare_iff a b).1 h.1).resolve_right h.2)

private theorem orderedWords_staircase {d : Nat} {a : List Nat} (h : a ∈ orderedWords d) :
    IsStaircase d a :=
  staircaseWords_complete.1 (List.mem_mergeSort.1 h)

private theorem degree_complement_pair {d : Nat} {a b : List Nat}
    (ha : IsStaircase d a) (hb : IsStaircase d b) :
    (List.zipWith Nat.add a (complement d b)).sum = a.sum + (complement d b).sum :=
  sum_zip_add _ _ ((staircase_exponents ha).1.trans
    (staircase_exponents (complement_staircase hb)).1.symm)

private theorem top_degree_complement {d : Nat} {b : List Nat} (hb : IsStaircase d b) :
    (descending d).sum = b.sum + (complement d b).sum := by
  rw [← sum_complement_self hb, degree_complement_pair hb hb]

theorem staircase_diagonal {d : Nat} (c : Fin d → R) {a : List Nat} (ha : IsStaircase d a) :
    pairing c a (complement d a) = 1 := by
  rw [pairing_agrees_below_top c a (complement d a) (by simp only [sum_complement_self ha, Nat.le_refl])]
  exact pairingEntry_diagonal ha

theorem staircase_below {d : Nat} (c : Fin d → R) {a b : List Nat}
    (ha : IsStaircase d a) (hb : IsStaircase d b) (after : DegreeLex b a) :
    pairing c a (complement d b) = 0 := by
  have deg : a.sum ≤ b.sum := after.elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1.symm)
  have sum_a := degree_complement_pair ha hb
  have sum_b := top_degree_complement hb
  rw [pairing_agrees_below_top c a (complement d b) (by omega)]
  rcases after with degLt | ⟨_, lex⟩
  · have notPerm : ¬ (List.zipWith Nat.add a (complement d b)).Perm (descending d) := by
      intro h
      have := perm_sum h
      omega
    simp only [pairingEntry, ite_eq_right notPerm]
  · exact pairingEntry_below_diagonal ha hb lex

/-- The selected `d!` independent columns for any monic relation of
  degree `d`. The diagonal equals one over any coefficient ring. -/
theorem monogenic_staircase_minor {d : Nat} (c : Fin d → R) (f : List Nat → R)
    (zeroOnRows : ∀ a ∈ orderedWords d,
      ((orderedWords d).map (fun b => pairing c a (complement d b) * f b)).sum = 0) :
    ∀ b ∈ orderedWords d, f b = 0 :=
  triangular_separates DegreeLex _ (orderedWords_sorted d) _
    (fun _ ha => staircase_diagonal c (orderedWords_staircase ha))
    (fun _ ha _ hb => staircase_below c (orderedWords_staircase ha) (orderedWords_staircase hb))
    f zeroOnRows

/-- The minor determinant is one in the order used to enumerate its
rows and columns. -/
theorem monogenic_staircase_determinant {d : Nat} (c : Fin d → R)
    (sign : List (List Nat) → R) (identitySign : sign (orderedWords d) = 1) :
    ((PlanarPairing.permutationWords (orderedWords d)).map (fun q =>
       sign q * productAlong (fun a b => pairing c a (complement d b)) (orderedWords d) q)).sum = 1 :=
  determinant_of_unit_triangular DegreeLex _ (orderedWords_sorted d) (orderedWords_nodup d) _
    (fun _ ha => staircase_diagonal c (orderedWords_staircase ha))
    (fun _ ha _ hb => staircase_below c (orderedWords_staircase ha) (orderedWords_staircase hb))
    sign identitySign

section Evaluation
variable {A : Type} [CommRing A]
variable (image : R → A) (mapOne : image 1 = 1)
variable (mapMul : ∀ a b, image (a * b) = image a * image b)

private theorem sum_append (a b : List A) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x tail ih =>
    rw [List.cons_append, List.sum_cons, ih, List.sum_cons, AddCommMonoid.add_assoc]

private theorem sum_flatMap {X Y : Type} (ls : List X) (f : X → List Y) (g : Y → A) :
    ((ls.flatMap f).map g).sum = (ls.map (fun x => ((f x).map g).sum)).sum := by
  induction ls with
  | nil => rfl
  | cons x tail ih =>
    rw [List.flatMap_cons, List.map_append, sum_append, List.map_cons, List.sum_cons, ih]

private theorem mul_sum {X : Type} (ls : List X) (r : A) (f : X → A) :
    r * (ls.map f).sum = (ls.map (fun x => r * f x)).sum := by
  induction ls with
  | nil => exact Semiring.mul_zero _
  | cons x tail ih =>
    rw [List.map_cons, List.sum_cons, Semiring.left_distrib, ih, List.map_cons, List.sum_cons]

include mapOne mapMul in
/-- The power reduction computes the value of the power in every
commutative algebra where the specified monic relation holds. -/
theorem evaluate_reducePower {d : Nat} (c : Fin d → R) (x : A)
    (relation : x ^ d = ((List.finRange d).map (fun i => image (c i) * x ^ i.val)).sum)
    (n : Nat) : ((reducePower c n).map (fun p => image p.2 * x ^ p.1)).sum = x ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < d
    · rw [reducePower_small c small]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mapOne,
        Semiring.one_mul, Semiring.add_zero]
    · rw [reducePower, dite_eq_right small, sum_flatMap]
      calc
        _ = ((List.finRange d).map (fun i => image (c i) * x ^ (n - d + i.val))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro i _
          simp only [List.map_map, Function.comp_def, mapMul, Semiring.mul_assoc]
          rw [← mul_sum, ih _ (by have := i.isLt; omega)]
        _ = x ^ (n - d) * ((List.finRange d).map (fun i => image (c i) * x ^ i.val)).sum := by
          rw [mul_sum]
          apply congrArg List.sum
          apply List.map_congr_left
          intro i _
          rw [Semiring.pow_add]
          grind
        _ = x ^ n := by
          rw [← relation, ← Semiring.pow_add]
          congr 1
          omega

include mapOne mapMul in
/-- The tensor normal form preserves evaluation in any ring with
one generator for each tensor factor and the identical monic relation
in every factor. -/
theorem evaluate_normalized {d : Nat} (c : Fin d → R) (points : List A) (word : List Nat)
    (lengths : word.length = points.length)
    (relation : ∀ x ∈ points,
      x ^ d = ((List.finRange d).map (fun i => image (c i) * x ^ i.val)).sum) :
    ((normalize c word).map (fun p => image p.2 * TruncatedTensorEvaluation.evaluate points p.1)).sum =
      TruncatedTensorEvaluation.evaluate points word := by
  induction points generalizing word with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero (by simpa using lengths)
    subst word
    simp only [normalize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mapOne,
      TruncatedTensorEvaluation.evaluate, Semiring.one_mul, Semiring.add_zero]
  | cons x xs ih =>
    cases word with
    | nil => cases lengths
    | cons n rest =>
      have tailEq := ih rest (by simpa using lengths)
        (fun z hz => relation z (List.mem_cons_of_mem _ hz))
      simp only [normalize, sum_flatMap, TruncatedTensorEvaluation.evaluate]
      calc
        _ = ((reducePower c n).map (fun p =>
            (image p.2 * x ^ p.1) * TruncatedTensorEvaluation.evaluate xs rest)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro p _
          rw [← tailEq, mul_sum]
          simp only [List.map_map, Function.comp_def, mapMul, TruncatedTensorEvaluation.evaluate]
          apply congrArg List.sum
          apply List.map_congr_left
          intro q _
          grind
        _ = _ := by
          rw [CommSemiring.mul_comm _ (TruncatedTensorEvaluation.evaluate xs rest)]
          have h := mul_sum (reducePower c n) (TruncatedTensorEvaluation.evaluate xs rest)
            (fun p => image p.2 * x ^ p.1)
          simp only [CommSemiring.mul_comm (TruncatedTensorEvaluation.evaluate xs rest)] at h
          rw [← h, evaluate_reducePower image mapOne mapMul c x (relation x List.mem_cons_self)]
          exact CommSemiring.mul_comm _ _

include mapOne mapMul in
theorem evaluate_normalized_product {d : Nat} (c : Fin d → R) (points : List A)
    (size : points.length = d) (a b : TensorWord d)
    (relation : ∀ x ∈ points,
      x ^ d = ((List.finRange d).map (fun i => image (c i) * x ^ i.val)).sum) :
    ((normalize c (List.zipWith Nat.add a.val b.val)).map
      (fun p => image p.2 * TruncatedTensorEvaluation.evaluate points p.1)).sum =
      TruncatedTensorEvaluation.evaluate points a.val * TruncatedTensorEvaluation.evaluate points b.val := by
  have la := a.property.1.trans size.symm
  have lb := b.property.1.trans size.symm
  rw [evaluate_normalized image mapOne mapMul c points _
    (by rw [List.length_zipWith, la, lb, Nat.min_self]) relation]
  exact TruncatedTensorEvaluation.evaluate_zip_add points a.val b.val la lb

end Evaluation

end MonogenicPairing

#print axioms MonogenicPairing.normalize_degree
#print axioms MonogenicPairing.pairing_agrees_below_top
#print axioms MonogenicPairing.orderedWords_length
#print axioms MonogenicPairing.monogenic_staircase_minor
#print axioms MonogenicPairing.monogenic_staircase_determinant
#print axioms MonogenicPairing.evaluate_reducePower
#print axioms MonogenicPairing.evaluate_normalized_product
