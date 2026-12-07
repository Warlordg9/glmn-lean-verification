import CurvilinearPairing

/-! Universal interpretation of the curvilinear tensor-word
multiplication. Any d nilpotent generators of order at most d in any
commutative test ring evaluate the modeled words and preserve their
literal truncated product. -/

namespace TruncatedTensorEvaluation
open Lean.Grind
open CurvilinearPairing

variable {R : Type} [CommRing R]

def evaluate : List R → List Nat → R
  | x :: xs, n :: ns => x ^ n * evaluate xs ns
  | _, _ => 1

theorem evaluate_zip_add (points : List R) (a b : List Nat)
    (la : a.length = points.length) (lb : b.length = points.length) :
    evaluate points (List.zipWith Nat.add a b) = evaluate points a * evaluate points b := by
  induction points generalizing a b with
  | nil => simp only [evaluate, Semiring.one_mul]
  | cons x rest ih =>
    cases a with
    | nil => simp at la
    | cons i as =>
      cases b with
      | nil => simp at lb
      | cons j bs =>
        have ha : as.length = rest.length := by simpa using la
        have hb : bs.length = rest.length := by simpa using lb
        simp only [List.zipWith_cons_cons, evaluate, ih as bs ha hb]
        grind

theorem pow_zero_after (x : R) (d n : Nat) (zero : x ^ d = 0) (hn : d ≤ n) :
    x ^ n = 0 := by
  have eq : d + (n - d) = n := by omega
  rw [← eq, Semiring.pow_add, zero, Semiring.zero_mul]

theorem evaluate_zero_at_large (points : List R) (word : List Nat) (d n : Nat)
    (same : word.length = points.length) (nilpotents : ∀ x ∈ points, x ^ d = 0)
    (member : n ∈ word) (large : d ≤ n) : evaluate points word = 0 := by
  induction points generalizing word with
  | nil =>
    have h : word = [] := List.eq_nil_of_length_eq_zero (by simpa using same)
    rw [h] at member
    cases member
  | cons x rest ih =>
    cases word with
    | nil => cases member
    | cons h tail =>
      rcases List.mem_cons.mp member with eq | ht
      · subst h
        rw [evaluate, pow_zero_after _ _ _ (nilpotents x List.mem_cons_self) large,
          Semiring.zero_mul]
      · rw [evaluate, ih tail (by simpa using same)
          (fun p hp => nilpotents p (List.mem_cons_of_mem _ hp)) ht, Semiring.mul_zero]

def evaluateProduct {d : Nat} (points : List R) : Option (TensorWord d) → R
  | none => 0
  | some word => evaluate points word.val

/-- In the polynomial algebra with tᵢ^d=0 the truncated tensor-word
model evaluates multiplicatively. Overflow means one of those defining
relations annihilates the corresponding monomial. -/
theorem evaluate_truncated_product {d : Nat} (points : List R)
    (size : points.length = d) (nilpotents : ∀ x ∈ points, x ^ d = 0)
    (a b : TensorWord d) :
    evaluateProduct points (productWord a b) =
      evaluate points a.val * evaluate points b.val := by
  let total := List.zipWith Nat.add a.val b.val
  have la := a.property.1.trans size.symm
  have lb := b.property.1.trans size.symm
  have expansion : evaluate points total = evaluate points a.val * evaluate points b.val :=
    evaluate_zip_add points a.val b.val la lb
  by_cases small : total.all (fun e => decide (e < d))
  · unfold productWord
    simp only [total, small, dite_eq_left, evaluateProduct]
    exact expansion
  · have existsLarge : ∃ n ∈ total, d ≤ n := by
      apply Classical.byContradiction
      intro noLarge
      apply small
      apply List.all_eq_true.mpr
      intro n hn
      apply _root_.decide_eq_true
      have h : ¬d ≤ n := fun le => noLarge ⟨n, hn, le⟩
      omega
    obtain ⟨n, hn, hle⟩ := existsLarge
    have hlen : total.length = points.length := by
      unfold total
      rw [List.length_zipWith, la, lb, Nat.min_self]
    have zero := evaluate_zero_at_large points total d n hlen nilpotents hn hle
    rw [← expansion, zero]
    unfold productWord
    simp [total, small, evaluateProduct]

end TruncatedTensorEvaluation

#print axioms TruncatedTensorEvaluation.evaluate_zip_add
#print axioms TruncatedTensorEvaluation.evaluate_zero_at_large
#print axioms TruncatedTensorEvaluation.evaluate_truncated_product
