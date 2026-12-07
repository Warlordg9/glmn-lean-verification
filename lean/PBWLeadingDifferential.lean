import PBWDeletion

/-!
# Leading words under iterated differentials

A word derivative whose append correction is one degree below its
signed deletion part detects ordered words. The proof compares the
append rule with the concrete single-letter deletions and then iterates
through a strict word-length filtration.
-/
namespace PBWLeadingDifferential
open Lean.Grind

variable {K U I : Type} [Ring K] [Ring U] [DecidableEq I]

omit [DecidableEq I] in
private theorem list_snoc_induction {P : List I → Prop}
    (nil : P []) (snoc : ∀ w b, P w → P (w ++ [b])) (w : List I) : P w := by
  have rev : ∀ v, P (List.reverse v) := by
    intro v
    induction v with
    | nil => exact nil
    | cons b v ih =>
      rw [List.reverse_cons]
      exact snoc v.reverse b ih
  simpa only [List.reverse_reverse] using rev w.reverse

private theorem signedPrefix (a b c : Bool) (x : K) :
    PBWDeletion.signed (a && b) (PBWDeletion.signed (a && c) x) =
      PBWDeletion.signed (a && (xor b c)) x := by
  cases a <;> cases b <;> cases c <;>
    simp [PBWDeletion.signed, AddCommGroup.neg_neg]

private theorem deletions_append_single (odd : I → Bool) (a b : I) (w : List I) :
    PBWDeletion.deletions (K := K) odd a (w ++ [b]) =
      (PBWDeletion.deletions (K := K) odd a w).map
        (fun (c, x) => (c, x ++ [b])) ++
      (if b = a then [(PBWDeletion.signed (odd a && PBWDeletion.wordParity odd w) 1, w)]
        else []) := by
  induction w with
  | nil =>
    by_cases h : b = a <;> simp [PBWDeletion.deletions, PBWDeletion.wordParity,
      PBWDeletion.signed, h]
  | cons x w ih =>
    rw [List.cons_append, PBWDeletion.deletions, ih, PBWDeletion.deletions]
    rw [List.map_append, List.map_append, List.append_assoc]
    congr 1
    · by_cases h : x = a <;> simp [h]
    · congr 1
      · simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro t _
        cases t
        rfl
      · by_cases h : b = a <;> simp [h, PBWDeletion.wordParity, signedPrefix]

/-- Data for a linear differential with the appropriate append
recurrence and a strict word-length filtration on its values. -/
structure Model (K U I : Type) [Ring K] [Ring U] [DecidableEq I] where
  odd : I → Bool
  coefficient : K → U
  coefficient_zero : coefficient 0 = 0
  coefficient_one : coefficient 1 = 1
  coefficient_add : ∀ a b, coefficient (a + b) = coefficient a + coefficient b
  coefficient_mul : ∀ a b, coefficient (a * b) = coefficient a * coefficient b
  letter : I → U
  value : List I → U
  value_nil : value [] = 1
  value_snoc : ∀ w b, value (w ++ [b]) = value w * letter b
  below : Nat → U → Prop
  below_zero : ∀ d, below d 0
  below_empty : ∀ x, below 0 x → x = 0
  below_mono : ∀ {d e x}, d ≤ e → below d x → below e x
  below_sub : ∀ {d x y}, below d x → below d y → below d (x - y)
  below_mul_letter : ∀ {d x}, below d x → ∀ b, below (d + 1) (x * letter b)
  derivative : I → U → U
  derivative_add : ∀ a x y, derivative a (x + y) = derivative a x + derivative a y
  derivative_scale : ∀ a c x, derivative a (coefficient c * x) = coefficient c * derivative a x
  derivative_one : ∀ a, derivative a 1 = 0
  derivative_lower : ∀ a {d x}, below (d + 1) x → below d (derivative a x)
  correction : I → I → List I → U
  correction_below : ∀ a b w, below w.length (correction a b w)
  derivative_append : ∀ a b w,
    derivative a (value (w ++ [b])) =
      derivative a (value w) * letter b +
        (if b = a then
          coefficient (PBWDeletion.signed (odd a && PBWDeletion.wordParity odd w) 1) *
            value w
        else 0) - correction a b w

def combination (M : Model K U I) (terms : List (K × List I)) : U :=
  (terms.map (fun t => M.coefficient t.1 * M.value t.2)).sum

private theorem combination_append (M : Model K U I) (x y : List (K × List I)) :
    combination M (x ++ y) = combination M x + combination M y := by
  induction x with
  | nil => simp [combination, AddCommMonoid.zero_add]
  | cons t x ih =>
    change (M.coefficient t.1 * M.value t.2 + combination M (x ++ y)) =
      (M.coefficient t.1 * M.value t.2 + combination M x) + combination M y
    rw [ih, AddCommMonoid.add_assoc]

private theorem combination_extend (M : Model K U I) (b : I) (terms : List (K × List I)) :
    combination M (terms.map (fun (c, w) => (c, w ++ [b]))) =
      combination M terms * M.letter b := by
  induction terms with
  | nil => symm; exact Semiring.zero_mul _
  | cons t terms ih =>
    rcases t with ⟨c, w⟩
    change M.coefficient c * M.value (w ++ [b]) +
        combination M (terms.map (fun (c, w) => (c, w ++ [b]))) =
      (M.coefficient c * M.value w + combination M terms) * M.letter b
    rw [M.value_snoc, ih, Semiring.right_distrib, Semiring.mul_assoc]

private theorem deletion_combination_append (M : Model K U I) (a b : I) (w : List I) :
    combination M (PBWDeletion.deletions M.odd a (w ++ [b])) =
      combination M (PBWDeletion.deletions M.odd a w) * M.letter b +
        (if b = a then
          M.coefficient (PBWDeletion.signed (M.odd a && PBWDeletion.wordParity M.odd w) 1) *
            M.value w
        else 0) := by
  rw [deletions_append_single, combination_append, combination_extend]
  by_cases h : b = a <;> simp [h, combination, AddCommMonoid.add_zero]

/-- The remainder after a word derivative and its leading deletion part
has strict length below the length of a deletion term. -/
theorem derivative_word_error (M : Model K U I) (a : I) (w : List I) :
    M.below (w.length - 1)
      (M.derivative a (M.value w) - combination M (PBWDeletion.deletions M.odd a w)) := by
  refine list_snoc_induction (P := fun t => M.below (t.length - 1)
    (M.derivative a (M.value t) - combination M (PBWDeletion.deletions M.odd a t))) ?_ ?_ w
  ·
    simp only [M.value_nil, M.derivative_one, PBWDeletion.deletions, combination,
      List.map_nil, List.sum_nil, List.length_nil]
    have equal : (0 : U) - 0 = 0 := by grind only
    rw [equal]
    exact M.below_zero _
  · intro w b ih
    have productError :
        M.below w.length
          ((M.derivative a (M.value w) - combination M (PBWDeletion.deletions M.odd a w)) *
            M.letter b) := by
      by_cases empty : w = []
      · subst w
        have zero := M.below_empty _ ih
        rw [zero, Semiring.zero_mul]
        exact M.below_zero _
      · have pos := List.length_pos_iff.2 empty
        have bound : w.length - 1 + 1 = w.length := by omega
        have h := M.below_mul_letter ih b
        rw [bound] at h
        exact h
    have remainder := M.below_sub productError (M.correction_below a b w)
    rw [M.derivative_append, deletion_combination_append]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    have same (x y g h e : U) : (x * g + h - e) - (y * g + h) = (x - y) * g - e := by
      simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
      grind only
    rw [same]
    exact remainder

def iterate (M : Model K U I) (requests : List I) (x : U) : U :=
  match requests with
  | [] => x
  | a :: tail => iterate M tail (M.derivative a x)

theorem iterate_add (M : Model K U I) (req : List I) (x y : U) :
    iterate M req (x + y) = iterate M req x + iterate M req y := by
  induction req generalizing x y with
  | nil => rfl
  | cons a req ih => simp only [iterate, M.derivative_add, ih]

theorem iterate_scale (M : Model K U I) (req : List I) (c : K) (x : U) :
    iterate M req (M.coefficient c * x) = M.coefficient c * iterate M req x := by
  induction req generalizing x with
  | nil => rfl
  | cons a req ih => simp only [iterate, M.derivative_scale, ih]

theorem iterate_zero (M : Model K U I) (req : List I) : iterate M req 0 = 0 := by
  have zero : ∀ a, M.derivative a 0 = 0 := by
    intro a
    have h := M.derivative_add a 0 0
    rw [AddCommMonoid.add_zero] at h
    grind only
  induction req with
  | nil => rfl
  | cons a req ih => simp only [iterate, zero, ih]

private theorem iterate_kills_below (M : Model K U I) (req : List I) (x : U)
    (h : M.below req.length x) : iterate M req x = 0 := by
  induction req generalizing x with
  | nil => exact M.below_empty _ h
  | cons a req ih => exact ih _ (M.derivative_lower a h)

private theorem iterate_combination (M : Model K U I) (req : List I) (terms : List (K × List I))
    (termEq : ∀ t ∈ terms, iterate M req (M.value t.2) =
      M.coefficient (PBWDeletion.pairing M.odd req t.2)) :
    iterate M req (combination M terms) =
      M.coefficient ((terms.map (fun t => t.1 * PBWDeletion.pairing M.odd req t.2)).sum) := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, iterate_zero, M.coefficient_zero]
  | cons t ts ih =>
    change iterate M req (M.coefficient t.1 * M.value t.2 + combination M ts) = _
    rw [iterate_add, iterate_scale, termEq t (by simp)]
    rw [ih (fun u hu => termEq u (by simp [hu]))]
    simp only [List.map_cons, List.sum_cons, M.coefficient_add, M.coefficient_mul]

/-- Testing a monomial at least as many times as its length returns the
scalar deletion pairing. In particular, shorter monomials vanish and
the top-degree test is diagonal on ordered words. -/
theorem leading_pairing (M : Model K U I) (requests source : List I)
    (bound : source.length ≤ requests.length) :
    iterate M requests (M.value source) = M.coefficient (PBWDeletion.pairing M.odd requests source) := by
  induction requests generalizing source with
  | nil =>
    have empty : source = [] := List.eq_nil_of_length_eq_zero (by simpa using bound)
    subst source
    simp only [iterate, M.value_nil, PBWDeletion.pairing, ite_true, M.coefficient_one]
  | cons a tail ih =>
    let lead := combination M (PBWDeletion.deletions M.odd a source)
    let error := M.derivative a (M.value source) - lead
    have errorBound : M.below tail.length error :=
      M.below_mono (by simp only [List.length_cons] at bound; omega)
        (derivative_word_error M a source)
    have split : M.derivative a (M.value source) = lead + error := by
      dsimp only [error]
      grind only
    change iterate M tail (M.derivative a (M.value source)) = _
    rw [split, iterate_add, iterate_kills_below M tail error errorBound, AddCommMonoid.add_zero]
    apply iterate_combination
    intro t ht
    have len := PBWDeletion.deletion_term_length_succ M.odd a source ht
    exact ih t.2 (by simp only [List.length_cons] at bound; omega)

theorem leading_pair_combination (M : Model K U I) (requests : List I)
    (terms : List (K × List I)) (bound : ∀ t ∈ terms, t.2.length ≤ requests.length) :
    iterate M requests (combination M terms) =
      M.coefficient (PBWDeletion.pairCombination M.odd requests terms) :=
  iterate_combination M requests terms (fun t ht => leading_pairing M requests t.2 (bound t ht))

end PBWLeadingDifferential

#print axioms PBWLeadingDifferential.derivative_word_error
#print axioms PBWLeadingDifferential.leading_pairing
#print axioms PBWLeadingDifferential.leading_pair_combination
