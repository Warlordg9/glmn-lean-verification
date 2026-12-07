import Lean

/-!
Straightening for the spanning half of the super-PBW theorem in an
associative ring. If two generators are in decreasing order, their
product can be swapped with sign at the cost of terms of smaller word
length. A repeated odd letter reduces entirely to shorter words.
-/
namespace PBWSpanning

open Lean.Grind

section Order

variable {I : Type}

def admissible (index : I → Nat) (odd : I → Bool) (x y : I) : Prop :=
  index x < index y ∨ x = y ∧ odd x = false

def Ordered (index : I → Nat) (odd : I → Bool) (word : List I) : Prop :=
  word.Pairwise (admissible index odd)

theorem admissible_trans (index : I → Nat) (odd : I → Bool) {x y z : I}
    (hxy : admissible index odd x y) (hyz : admissible index odd y z) :
    admissible index odd x z := by
  rcases hxy with hxy | ⟨rfl, _⟩
  · rcases hyz with hyz | ⟨rfl, _⟩
    · exact Or.inl (Nat.lt_trans hxy hyz)
    · exact Or.inl hxy
  · exact hyz

private theorem adjacent_obstruction (index : I → Nat) (odd : I → Bool)
    (word : List I) (h : ¬ Ordered index odd word) :
    ∃ pre x y post, word = pre ++ x :: y :: post ∧ ¬ admissible index odd x y := by
  induction word with
  | nil => exact False.elim (h List.Pairwise.nil)
  | cons x tail ih =>
    cases tail with
    | nil =>
      apply False.elim
      apply h
      simp [Ordered]
    | cons y ys =>
      by_cases good : admissible index odd x y
      · by_cases suffix : Ordered index odd (y :: ys)
        · apply False.elim
          apply h
          rw [Ordered, List.pairwise_cons]
          refine ⟨?_, suffix⟩
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact good
          · have hyz := (List.pairwise_cons.1 suffix).1 z hz
            exact admissible_trans index odd good hyz
        · obtain ⟨pre, i, j, post, heq, bad⟩ := ih suffix
          exact ⟨x :: pre, i, j, post, congrArg (List.cons x) heq, bad⟩
      · exact ⟨[], x, y, ys, rfl, good⟩

def inversions (index : I → Nat) : List I → Nat
  | [] => 0
  | x :: tail => tail.countP (fun y => decide (index y < index x)) + inversions index tail

/-- An adjacent decreasing pair has one more inversion than its swap. -/
theorem inversions_adjacent (index : I → Nat) (pre post : List I) (x y : I)
    (hyx : index y < index x) :
    inversions index (pre ++ x :: y :: post) =
      inversions index (pre ++ y :: x :: post) + 1 := by
  induction pre with
  | nil =>
    have hxy : ¬ index x < index y := Nat.not_lt_of_ge (Nat.le_of_lt hyx)
    simp [inversions, hyx, hxy]
    omega
  | cons z zs ih =>
    have perm : (zs ++ x :: y :: post).Perm (zs ++ y :: x :: post) :=
      (List.Perm.swap y x post).append_left zs
    simp only [List.cons_append, inversions, ih,
      perm.countP_eq (fun t => decide (index t < index z))]
    omega

end Order

section AssociativeRing

variable {R I : Type} [Ring R]

def ScalarCentral (c : R) : Prop := ∀ a : R, c * a = a * c

def wordValue (g : I → R) : List I → R
  | [] => 1
  | x :: xs => g x * wordValue g xs

theorem wordValue_append (g : I → R) (xs ys : List I) :
    wordValue g (xs ++ ys) = wordValue g xs * wordValue g ys := by
  induction xs with
  | nil => simp [wordValue, Semiring.one_mul]
  | cons x xs ih => simp [wordValue, ih, Semiring.mul_assoc]

def linearValue (g : I → R) (terms : List (R × I)) : R :=
  (terms.map (fun (c, x) => c * g x)).sum

def signed (p : Bool) (r : R) : R := if p then -r else r

/-- For an odd generator the signed defining relation gives twice its
square. Left multiplication by an inverse of two solves that relation. -/
theorem odd_square_from_signed_relation (r b inverseTwo : R)
    (inv : inverseTwo * ((1 : R) + 1) = 1)
    (relation : r = signed true r + b) :
    r = inverseTwo * b := by
  have twice : r + r = b := by
    change r = -r + b at relation
    grind
  calc
    r = (inverseTwo * ((1 : R) + 1)) * r := by rw [inv, Semiring.one_mul]
    _ = inverseTwo * (((1 : R) + 1) * r) := Semiring.mul_assoc _ _ _
    _ = inverseTwo * (r + r) := by rw [Semiring.right_distrib, Semiring.one_mul]
    _ = inverseTwo * b := by rw [twice]

theorem odd_square_zero_from_signed_relation (r inverseTwo : R)
    (inv : inverseTwo * ((1 : R) + 1) = 1)
    (relation : r = signed true r) :
    r = 0 := by
  have h : r = signed true r + 0 := by simpa only [AddCommMonoid.add_zero] using relation
  rw [odd_square_from_signed_relation r 0 inverseTwo inv h, Semiring.mul_zero]


private theorem context_pair_wordValue (g : I → R) (pre post : List I) (x y : I) :
    wordValue g (pre ++ x :: y :: post) =
      wordValue g pre * (g x * g y) * wordValue g post := by
  simp [wordValue_append, wordValue, Semiring.mul_assoc]

private theorem context_single_wordValue (g : I → R) (pre post : List I) (x : I) :
    wordValue g (pre ++ x :: post) =
      wordValue g pre * g x * wordValue g post := by
  simp [wordValue_append, wordValue, Semiring.mul_assoc]

private theorem context_linearValue (g : I → R) (pre post : List I) (terms : List (R × I))
    (central : ∀ t ∈ terms, ScalarCentral t.1) :
    wordValue g pre * linearValue g terms * wordValue g post =
      (terms.map (fun (c, x) => c * wordValue g (pre ++ x :: post))).sum := by
  induction terms with
  | nil => simp [linearValue, Semiring.mul_zero, Semiring.zero_mul]
  | cons t rest ih =>
    obtain ⟨c, x⟩ := t
    have hc := central (c, x) (by simp) (wordValue g pre)
    have hrest := ih (fun t h => central t (by simp [h]))
    simp only [linearValue, List.map_cons, List.sum_cons, Semiring.left_distrib,
      Semiring.right_distrib]
    rw [← linearValue, hrest]
    congr 1
    rw [context_single_wordValue]
    simp only [← Semiring.mul_assoc, hc]

/-- Linear combinations of ordered words of length at most `degree`.
The constructors use only the coefficients allowed by `scalar`. -/
inductive InOrderedSpan (scalar : R → Prop) (g : I → R) (index : I → Nat) (odd : I → Bool)
    (degree : Nat) : R → Prop
  | zero : InOrderedSpan scalar g index odd degree 0
  | word (w : List I) : w.length ≤ degree → Ordered index odd w →
      InOrderedSpan scalar g index odd degree (wordValue g w)
  | add {a b : R} : InOrderedSpan scalar g index odd degree a →
      InOrderedSpan scalar g index odd degree b → InOrderedSpan scalar g index odd degree (a+b)
  | neg {a : R} : InOrderedSpan scalar g index odd degree a → InOrderedSpan scalar g index odd degree (-a)
  | smul {a c : R} : scalar c → InOrderedSpan scalar g index odd degree a →
      InOrderedSpan scalar g index odd degree (c*a)

private theorem signed_mem (scalar : R → Prop) (g : I → R) (index : I → Nat) (odd : I → Bool)
    (degree : Nat) (p : Bool) (value : R)
    (mem : InOrderedSpan scalar g index odd degree value) :
    InOrderedSpan scalar g index odd degree (signed p value) := by
  cases p
  · exact mem
  · exact .neg mem

private theorem sum_mem (scalar : R → Prop) (g : I → R) (index : I → Nat) (odd : I → Bool) (degree : Nat)
    (terms : List (R × I)) (pre post : List I)
    (coefficients : ∀ t ∈ terms, scalar t.1)
    (mem : ∀ t ∈ terms, InOrderedSpan scalar g index odd degree (wordValue g (pre ++ t.2 :: post))) :
    InOrderedSpan scalar g index odd degree
      ((terms.map (fun (c, x) => c * wordValue g (pre ++ x :: post))).sum) := by
  induction terms with
  | nil => exact .zero
  | cons t rest ih =>
    rcases t with ⟨c, x⟩
    simp only [List.map_cons, List.sum_cons]
    apply InOrderedSpan.add
    · exact .smul (coefficients (c, x) (by simp)) (mem (c, x) (by simp))
    · exact ih (fun t h => coefficients t (by simp [h])) (fun t h => mem t (by simp [h]))

/-- The super-PBW relations imply that ordered words with no repeated
odd letter span. Straightening uses lexicographic induction on word
length and inversion count. The bound on lengths is preserved. -/
theorem ordered_words_span
    (scalar : R → Prop) (central : ∀ c, scalar c → ScalarCentral c)
    (g : I → R) (index : I → Nat) (injective : Function.Injective index)
    (odd : I → Bool) (commutator : I → I → List (R × I))
    (square : I → List (R × I))
    (commScalars : ∀ x y t, t ∈ commutator x y → scalar t.1)
    (squareScalars : ∀ x t, t ∈ square x → scalar t.1)
    (swapRule : ∀ x y, index y < index x →
      g x * g y = signed (odd x && odd y) (g y * g x) + linearValue g (commutator x y))
    (squareRule : ∀ x, odd x = true → g x * g x = linearValue g (square x))
    (degree : Nat) (word : List I) (len : word.length ≤ degree) :
    InOrderedSpan scalar g index odd degree (wordValue g word) := by
  have byLength : ∀ k, ∀ w : List I, w.length = k → k ≤ degree →
      InOrderedSpan scalar g index odd degree (wordValue g w) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k previous =>
      have byInversions : ∀ j, ∀ w : List I, w.length = k → k ≤ degree →
          inversions index w = j → InOrderedSpan scalar g index odd degree (wordValue g w) := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j lower =>
          intro w hw hd hj
          classical
          by_cases ordered : Ordered index odd w
          · exact .word w (hw ▸ hd) ordered
          · obtain ⟨pre, x, y, post, rfl, bad⟩ := adjacent_obstruction index odd w ordered
            have shorter : ∀ z, (pre ++ z :: post).length < k := by
              intro z
              simp only [List.length_append, List.length_cons] at hw ⊢
              omega
            have residual : ∀ terms : List (R × I), (∀ t ∈ terms, scalar t.1) →
                InOrderedSpan scalar g index odd degree
                  (wordValue g pre * linearValue g terms * wordValue g post) := by
              intro terms coefficients
              rw [context_linearValue g pre post terms (fun t ht => central t.1 (coefficients t ht))]
              apply sum_mem scalar g index odd degree terms pre post coefficients
              intro t _
              exact previous _ (shorter t.2) _ rfl (Nat.le_trans (Nat.le_of_lt (shorter t.2)) hd)
            rw [context_pair_wordValue]
            by_cases decreasing : index y < index x
            · have sameLen : (pre ++ y :: x :: post).length = k := by
                simpa only [List.length_append, List.length_cons] using hw
              have invLower : inversions index (pre ++ y :: x :: post) < j := by
                rw [inversions_adjacent index pre post x y decreasing] at hj
                omega
              have swapped := lower _ invLower _ sameLen hd rfl
              have localEq :
                  wordValue g pre * signed (odd x && odd y) (g y * g x) * wordValue g post =
                    signed (odd x && odd y) (wordValue g (pre ++ y :: x :: post)) := by
                cases hsign : odd x && odd y <;>
                  simp [signed, context_pair_wordValue, Ring.mul_neg, Ring.neg_mul]
              rw [swapRule x y decreasing, Semiring.left_distrib, Semiring.right_distrib, localEq]
              exact .add (signed_mem scalar g index odd degree _ _ swapped)
                (residual (commutator x y) (commScalars x y))
            · have hnotlt : ¬ index x < index y := fun h => bad (Or.inl h)
              have equal : x = y := injective (by omega)
              subst y
              have hodd : odd x = true := by
                cases hx : odd x
                · exact False.elim (bad (Or.inr ⟨rfl, hx⟩))
                · rfl
              rw [squareRule x hodd]
              exact residual (square x) (squareScalars x)
      intro w hw hd
      exact byInversions _ w hw hd rfl
  exact byLength _ word rfl len

/-- Enlarging the permitted degree preserves span membership. -/
theorem InOrderedSpan.mono {scalar : R → Prop} {g : I → R} {index : I → Nat} {odd : I → Bool}
    {d d' : Nat} {a : R} (h : InOrderedSpan scalar g index odd d a) (le : d ≤ d') :
    InOrderedSpan scalar g index odd d' a := by
  induction h with
  | zero => exact .zero
  | word w len ordered => exact .word w (Nat.le_trans len le) ordered
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | neg _ ih => exact .neg ih
  | smul hc _ ih => exact .smul hc ih

/-- If words of bounded length straighten, products of two already
straightened spans lie in the span at the sum of their degree bounds. -/
theorem ordered_span_mul {scalar : R → Prop} {g : I → R} {index : I → Nat} {odd : I → Bool}
    {d e : Nat} {a b : R} (central : ∀ c, scalar c → ScalarCentral c)
    (ha : InOrderedSpan scalar g index odd d a)
    (hb : InOrderedSpan scalar g index odd e b)
    (straightens : ∀ w, w.length ≤ d+e →
      InOrderedSpan scalar g index odd (d+e) (wordValue g w)) :
    InOrderedSpan scalar g index odd (d+e) (a*b) := by
  induction ha with
  | zero =>
    rw [Semiring.zero_mul]
    exact .zero
  | word u lu _ =>
    induction hb with
    | zero =>
      rw [Semiring.mul_zero]
      exact .zero
    | word v lv _ =>
      rw [← wordValue_append]
      exact straightens (u ++ v) (by simp only [List.length_append]; omega)
    | add _ _ ih₁ ih₂ =>
      rw [Semiring.left_distrib]
      exact .add ih₁ ih₂
    | neg _ ih =>
      rw [Ring.mul_neg]
      exact .neg ih
    | smul hc _ ih =>
      rw [← Semiring.mul_assoc, ← central _ hc (wordValue g u), Semiring.mul_assoc]
      exact .smul hc ih
  | add _ _ ih₁ ih₂ =>
    rw [Semiring.right_distrib]
    exact .add ih₁ ih₂
  | neg _ ih =>
    rw [Ring.neg_mul]
    exact .neg ih
  | smul hc _ ih =>
    rw [Semiring.mul_assoc]
    exact .smul hc ih


end AssociativeRing
end PBWSpanning

#print axioms PBWSpanning.inversions_adjacent
#print axioms PBWSpanning.context_linearValue
#print axioms PBWSpanning.ordered_words_span

#print axioms PBWSpanning.odd_square_from_signed_relation
#print axioms PBWSpanning.odd_square_zero_from_signed_relation

#print axioms PBWSpanning.InOrderedSpan.mono
#print axioms PBWSpanning.ordered_span_mul
