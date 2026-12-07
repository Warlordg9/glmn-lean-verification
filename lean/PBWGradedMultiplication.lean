import PBWFiltration

/-! Simultaneous straightening in the enveloping and symmetric
presentations. The same ordered combination represents a word in the
symmetric superalgebra and the word's principal symbol in the
enveloping algebra. -/
namespace PBWGradedMultiplication

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}

private theorem context_pair (q : Bool) (pre post : List (Root m n)) (a b : Root m n) :
    wordValue (K := K) q (pre ++ a :: b :: post) =
      wordValue q pre * (unit q a * unit q b) * wordValue q post := by
  simp [wordValue, PBWSpanning.wordValue_append, PBWSpanning.wordValue, Semiring.mul_assoc]

private theorem context_signed (q : Bool) (pre post : List (Root m n)) (a b : Root m n)
    (p : Bool) :
    wordValue (K := K) q pre * PBWSpanning.signed p (unit q a * unit q b) *
        wordValue q post =
      PBWSpanning.signed p (wordValue q (pre ++ a :: b :: post)) := by
  rw [context_pair]
  cases p <;> simp [PBWSpanning.signed, Ring.mul_neg, Ring.neg_mul]

private def bracketValue (a b : Root m n) : MatAlgebra K m n true :=
  mk (bracketOfUnits m n a b)

variable [IsCharP K 0] in
private theorem bracket_span (a b : Root m n) :
    Span (K := K) true 1 (bracketValue a b) := by
  apply (expression_spans true (bracketOfUnits m n a b)).mono
  by_cases hab : a.2 = b.1 <;> by_cases hba : b.2 = a.1 <;>
    by_cases hsign : rootParity a && rootParity b <;>
    simp [TensorPresentation.signed, expressionDegree, hab, hba, hsign]

private theorem swap_symmetric (pre post : List (Root m n)) (a b : Root m n) :
    wordValue (K := K) false (pre ++ a :: b :: post) =
      PBWSpanning.signed (rootParity a && rootParity b)
        (wordValue false (pre ++ b :: a :: post)) := by
  have h := defining_relation (symmetricRelations (K := K) m n) a b
  change unit false a * unit false b =
    PBWSpanning.signed (rootParity a && rootParity b) (unit false b * unit false a) + 0 at h
  rw [AddCommMonoid.add_zero] at h
  calc
    _ = wordValue false pre * (unit false a * unit false b) * wordValue false post :=
      context_pair false pre post a b
    _ = wordValue false pre * PBWSpanning.signed (rootParity a && rootParity b)
          (unit false b * unit false a) * wordValue false post :=
      congrArg (fun x => wordValue false pre * x * wordValue false post) h
    _ = _ := context_signed false pre post b a _

variable [IsCharP K 0] in
private theorem swap_enveloping (pre post : List (Root m n)) (a b : Root m n) :
    Below (K := K) true (pre ++ a :: b :: post).length
      (wordValue true (pre ++ a :: b :: post) -
        PBWSpanning.signed (rootParity a && rootParity b)
          (wordValue true (pre ++ b :: a :: post))) := by
  let e : MatAlgebra K m n true :=
    wordValue true pre * bracketValue a b * wordValue true post
  let product (x y : Root m n) : MatAlgebra K m n true := unit true x * unit true y
  let s : MatAlgebra K m n true := PBWSpanning.signed (rootParity a && rootParity b) (product b a)
  have h : product a b = s + bracketValue a b :=
    defining_relation (envelopingRelations m n) a b
  have he : wordValue true (pre ++ a :: b :: post) =
      PBWSpanning.signed (rootParity a && rootParity b)
        (wordValue true (pre ++ b :: a :: post)) + e := by
    calc
      _ = wordValue true pre * product a b * wordValue true post :=
        context_pair true pre post a b
      _ = wordValue true pre * (s + bracketValue a b) * wordValue true post :=
        congrArg (fun x => wordValue true pre * x * wordValue true post) h
      _ = _ := by
        rw [Semiring.left_distrib, Semiring.right_distrib]
        apply congrArg (· + e)
        exact context_signed true pre post b a _
  have sub_eq : wordValue true (pre ++ a :: b :: post) -
      PBWSpanning.signed (rootParity a && rootParity b) (wordValue true (pre ++ b :: a :: post))
      = e := by
    rw [he]
    grind
  rw [sub_eq]
  have hlen : (pre ++ a :: b :: post).length = (pre.length + 1 + post.length) + 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  rw [hlen]
  exact span_mul true
    (span_mul true (word_spans true pre pre.length (Nat.le_refl _)) (bracket_span a b))
    (word_spans true post post.length (Nat.le_refl _))

variable [IsCharP K 0] in
private theorem context_odd_square_zero (q : Bool) (pre post : List (Root m n)) (a : Root m n)
    (odd : rootParity a = true) :
    wordValue (K := K) q (pre ++ a :: a :: post) = 0 := by
  rw [context_pair, odd_square_zero q a odd, Semiring.mul_zero, Semiring.zero_mul]

private def signedTerms (p : Bool) (xs : List (K × RootWord m n)) : List (K × RootWord m n) :=
  if p then xs.map (fun x => (-x.1, x.2)) else xs

private theorem signedTerms_length (p : Bool) (xs : List (K × RootWord m n)) (d : Nat)
    (hx : ∀ t ∈ xs, t.2.val.length = d) :
    ∀ t ∈ signedTerms p xs, t.2.val.length = d := by
  intro t ht
  cases p with
  | false => exact hx t ht
  | true =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hx u hu

private theorem signedTerms_value (p q : Bool) (xs : List (K × RootWord m n)) :
    combination q (signedTerms p xs) = PBWSpanning.signed p (combination q xs) := by
  cases p
  · rfl
  · exact combination_neg q xs

private theorem below_signed_difference (p : Bool) (d : Nat) (u v : MatAlgebra K m n true)
    (h : Below true d (u-v)) :
    Below true d (PBWSpanning.signed p u - PBWSpanning.signed p v) := by
  cases p
  · exact h
  · change Below true d (-u - -v)
    have hneg : -u - -v = -(u-v) := by
      simp only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]
    rw [hneg]
    exact below_neg true d h

variable [IsCharP K 0] in
/-- Straightening preserves all degree-`length w` coefficients on
passing from the enveloping algebra to the symmetric superalgebra. -/
theorem word_straightens_at_top (w : List (Root m n)) :
    ∃ xs : List (K × RootWord m n),
      (∀ t ∈ xs, t.2.val.length = w.length) ∧
      combination false xs = wordValue false w ∧
      Below true w.length (wordValue true w - combination true xs) := by
  classical
  have ind : ∀ i, ∀ w : List (Root m n), PBWSpanning.inversions position w = i →
      ∃ xs : List (K × RootWord m n),
        (∀ t ∈ xs, t.2.val.length = w.length) ∧
        combination false xs = wordValue false w ∧
        Below true w.length (wordValue true w - combination true xs) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i smaller =>
      intro w hi
      by_cases good : PBWSpanning.Ordered position rootParity w
      · let xs : List (K × RootWord m n) := [(1, ⟨w, good⟩)]
        have eval (q : Bool) : combination q xs = wordValue q w := by
          simp [xs, combination, Semiring.one_mul, AddCommMonoid.add_zero]
        refine ⟨xs, by simp [xs], eval false, ?_⟩
        rw [eval true, AddCommGroup.sub_self]
        exact below_zero true _
      · obtain ⟨pre, a, b, post, rfl, bad⟩ := PBWSpanning.adjacent_obstruction position rootParity w good
        by_cases decreasing : position b < position a
        · let swapped := pre ++ b :: a :: post
          have fewer : PBWSpanning.inversions position swapped < i := by
            change PBWSpanning.inversions position (pre ++ b :: a :: post) < i
            rw [PBWSpanning.inversions_adjacent position pre post a b decreasing] at hi
            omega
          obtain ⟨xs, lengths, hs, hu⟩ := smaller _ fewer swapped rfl
          have same : swapped.length = (pre ++ a :: b :: post).length := by simp [swapped]
          let p := rootParity a && rootParity b
          refine ⟨signedTerms p xs, signedTerms_length p xs _ (by simpa only [same] using lengths), ?_, ?_⟩
          · rw [signedTerms_value, hs]
            exact (swap_symmetric pre post a b).symm
          · rw [signedTerms_value]
            have h₁ := swap_enveloping (K := K) pre post a b
            have h₂ := below_signed_difference p swapped.length _ _ hu
            rw [same] at h₂
            have h := below_add true _ h₁ h₂
            change Below true _ ((wordValue true (pre ++ a :: b :: post) -
              PBWSpanning.signed p (wordValue true swapped)) +
                (PBWSpanning.signed p (wordValue true swapped) -
                  PBWSpanning.signed p (combination true xs))) at h
            have hsum : (wordValue true (pre ++ a :: b :: post) -
              PBWSpanning.signed p (wordValue true swapped)) +
                (PBWSpanning.signed p (wordValue true swapped) -
                  PBWSpanning.signed p (combination true xs)) =
                    wordValue true (pre ++ a :: b :: post) -
                      PBWSpanning.signed p (combination true xs) := by grind
            simpa only [hsum] using h
        · have notIncreasing : ¬ position a < position b := fun h => bad (Or.inl h)
          have same : a = b := position_injective (by omega)
          subst b
          have odd : rootParity a = true := by
            cases h : rootParity a
            · exact False.elim (bad (Or.inr ⟨rfl, h⟩))
            · rfl
          refine ⟨[], by simp, ?_, ?_⟩
          · exact (context_odd_square_zero false pre post a odd).symm
          · rw [context_odd_square_zero true pre post a odd]
            change Below true _ ((0 : MatAlgebra K m n true) - 0)
            rw [AddCommGroup.sub_self]
            exact below_zero true _
  exact ind _ w rfl

/-- The two values have the same homogeneous expression, up to lower
degree in the enveloping presentation. -/
def Matched (d : Nat) (u : MatAlgebra K m n true) (s : MatAlgebra K m n false) : Prop :=
  ∃ xs : List (K × RootWord m n),
    (∀ t ∈ xs, t.2.val.length = d) ∧ combination false xs = s ∧
    Below true d (u - combination true xs)

private theorem matched_zero (d : Nat) :
    Matched d (0 : MatAlgebra K m n true) 0 :=
  ⟨[], by simp, rfl, by simpa [combination, AddCommGroup.sub_self] using
    (below_zero (K := K) (m := m) (n := n) true d)⟩

private theorem matched_add {d : Nat} {u u' : MatAlgebra K m n true}
    {s s' : MatAlgebra K m n false} (h : Matched d u s) (h' : Matched d u' s') :
    Matched d (u + u') (s + s') := by
  obtain ⟨xs, lengths, hx, hu⟩ := h
  obtain ⟨ys, lengths', hy, hu'⟩ := h'
  refine ⟨xs ++ ys, fun t ht => (List.mem_append.1 ht).elim (lengths t) (lengths' t), ?_, ?_⟩
  · rw [combination_append, hx, hy]
  · rw [combination_append]
    have eq : u + u' - (combination true xs + combination true ys) =
        (u - combination true xs) + (u' - combination true ys) := by grind
    rw [eq]
    exact below_add true d hu hu'

private theorem matched_scale {d : Nat} {u : MatAlgebra K m n true}
    {s : MatAlgebra K m n false} (c : K) (h : Matched d u s) :
    Matched d (coeff c * u) (coeff c * s) := by
  obtain ⟨xs, lengths, hx, hu⟩ := h
  refine ⟨xs.map (fun x => (c*x.1, x.2)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hit, rfl⟩ := List.mem_map.1 ht
    exact lengths x hit
  · rw [combination_scale, hx]
  · rw [combination_scale]
    have eq : coeff c*u - coeff c*combination true xs =
        coeff c*(u - combination true xs) := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
    rw [eq]
    exact below_scale true d c hu

private def termValue (q : Bool) (x : K × RootWord m n) : MatAlgebra K m n q :=
  coeff x.1 * wordValue q x.2.val

private theorem combination_cons (q : Bool) (x : K × RootWord m n) (xs : List (K × RootWord m n)) :
    combination q (x :: xs) = termValue q x + combination q xs := rfl

private theorem term_mul (q : Bool) (x y : K × RootWord m n) :
    termValue q x * termValue q y = coeff (x.1 * y.1) * wordValue q (x.2.val ++ y.2.val) := by
  simp only [termValue, wordValue, PBWSpanning.wordValue_append, coeff_mul]
  rw [← Semiring.mul_assoc (coeff x.1 * _) (coeff y.1) _,
    Semiring.mul_assoc (coeff x.1) _ (coeff y.1),
    ← coeff_central _ y.1 _, ← Semiring.mul_assoc (coeff x.1) (coeff y.1) _,
    Semiring.mul_assoc (coeff x.1 * coeff y.1) _ _]

variable [IsCharP K 0]

private theorem term_mul_straightens (x y : K × RootWord m n) :
    Matched (x.2.val.length + y.2.val.length)
      (termValue true x * termValue true y) (termValue false x * termValue false y) := by
  rw [term_mul, term_mul]
  apply matched_scale
  have h : Matched (x.2.val ++ y.2.val).length
      (wordValue (K := K) true (x.2.val ++ y.2.val))
      (wordValue false (x.2.val ++ y.2.val)) := word_straightens_at_top _
  simpa only [List.length_append] using h

/-- Homogeneous combinations multiply in the same way after taking
principal symbols in the two presentations. -/
theorem combination_mul_straightens_at_top (d e : Nat) (xs ys : List (K × RootWord m n))
    (hxs : ∀ t ∈ xs, t.2.val.length = d) (hys : ∀ t ∈ ys, t.2.val.length = e) :
    Matched (d + e) (combination true xs * combination true ys)
      (combination false xs * combination false ys) := by
  induction xs with
  | nil =>
    change Matched (d + e) (0 * combination true ys) (0 * combination false ys)
    rw [Semiring.zero_mul, Semiring.zero_mul]
    exact matched_zero _
  | cons x xs ih =>
    simp only [combination_cons, Semiring.right_distrib]
    apply matched_add ?_ (ih fun t ht => hxs t (by simp [ht]))
    have hd := hxs x (by simp)
    clear hxs ih
    induction ys with
    | nil =>
      change Matched (d + e) (termValue true x * 0) (termValue false x * 0)
      rw [Semiring.mul_zero, Semiring.mul_zero]
      exact matched_zero _
    | cons y ys ih =>
      simp only [combination_cons, Semiring.left_distrib]
      apply matched_add ?_ (ih fun t ht => hys t (by simp [ht]))
      rw [← hd, ← hys y (by simp)]
      exact term_mul_straightens x y

end PBWGradedMultiplication

#print axioms PBWGradedMultiplication.word_straightens_at_top

#print axioms PBWGradedMultiplication.combination_mul_straightens_at_top
