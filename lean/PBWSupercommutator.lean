import PBWDeletion
import PBWFiltration
import EnvelopingParity

/-!
For the matrix enveloping presentation, the supercommutator of two
words decreases the total PBW degree by at least one.
-/
namespace PBWSupercommutator

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration

section RingIdentities

variable {R : Type} [Ring R]

def signed (p : Bool) (x : R) : R := if p then -x else x

def bracket (p q : Bool) (x y : R) : R :=
  x*y - signed (p && q) (y*x)

theorem bracket_product_left (p q r : Bool) (x y z : R) :
    bracket (xor p q) r (x*y) z =
      x * bracket q r y z + signed (q && r) (bracket p r x z) * y := by
  cases p <;> cases q <;> cases r <;>
    simp [bracket, signed, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib,
      Semiring.left_distrib, Semiring.mul_assoc] <;> grind

theorem bracket_product_right (p q r : Bool) (x y z : R) :
    bracket p (xor q r) x (y*z) =
      bracket p q x y * z + signed (p && q) (y * bracket p r x z) := by
  cases p <;> cases q <;> cases r <;>
    simp [bracket, signed, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib,
      Semiring.left_distrib, Semiring.mul_assoc] <;> grind

theorem bracket_one_left (p : Bool) (x : R) : bracket false p 1 x = 0 := by
  simp [bracket, signed, Semiring.one_mul, Semiring.mul_one, AddCommGroup.sub_self]

theorem bracket_one_right (p : Bool) (x : R) : bracket p false x 1 = 0 := by
  simp [bracket, signed, Semiring.one_mul, Semiring.mul_one, AddCommGroup.sub_self]

theorem bracket_add_left (p q : Bool) (x y z : R) :
    bracket p q (x+y) z = bracket p q x z + bracket p q y z := by
  cases p <;> cases q <;>
    simp [bracket, signed, Semiring.right_distrib, Semiring.left_distrib] <;> grind

theorem bracket_add_right (p q : Bool) (x y z : R) :
    bracket p q x (y+z) = bracket p q x y + bracket p q x z := by
  cases p <;> cases q <;>
    simp [bracket, signed, Semiring.right_distrib, Semiring.left_distrib] <;> grind

theorem bracket_zero_left (p q : Bool) (x : R) : bracket p q 0 x = 0 := by
  cases p <;> cases q <;>
    simp [bracket, signed, Semiring.zero_mul, Semiring.mul_zero,
      AddCommGroup.neg_zero, AddCommGroup.sub_self]

theorem bracket_zero_right (p q : Bool) (x : R) : bracket p q x 0 = 0 := by
  cases p <;> cases q <;>
    simp [bracket, signed, Semiring.zero_mul, Semiring.mul_zero,
      AddCommGroup.neg_zero, AddCommGroup.sub_self]

theorem bracket_central_left (p q : Bool) (c x y : R) (central : ∀ a, c*a = a*c) :
    bracket p q (c*x) y = c * bracket p q x y := by
  have move : y*(c*x) = c*(y*x) := by
    rw [← Semiring.mul_assoc y c, ← central y, Semiring.mul_assoc]
  cases p <;> cases q <;>
    simp [bracket, signed, AddCommGroup.sub_eq_add_neg, move,
      Semiring.left_distrib, Semiring.mul_assoc, Ring.mul_neg]

theorem bracket_central_right (p q : Bool) (c x y : R) (central : ∀ a, c*a = a*c) :
    bracket p q x (c*y) = c * bracket p q x y := by
  have move : x*(c*y) = c*(x*y) := by
    rw [← Semiring.mul_assoc x c, ← central x, Semiring.mul_assoc]
  cases p <;> cases q <;>
    simp [bracket, signed, AddCommGroup.sub_eq_add_neg, move,
      Semiring.left_distrib, Semiring.mul_assoc, Ring.mul_neg]


theorem bracket_neg_left (p q : Bool) (x y : R) :
    bracket p q (-x) y = -bracket p q x y := by
  cases p <;> cases q <;> simp [bracket, signed, Ring.neg_mul, Ring.mul_neg] <;> grind

theorem bracket_neg_right (p q : Bool) (x y : R) :
    bracket p q x (-y) = -bracket p q x y := by
  cases p <;> cases q <;> simp [bracket, signed, Ring.neg_mul, Ring.mul_neg] <;> grind

theorem bracket_sub_left (p q : Bool) (x y z : R) :
    bracket p q (x-y) z = bracket p q x z - bracket p q y z := by
  simp only [AddCommGroup.sub_eq_add_neg, bracket_add_left, bracket_neg_left]

theorem bracket_sub_right (p q : Bool) (x y z : R) :
    bracket p q x (y-z) = bracket p q x y - bracket p q x z := by
  simp only [AddCommGroup.sub_eq_add_neg, bracket_add_right, bracket_neg_right]


theorem bracket_superantisymm (p q : Bool) (x y : R) :
    bracket p q x y = signed (!(p && q)) (bracket q p y x) := by
  cases p <;> cases q <;> simp [bracket, signed] <;> grind

theorem bracket_superJacobi (p q r : Bool) (x y z : R) :
    bracket p (xor q r) x (bracket q r y z) =
      bracket (xor p q) r (bracket p q x y) z +
        signed (p && q) (bracket q (xor p r) y (bracket p r x z)) := by
  cases p <;> cases q <;> cases r <;>
    simp [bracket, signed, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib,
      Semiring.left_distrib, Semiring.mul_assoc] <;> grind


private theorem add_sub_left (s t : R) : (s+t)-s = t :=
  (congrArg (fun x => x-s) (Semiring.add_comm s t)).trans AddCommGroup.add_sub_cancel


end RingIdentities

section MatrixWords

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

abbrev wordParity (w : List (Root m n)) : Bool := PBWDeletion.wordParity rootParity w

omit [IsCharP K 0] in
private theorem below_signed (p : Bool) (d : Nat) (x : Enveloping K m n)
    (hx : Below true d x) : Below true d (signed p x) := by
  cases p
  · exact hx
  · exact below_neg true d hx

omit [IsCharP K 0] in
theorem generator_bracket (a b : Root m n) :
    bracket (rootParity a) (rootParity b) (unit (K := K) true a) (unit true b) =
      mk (S := envelopingRelations m n) (bracketOfUnits m n a b) := by
  have relation := defining_relation (envelopingRelations (K := K) m n) a b
  change unit (K := K) true a * unit true b =
    signed (rootParity a && rootParity b) (unit true b * unit true a) +
      mk (S := envelopingRelations m n) (bracketOfUnits m n a b) at relation
  have cancel := congrArg (fun x : Enveloping K m n =>
    x - signed (rootParity a && rootParity b) (unit true b * unit true a)) relation
  exact cancel.trans (add_sub_left _ _)

/-- Two matrix generators have supercommutator of degree at most one. -/
theorem generator_bracket_below (a b : Root m n) :
    Below true 2 (bracket (rootParity a) (rootParity b)
      (unit (K := K) true a) (unit true b)) := by
  rw [generator_bracket]
  have span := expression_spans (K := K) true (bracketOfUnits m n a b)
  have bound : expressionDegree (bracketOfUnits (K := K) m n a b) ≤ 1 := by
    unfold bracketOfUnits TensorPresentation.signed
    by_cases h₁ : a.2 = b.1 <;> by_cases h₂ : b.2 = a.1 <;>
      by_cases h₃ : rootParity a && rootParity b <;>
      simp [expressionDegree, h₁, h₂, h₃]
  exact span.mono bound

theorem generator_word_bracket_below (a : Root m n) (v : List (Root m n)) :
    Below true (1+v.length)
      (bracket (rootParity a) (wordParity v) (unit (K := K) true a) (wordValue true v)) := by
  induction v with
  | nil =>
    change Below true 1 (bracket (rootParity a) false (unit (K := K) true a) 1)
    rw [bracket_one_right]
    exact below_zero true _
  | cons b tail ih =>
    change Below true (1+(b::tail).length)
      (bracket (rootParity a) (xor (rootParity b) (wordParity tail))
        (unit (K := K) true a) (unit true b * wordValue true tail))
    rw [bracket_product_right]
    have first := below_mul_span true (generator_bracket_below (K := K) a b)
      (word_spans (K := K) true tail tail.length (Nat.le_refl _))
    have second := span_mul_below true
      (expression_spans (K := K) true (Expr.generator b)) ih
    change Below true (1+(1+tail.length))
      (unit (K := K) true b *
        bracket (rootParity a) (wordParity tail) (unit true a) (wordValue true tail)) at second
    have length₁ : 2+tail.length = 1+(b::tail).length := by simp; omega
    have length₂ : 1+(1+tail.length) = 1+(b::tail).length := by simp [Nat.add_comm]
    rw [length₁] at first
    rw [length₂] at second
    exact below_add true _ first (below_signed _ _ _ second)

/-- The product of two words commutes with the Koszul sign on the
associated graded piece of total degree `u.length + v.length`. -/
theorem word_commutator_below (u v : List (Root m n)) :
    Below true (u.length+v.length)
      (bracket (wordParity u) (wordParity v)
        (wordValue (K := K) true u) (wordValue true v)) := by
  induction u with
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    change Below true v.length (bracket false (wordParity v) 1 (wordValue (K := K) true v))
    rw [bracket_one_left]
    exact below_zero true _
  | cons a tail ih =>
    change Below true ((a::tail).length+v.length)
      (bracket (xor (rootParity a) (wordParity tail)) (wordParity v)
        (unit (K := K) true a * wordValue true tail) (wordValue true v))
    rw [bracket_product_left]
    have first := span_mul_below true
      (expression_spans (K := K) true (Expr.generator a)) ih
    change Below true (1+(tail.length+v.length))
      (unit (K := K) true a *
        bracket (wordParity tail) (wordParity v) (wordValue true tail) (wordValue true v)) at first
    have signedBracket := below_signed (wordParity tail && wordParity v) (1+v.length) _
      (generator_word_bracket_below (K := K) a v)
    have second := below_mul_span true signedBracket
      (word_spans (K := K) true tail tail.length (Nat.le_refl _))
    have e₁ : 1+(tail.length+v.length) = (a::tail).length+v.length := by simp; omega
    have e₂ : 1+v.length+tail.length = (a::tail).length+v.length := by simp; omega
    rw [e₁] at first
    rw [e₂] at second
    exact below_add true _ first second

omit [IsCharP K 0] in
theorem below_mono {d e : Nat} {x : MatAlgebra K m n true} (h : d ≤ e)
    (hx : Below true d x) : Below true e x := by
  cases d with
  | zero =>
    change x = 0 at hx
    rw [hx]
    exact below_zero true _
  | succ d =>
    cases e with
    | zero => omega
    | succ e => exact hx.mono (by omega)

private theorem word_combination_commutator_below (p q : Bool) (d e : Nat)
    (w : List (Root m n)) (wp : wordParity w = p) (len : w.length ≤ d)
    (ys : List (K × RootWord m n))
    (yInfo : ∀ t ∈ ys, t.2.val.length ≤ e ∧ wordParity t.2.val = q) :
    Below true (d+e) (bracket p q (wordValue true w) (combination true ys)) := by
  induction ys with
  | nil =>
    change Below true (d+e) (bracket p q (wordValue true w) 0)
    rw [bracket_zero_right]
    exact below_zero true _
  | cons y ys ih =>
    simp only [combination, List.map_cons, List.sum_cons]
    rw [bracket_add_right, bracket_central_right _ _ _ _ _ (coeff_central _ _)]
    have hy := yInfo y (by simp)
    have hword := word_commutator_below (K := K) w y.2.val
    rw [wp, hy.2] at hword
    apply below_add true _
    · apply below_scale true _
      exact below_mono (Nat.add_le_add len hy.1) hword
    · exact ih (fun t ht => yInfo t (by simp [ht]))

/-- Any homogeneous combinations of bounded-length words have a
supercommutator strictly below the sum of their length bounds. -/
theorem combination_commutator_below (p q : Bool) (d e : Nat)
    (xs ys : List (K × RootWord m n))
    (xInfo : ∀ t ∈ xs, t.2.val.length ≤ d ∧ wordParity t.2.val = p)
    (yInfo : ∀ t ∈ ys, t.2.val.length ≤ e ∧ wordParity t.2.val = q) :
    Below true (d+e) (bracket p q (combination true xs) (combination true ys)) := by
  induction xs with
  | nil =>
    change Below true (d+e) (bracket p q 0 (combination true ys))
    rw [bracket_zero_left]
    exact below_zero true _
  | cons x xs ih =>
    simp only [combination, List.map_cons, List.sum_cons]
    rw [bracket_add_left, bracket_central_left _ _ _ _ _ (coeff_central _ _)]
    have hx := xInfo x (by simp)
    exact below_add true _ (below_scale true _ _ (word_combination_commutator_below
      p q d e x.2.val hx.2 hx.1 ys yInfo)) (ih fun t ht => xInfo t (by simp [ht]))



private def envelopeWord (w : List (Root m n)) : Enveloping K m n :=
  wordValue true w

private def envelopeCombination (xs : List (K × RootWord m n)) : Enveloping K m n :=
  combination true xs

omit [IsCharP K 0] in
theorem parity_word (w : List (Root m n)) :
    EnvelopingParity.parityAutomorphism (wordValue (K := K) true w) =
      signed (wordParity w) (wordValue true w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    let X : Enveloping K m n := gen a
    let Y : Enveloping K m n := envelopeWord w
    have eigX : EnvelopingParity.parityAutomorphism X = signed (rootParity a) X :=
      EnvelopingParity.parity_gen a
    have eigY : EnvelopingParity.parityAutomorphism Y = signed (wordParity w) Y := ih
    change EnvelopingParity.parityAutomorphism (X*Y) =
      signed (xor (rootParity a) (wordParity w)) (X*Y)
    rw [EnvelopingParity.parity_mul, eigX, eigY]
    cases rootParity a <;> cases wordParity w <;>
      simp [signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]


private def half (K : Type) [Field K] : K := ((1 : K)+1)⁻¹

private theorem half_two : half K * (1+1) = 1 := by
  have twoNonzero : ((1 : K)+1) ≠ 0 := by
    have nonzero := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at nonzero
    intro impossible
    exact (by decide : ¬ (2 % 0 = 0)) (nonzero.1 impossible)
  unfold half
  rw [CommSemiring.mul_comm]
  exact Field.mul_inv_cancel twoNonzero

private theorem half_double (x : Enveloping K m n) : coeff (half K) * (x+x) = x := by
  have distribute : (coeff (1+1 : K) : Enveloping K m n) * x = x+x := by
    rw [coeff_add, coeff_one, Semiring.right_distrib, Semiring.one_mul]
  rw [← distribute, ← Semiring.mul_assoc, ← coeff_mul, half_two, coeff_one, Semiring.one_mul]

private def project (p : Bool) (x : Enveloping K m n) : Enveloping K m n :=
  coeff (half K) * (x + signed p (EnvelopingParity.parityAutomorphism x))

omit [IsCharP K 0] in
private theorem project_add (p : Bool) (x y : Enveloping K m n) :
    project p (x+y) = project p x + project p y := by
  unfold project
  rw [EnvelopingParity.parity_add]
  cases p <;> simp [signed, Semiring.left_distrib] <;> grind

private theorem project_of_eigen (p q : Bool) (x : Enveloping K m n)
    (eig : EnvelopingParity.parityAutomorphism x = signed q x) :
    project p x = if q = p then x else 0 := by
  rw [project, eig]
  cases p <;> cases q <;>
    simp [signed, AddCommGroup.neg_neg, AddCommGroup.add_neg_cancel, Semiring.mul_zero,
      half_double]


omit [IsCharP K 0] in
private theorem parity_scaled_word (c : K) (w : List (Root m n)) :
    EnvelopingParity.parityAutomorphism
      (coeff c * envelopeWord (K := K) w) =
    signed (wordParity w) (coeff c * envelopeWord w) := by
  have hw : EnvelopingParity.parityAutomorphism (envelopeWord (K := K) w) =
    signed (wordParity w) (envelopeWord w) := parity_word w
  rw [EnvelopingParity.parity_mul, EnvelopingParity.parity_coeff, hw]
  cases wordParity w <;> simp [signed, Ring.mul_neg]

omit [IsCharP K 0] in
private theorem envelope_combination_cons (x : K × RootWord m n)
    (xs : List (K × RootWord m n)) :
    envelopeCombination (x::xs) = coeff x.1 * envelopeWord x.2.val + envelopeCombination xs := rfl

private theorem project_combination (p : Bool) (xs : List (K × RootWord m n)) :
    project p (envelopeCombination xs) =
      envelopeCombination (xs.filter fun t => decide (wordParity t.2.val = p)) := by
  induction xs with
  | nil =>
    have zeroEigen : EnvelopingParity.parityAutomorphism (0 : Enveloping K m n) = signed p 0 := by
      change EnvelopingParity.parityAutomorphism (coeff (0 : K) : Enveloping K m n) = _
      rw [EnvelopingParity.parity_coeff]
      cases p <;> simp [signed, AddCommGroup.neg_zero]
    exact (project_of_eigen p p _ zeroEigen).trans (ite_eq_left rfl)
  | cons x xs ih =>
    rw [envelope_combination_cons, project_add,
      project_of_eigen p (wordParity x.2.val) _ (parity_scaled_word x.1 x.2.val), ih]
    by_cases h : wordParity x.2.val = p
    · simp [h, envelope_combination_cons]
    · simp [h, AddCommMonoid.zero_add]


/-- Homogeneous elements of the actual enveloping algebra admit
homogeneous PBW representatives without changing the length bound. -/
theorem homogeneous_span_combination (p : Bool) {d : Nat} {x : Enveloping K m n}
    (hx : Span true d x) (eig : EnvelopingParity.parityAutomorphism x = signed p x) :
    ∃ xs : List (K × RootWord m n),
      (∀ t ∈ xs, t.2.val.length ≤ d ∧ wordParity t.2.val = p) ∧ combination true xs = x := by
  obtain ⟨xs, supported, value⟩ := (span_iff_combination true d x).1 hx
  refine ⟨xs.filter (fun t => decide (wordParity t.2.val = p)), ?_, ?_⟩
  · intro t ht
    have hm := List.mem_filter.1 ht
    exact ⟨supported t hm.1, of_decide_eq_true hm.2⟩
  · change envelopeCombination (xs.filter (fun t => decide (wordParity t.2.val = p))) = x
    have hv : envelopeCombination xs = x := value
    calc
      _ = project p (envelopeCombination xs) := (project_combination p xs).symm
      _ = project p x := congrArg (project p) hv
      _ = x := (project_of_eigen p p x eig).trans (ite_eq_left rfl)

theorem span_commutator_below (p q : Bool) {d e : Nat} {x y : Enveloping K m n}
    (hx : Span true d x) (hy : Span true e y)
    (px : EnvelopingParity.parityAutomorphism x = signed p x)
    (py : EnvelopingParity.parityAutomorphism y = signed q y) :
    Below true (d+e) (bracket p q x y) := by
  obtain ⟨xs, xsInfo, rfl⟩ := homogeneous_span_combination p hx px
  obtain ⟨ys, ysInfo, rfl⟩ := homogeneous_span_combination q hy py
  exact combination_commutator_below p q d e xs ys xsInfo ysInfo


omit [IsCharP K 0] in
theorem parity_signed (p : Bool) (x : Enveloping K m n) :
    EnvelopingParity.parityAutomorphism (signed p x) =
      signed p (EnvelopingParity.parityAutomorphism x) := by
  cases p
  · rfl
  · exact EnvelopingParity.parity_neg x

omit [IsCharP K 0] in
theorem parity_sub (x y : Enveloping K m n) :
    EnvelopingParity.parityAutomorphism (x-y) =
      EnvelopingParity.parityAutomorphism x - EnvelopingParity.parityAutomorphism y := by
  simp only [AddCommGroup.sub_eq_add_neg, EnvelopingParity.parity_add, EnvelopingParity.parity_neg]

omit [IsCharP K 0] in
theorem bracket_parity (p q : Bool) (x y : Enveloping K m n)
    (px : EnvelopingParity.parityAutomorphism x = signed p x)
    (py : EnvelopingParity.parityAutomorphism y = signed q y) :
    EnvelopingParity.parityAutomorphism (bracket p q x y) =
      signed (xor p q) (bracket p q x y) := by
  rw [bracket, parity_sub, EnvelopingParity.parity_mul, parity_signed,
    EnvelopingParity.parity_mul, px, py]
  cases p <;> cases q <;>
    simp [signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg] <;> grind


end MatrixWords
end PBWSupercommutator

#print axioms PBWSupercommutator.bracket_product_left
#print axioms PBWSupercommutator.bracket_product_right
#print axioms PBWSupercommutator.generator_bracket
#print axioms PBWSupercommutator.word_commutator_below

#print axioms PBWSupercommutator.combination_commutator_below

#print axioms PBWSupercommutator.homogeneous_span_combination
#print axioms PBWSupercommutator.span_commutator_below

#print axioms PBWSupercommutator.bracket_sub_left
#print axioms PBWSupercommutator.bracket_sub_right
#print axioms PBWSupercommutator.bracket_parity

#print axioms PBWSupercommutator.bracket_superantisymm
#print axioms PBWSupercommutator.bracket_superJacobi
