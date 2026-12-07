import SymmetricPBWBasis

/-! The PBW filtration on the two matrix presentations and evaluation
of the constant term at the augmentation of the enveloping algebra. -/
namespace PBWFiltration

open Lean.Grind TensorPresentation MatrixPBWSpanning
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}

abbrev RootWord (m n : Nat) := SymmetricPBWBasis.RootWord m n

abbrev Span (q : Bool) (d : Nat) (x : MatAlgebra K m n q) : Prop :=
  PBWSpanning.InOrderedSpan (scalarImage q) (unit q) position rootParity d x

def wordValue (q : Bool) (w : List (Root m n)) : MatAlgebra K m n q :=
  PBWSpanning.wordValue (unit q) w

def combination (q : Bool) (xs : List (K × RootWord m n)) : MatAlgebra K m n q :=
  (xs.map (fun (c, w) => coeff c * wordValue q w.val)).sum

theorem combination_append (q : Bool) (xs ys : List (K × RootWord m n)) :
    combination q (xs ++ ys) = combination q xs + combination q ys := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, combination, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, AddCommMonoid.add_assoc]

theorem combination_scale (q : Bool) (c : K) (xs : List (K × RootWord m n)) :
    combination q (xs.map (fun x => (c*x.1, x.2))) = coeff c * combination q xs := by
  induction xs with
  | nil => exact (Semiring.mul_zero _).symm
  | cons x xs ih =>
    simp only [List.map_cons, combination, List.sum_cons] at ih ⊢
    rw [ih, coeff_mul, Semiring.left_distrib, Semiring.mul_assoc]

theorem combination_neg (q : Bool) (xs : List (K × RootWord m n)) :
    combination q (xs.map (fun x => (-x.1, x.2))) = -combination q xs := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons x xs ih =>
    simp only [List.map_cons, combination, List.sum_cons] at ih ⊢
    rw [ih, coeff_neg, Ring.neg_mul, AddCommGroup.neg_add]

theorem span_iff_combination (q : Bool) (d : Nat) (x : MatAlgebra K m n q) :
    Span q d x ↔ ∃ xs : List (K × RootWord m n),
      (∀ t ∈ xs, t.2.val.length ≤ d) ∧ combination q xs = x := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨[], by simp, rfl⟩
    | word w hw ordered =>
      refine ⟨[(1, ⟨w, ordered⟩)], by simpa, ?_⟩
      simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        coeff_one, Semiring.one_mul, AddCommMonoid.add_zero, wordValue]
    | add _ _ ihu ihv =>
      obtain ⟨xs, hx, ex⟩ := ihu
      obtain ⟨ys, hy, ey⟩ := ihv
      exact ⟨xs ++ ys, fun t ht => (List.mem_append.1 ht).elim (hx t) (hy t),
        (combination_append q xs ys).trans (by rw [ex, ey])⟩
    | neg _ ih =>
      obtain ⟨xs, hx, ex⟩ := ih
      refine ⟨xs.map (fun x => (-x.1, x.2)), ?_, (combination_neg q xs).trans (congrArg Neg.neg ex)⟩
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact hx u hu
    | smul hc _ ih =>
      obtain ⟨c, rfl⟩ := hc
      obtain ⟨xs, hx, ex⟩ := ih
      refine ⟨xs.map (fun x => (c*x.1, x.2)), ?_,
        (combination_scale q c xs).trans (congrArg (coeff c * ·) ex)⟩
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact hx u hu
  · rintro ⟨xs, hxs, rfl⟩
    induction xs with
    | nil => exact .zero
    | cons x xs ih =>
      exact .add (.smul ⟨x.1, rfl⟩ (.word _ (hxs x (by simp)) x.2.property))
        (ih fun t ht => hxs t (by simp [ht]))

def Below (q : Bool) : Nat → MatAlgebra K m n q → Prop
  | 0, x => x = 0
  | d+1, x => Span q d x

theorem below_zero (q : Bool) (d : Nat) :
    Below (K := K) (m := m) (n := n) q d 0 := by
  cases d
  · rfl
  · exact .zero

theorem below_add (q : Bool) (d : Nat) {x y : MatAlgebra K m n q} (hx : Below q d x)
    (hy : Below q d y) : Below q d (x+y) := by
  cases d with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    simpa [Below, hx, hy] using (AddCommMonoid.zero_add (0 : MatAlgebra K m n q))
  | succ d => exact .add hx hy

theorem below_neg (q : Bool) (d : Nat) {x : MatAlgebra K m n q} (hx : Below q d x) :
    Below q d (-x) := by
  cases d with
  | zero =>
    change x = 0 at hx
    simpa [Below, hx] using (AddCommGroup.neg_zero (M := MatAlgebra K m n q))
  | succ d => exact .neg hx

theorem below_scale (q : Bool) (d : Nat) (c : K) {x : MatAlgebra K m n q} (hx : Below q d x) :
    Below q d (coeff c * x) := by
  cases d with
  | zero =>
    change x = 0 at hx
    simp [Below, hx, Semiring.mul_zero]
  | succ d => exact .smul ⟨c, rfl⟩ hx

theorem below_iff_combination (q : Bool) (d : Nat) (x : MatAlgebra K m n q) :
    Below q d x ↔ ∃ xs : List (K × RootWord m n),
      (∀ t ∈ xs, t.2.val.length < d) ∧ combination q xs = x := by
  cases d with
  | zero =>
    constructor
    · intro h
      exact ⟨[], by simp, h.symm⟩
    · rintro ⟨xs, hxs, rfl⟩
      cases xs with
      | nil => rfl
      | cons x xs => exact (Nat.not_lt_zero _ (hxs x (by simp))).elim
  | succ d =>
    exact (span_iff_combination q d x).trans (by
      simp only [Nat.lt_succ_iff])

variable [IsCharP K 0]

theorem span_mul (q : Bool) {d e : Nat} {x y : MatAlgebra K m n q}
    (hx : Span q d x) (hy : Span q e y) : Span q (d+e) (x*y) :=
  PBWSpanning.ordered_span_mul
    (fun _ ⟨a, e⟩ z => e ▸ coeff_central _ a z) hx hy
    (fun w h => word_spans q w _ h)

theorem below_mul_span (q : Bool) {d e : Nat} {x y : MatAlgebra K m n q}
    (hx : Below q d x) (hy : Span q e y) : Below q (d+e) (x*y) := by
  cases d with
  | zero =>
    change x = 0 at hx
    rw [hx, Semiring.zero_mul]
    exact below_zero q _
  | succ d =>
    have h : d+1+e = d+e+1 := by omega
    rw [h]
    exact span_mul q hx hy

theorem span_mul_below (q : Bool) {d e : Nat} {x y : MatAlgebra K m n q}
    (hx : Span q d x) (hy : Below q e y) : Below q (d+e) (x*y) := by
  cases e with
  | zero =>
    change y = 0 at hy
    rw [hy, Semiring.mul_zero]
    exact below_zero q _
  | succ e => exact span_mul q hx hy

end PBWFiltration

namespace EnvelopingAugmentation

open Lean.Grind TensorPresentation

variable {K : Type} [CommRing K] {m n : Nat}

def model (K : Type) [CommRing K] (m n : Nat) :
    Model (envelopingRelations (K := K) m n) K where
  c := id
  g := fun _ => 0
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_mul := fun _ _ => rfl
  central := CommSemiring.mul_comm
  equations a b := by
    by_cases h₁ : a.2 = b.1 <;> by_cases h₂ : b.2 = a.1 <;>
      by_cases hs : rootParity a && rootParity b <;>
      simp [envelopingRelations, bracketOfUnits, TensorPresentation.signed,
        h₁, h₂, hs, evaluate, Semiring.zero_mul, AddCommGroup.neg_zero,
        AddCommMonoid.zero_add]

def augmentation (x : Enveloping K m n) : K := realize _ (model K m n) x

theorem augmentation_zero : augmentation (0 : Enveloping K m n) = 0 := rfl
theorem augmentation_one : augmentation (1 : Enveloping K m n) = 1 := rfl

theorem augmentation_add (x y : Enveloping K m n) :
    augmentation (x+y) = augmentation x + augmentation y :=
  realize_add _ _ x y

theorem augmentation_mul (x y : Enveloping K m n) :
    augmentation (x*y) = augmentation x * augmentation y :=
  realize_mul _ _ x y

theorem augmentation_coeff (c : K) :
    augmentation (m := m) (n := n) (coeff c) = c := rfl

theorem augmentation_gen (a : Root m n) :
    augmentation (K := K) (gen (S := envelopingRelations m n) a) = 0 := rfl

theorem augmentation_word (w : List (Root m n)) :
    augmentation (K := K) (PBWSpanning.wordValue (gen (S := envelopingRelations m n)) w) =
      if w.isEmpty then 1 else 0 := by
  cases w with
  | nil => rfl
  | cons a rest =>
    simp only [PBWSpanning.wordValue, augmentation_mul, augmentation_gen, Semiring.zero_mul,
      List.isEmpty_cons, Bool.false_eq_true, ite_false]

end EnvelopingAugmentation

#print axioms PBWFiltration.span_iff_combination
#print axioms PBWFiltration.below_iff_combination
#print axioms PBWFiltration.below_mul_span
#print axioms PBWFiltration.span_mul_below
#print axioms EnvelopingAugmentation.augmentation_word
