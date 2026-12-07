import PBWFiltration

/-! Degreewise associated graded of the word filtration. The quotient
relations are defined by the previous stage of the actual filtration. -/
namespace PBWGradedPieces

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}

abbrev Bounded (q : Bool) (d : Nat) := {x : MatAlgebra K m n q // Span q d x}

def Same (q : Bool) (d : Nat) (x y : Bounded (K := K) (m := m) (n := n) q d) : Prop :=
  Below q d (x.val-y.val)

theorem same_refl (q : Bool) (d : Nat) (x : Bounded (K := K) (m := m) (n := n) q d) :
    Same q d x x := by
  simp only [Same, AddCommGroup.sub_self]
  exact below_zero q d

theorem same_symm (q : Bool) (d : Nat) {x y : Bounded (K := K) (m := m) (n := n) q d}
    (h : Same q d x y) : Same q d y x := by
  unfold Same at *
  have h' := below_neg q d h
  have eq : -(x.val-y.val) = y.val-x.val := by grind
  rwa [eq] at h'

theorem same_trans (q : Bool) (d : Nat) {x y z : Bounded (K := K) (m := m) (n := n) q d}
    (xy : Same q d x y) (yz : Same q d y z) : Same q d x z := by
  unfold Same at *
  have h := below_add q d xy yz
  have eq : (x.val-y.val)+(y.val-z.val) = x.val-z.val := by grind
  rwa [eq] at h

def stageSetoid (q : Bool) (d : Nat) : Setoid (Bounded (K := K) (m := m) (n := n) q d) where
  r := Same q d
  iseqv := ⟨same_refl q d, same_symm q d, same_trans q d⟩

abbrev Piece (q : Bool) (d : Nat) := Quotient (stageSetoid (K := K) (m := m) (n := n) q d)

def symbol (q : Bool) (d : Nat) (x : Bounded (K := K) (m := m) (n := n) q d) :
    Piece (K := K) (m := m) (n := n) q d :=
  Quotient.mk _ x

theorem symbol_eq_iff (q : Bool) (d : Nat) (x y : Bounded (K := K) (m := m) (n := n) q d) :
    symbol q d x = symbol q d y ↔ Same q d x y :=
  ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ (stageSetoid q d) x y h⟩

def zero (q : Bool) (d : Nat) : Piece (K := K) (m := m) (n := n) q d :=
  symbol q d ⟨0, .zero⟩

def add (q : Bool) (d : Nat) :
    Piece (K := K) (m := m) (n := n) q d → Piece (K := K) (m := m) (n := n) q d →
      Piece (K := K) (m := m) (n := n) q d :=
  Quotient.lift₂ (fun x y => symbol q d ⟨x.val+y.val, .add x.property y.property⟩) (by
    intro x y u v hx hy
    apply Quotient.sound
    change Below q d (x.val+y.val-(u.val+v.val))
    have eq : x.val+y.val-(u.val+v.val) = (x.val-u.val)+(y.val-v.val) := by grind
    rw [eq]
    exact below_add q d hx hy)

def smul (q : Bool) (d : Nat) (c : K) :
    Piece (K := K) (m := m) (n := n) q d → Piece (K := K) (m := m) (n := n) q d :=
  Quotient.lift (fun x => symbol q d ⟨coeff c * x.val, .smul ⟨c, rfl⟩ x.property⟩) (by
    intro x y h
    apply Quotient.sound
    change Below q d (coeff c * x.val-coeff c * y.val)
    have eq : coeff c * x.val-coeff c * y.val = coeff c * (x.val-y.val) := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
    rw [eq]
    exact below_scale q d c h)

section
variable [IsCharP K 0]

def mul (q : Bool) (d e : Nat) :
    Piece (K := K) (m := m) (n := n) q d → Piece (K := K) (m := m) (n := n) q e →
      Piece (K := K) (m := m) (n := n) q (d+e) :=
  Quotient.lift₂ (fun x y => symbol q (d+e) ⟨x.val*y.val, span_mul q x.property y.property⟩) (by
    intro x y u v hx hy
    apply Quotient.sound
    change Below q (d+e) (x.val*y.val-u.val*v.val)
    have eq : x.val*y.val-u.val*v.val = (x.val-u.val)*y.val+u.val*(y.val-v.val) := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Semiring.left_distrib,
        Ring.neg_mul, Ring.mul_neg]
      grind
    rw [eq]
    exact below_add q (d+e) (below_mul_span q hx y.property) (span_mul_below q u.property hy))

end

def combinationSymbol (q : Bool) (d : Nat) (xs : List (K × RootWord m n))
    (bound : ∀ t ∈ xs, t.2.val.length ≤ d) : Piece (K := K) (m := m) (n := n) q d :=
  symbol q d ⟨combination q xs, (span_iff_combination q d _).2 ⟨xs, bound, rfl⟩⟩

/-- Degree-d symbols are represented by combinations of ordered words of
length exactly d. Lower terms of a spanning expression disappear. -/
theorem symbol_represented (q : Bool) (d : Nat) (x : Piece (K := K) (m := m) (n := n) q d) :
    ∃ (xs : List (K × RootWord m n)) (len : ∀ t ∈ xs, t.2.val.length = d),
      combinationSymbol q d xs (fun t ht => Nat.le_of_eq (len t ht)) = x := by
  refine Quotient.inductionOn x ?_
  intro x
  obtain ⟨xs, bound, eval⟩ := (span_iff_combination q d x.val).1 x.property
  let top := xs.filter fun t => t.2.val.length == d
  let lower := xs.filter fun t => t.2.val.length != d
  have len : ∀ t ∈ top, t.2.val.length = d := fun t ht =>
    beq_iff_eq.mp (List.mem_filter.mp ht).2
  have split : combination q xs = combination q top+combination q lower := by
    unfold top lower
    clear len eval bound x
    induction xs with
    | nil => exact (AddCommMonoid.zero_add _).symm
    | cons t xs ih =>
      by_cases h : t.2.val.length = d
      · simp only [List.filter_cons, h, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
          ite_true, ite_false, combination, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, AddCommMonoid.add_assoc]
      · have hb : (t.2.val.length == d) = false := beq_eq_false_iff_ne.mpr h
        have hn : (t.2.val.length != d) = true := by simp [bne, hb]
        simp only [List.filter_cons, hb, hn, Bool.false_eq_true, ite_true, ite_false,
          combination, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        grind
  have residual : Below q d (combination q lower) := by
    apply (below_iff_combination q d _).2
    refine ⟨lower, ?_, rfl⟩
    intro t ht
    have facts := List.mem_filter.mp ht
    have le := bound t facts.1
    have ne : t.2.val.length ≠ d := bne_iff_ne.mp facts.2
    omega
  refine ⟨top, len, Quotient.sound ?_⟩
  change Below q d (combination q top-x.val)
  rw [← eval, split]
  have eq : combination q top-(combination q top+combination q lower) = -combination q lower := by
    grind
  rw [eq]
  exact below_neg q d residual

end PBWGradedPieces

#print axioms PBWGradedPieces.symbol_eq_iff
#print axioms PBWGradedPieces.mul
#print axioms PBWGradedPieces.symbol_represented
