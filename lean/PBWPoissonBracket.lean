import PBWSupercommutator
import PBWGradedPieces

/-!
The degree -1 bracket on homogeneous PBW symbols of the actual
matrix enveloping algebra. Its independence of representatives follows
from the strict degree bound for the supercommutator.
-/
namespace PBWPoissonBracket

open Lean.Grind TensorPresentation PBWFiltration PBWSupercommutator

section AdditiveIdentities

variable {R : Type} [Ring R]

private theorem signed_sub (p : Bool) (x y : R) :
    PBWSupercommutator.signed p (x-y) = PBWSupercommutator.signed p x - PBWSupercommutator.signed p y := by
  cases p <;> simp [PBWSupercommutator.signed] <;> grind

private theorem bracket_difference (p q : Bool) (x y x' y' : R) :
    bracket p q x y - bracket p q x' y' =
      bracket p q (x-x') y + bracket p q x' (y-y') := by
  rw [bracket_sub_left, bracket_sub_right]
  grind

end AdditiveIdentities

section MatrixBracket

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

private abbrev U := Enveloping K m n

abbrev Homogeneous (p : Bool) (x : U (K := K) (m := m) (n := n)) : Prop :=
  EnvelopingParity.parityAutomorphism x = PBWSupercommutator.signed p x

omit [IsCharP K 0] in
theorem homogeneous_sub {p : Bool} {x y : U (K := K) (m := m) (n := n)}
    (hx : Homogeneous p x) (hy : Homogeneous p y) : Homogeneous p (x-y) := by
  unfold Homogeneous at *
  rw [parity_sub, hx, hy, signed_sub]

/-- Bracketing with a change of the first representative lowers
degree one more time. The degree-zero case is equality in the algebra. -/
theorem bracket_below_left (p q : Bool) {d e : Nat} {x y : U (K := K) (m := m) (n := n)}
    (hx : Below true d x) (hy : Span true e y)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    Below true (d+e-1) (bracket p q x y) := by
  cases d with
  | zero =>
    change x = 0 at hx
    change Below true (0+e-1) (bracket (R := U (K := K) (m := m) (n := n)) p q x y)
    rw [hx, bracket_zero_left]
    exact below_zero true _
  | succ d =>
    have bound := span_commutator_below p q hx hy px py
    have ed : (d+1)+e-1 = d+e := by omega
    rwa [ed]

theorem bracket_below_right (p q : Bool) {d e : Nat} {x y : U (K := K) (m := m) (n := n)}
    (hx : Span true d x) (hy : Below true e y)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    Below true (d+e-1) (bracket p q x y) := by
  cases e with
  | zero =>
    change y = 0 at hy
    change Below true (d+0-1) (bracket (R := U (K := K) (m := m) (n := n)) p q x y)
    rw [hy, bracket_zero_right]
    exact below_zero true _
  | succ e =>
    have bound := span_commutator_below p q hx hy px py
    have ed : d+(e+1)-1 = d+e := by omega
    rwa [ed]

structure Representative (p : Bool) (d : Nat) where
  value : U (K := K) (m := m) (n := n)
  bounded : Span true d value
  homogeneous : Homogeneous p value

def representativeSame (p : Bool) (d : Nat)
    (x y : Representative (K := K) (m := m) (n := n) p d) : Prop :=
  Below true d (x.value-y.value)

def asBounded {p : Bool} {d : Nat}
    (x : Representative (K := K) (m := m) (n := n) p d) :
    PBWGradedPieces.Bounded (K := K) (m := m) (n := n) true d :=
  ⟨x.value, x.bounded⟩

omit [IsCharP K 0] in
def homogeneousSetoid (p : Bool) (d : Nat) :
    Setoid (Representative (K := K) (m := m) (n := n) p d) where
  r := representativeSame p d
  iseqv := ⟨(fun x => PBWGradedPieces.same_refl true d (asBounded x)),
    (fun {x y} h => PBWGradedPieces.same_symm true d (x := asBounded x) (y := asBounded y) h),
    (fun {x y z} a b => PBWGradedPieces.same_trans true d (x := asBounded x)
      (y := asBounded y) (z := asBounded z) a b)⟩

abbrev Piece (p : Bool) (d : Nat) :=
  Quotient (homogeneousSetoid (K := K) (m := m) (n := n) p d)

omit [IsCharP K 0] in
def symbol {p : Bool} {d : Nat}
    (x : Representative (K := K) (m := m) (n := n) p d) : Piece (K := K) (m := m) (n := n) p d :=
  Quotient.mk _ x

omit [IsCharP K 0] in
private theorem previous_span {d : Nat} {x : U (K := K) (m := m) (n := n)}
    (h : Below true d x) : Span true (d-1) x := by
  cases d with
  | zero =>
    change x = 0 at h
    rw [h]
    exact .zero
  | succ d => exact h

def bracketRepresentative {p q : Bool} {d e : Nat}
    (x : Representative (K := K) (m := m) (n := n) p d)
    (y : Representative (K := K) (m := m) (n := n) q e) :
    Representative (K := K) (m := m) (n := n) (xor p q) (d+e-1) where
  value := bracket p q x.value y.value
  bounded := previous_span (span_commutator_below p q
    x.bounded y.bounded x.homogeneous y.homogeneous)
  homogeneous := bracket_parity p q x.value y.value x.homogeneous y.homogeneous

/-- Independence of the homogeneous filtered representatives. -/
theorem bracket_respects {p q : Bool} {d e : Nat}
    {x x' : Representative (K := K) (m := m) (n := n) p d}
    {y y' : Representative (K := K) (m := m) (n := n) q e}
    (hx : representativeSame p d x x') (hy : representativeSame q e y y') :
    representativeSame (xor p q) (d+e-1)
      (bracketRepresentative x y) (bracketRepresentative x' y') := by
  change Below true (d+e-1) (bracket p q x.value y.value - bracket p q x'.value y'.value)
  rw [bracket_difference]
  exact below_add true _ (bracket_below_left p q hx y.bounded
    (homogeneous_sub x.homogeneous x'.homogeneous) y.homogeneous)
    (bracket_below_right p q x'.bounded hy x'.homogeneous
      (homogeneous_sub y.homogeneous y'.homogeneous))

/-- The supercommutator induces a bracket of degree -1 on homogeneous
symbols of the PBW filtration. -/
def poissonBracket {p q : Bool} {d e : Nat} :
    Piece (K := K) (m := m) (n := n) p d →
    Piece (K := K) (m := m) (n := n) q e →
    Piece (K := K) (m := m) (n := n) (xor p q) (d+e-1) :=
  Quotient.lift₂ (fun x y => symbol (bracketRepresentative x y)) (by
    intro x y x' y' hx hy
    exact Quotient.sound (bracket_respects hx hy))

theorem poissonBracket_symbols {p q : Bool} {d e : Nat}
    (x : Representative (K := K) (m := m) (n := n) p d)
    (y : Representative (K := K) (m := m) (n := n) q e) :
    poissonBracket (symbol x) (symbol y) = symbol (bracketRepresentative x y) := rfl

omit [IsCharP K 0] in
def forgetParity (p : Bool) (d : Nat) :
    Piece (K := K) (m := m) (n := n) p d → PBWGradedPieces.Piece (K := K) (m := m) (n := n) true d :=
  Quotient.lift (fun x => PBWGradedPieces.symbol true d (asBounded x)) (by
    intro x y h
    exact (PBWGradedPieces.symbol_eq_iff true d _ _).2 h)

omit [IsCharP K 0] in
theorem forgetParity_injective (p : Bool) (d : Nat) :
    Function.Injective (forgetParity (K := K) (m := m) (n := n) p d) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y e
  apply Quotient.sound
  exact (PBWGradedPieces.symbol_eq_iff true d (asBounded x) (asBounded y)).1 e

end MatrixBracket
end PBWPoissonBracket

#print axioms PBWPoissonBracket.bracket_respects
#print axioms PBWPoissonBracket.poissonBracket
#print axioms PBWPoissonBracket.poissonBracket_symbols
#print axioms PBWPoissonBracket.forgetParity_injective
