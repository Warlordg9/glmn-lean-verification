import RectangleTensorTransport
import PlanarPairing

/-! Top exterior coefficient of the fourfold product, written as the
coordinate determinant. This connects the rank certificates to the
actual algebra multiplication without assuming an exterior-power API. -/

namespace RectangleAlternant
open Lean.Grind
open RectangleCoordinateAlgebra RectangleTensorTransport RectangularPairing22
attribute [local instance] Ring.intCast

variable {R : Type} [CommRing R]

def coordinate (z : Rectangle R) : Nat → R
  | 0 => z.value.value
  | 1 => z.tangent.value
  | 2 => z.value.tangent
  | 3 => z.tangent.tangent
  | _ => 0

theorem coordinate_zero (i : Nat) : coordinate (0 : Rectangle R) i = 0 := by
  unfold coordinate
  split <;> rfl

def integerCoordinate (label i : Nat) : Int := if label = i then 1 else 0

theorem coordinate_basis (label i : Nat) (hl : label < 4) (hi : i < 4) :
    coordinate (basis (R := R) label) i = Int.cast (integerCoordinate label i) := by
  have hl' : label = 0 ∨ label = 1 ∨ label = 2 ∨ label = 3 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hl' with rfl | rfl | rfl | rfl <;>
    rcases hi' with rfl | rfl | rfl | rfl <;>
    simp [coordinate, basis, integerCoordinate, x, y, DualNumbers.constant,
      DualNumbers.infinitesimal, Ring.intCast_one, Ring.intCast_zero,
      Semiring.mul_one, Semiring.mul_zero,
      AddCommMonoid.zero_add, Semiring.add_zero]

def positions : List (List (Fin 4)) := PlanarPairing.permutationWords (List.finRange 4)

def index (q : List (Fin 4)) (i : Nat) : Nat := (q.getD i 0).val

theorem index_bound (q : List (Fin 4)) (i : Nat) : index q i < 4 := (q.getD i 0).isLt

def sign (q : List (Fin 4)) : Int := PlanarPairing.wordSign (q.map Fin.val)

/-- Ordinary Leibniz determinant of the four coordinate rows, with
the basis ordered as 1,Y,X,XY. -/
def orientedTop (a b c d : Rectangle R) : R :=
  (positions.map (fun q => Int.cast (sign q) * coordinate a (index q 0) *
    coordinate b (index q 1) * coordinate c (index q 2) * coordinate d (index q 3))).sum

def integerTop (a b c d : Nat) : Int :=
  (positions.map (fun q => sign q * integerCoordinate a (index q 0) *
    integerCoordinate b (index q 1) * integerCoordinate c (index q 2) *
    integerCoordinate d (index q 3))).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem all_basis_alt_verified :
    (List.range 4).all (fun a => (List.range 4).all (fun b =>
      (List.range 4).all (fun c => (List.range 4).all (fun d =>
        integerTop a b c d == topAlt (a,b,c,d))))) = true := by decide

theorem integerTop_correct (a b c d : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    integerTop a b c d = topAlt (a,b,c,d) := by
  have h₁ := List.all_eq_true.mp all_basis_alt_verified a (List.mem_range.mpr ha)
  have h₂ := List.all_eq_true.mp h₁ b (List.mem_range.mpr hb)
  have h₃ := List.all_eq_true.mp h₂ c (List.mem_range.mpr hc)
  exact beq_iff_eq.mp (List.all_eq_true.mp h₃ d (List.mem_range.mpr hd))

private theorem cast_mapped_sum {I : Type} (l : List I) (f : I → Int) :
    (Int.cast (R := R) (l.map f).sum) = (l.map fun a => Int.cast (R := R) (f a)).sum := by
  induction l with
  | nil => exact Ring.intCast_zero
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Ring.intCast_add, ih]

theorem orientedTop_basis (a b c d : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    orientedTop (basis (R := R) a) (basis b) (basis c) (basis d) =
      Int.cast (topAlt (a,b,c,d)) := by
  rw [← integerTop_correct a b c d ha hb hc hd]
  unfold orientedTop integerTop
  rw [cast_mapped_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  simp only [coordinate_basis _ _ ha (index_bound _ _), coordinate_basis _ _ hb (index_bound _ _),
    coordinate_basis _ _ hc (index_bound _ _), coordinate_basis _ _ hd (index_bound _ _),
    Ring.intCast_mul]

private theorem sum_zero_terms {I : Type} (l : List I) (f : I → R) (zero : ∀ i, f i = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, zero a, ih, Semiring.add_zero]

@[simp] theorem orientedTop_zero₁ (b c d : Rectangle R) : orientedTop 0 b c d = 0 := by
  apply sum_zero_terms
  intro q
  simp only [coordinate_zero, Semiring.mul_zero, Semiring.zero_mul]

@[simp] theorem orientedTop_zero₂ (a c d : Rectangle R) : orientedTop a 0 c d = 0 := by
  apply sum_zero_terms
  intro q
  simp only [coordinate_zero, Semiring.mul_zero, Semiring.zero_mul]

@[simp] theorem orientedTop_zero₃ (a b d : Rectangle R) : orientedTop a b 0 d = 0 := by
  apply sum_zero_terms
  intro q
  simp only [coordinate_zero, Semiring.mul_zero, Semiring.zero_mul]

@[simp] theorem orientedTop_zero₄ (a b c : Rectangle R) : orientedTop a b c 0 = 0 := by
  apply sum_zero_terms
  intro q
  simp only [coordinate_zero, Semiring.mul_zero]

private theorem labelProductBound (a b out : Nat) (ha : a < 4) (hb : b < 4)
    (result : multiplyLabels a b = some out) : out < 4 := by
  have qa : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have qb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases qa with rfl | rfl | rfl | rfl <;>
    rcases qb with rfl | rfl | rfl | rfl <;>
    simp [multiplyLabels, Option.some.injEq] at result <;> omega

def topOfOptions (a b c d : Option Nat) : Int :=
  match a, b, c, d with
  | some a', some b', some c', some d' => topAlt (a', b', c', d')
  | _, _, _, _ => 0

theorem orientedTop_options (a b c d : Option Nat)
    (ha : ∀ u, a = some u → u < 4) (hb : ∀ u, b = some u → u < 4)
    (hc : ∀ u, c = some u → u < 4) (hd : ∀ u, d = some u → u < 4) :
    orientedTop (interpretLabel (R := R) a) (interpretLabel b) (interpretLabel c) (interpretLabel d) =
      Int.cast (topOfOptions a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [topOfOptions, interpretLabel, orientedTop_zero₁, orientedTop_zero₂, orientedTop_zero₃,
      orientedTop_zero₄, Ring.intCast_zero]
  apply orientedTop_basis _ _ _ _ (ha _ rfl) (hb _ rfl) (hc _ rfl) (hd _ rfl)

/-- The sign matrix entries are literally the coordinate determinant
of four products in the rectangle algebra, in the chosen basis. -/
theorem pairing_on_rectangle_monomials (row col : Nat) :
    orientedTop (basis (R := R) (digit row 3) * basis (digit col 3))
      (basis (digit row 2) * basis (digit col 2))
      (basis (digit row 1) * basis (digit col 1))
      (basis (digit row 0) * basis (digit col 0)) = Int.cast (tensorAlt row col) := by
  rw [product_in_rectangle, product_in_rectangle, product_in_rectangle, product_in_rectangle]
  let a := multiplyLabels (digit row 3) (digit col 3)
  let b := multiplyLabels (digit row 2) (digit col 2)
  let c := multiplyLabels (digit row 1) (digit col 1)
  let d := multiplyLabels (digit row 0) (digit col 0)
  have bound (i : Nat) (q : Nat) (e : multiplyLabels (digit row i) (digit col i) = some q) :
      q < 4 := labelProductBound _ _ _ (digit_bound _ _) (digit_bound _ _) e
  change orientedTop (interpretLabel a) (interpretLabel b) (interpretLabel c) (interpretLabel d) = _
  rw [orientedTop_options a b c d (bound 3) (bound 2) (bound 1) (bound 0)]
  congr 1
  change _ = (match (do
    let a' ← a
    let b' ← b
    let c' ← c
    let d' ← d
    pure (a',b',c',d')) with
    | none => 0
    | some w => topAlt w)
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end RectangleAlternant

#print axioms RectangleAlternant.coordinate_basis
#print axioms RectangleAlternant.integerTop_correct
#print axioms RectangleAlternant.orientedTop_basis
#print axioms RectangleAlternant.orientedTop_options
#print axioms RectangleAlternant.pairing_on_rectangle_monomials
