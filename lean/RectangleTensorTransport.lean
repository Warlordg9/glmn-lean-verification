import RectangleCoordinateAlgebra
import RectangularPairing22

/-! Identification of the integer rank certificates with the actual
basis product in the four-dimensional rectangle algebra. The bit
encoding is proved equivalent to coordinatewise multiplication; the
top coefficient is the oriented sign on the four distinct labels. -/

namespace RectangleTensorTransport
open Lean.Grind
open RectangleCoordinateAlgebra
open RectangularPairing22
attribute [local instance] Ring.intCast

abbrev Four (A : Type) := A × A × A × A

def decode (w : Nat) : Four Nat := (digit w 3, digit w 2, digit w 1, digit w 0)
def encode (w : Four Nat) : Nat := 64 * w.1 + 16 * w.2.1 + 4 * w.2.2.1 + w.2.2.2

theorem digit_bound (w i : Nat) : digit w i < 4 :=
  Nat.mod_lt _ (by decide)

theorem encode_decode (w : Nat) (hw : w < 256) : encode (decode w) = w := by
  change 64 * (w / 64 % 4) + 16 * (w / 16 % 4) + 4 * (w / 4 % 4) + (w / 1 % 4) = w
  omega

theorem decode_encode (a b c d : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    decode (encode (a, b, c, d)) = (a, b, c, d) := by
  apply Prod.ext
  · change (64 * a + 16 * b + 4 * c + d) / 64 % 4 = a
    omega
  · apply Prod.ext
    · change (64 * a + 16 * b + 4 * c + d) / 16 % 4 = b
      omega
    · apply Prod.ext
      · change (64 * a + 16 * b + 4 * c + d) / 4 % 4 = c
        omega
      · change (64 * a + 16 * b + 4 * c + d) / 1 % 4 = d
        omega

theorem digit_and (a b i : Nat) : digit (a &&& b) i = (digit a i &&& digit b i) := by
  have pow4 : 4 ^ i = 2 ^ (2 * i) := by rw [Nat.pow_mul]
  unfold digit
  rw [pow4, Nat.and_div_two_pow]
  exact Nat.and_mod_two_pow (n := 2)

private theorem no_digit_carry (a b : Nat) (ha : a < 4) (hb : b < 4) (disjoint : a &&& b = 0) :
    a + b < 4 := by
  have casesA : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have casesB : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases casesA with rfl | rfl | rfl | rfl <;>
    rcases casesB with rfl | rfl | rfl | rfl <;>
    revert disjoint <;> decide

def products (u v : Four Nat) : Option (Four Nat) := do
  let a ← multiplyLabels u.1 v.1
  let b ← multiplyLabels u.2.1 v.2.1
  let c ← multiplyLabels u.2.2.1 v.2.2.1
  let d ← multiplyLabels u.2.2.2 v.2.2.2
  return (a, b, c, d)

theorem products_of_disjoint (row col : Nat) (hr : row < 256) (hc : col < 256)
    (overlap : row &&& col = 0) :
    products (decode row) (decode col) = some (decode (row + col)) := by
  have noOverlap (i : Nat) : digit row i &&& digit col i = 0 := by
    rw [← digit_and, overlap]
    unfold digit
    rw [Nat.zero_div, Nat.zero_mod]
  have bounded (i : Nat) : digit row i + digit col i < 4 :=
    no_digit_carry _ _ (digit_bound _ _) (digit_bound _ _) (noOverlap i)
  let w : Four Nat := (digit row 3 + digit col 3, digit row 2 + digit col 2,
    digit row 1 + digit col 1, digit row 0 + digit col 0)
  have coordinates : products (decode row) (decode col) = some w := by
    simp [products, w, decode, multiplyLabels, noOverlap]
  have encoded : encode w = row + col := by
    have a := encode_decode row hr
    have b := encode_decode col hc
    change 64 * digit row 3 + 16 * digit row 2 + 4 * digit row 1 + digit row 0 = row at a
    change 64 * digit col 3 + 16 * digit col 2 + 4 * digit col 1 + digit col 0 = col at b
    change 64 * (digit row 3 + digit col 3) + 16 * (digit row 2 + digit col 2) +
      4 * (digit row 1 + digit col 1) + (digit row 0 + digit col 0) = row + col
    omega
  rw [coordinates, ← encoded]
  exact congrArg some (decode_encode _ _ _ _ (bounded 3) (bounded 2) (bounded 1) (bounded 0)).symm

theorem products_of_overlap (row col : Nat) (hr : row < 256) (overlap : row &&& col ≠ 0) :
    products (decode row) (decode col) = none := by
  let a := digit row 3 &&& digit col 3
  let b := digit row 2 &&& digit col 2
  let c := digit row 1 &&& digit col 1
  let d := digit row 0 &&& digit col 0
  have notAll : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
    intro ⟨ha, hb, hc, hd⟩
    have encoded := encode_decode (row &&& col) (Nat.lt_of_le_of_lt Nat.and_le_left hr)
    unfold encode decode at encoded
    rw [digit_and, digit_and, digit_and, digit_and] at encoded
    change 64 * a + 16 * b + 4 * c + d = row &&& col at encoded
    rw [ha, hb, hc, hd] at encoded
    exact overlap encoded.symm
  unfold products decode multiplyLabels
  change (do
    let i ← (if a == 0 then some (digit row 3 + digit col 3) else none)
    let j ← (if b == 0 then some (digit row 2 + digit col 2) else none)
    let k ← (if c == 0 then some (digit row 1 + digit col 1) else none)
    let l ← (if d == 0 then some (digit row 0 + digit col 0) else none)
    pure (i, j, k, l)) = none
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · have hd : d ≠ 0 := fun h => notAll ⟨ha, hb, hc, h⟩
        simp [ha, hb, hc, hd]
      · simp [ha, hb, hc]
    · simp [ha, hb]
  · simp [ha]

def topAlt (w : Four Nat) : Int :=
  let (a, b, c, d) := w
  if a == b || a == c || a == d || b == c || b == d || c == d then 0 else
    if (inversion a b + inversion a c + inversion a d + inversion b c +
        inversion b d + inversion c d) % 2 == 0 then 1 else -1

def tensorAlt (row col : Nat) : Int :=
  match products (decode row) (decode col) with
  | none => 0
  | some d => topAlt d

/-- In the actual four-variable basis product, the short bit formula
gives precisely the same top alternating coefficient. -/
theorem tensorAlt_eq_entry (row col : Nat) (hr : row < 256) (hc : col < 256) :
    tensorAlt row col = entry row col := by
  by_cases hz : row &&& col = 0
  · unfold tensorAlt
    rw [products_of_disjoint row col hr hc hz]
    simp [topAlt, decode, entry, hz]
  · unfold tensorAlt
    rw [products_of_overlap row col hr hz]
    simp [entry, hz]

section Ring

variable {R : Type} [CommRing R]

/-- Each selected tensor factor has the literal rectangle algebra
product checked by the corresponding component of the encoded word. -/
theorem product_in_rectangle (row col i : Nat) :
    basis (R := R) (digit row i) * basis (digit col i) =
      interpretLabel (multiplyLabels (digit row i) (digit col i)) :=
  basis_product _ _ (digit_bound _ _) (digit_bound _ _)

private theorem pivotBoundCheck :
    (List.range 24).all (fun i => decide (pivotRows[i]! < 256 ∧ pivotColumns[i]! < 256)) = true := by
  decide

theorem pivotRow_bound (i : Nat) : pivotRows[i]! < 256 := by
  by_cases hi : i < 24
  · exact (_root_.of_decide_eq_true (List.all_eq_true.mp pivotBoundCheck i (List.mem_range.mpr hi))).1
  · rw [getElem!_neg pivotRows i (show ¬i < pivotRows.size from hi)]
    decide

theorem pivotColumn_bound (i : Nat) (hi : i < 24) : pivotColumns[i]! < 256 :=
  (_root_.of_decide_eq_true (List.all_eq_true.mp pivotBoundCheck i (List.mem_range.mpr hi))).2

def tensorCombination (terms : List (Nat × Int)) (col : Nat) : R :=
  (terms.map (fun p => Int.cast p.2 * Int.cast (tensorAlt pivotRows[p.1]! col))).sum

theorem tensorCombination_eq (terms : List (Nat × Int)) (col : Nat) (hc : col < 256) :
    tensorCombination (R := R) terms col = matrixProductRowOver terms col := by
  unfold tensorCombination matrixProductRowOver
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [tensorAlt_eq_entry _ _ (pivotRow_bound _) hc]

theorem tensor_row_certificate (row col : Nat) (hr : row < 256) (hc : col < 256) :
    Int.cast (R := R) (tensorAlt row col) = tensorCombination spanningRows[row]! col := by
  rw [tensorAlt_eq_entry row col hr hc, tensorCombination_eq _ _ hc, row_certificate_over_ring row col hr hc]

/-- Rank certificates expressed in the basis multiplication of the
rectangle coordinate algebra. The left inverse certifies the 24
independent columns and the row expansions certify the upper bound. -/
theorem tensor_minor_certificate (i j : Nat) (hi : i < 24) (hj : j < 24) :
    tensorCombination (R := R) inverseRows[i]! pivotColumns[j]! = (if i == j then 1 else 0) := by
  rw [tensorCombination_eq _ _ (pivotColumn_bound j hj), minor_certificate_over_ring i j hi hj]

end Ring
end RectangleTensorTransport

#print axioms RectangleTensorTransport.digit_and
#print axioms RectangleTensorTransport.products_of_disjoint
#print axioms RectangleTensorTransport.products_of_overlap
#print axioms RectangleTensorTransport.tensorAlt_eq_entry
#print axioms RectangleTensorTransport.product_in_rectangle
#print axioms RectangleTensorTransport.tensor_row_certificate
#print axioms RectangleTensorTransport.tensor_minor_certificate
