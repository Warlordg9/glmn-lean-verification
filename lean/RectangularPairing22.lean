import Lean

/-! Exact integral certificates for the alternating product pairing of
K[x,y]/(x²,y²) on its fourfold tensor monomials. Each label is encoded
as 2a+b for xᵃyᵇ; each word is the base-four number with those four
labels as digits. The certificates are checked against the formula. -/

namespace RectangularPairing22

def digit (w pos : Nat) : Nat := w / (4 ^ pos) % 4

def inversion (a b : Nat) : Nat := if b < a then 1 else 0

/-- The bit test checks that no coordinate exponent exceeds one.
If the product word has all four labels exactly once, its coefficient
in the oriented top exterior power is its permutation sign. -/
def entry (row col : Nat) : Int :=
  if row &&& col != 0 then 0 else
    let total := row + col
    let a := digit total 3
    let b := digit total 2
    let c := digit total 1
    let d := digit total 0
    if a == b || a == c || a == d || b == c || b == d || c == d then 0 else
      if (inversion a b + inversion a c + inversion a d + inversion b c +
          inversion b d + inversion c d) % 2 == 0 then 1 else -1

def pivotRows : Array Nat := #[0, 1, 4, 16, 5, 17, 2, 8, 32, 3, 6, 9, 18, 24, 33, 7, 19, 25, 10, 34, 11, 26, 35, 27]

def pivotColumns : Array Nat := #[27, 11, 26, 35, 10, 34, 7, 19, 25, 3, 6, 9, 18, 24, 33, 2, 8, 32, 5, 17, 1, 4, 16, 0]

def inverseRows : Array (List (Nat × Int)) := #[
  [(0, 1)], [(3, 1)], [(1, 1)], [(1, -1), (2, -1)],
  [(5, 1)], [(4, -1)], [(6, -1), (8, -1)], [(7, 1)],
  [(6, 1)], [(9, -2), (10, -1), (13, 1), (14, -1)], [(9, -1), (14, -1)], [(12, 1)],
  [(11, 1)], [(9, 1)], [(9, -1), (10, -1)], [(15, -1), (17, 1)],
  [(16, 1)], [(15, -1)], [(19, -1)], [(18, 1)],
  [(21, 1), (22, -1)], [(22, -1)], [(20, 1)], [(23, 1)]
]

def spanningRows : Array (List (Nat × Int)) := #[
  [(0, 1)], [(1, 1)], [(6, 1)], [(9, 1)],
  [(2, 1)], [(4, 1)], [(10, 1)], [(15, 1)],
  [(7, 1)], [(11, 1)], [(18, 1)], [(20, 1)],
  [(9, -1), (10, -1), (11, -1)], [(15, -1)], [(20, -1)], [],
  [(3, 1)], [(5, 1)], [(12, 1)], [(16, 1)],
  [(4, -1), (5, -1)], [], [(15, -1), (16, -1)], [],
  [(13, 1)], [(17, 1)], [(21, 1)], [(23, 1)],
  [(15, 1), (17, -1)], [], [(23, -1)], [],
  [(8, 1)], [(14, 1)], [(19, 1)], [(22, 1)],
  [(9, 2), (10, 1), (11, 1), (12, 1), (13, -1), (14, 1)], [(15, 1), (16, 1), (17, -1)], [(20, 1), (21, -1), (22, 1)], [(23, -1)],
  [(18, -1), (19, -1)], [(20, -1), (22, -1)], [], [],
  [(21, 1), (22, -1)], [(23, 1)], [], [],
  [(9, -1), (12, -1), (14, -1)], [(16, -1)], [(22, -1)], [],
  [(15, -1), (17, 1)], [], [(23, 1)], [],
  [(21, -1), (22, 1)], [(23, -1)], [], [],
  [], [], [], [],
  [(1, -1), (2, -1), (3, -1)], [(4, -1), (5, -1)], [(9, -1), (10, -1), (12, -1)], [(15, -1), (16, -1)],
  [(5, 1)], [], [(16, 1)], [],
  [(9, 1), (10, 1), (13, -1)], [(15, 1), (17, -1)], [(21, -1)], [(23, -1)],
  [(17, 1)], [], [(23, 1)], [],
  [(4, 1)], [], [(15, 1)], [],
  [], [], [], [],
  [(15, -1)], [], [], [],
  [], [], [], [],
  [(9, -1), (10, -1), (11, -1), (13, 1), (14, -1)], [(15, -1), (17, 1)], [(20, -1), (21, 1), (22, -1)], [(23, 1)],
  [(16, -1)], [], [], [],
  [(20, 1), (22, 1)], [], [], [],
  [(23, -1)], [], [], [],
  [(15, 1), (16, 1), (17, -1)], [], [(23, -1)], [],
  [], [], [], [],
  [(23, 1)], [], [], [],
  [], [], [], [],
  [(6, -1), (7, -1), (8, -1)], [(9, -1), (11, -1), (14, -1)], [(18, -1), (19, -1)], [(20, -1), (22, -1)],
  [(9, -1), (10, -1), (12, -1), (13, 1), (14, -1)], [(15, -1), (16, -1), (17, 1)], [(21, 1), (22, -1)], [(23, 1)],
  [(19, 1)], [(22, 1)], [], [],
  [(20, 1), (21, -1), (22, 1)], [(23, -1)], [], [],
  [(9, 1), (13, -1), (14, 1)], [(17, -1)], [(21, -1), (22, 1)], [(23, -1)],
  [(15, 1), (16, 1)], [], [], [],
  [(22, -1)], [], [], [],
  [(23, 1)], [], [], [],
  [(18, 1)], [(20, 1)], [], [],
  [(20, -1)], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [(21, 1)], [(23, 1)], [], [],
  [(23, -1)], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [(9, 1), (10, 1), (11, 1), (12, 1), (14, 1)], [(15, 1), (16, 1)], [(20, 1), (22, 1)], [],
  [(17, -1)], [], [(23, -1)], [],
  [(20, -1), (21, 1), (22, -1)], [(23, 1)], [], [],
  [], [], [], [],
  [(15, -1), (16, -1), (17, 1)], [], [(23, 1)], [],
  [], [], [], [],
  [(23, -1)], [], [], [],
  [], [], [], [],
  [(21, -1)], [(23, -1)], [], [],
  [(23, 1)], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []
]

def matrixProductRow (terms : List (Nat × Int)) (col : Nat) : Int :=
  (terms.map (fun p => p.2 * entry pivotRows[p.1]! col)).sum

def inverseCheck : Bool :=
  (List.range 24).all fun i => (List.range 24).all fun j =>
    matrixProductRow inverseRows[i]! pivotColumns[j]! == (if i == j then 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem inverse_verified : inverseCheck = true := by decide

def rowBlockCheck (block : Nat) : Bool :=
  (List.range 16).all fun i => (List.range 256).all fun j =>
    let r := 16 * block + i
    matrixProductRow spanningRows[r]! j == entry r j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_0 : rowBlockCheck 0 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_1 : rowBlockCheck 1 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_2 : rowBlockCheck 2 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_3 : rowBlockCheck 3 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_4 : rowBlockCheck 4 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_5 : rowBlockCheck 5 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_6 : rowBlockCheck 6 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_7 : rowBlockCheck 7 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_8 : rowBlockCheck 8 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_9 : rowBlockCheck 9 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_10 : rowBlockCheck 10 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_11 : rowBlockCheck 11 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_12 : rowBlockCheck 12 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_13 : rowBlockCheck 13 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_14 : rowBlockCheck 14 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowBlock_verified_15 : rowBlockCheck 15 = true := by decide

theorem row_block_verified (block : Nat) (bound : block < 16) : rowBlockCheck block = true := by
  have cases : block = 0 ∨ block = 1 ∨ block = 2 ∨ block = 3 ∨ block = 4 ∨ block = 5 ∨ block = 6 ∨ block = 7 ∨ block = 8 ∨ block = 9 ∨ block = 10 ∨ block = 11 ∨ block = 12 ∨ block = 13 ∨ block = 14 ∨ block = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowBlock_verified_0
  · exact rowBlock_verified_1
  · exact rowBlock_verified_2
  · exact rowBlock_verified_3
  · exact rowBlock_verified_4
  · exact rowBlock_verified_5
  · exact rowBlock_verified_6
  · exact rowBlock_verified_7
  · exact rowBlock_verified_8
  · exact rowBlock_verified_9
  · exact rowBlock_verified_10
  · exact rowBlock_verified_11
  · exact rowBlock_verified_12
  · exact rowBlock_verified_13
  · exact rowBlock_verified_14
  · exact rowBlock_verified_15

/-- The selected 24 by 24 minor has a left inverse over the integers. -/
theorem inverse_entry (i j : Nat) (hi : i < 24) (hj : j < 24) :
    matrixProductRow inverseRows[i]! pivotColumns[j]! = (if i == j then 1 else 0) := by
  have whole : (List.range 24).all (fun i => (List.range 24).all fun j =>
      matrixProductRow inverseRows[i]! pivotColumns[j]! == (if i == j then 1 else 0)) = true :=
    inverse_verified
  have atI := List.all_eq_true.mp whole i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp (List.all_eq_true.mp atI j (List.mem_range.mpr hj))

/-- Every row of the literal 256 by 256 pairing matrix is the displayed
integer linear combination of the selected 24 rows. -/
theorem row_expansion (row col : Nat) (hr : row < 256) (hc : col < 256) :
    entry row col = matrixProductRow spanningRows[row]! col := by
  let block := row / 16
  let offset := row % 16
  have hblock : block < 16 := by omega
  have hoffset : offset < 16 := by omega
  have decode : 16 * block + offset = row := by omega
  have all := row_block_verified block hblock
  unfold rowBlockCheck at all
  have a := List.all_eq_true.mp all offset (List.mem_range.mpr hoffset)
  have here := beq_iff_eq.mp (List.all_eq_true.mp a col (List.mem_range.mpr hc))
  simpa only [decode] using here.symm

section RingTransfer

open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type} [CommRing R]

private theorem cast_mapped_sum {I : Type} (l : List I) (f : I → Int) :
    (Int.cast (R := R) (l.map f).sum) = (l.map fun a => Int.cast (R := R) (f a)).sum := by
  induction l with
  | nil => exact Ring.intCast_zero
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Ring.intCast_add, ih]

def matrixProductRowOver (terms : List (Nat × Int)) (col : Nat) : R :=
  (terms.map (fun p => Int.cast p.2 * Int.cast (entry pivotRows[p.1]! col))).sum

theorem cast_matrixProductRow (terms : List (Nat × Int)) (col : Nat) :
    Int.cast (R := R) (matrixProductRow terms col) = matrixProductRowOver terms col := by
  simp only [matrixProductRow, matrixProductRowOver, cast_mapped_sum, Ring.intCast_mul]

/-- The row factorization survives extension of coefficients to every
commutative ring, in particular the ground field in the manuscript. -/
theorem row_certificate_over_ring (row col : Nat) (hr : row < 256) (hc : col < 256) :
    Int.cast (R := R) (entry row col) = matrixProductRowOver spanningRows[row]! col := by
  rw [row_expansion row col hr hc, cast_matrixProductRow]

/-- The selected minor retains its explicit left inverse after any
extension of coefficients. Its rank is therefore 24 over every field. -/
theorem minor_certificate_over_ring (i j : Nat) (hi : i < 24) (hj : j < 24) :
    matrixProductRowOver (R := R) inverseRows[i]! pivotColumns[j]! = (if i == j then 1 else 0) := by
  rw [← cast_matrixProductRow, inverse_entry i j hi hj]
  split <;> simp only [Ring.intCast_zero, Ring.intCast_one]

end RingTransfer

end RectangularPairing22

#print axioms RectangularPairing22.inverse_entry
#print axioms RectangularPairing22.row_expansion
#print axioms RectangularPairing22.row_certificate_over_ring
#print axioms RectangularPairing22.minor_certificate_over_ring
