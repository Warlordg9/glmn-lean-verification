import QuadraticSpectralModel
import RectangleAlternant

/-! Rank certificates for the oriented alternating product pairing
in the homogeneous (2,2) spectral model. The ordered basis is
1,Y,X,XY with X and Y explicitly recovered from lambda,t. -/

namespace QuadraticOriginRank22
open Lean.Grind
open QuadraticSpectralModel RectangleCoordinateAlgebra
open RectangleAlternant RectangleTensorTransport RectangularPairing22

variable {R : Type} [CommRing R]

def spectralBasis (d : Data R) (i : Nat) : Rectangle R :=
  let generators := fromSpectral (d.map (rectangleScalarMap R)) (distinguishedSpectral d).val
  match i with
  | 0 => 1
  | 1 => generators.2
  | 2 => generators.1
  | 3 => generators.1 * generators.2
  | _ => 0

theorem spectralBasis_eq (d : Data R) (i : Nat) : spectralBasis d i = basis i := by
  have recover :
      fromSpectral (d.map (rectangleScalarMap R)) (distinguishedSpectral d).val = (x, y) := by
    change fromSpectral (d.map (rectangleScalarMap R))
      (toSpectral (d.map (rectangleScalarMap R)) (x, y)) = (x, y)
    rw [fromSpectral_toSpectral]
  unfold spectralBasis
  rw [recover]
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

def spectralPairing (d : Data R) (row col : Nat) : R :=
  orientedTop (spectralBasis d (digit row 3) * spectralBasis d (digit col 3))
    (spectralBasis d (digit row 2) * spectralBasis d (digit col 2))
    (spectralBasis d (digit row 1) * spectralBasis d (digit col 1))
    (spectralBasis d (digit row 0) * spectralBasis d (digit col 0))

attribute [local instance] Ring.intCast

theorem spectralPairing_matches_tensor (d : Data R) (row col : Nat) :
    spectralPairing d row col = Int.cast (tensorAlt row col) := by
  simp only [spectralPairing, spectralBasis_eq, pairing_on_rectangle_monomials]

def spectralCombination (d : Data R) (terms : List (Nat × Int)) (col : Nat) : R :=
  (terms.map (fun p => Int.cast p.2 * spectralPairing d pivotRows[p.1]! col)).sum

theorem spectralCombination_matches_tensor (d : Data R) (terms : List (Nat × Int)) (col : Nat) :
    spectralCombination d terms col = tensorCombination terms col := by
  simp only [spectralCombination, tensorCombination, spectralPairing_matches_tensor]

/-- Every row of the homogeneous (2,2) pairing is an explicit linear
combination of the selected 24 rows in the transformed spectral basis. -/
theorem spectral_row_certificate (d : Data R) (row col : Nat)
    (hr : row < 256) (hc : col < 256) :
    spectralPairing d row col = spectralCombination d spanningRows[row]! col := by
  rw [spectralPairing_matches_tensor, spectralCombination_matches_tensor,
    tensor_row_certificate row col hr hc]

/-- The 24 selected columns admit a left inverse after restriction to
the selected rows. Together with the row certificate this gives exact
rank 24 over a field. -/
theorem spectral_minor_certificate (d : Data R) (i j : Nat) (hi : i < 24) (hj : j < 24) :
    spectralCombination d inverseRows[i]! pivotColumns[j]! = (if i == j then 1 else 0) := by
  rw [spectralCombination_matches_tensor, tensor_minor_certificate i j hi hj]

end QuadraticOriginRank22

#print axioms QuadraticOriginRank22.spectralBasis_eq
#print axioms QuadraticOriginRank22.spectralPairing_matches_tensor
#print axioms QuadraticOriginRank22.spectral_row_certificate
#print axioms QuadraticOriginRank22.spectral_minor_certificate
