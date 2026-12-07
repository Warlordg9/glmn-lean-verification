import FormalMatrixInverse

/-!
# Formal inverse of an even spectral pencil

The inverse is constructed at arbitrary matrix size once the scalar
constant diagonal entries are units. All operations are the existing
coefficientwise Cauchy products.
-/
namespace FormalPencilInverse

open Lean.Grind
open MatrixSuperalgebra (Matrix mAdd mMul zeroMatrix)
open BerezinianReduction (Index Series diagonal identity seriesProduct innerProduct
  diagonal_mul_entry mul_diagonal_entry)
open FormalMatrixInverse (unitSeries series_product_assoc normalized_series_inverse
  unit_series_mul mul_unit_series)

variable {m n : Nat} {R : Type} [Ring R]

def constantSeries (a : Matrix m n R) : Series m n R
  | 0 => a
  | _ + 1 => zeroMatrix

private theorem product_zero_left (x : Matrix m n R) : mMul zeroMatrix x = zeroMatrix := by
  funext i j
  simp only [mMul, zeroMatrix, Semiring.zero_mul, MatrixSuperalgebra.sumZeros]

private theorem product_zero_right (x : Matrix m n R) : mMul x zeroMatrix = zeroMatrix := by
  funext i j
  simp only [mMul, zeroMatrix, Semiring.mul_zero, MatrixSuperalgebra.sumZeros]

private theorem add_zero_matrix (x : Matrix m n R) : mAdd x zeroMatrix = x := by
  funext i j
  exact AddCommMonoid.add_zero _

private theorem zero_add_matrix (x : Matrix m n R) : mAdd zeroMatrix x = x := by
  funext i j
  exact AddCommMonoid.zero_add _

theorem constant_series_product (a b : Matrix m n R) :
    seriesProduct (constantSeries a) (constantSeries b) = constantSeries (mMul a b) := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    have inner : innerProduct (constantSeries a) (constantSeries b) k = zeroMatrix := by
      funext i j
      simp only [innerProduct, constantSeries, product_zero_left, zeroMatrix,
        MatrixSuperalgebra.sumZeros]
    simp only [seriesProduct, constantSeries, inner, product_zero_left,
      product_zero_right, add_zero_matrix]

theorem constant_identity : constantSeries (identity (m := m) (n := n) (R := R)) =
    unitSeries := by
  funext k
  cases k <;> rfl

theorem diagonal_product (a b : Index m n → R) :
    mMul (diagonal a) (diagonal b) = diagonal (fun i => a i * b i) := by
  funext i j
  rw [diagonal_mul_entry]
  by_cases ij : i = j <;> simp [diagonal, ij, Semiring.mul_zero]

/-- Every series with invertible constant diagonal has a two-sided
inverse. The constant diagonal of the inverse is the specified
entrywise inverse. -/
theorem inverse_of_diagonal_constant
    (a : Series m n R) (ν inv : Index m n → R)
    (aZero : a 0 = diagonal ν)
    (right : ∀ i, ν i * inv i = 1) (left : ∀ i, inv i * ν i = 1) :
    ∃ b : Series m n R, b 0 = diagonal inv ∧
      seriesProduct a b = unitSeries ∧ seriesProduct b a = unitSeries := by
  let G := constantSeries (diagonal inv)
  let H := constantSeries (diagonal ν)
  let N := seriesProduct a G
  have matricesLeft : mMul (diagonal inv) (diagonal ν) = identity := by
    rw [diagonal_product]
    exact congrArg diagonal (funext left)
  have matricesRight : mMul (diagonal ν) (diagonal inv) = identity := by
    rw [diagonal_product]
    exact congrArg diagonal (funext right)
  have normZero : N 0 = identity := by
    change mMul (a 0) (diagonal inv) = identity
    rw [aZero, matricesRight]
  have invertGH : seriesProduct G H = unitSeries := by
    change seriesProduct (constantSeries (diagonal inv)) (constantSeries (diagonal ν)) = unitSeries
    rw [constant_series_product, matricesLeft, constant_identity]
  obtain ⟨NInv, NInvZero, rightN, leftN⟩ := normalized_series_inverse N normZero
  let b := seriesProduct G NInv
  have bZero : b 0 = diagonal inv := by
    change mMul (diagonal inv) (NInv 0) = diagonal inv
    rw [NInvZero]
    funext i j
    unfold identity
    rw [mul_diagonal_entry, Semiring.mul_one]
  refine ⟨b, bZero, ?_, ?_⟩
  · change seriesProduct a (seriesProduct G NInv) = unitSeries
    rw [← series_product_assoc]
    exact rightN
  · calc
      seriesProduct b a = seriesProduct (seriesProduct b a) unitSeries :=
        (mul_unit_series _).symm
      _ = seriesProduct (seriesProduct b a) (seriesProduct G H) := by rw [invertGH]
      _ = seriesProduct (seriesProduct b (seriesProduct a G)) H := by
        rw [← series_product_assoc (seriesProduct b a) G H, series_product_assoc b a G]
      _ = seriesProduct (seriesProduct G (seriesProduct NInv N)) H := by
        change seriesProduct (seriesProduct (seriesProduct G NInv) N) H = _
        rw [series_product_assoc G NInv N]
      _ = unitSeries := by rw [leftN, mul_unit_series, invertGH]

end FormalPencilInverse

#print axioms FormalPencilInverse.constant_series_product
#print axioms FormalPencilInverse.inverse_of_diagonal_constant
