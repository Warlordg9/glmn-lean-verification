import QuadraticOriginRank22

/-! Field specialization of the homogeneous (2,2) rank certificates.
The determinant of the coordinate change is nonzero for disjoint
spectral slopes. Only existence of square roots and characteristic
different from two enter its normalization. -/

namespace QuadraticOriginRank22Field
open Lean.Grind
open QuadraticSpectralOrigin22 QuadraticSpectralModel
open QuadraticOriginRank22 RectangularPairing22

variable {K : Type} [Field K]

private theorem product_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Field.of_mul_eq_zero h with h | h
  · exact ha h
  · exact hb h

private theorem difference_ne_zero {a b : K} (h : a ≠ b) : a - b ≠ 0 := by
  intro hz
  apply h
  grind

/-- The two homogeneous spectral polynomials admit the chosen
rectangle coordinates for every disjoint (2,2) simple spectrum. -/
theorem data_of_directions (nu1 nu2 mu1 mu2 : K) (firstDistinct : nu2 ≠ nu1)
    (cross11 : mu1 ≠ nu1) (cross12 : nu2 ≠ mu1)
    (cross21 : mu2 ≠ nu1) (cross22 : nu2 ≠ mu2)
    (twoNeZero : (1 + 1 : K) ≠ 0)
    (squareRoot : ∀ a : K, ∃ d : K, d ^ (1 + 1) = a) :
    ∃ d : Data K, d.nu1 = nu1 ∧ d.nu2 = nu2 ∧ d.mu1 = mu1 ∧ d.mu2 = mu2 := by
  let gapInv := (nu2 - nu1)⁻¹
  have gapUnit : gapInv * (nu2 - nu1) = 1 :=
    Field.inv_mul_cancel (difference_ne_zero firstDistinct)
  have gapNeZero : gapInv ≠ 0 := by
    change (nu2 - nu1)⁻¹ ≠ 0
    exact fun h => difference_ne_zero firstDistinct (Field.inv_eq_zero_iff.mp h)
  let alpha := pureX nu2 mu1 mu2 gapInv
  let beta := pureY nu1 mu1 mu2 gapInv
  have ha : alpha ≠ 0 := product_ne_zero
    (product_ne_zero gapNeZero (difference_ne_zero cross12))
    (product_ne_zero gapNeZero (difference_ne_zero cross22))
  have hb : beta ≠ 0 := product_ne_zero
    (product_ne_zero gapNeZero (difference_ne_zero cross11))
    (product_ne_zero gapNeZero (difference_ne_zero cross21))
  obtain ⟨scale, root⟩ := squareRoot (alpha * beta⁻¹)
  have scaleNeZero : scale ≠ 0 := by
    intro h
    rw [h, Semiring.pow_succ, Semiring.mul_zero] at root
    exact product_ne_zero ha (fun e => hb (Field.inv_eq_zero_iff.mp e)) root.symm
  have normalized : beta * scale ^ (1 + 1) = alpha * (-1) ^ (1 + 1) := by
    have betaUnit := Field.mul_inv_cancel hb
    rw [root]
    simp only [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
    grind
  let data : Data K := {
    nu1 := nu1
    nu2 := nu2
    mu1 := mu1
    mu2 := mu2
    gapInv := gapInv
    scale := scale
    scaleInv := scale⁻¹
    alphaInv := alpha⁻¹
    half := (1 + 1)⁻¹
    gapUnit := gapUnit
    alphaUnit := Field.inv_mul_cancel ha
    scaleUnit := Field.inv_mul_cancel scaleNeZero
    halfUnit := Field.inv_mul_cancel twoNeZero
    root := normalized
  }
  exact ⟨data, rfl, rfl, rfl, rfl⟩

/-- Actual homogeneous (2,2) rank factorization and left-inverse
certificates for the stated spectral parameters. -/
theorem rank_certificates_of_directions (nu1 nu2 mu1 mu2 : K)
    (firstDistinct : nu2 ≠ nu1)
    (cross11 : mu1 ≠ nu1) (cross12 : nu2 ≠ mu1)
    (cross21 : mu2 ≠ nu1) (cross22 : nu2 ≠ mu2)
    (twoNeZero : (1 + 1 : K) ≠ 0)
    (squareRoot : ∀ a : K, ∃ d : K, d ^ (1 + 1) = a) :
    ∃ d : Data K, d.nu1 = nu1 ∧ d.nu2 = nu2 ∧ d.mu1 = mu1 ∧ d.mu2 = mu2 ∧
      (∀ row col, row < 256 → col < 256 →
        spectralPairing d row col = spectralCombination d spanningRows[row]! col) ∧
      (∀ i j, i < 24 → j < 24 →
        spectralCombination d inverseRows[i]! pivotColumns[j]! = (if i == j then 1 else 0)) := by
  obtain ⟨d, h1, h2, h3, h4⟩ := data_of_directions nu1 nu2 mu1 mu2 firstDistinct
    cross11 cross12 cross21 cross22 twoNeZero squareRoot
  exact ⟨d, h1, h2, h3, h4, spectral_row_certificate d, spectral_minor_certificate d⟩

end QuadraticOriginRank22Field

#print axioms QuadraticOriginRank22Field.data_of_directions
#print axioms QuadraticOriginRank22Field.rank_certificates_of_directions
