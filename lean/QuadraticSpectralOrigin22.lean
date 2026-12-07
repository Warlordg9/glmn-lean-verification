import QuadraticPlanarContraction

/-! Reduction of the homogeneous (2,2) spectral fiber to the exact
rectangle ideal. Both linear factors of the first polynomial are
coordinates. The pure terms in the second polynomial are nonzero for
disjoint directions. Normalizing them leaves the rectangle after an
invertible linear coordinate change. -/

namespace QuadraticSpectralOrigin22
open Lean.Grind
open QuadraticPlanarContraction

variable {R : Type} [CommRing R]

def spectralFactors (nu1 nu2 : R) (p : R × R) : R × R :=
  (p.1 - nu1 * p.2, p.1 - nu2 * p.2)

def restore (nu1 gapInv : R) (p : R × R) : R × R :=
  (p.1 + nu1 * (gapInv * (p.1 - p.2)), gapInv * (p.1 - p.2))

theorem factors_restore (nu1 nu2 gapInv : R) (p : R × R)
    (gapUnit : gapInv * (nu2 - nu1) = 1) :
    spectralFactors nu1 nu2 (restore nu1 gapInv p) = p := by
  apply Prod.ext
  · simp only [spectralFactors, restore]
    grind
  · simp only [spectralFactors, restore]
    calc
      _ = p.1 - (gapInv * (nu2 - nu1)) * (p.1 - p.2) := by grind
      _ = p.2 := by rw [gapUnit]; grind

theorem restore_factors (nu1 nu2 gapInv : R) (p : R × R)
    (gapUnit : gapInv * (nu2 - nu1) = 1) :
    restore nu1 gapInv (spectralFactors nu1 nu2 p) = p := by
  have h : gapInv * ((p.1 - nu1 * p.2) - (p.1 - nu2 * p.2)) = p.2 := by
    calc
      _ = (gapInv * (nu2 - nu1)) * p.2 := by grind
      _ = p.2 := by rw [gapUnit, Semiring.one_mul]
  apply Prod.ext
  · simp only [restore, spectralFactors, h]
    grind
  · exact h

def fromX (nu2 mu gapInv : R) : R := gapInv * (nu2 - mu)
def fromY (nu1 mu gapInv : R) : R := gapInv * (mu - nu1)

theorem other_factor_restore (nu1 nu2 mu gapInv : R) (p : R × R)
    (gapUnit : gapInv * (nu2 - nu1) = 1) :
    (restore nu1 gapInv p).1 - mu * (restore nu1 gapInv p).2 =
      fromX nu2 mu gapInv * p.1 + fromY nu1 mu gapInv * p.2 := by
  have sum : fromX nu2 mu gapInv + fromY nu1 mu gapInv = 1 := by
    unfold fromX fromY
    calc
      _ = gapInv * (nu2 - nu1) := by grind
      _ = 1 := gapUnit
  simp only [restore]
  calc
    _ = (1 - fromY nu1 mu gapInv) * p.1 + fromY nu1 mu gapInv * p.2 := by
      unfold fromY
      grind
    _ = _ := by grind

def pureX (nu2 mu1 mu2 gapInv : R) : R :=
  fromX nu2 mu1 gapInv * fromX nu2 mu2 gapInv

def pureY (nu1 mu1 mu2 gapInv : R) : R :=
  fromY nu1 mu1 gapInv * fromY nu1 mu2 gapInv

def mixed (nu1 nu2 mu1 mu2 gapInv : R) : R :=
  fromX nu2 mu1 gapInv * fromY nu1 mu2 gapInv +
    fromX nu2 mu2 gapInv * fromY nu1 mu1 gapInv

private theorem square (x : R) : x ^ (1 + 1) = x * x := by
  simp only [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]

theorem quadratic_restore (nu1 nu2 mu1 mu2 gapInv : R) (p : R × R)
    (gapUnit : gapInv * (nu2 - nu1) = 1) :
    ((restore nu1 gapInv p).1 - mu1 * (restore nu1 gapInv p).2) *
      ((restore nu1 gapInv p).1 - mu2 * (restore nu1 gapInv p).2) =
    pureX nu2 mu1 mu2 gapInv * p.1 ^ (1 + 1) +
      pureY nu1 mu1 mu2 gapInv * p.2 ^ (1 + 1) +
      p.1 * p.2 * mixed nu1 nu2 mu1 mu2 gapInv := by
  rw [other_factor_restore nu1 nu2 mu1 gapInv p gapUnit,
    other_factor_restore nu1 nu2 mu2 gapInv p gapUnit, square, square]
  unfold pureX pureY mixed
  grind

private theorem subtract_second_ideal (a b z : R) :
    InIdeal (a - b) b z ↔ InIdeal a b z := by
  constructor
  · intro h
    obtain ⟨r, s, eq⟩ := h
    refine ⟨r, s - r, ?_⟩
    rw [eq]
    grind
  · intro h
    obtain ⟨r, s, eq⟩ := h
    refine ⟨r, s + r, ?_⟩
    rw [eq]
    grind

/-- In the (2,2) case there is no rank semicontinuity step from the
homogeneous fiber to the rectangle: their ideals are equivalent by an
invertible linear coordinate change. The square root for the change
of coordinates is supplied as `root`. -/
theorem spectral_origin_rectangle (nu1 nu2 mu1 mu2 gapInv u v scale scaleInv alphaInv half z : R)
    (gapUnit : gapInv * (nu2 - nu1) = 1)
    (alphaUnit : alphaInv * pureX nu2 mu1 mu2 gapInv = 1)
    (scaleUnit : scaleInv * scale = 1) (halfUnit : half * (1 + 1) = 1)
    (root : pureY nu1 mu1 mu2 gapInv * scale ^ (1 + 1) =
      pureX nu2 mu1 mu2 gapInv * (-1) ^ (1 + 1)) :
    let p := restore nu1 gapInv (u + v, scale * (u - v))
    InIdeal ((p.1 - nu1 * p.2) * (p.1 - nu2 * p.2))
      ((p.1 - mu1 * p.2) * (p.1 - mu2 * p.2)) z ↔
      InIdeal (u * u) (v * v) z := by
  let w := (u + v, scale * (u - v))
  have own := factors_restore nu1 nu2 gapInv w gapUnit
  have first : (restore nu1 gapInv w).1 - nu1 * (restore nu1 gapInv w).2 = w.1 :=
    congrArg Prod.fst own
  have second : (restore nu1 gapInv w).1 - nu2 * (restore nu1 gapInv w).2 = w.2 :=
    congrArg Prod.snd own
  change InIdeal (((restore nu1 gapInv w).1 - nu1 * (restore nu1 gapInv w).2) *
      ((restore nu1 gapInv w).1 - nu2 * (restore nu1 gapInv w).2))
      (((restore nu1 gapInv w).1 - mu1 * (restore nu1 gapInv w).2) *
       ((restore nu1 gapInv w).1 - mu2 * (restore nu1 gapInv w).2)) z ↔ _
  rw [first, second, quadratic_restore nu1 nu2 mu1 mu2 gapInv w gapUnit]
  have h := contraction_binary_form u v 1 half (pureX nu2 mu1 mu2 gapInv)
    (pureY nu1 mu1 mu2 gapInv) alphaInv scale scaleInv
    (mixed nu1 nu2 mu1 mu2 gapInv) z 1 halfUnit alphaUnit scaleUnit root
  simp only [w, Semiring.one_mul, square] at h ⊢
  exact h.trans (subtract_second_ideal _ _ _)

section SplitField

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

/-- In a field with square roots and characteristic different from
two, the necessary scalar choices exist for every pair of disjoint
spectral blocks with first block of size two. -/
theorem rectangle_of_disjoint_directions (nu1 nu2 mu1 mu2 : K)
    (firstDistinct : nu2 ≠ nu1)
    (cross11 : mu1 ≠ nu1) (cross12 : nu2 ≠ mu1)
    (cross21 : mu2 ≠ nu1) (cross22 : nu2 ≠ mu2)
    (twoNeZero : (1 + 1 : K) ≠ 0)
    (squareRoot : ∀ a : K, ∃ d : K, d ^ (1 + 1) = a) :
    ∃ gapInv scale : K, gapInv * (nu2 - nu1) = 1 ∧ scale ≠ 0 ∧
      ∀ u v z : K,
        let p := restore nu1 gapInv (u + v, scale * (u - v))
        InIdeal ((p.1 - nu1 * p.2) * (p.1 - nu2 * p.2))
          ((p.1 - mu1 * p.2) * (p.1 - mu2 * p.2)) z ↔
          InIdeal (u * u) (v * v) z := by
  let gapInv := (nu2 - nu1)⁻¹
  have gapUnit : gapInv * (nu2 - nu1) = 1 :=
    Field.inv_mul_cancel (difference_ne_zero firstDistinct)
  have gapNeZero : gapInv ≠ 0 := by
    change (nu2 - nu1)⁻¹ ≠ 0
    intro h
    exact difference_ne_zero firstDistinct (Field.inv_eq_zero_iff.mp h)
  let alpha := pureX nu2 mu1 mu2 gapInv
  let beta := pureY nu1 mu1 mu2 gapInv
  have ha : alpha ≠ 0 := product_ne_zero
    (product_ne_zero gapNeZero (difference_ne_zero cross12))
    (product_ne_zero gapNeZero (difference_ne_zero cross22))
  have hb : beta ≠ 0 := product_ne_zero
    (product_ne_zero gapNeZero (difference_ne_zero cross11))
    (product_ne_zero gapNeZero (difference_ne_zero cross21))
  have hbInv : beta⁻¹ ≠ 0 := by
    intro h
    exact hb (Field.inv_eq_zero_iff.mp h)
  obtain ⟨scale, root⟩ := squareRoot (alpha * beta⁻¹)
  have hscale : scale ≠ 0 := by
    intro h
    exact product_ne_zero ha hbInv (by
      rw [h, square, Semiring.zero_mul] at root
      exact root.symm)
  have normalized : beta * scale ^ (1 + 1) = alpha * (-1) ^ (1 + 1) := by
    have prod := Field.mul_inv_cancel hb
    rw [root, square]
    grind
  refine ⟨gapInv, scale, gapUnit, hscale, ?_⟩
  intro u v z
  exact spectral_origin_rectangle nu1 nu2 mu1 mu2 gapInv u v scale scale⁻¹
    alpha⁻¹ (1 + 1)⁻¹ z gapUnit (Field.inv_mul_cancel ha)
    (Field.inv_mul_cancel hscale) (Field.inv_mul_cancel twoNeZero) normalized

end SplitField

end QuadraticSpectralOrigin22

#print axioms QuadraticSpectralOrigin22.factors_restore
#print axioms QuadraticSpectralOrigin22.restore_factors
#print axioms QuadraticSpectralOrigin22.quadratic_restore
#print axioms QuadraticSpectralOrigin22.spectral_origin_rectangle
#print axioms QuadraticSpectralOrigin22.rectangle_of_disjoint_directions
