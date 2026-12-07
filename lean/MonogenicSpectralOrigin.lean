import QuadraticPlanarContraction

/-! The homogeneous spectral intersection is monogenic when a block
has size one. This proves an identity of the two defining ideals in
arbitrary test rings, with an explicit multiplier and its inverse. -/

namespace MonogenicSpectralOrigin
open Lean.Grind
open QuadraticPlanarContraction

variable {R : Type} [CommRing R]

def spectralProduct (lambda t : R) : List R → R
  | [] => 1
  | mu :: rest => (lambda - mu * t) * spectralProduct lambda t rest

def leadingCoefficient (nu : R) : List R → R
  | [] => 1
  | mu :: rest => (nu - mu) * leadingCoefficient nu rest

def remainderMultiplier (lambda t nu : R) : List R → R
  | [] => 0
  | mu :: rest =>
    spectralProduct lambda t rest + (nu - mu) * t * remainderMultiplier lambda t nu rest

/-- Polynomial division by lambda-nu*t, with the explicit remainder
obtained by substitution. -/
theorem spectral_remainder (lambda t nu : R) (labels : List R) :
    spectralProduct lambda t labels =
      leadingCoefficient nu labels * t ^ labels.length
        + (lambda - nu * t) * remainderMultiplier lambda t nu labels := by
  induction labels with
  | nil =>
    simp only [spectralProduct, leadingCoefficient, List.length_nil, Semiring.pow_zero,
      remainderMultiplier, Semiring.mul_zero, Semiring.add_zero, Semiring.one_mul]
  | cons mu rest ih =>
    simp only [spectralProduct, leadingCoefficient, List.length_cons, Semiring.pow_succ,
      remainderMultiplier]
    rw [ih]
    grind

/-- This is an equality of ideals, so it remains valid on nonreduced
test rings and does not rely on checking a reduced support. -/
theorem spectral_ideal (lambda t nu uInv z : R) (labels : List R)
    (unit : uInv * leadingCoefficient nu labels = 1) :
    InIdeal (lambda - nu * t) (spectralProduct lambda t labels) z ↔
      InIdeal (lambda - nu * t) (t ^ labels.length) z := by
  rw [spectral_remainder lambda t nu labels]
  exact ideal_change_of_generators _ _ _ _ _ _ unit

private theorem cancel_by_unit (a aInv b : R) (unit : aInv * a = 1)
    (eq : a * b = 0) : b = 0 := by
  calc
    b = (aInv * a) * b := by rw [unit, Semiring.one_mul]
    _ = aInv * (a * b) := Semiring.mul_assoc _ _ _
    _ = 0 := by rw [eq, Semiring.mul_zero]

abbrev SpectralSolutions (nu : R) (labels : List R) :=
  {p : R × R // p.1 - nu * p.2 = 0 ∧ spectralProduct p.1 p.2 labels = 0}

abbrev TruncatedSolutions (R : Type) [CommRing R] (n : Nat) :=
  {t : R // t ^ n = 0}

def toTruncated (nu uInv : R) (labels : List R)
    (unit : uInv * leadingCoefficient nu labels = 1)
    (p : SpectralSolutions nu labels) : TruncatedSolutions R labels.length :=
  ⟨p.val.2, by
    apply cancel_by_unit _ uInv _ unit
    have h := spectral_remainder p.val.1 p.val.2 nu labels
    rw [p.property.1, p.property.2, Semiring.zero_mul, Semiring.add_zero] at h
    exact h.symm⟩

def fromTruncated (nu : R) (labels : List R)
    (t : TruncatedSolutions R labels.length) : SpectralSolutions nu labels :=
  ⟨(nu * t.val, t.val), by
    have hzero : nu * t.val - nu * t.val = 0 := by grind
    refine ⟨hzero, ?_⟩
    rw [spectral_remainder, hzero, t.property, Semiring.mul_zero, Semiring.zero_mul,
      Semiring.add_zero]⟩

theorem truncated_roundtrip (nu uInv : R) (labels : List R)
    (unit : uInv * leadingCoefficient nu labels = 1) (t : TruncatedSolutions R labels.length) :
    toTruncated nu uInv labels unit (fromTruncated nu labels t) = t := by
  apply Subtype.ext
  rfl

theorem spectral_roundtrip (nu uInv : R) (labels : List R)
    (unit : uInv * leadingCoefficient nu labels = 1) (p : SpectralSolutions nu labels) :
    fromTruncated nu labels (toTruncated nu uInv labels unit p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change nu * p.val.2 = p.val.1
    have h := p.property.1
    grind
  · rfl

section Field
variable {K : Type} [Field K]

def leadingInverse (nu : K) : List K → K
  | [] => 1
  | mu :: rest => (nu - mu)⁻¹ * leadingInverse nu rest

/-- In a field disjoint spectral directions supply the unit, with no
extra nonvanishing hypothesis on their product. -/
theorem leadingInverse_correct (nu : K) (labels : List K)
    (disjoint : ∀ mu ∈ labels, nu ≠ mu) :
    leadingInverse nu labels * leadingCoefficient nu labels = 1 := by
  induction labels with
  | nil => exact Semiring.one_mul _
  | cons mu rest ih =>
    change (nu - mu)⁻¹ * leadingInverse nu rest *
      ((nu - mu) * leadingCoefficient nu rest) = 1
    have diff : nu - mu ≠ 0 := by
      intro hz
      apply disjoint mu (by simp)
      grind
    have h := Field.mul_inv_cancel diff
    have tail := ih (fun mu hm => disjoint mu (by simp [hm]))
    grind

theorem simple_spectral_ideal (lambda t nu z : K) (labels : List K)
    (disjoint : ∀ mu ∈ labels, nu ≠ mu) :
    InIdeal (lambda - nu * t) (spectralProduct lambda t labels) z ↔
      InIdeal (lambda - nu * t) (t ^ labels.length) z :=
  spectral_ideal lambda t nu (leadingInverse nu labels) z labels
    (leadingInverse_correct nu labels disjoint)

end Field
end MonogenicSpectralOrigin

#print axioms MonogenicSpectralOrigin.spectral_remainder
#print axioms MonogenicSpectralOrigin.spectral_ideal
#print axioms MonogenicSpectralOrigin.truncated_roundtrip
#print axioms MonogenicSpectralOrigin.spectral_roundtrip
#print axioms MonogenicSpectralOrigin.leadingInverse_correct
#print axioms MonogenicSpectralOrigin.simple_spectral_ideal
