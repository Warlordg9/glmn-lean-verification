import QuadraticSpectralOrigin22
import RectangleCoordinateAlgebra

/-! A coordinate-algebra model of the homogeneous (2,2) spectral
intersection. The rectangle algebra is universal for its spectral
equations in the explicitly chosen coordinates. -/

namespace QuadraticSpectralModel
open Lean.Grind
open QuadraticPlanarContraction QuadraticSpectralOrigin22 RectangleCoordinateAlgebra

variable {R S : Type} [CommRing R] [CommRing S]

structure Data (R : Type) [CommRing R] where
  nu1 : R
  nu2 : R
  mu1 : R
  mu2 : R
  gapInv : R
  scale : R
  scaleInv : R
  alphaInv : R
  half : R
  gapUnit : gapInv * (nu2 - nu1) = 1
  alphaUnit : alphaInv * pureX nu2 mu1 mu2 gapInv = 1
  scaleUnit : scaleInv * scale = 1
  halfUnit : half * (1 + 1) = 1
  root : pureY nu1 mu1 mu2 gapInv * scale ^ (1 + 1) =
    pureX nu2 mu1 mu2 gapInv * (-1) ^ (1 + 1)

theorem mapNeg (f : CoefficientMap R S) (a : R) : f.run (-a) = -f.run a := by
  have h := f.add (-a) a
  rw [Ring.neg_add_cancel, f.zero] at h
  grind

theorem mapSub (f : CoefficientMap R S) (a b : R) : f.run (a - b) = f.run a - f.run b := by
  rw [Ring.sub_eq_add_neg, f.add, mapNeg, ← Ring.sub_eq_add_neg]

theorem mapPow (f : CoefficientMap R S) (a : R) (n : Nat) :
    f.run (a ^ n) = f.run a ^ n := by
  induction n with
  | zero => simp only [Semiring.pow_zero, f.one]
  | succ n ih => simp only [Semiring.pow_succ, f.mul, ih]

def Data.map (d : Data R) (f : CoefficientMap R S) : Data S where
  nu1 := f.run d.nu1
  nu2 := f.run d.nu2
  mu1 := f.run d.mu1
  mu2 := f.run d.mu2
  gapInv := f.run d.gapInv
  scale := f.run d.scale
  scaleInv := f.run d.scaleInv
  alphaInv := f.run d.alphaInv
  half := f.run d.half
  gapUnit := by simpa only [f.mul, mapSub, f.one] using congrArg f.run d.gapUnit
  alphaUnit := by
    simpa only [pureX, fromX, f.mul, mapSub, f.one] using congrArg f.run d.alphaUnit
  scaleUnit := by simpa only [f.mul, f.one] using congrArg f.run d.scaleUnit
  halfUnit := by simpa only [f.mul, f.add, f.one] using congrArg f.run d.halfUnit
  root := by
    simpa only [pureX, fromX, pureY, fromY, f.mul, mapSub, mapPow, mapNeg, f.one] using
      congrArg f.run d.root

def scaleSecond (c : R) (p : R × R) : R × R := (p.1, c * p.2)

theorem scaleSecond_cancel (c cInv : R) (unit : cInv * c = 1) (p : R × R) :
    scaleSecond cInv (scaleSecond c p) = p := by
  apply Prod.ext
  · rfl
  · change cInv * (c * p.2) = p.2
    rw [← Semiring.mul_assoc, unit, Semiring.one_mul]

def toSpectral (d : Data R) (p : R × R) : R × R :=
  restore d.nu1 d.gapInv (scaleSecond d.scale (forward 1 p))

def fromSpectral (d : Data R) (p : R × R) : R × R :=
  inverse 1 d.half (scaleSecond d.scaleInv (spectralFactors d.nu1 d.nu2 p))

theorem fromSpectral_toSpectral (d : Data R) (p : R × R) : fromSpectral d (toSpectral d p) = p := by
  unfold fromSpectral toSpectral
  rw [factors_restore _ _ _ _ d.gapUnit, scaleSecond_cancel _ _ d.scaleUnit,
    inverse_forward _ _ d.halfUnit]

theorem toSpectral_fromSpectral (d : Data R) (p : R × R) : toSpectral d (fromSpectral d p) = p := by
  have swappedUnit : d.scale * d.scaleInv = 1 := by rw [CommSemiring.mul_comm, d.scaleUnit]
  unfold fromSpectral toSpectral
  rw [forward_inverse _ _ d.halfUnit, scaleSecond_cancel _ _ swappedUnit,
    restore_factors _ _ _ _ d.gapUnit]

def quadratic (a b : R) (p : R × R) : R := (p.1 - a * p.2) * (p.1 - b * p.2)

theorem transformedIdeal (d : Data R) (p : R × R) (z : R) :
    InIdeal (quadratic d.nu1 d.nu2 (toSpectral d p))
      (quadratic d.mu1 d.mu2 (toSpectral d p)) z ↔
      InIdeal (p.1 * p.1) (p.2 * p.2) z := by
  simpa only [quadratic, toSpectral, scaleSecond, forward, Semiring.one_mul] using
    spectral_origin_rectangle d.nu1 d.nu2 d.mu1 d.mu2 d.gapInv p.1 p.2
      d.scale d.scaleInv d.alphaInv d.half z d.gapUnit d.alphaUnit d.scaleUnit d.halfUnit d.root

private theorem zero_eq_of_sameIdeal {a b c d : R} (eq : ∀ z, InIdeal a b z ↔ InIdeal c d z) :
    (a = 0 ∧ b = 0) ↔ (c = 0 ∧ d = 0) := by
  have vanishes {i j z : R} (hi : i = 0) (hj : j = 0) (member : InIdeal i j z) : z = 0 := by
    obtain ⟨r, s, h⟩ := member
    rw [h, hi, hj, Semiring.mul_zero, Semiring.mul_zero, Semiring.add_zero]
  have ownA (i j : R) : InIdeal i j i := ⟨1, 0, by grind⟩
  have ownB (i j : R) : InIdeal i j j := ⟨0, 1, by grind⟩
  constructor
  · intro ⟨ha, hb⟩
    exact ⟨vanishes ha hb ((eq c).2 (ownA c d)), vanishes ha hb ((eq d).2 (ownB c d))⟩
  · intro ⟨hc, hd⟩
    exact ⟨vanishes hc hd ((eq a).1 (ownA a b)), vanishes hc hd ((eq b).1 (ownB a b))⟩

theorem transformedZeros (d : Data R) (p : R × R) :
    (quadratic d.nu1 d.nu2 (toSpectral d p) = 0 ∧
      quadratic d.mu1 d.mu2 (toSpectral d p) = 0) ↔
    (p.1 * p.1 = 0 ∧ p.2 * p.2 = 0) :=
  zero_eq_of_sameIdeal (transformedIdeal d p)

abbrev SpectralSolutions (d : Data R) :=
  {p : R × R // quadratic d.nu1 d.nu2 p = 0 ∧ quadratic d.mu1 d.mu2 p = 0}

abbrev RectangularSolutions (R : Type) [CommRing R] :=
  {p : R × R // p.1 * p.1 = 0 ∧ p.2 * p.2 = 0}

def spectralSolution (d : Data R) (p : RectangularSolutions R) : SpectralSolutions d :=
  ⟨toSpectral d p.val, (transformedZeros d p.val).2 p.property⟩

def rectangleSolution (d : Data R) (p : SpectralSolutions d) : RectangularSolutions R :=
  ⟨fromSpectral d p.val, (transformedZeros d _).1 (by
    rw [toSpectral_fromSpectral]
    exact p.property)⟩

theorem spectralSolution_roundtrip (d : Data R) (p : SpectralSolutions d) :
    spectralSolution d (rectangleSolution d p) = p := by
  apply Subtype.ext
  exact toSpectral_fromSpectral d p.val

theorem rectangleSolution_roundtrip (d : Data R) (p : RectangularSolutions R) :
    rectangleSolution d (spectralSolution d p) = p := by
  apply Subtype.ext
  exact fromSpectral_toSpectral d p.val

def rectangleScalarMap (R : Type) [CommRing R] : CoefficientMap R (Rectangle R) where
  run := scalar
  zero := scalar_zero
  one := scalar_one
  add := scalar_add
  mul := scalar_mul

/-- Distinguished coordinates in the actual rectangle algebra
satisfying both homogeneous spectral equations. -/
def distinguishedSpectral (d : Data R) : SpectralSolutions (d.map (rectangleScalarMap R)) :=
  spectralSolution (d.map (rectangleScalarMap R)) ⟨(x, y), x_square_zero, y_square_zero⟩

def rectangleEvaluate (f : CoefficientMap R S) (p : RectangularSolutions S) :
    CoefficientMap (Rectangle R) S where
  run := evaluate f p.val.1 p.val.2
  zero := by rw [← scalar_zero, evaluate_scalar, f.zero]
  one := by rw [← scalar_one, evaluate_scalar, f.one]
  add := evaluate_add f p.val.1 p.val.2
  mul := evaluate_mul f p.val.1 p.val.2 p.property.1 p.property.2

/-- The change of coordinates is natural even for target rings with
nilpotents. The scalar map is the restriction of the evaluation map. -/
theorem distinguishedSpectral_natural (d : Data R) (f : CoefficientMap R S)
    (g : CoefficientMap (Rectangle R) S) (scalarCompatibility : ∀ a, g.run (scalar a) = f.run a) :
    (g.run (distinguishedSpectral d).val.1, g.run (distinguishedSpectral d).val.2) =
      toSpectral (d.map f) (g.run x, g.run y) := by
  simp only [distinguishedSpectral, spectralSolution, toSpectral, scaleSecond, forward,
    restore, Data.map, rectangleScalarMap, g.add, g.mul, mapSub, g.one, scalarCompatibility]

/-- The canonical extension associated to a solution of the spectral
equations in a commutative test ring. -/
def evaluateSpectral (d : Data R) (f : CoefficientMap R S) (p : SpectralSolutions (d.map f)) :
    CoefficientMap (Rectangle R) S :=
  rectangleEvaluate f (rectangleSolution (d.map f) p)

theorem evaluateSpectral_scalar (d : Data R) (f : CoefficientMap R S)
    (p : SpectralSolutions (d.map f)) (a : R) :
    (evaluateSpectral d f p).run (scalar a) = f.run a :=
  evaluate_scalar _ _ _ a

theorem evaluateSpectral_generators (d : Data R) (f : CoefficientMap R S)
    (p : SpectralSolutions (d.map f)) :
    ((evaluateSpectral d f p).run (distinguishedSpectral d).val.1,
      (evaluateSpectral d f p).run (distinguishedSpectral d).val.2) = p.val := by
  rw [distinguishedSpectral_natural d f _ (evaluateSpectral_scalar d f p)]
  simp only [evaluateSpectral, rectangleEvaluate, evaluate_x, evaluate_y, rectangleSolution]
  exact toSpectral_fromSpectral _ _

theorem evaluateSpectral_unique (d : Data R) (f : CoefficientMap R S)
    (p : SpectralSolutions (d.map f)) (g : CoefficientMap (Rectangle R) S)
    (agreeScalars : ∀ a, g.run (scalar a) = f.run a)
    (agreeGenerators :
      (g.run (distinguishedSpectral d).val.1, g.run (distinguishedSpectral d).val.2) = p.val)
    (a : Rectangle R) : g.run a = (evaluateSpectral d f p).run a := by
  have pairEq : (g.run x, g.run y) = (rectangleSolution (d.map f) p).val := by
    change (g.run x, g.run y) = fromSpectral (d.map f) p.val
    rw [← agreeGenerators, distinguishedSpectral_natural d f g agreeScalars,
      fromSpectral_toSpectral]
  exact evaluate_unique f _ _ g.run g.add g.mul agreeScalars
    (congrArg Prod.fst pairEq) (congrArg Prod.snd pairEq) a

end QuadraticSpectralModel

#print axioms QuadraticSpectralModel.transformedIdeal
#print axioms QuadraticSpectralModel.spectralSolution_roundtrip
#print axioms QuadraticSpectralModel.rectangleSolution_roundtrip
#print axioms QuadraticSpectralModel.evaluateSpectral_generators
#print axioms QuadraticSpectralModel.evaluateSpectral_unique
