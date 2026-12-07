import QuadraticPlanarContraction

/-! The rectangular deformation occurs in the fixed-slope spectral family
for the shifts \((-1,1\mid-2,2)\). The certificate is valid over polynomial
rings as well as over any test ring with 3 invertible. -/
namespace RectangularSpectralSmoothing

open Lean.Grind QuadraticPlanarContraction

variable {R : Type} [CommRing R]

def rootProduct (x s : R) : R := x*(x-s)

def evenEquation (x t s : R) : R := rootProduct x s-rootProduct t s

def oddEquation (x t s : R) : R :=
  rootProduct x s-(1+1+1+1)*rootProduct t s

/-- The two pairs of generators define the exact same ideal, including
over nonreduced algebras and at the coincident four-point fibre. -/
theorem ideal_eq (x t s invThree z : R)
    (unit : invThree*(1+1+1)=1) :
    InIdeal (evenEquation x t s) (oddEquation x t s) z ↔
      InIdeal (rootProduct x s) (rootProduct t s) z := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a+b,-a-(1+1+1+1)*b,?_⟩
    unfold evenEquation oddEquation at h
    grind
  · rintro ⟨a,b,h⟩
    let c := invThree*(a+b)
    have cs : c*(1+1+1)=a+b := by
      unfold c
      calc
        (invThree*(a+b))*(1+1+1) = (invThree*(1+1+1))*(a+b) := by grind
        _ = a+b := by rw [unit,Semiring.one_mul]
    refine ⟨a+c,-c,?_⟩
    unfold evenEquation oddEquation
    grind

theorem at_origin (x t invThree z : R) (unit : invThree*(1+1+1)=1) :
    InIdeal (evenEquation x t 0) (oddEquation x t 0) z ↔
      InIdeal (x*x) (t*t) z := by
  rw [ideal_eq x t 0 invThree z unit]
  simp [rootProduct,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero]

section Field

variable {K : Type} [Field K]

theorem points (x t s invThree : K) (unit : invThree*(1+1+1)=1) :
    evenEquation x t s=0 ∧ oddEquation x t s=0 ↔
      (x=0 ∨ x=s) ∧ (t=0 ∨ t=s) := by
  constructor
  · rintro ⟨e,o⟩
    have collapse : (1+1+1)*rootProduct t s=0 := by
      simp only [evenEquation,oddEquation] at e o
      grind
    have fact : rootProduct t s=0 := by
      have := congrArg (invThree*·) collapse
      rwa [← Semiring.mul_assoc,unit,Semiring.one_mul,Semiring.mul_zero] at this
    have first : rootProduct x s=0 := by unfold evenEquation at e; grind
    unfold rootProduct at first fact
    refine ⟨?_,?_⟩
    · exact (Field.of_mul_eq_zero first).imp id (fun h => by grind)
    · exact (Field.of_mul_eq_zero fact).imp id (fun h => by grind)
  · rintro ⟨left,right⟩
    have px : rootProduct x s=0 := by rcases left with left | left <;> unfold rootProduct <;> grind
    have pt : rootProduct t s=0 := by rcases right with right | right <;> unfold rootProduct <;> grind
    unfold evenEquation oddEquation
    rw [px,pt]
    simp [Semiring.mul_zero,AddCommGroup.sub_self]

end Field
end RectangularSpectralSmoothing

#print axioms RectangularSpectralSmoothing.ideal_eq
#print axioms RectangularSpectralSmoothing.at_origin
#print axioms RectangularSpectralSmoothing.points
