import Lean

namespace RankThree

open Lean.Grind

def bit (value : Bool) : Int := if value then 1 else 0

/-- The possible exterior factors of a weight-zero monomial in `gl(2|1)`.
`x,y` are the exponents of E12,E21. `u,v,r,s` record E13,E31,E23,E32. -/
theorem zero_weight_shapes (x y : Nat) (u v r s : Bool) :
    ((x : Int) - (y : Int) + bit u - bit v = 0 ∧
      (y : Int) - (x : Int) + bit r - bit s = 0) ↔
    (u = false ∧ v = false ∧ r = false ∧ s = false ∧ x = y) ∨
    (u = true ∧ v = true ∧ r = false ∧ s = false ∧ x = y) ∨
    (u = false ∧ v = false ∧ r = true ∧ s = true ∧ x = y) ∨
    (u = false ∧ v = true ∧ r = true ∧ s = false ∧ x = y + 1) ∨
    (u = true ∧ v = false ∧ r = false ∧ s = true ∧ y = x + 1) ∨
    (u = true ∧ v = true ∧ r = true ∧ s = true ∧ x = y) := by
  cases u <;> cases v <;> cases r <;> cases s <;> simp [bit] <;> omega

structure Coefficients (R : Type) where
  p : R
  q : R
  forward : R
  backward : R

section Kernel

variable {R : Type} [CommRing R]

/-- Coordinates of `{H,f}` on `P,Q,B,C`. The 1 and `P*Q` coordinates
vanish. `h` is the coefficient-ring variable H and `delta` is Δ. -/
def adH (h rho delta : R) (z : Coefficients R) : Coefficients R :=
  ⟨(z.forward - z.backward) * h * (1 - rho),
    -(z.forward - z.backward) * h,
    z.p - (1 - rho) * z.q - delta * z.forward,
    -(z.p - (1 - rho) * z.q) + delta * z.backward⟩

def InKernel (h rho delta : R) (z : Coefficients R) : Prop :=
  (adH h rho delta z).p = 0 ∧ (adH h rho delta z).q = 0 ∧
  (adH h rho delta z).forward = 0 ∧ (adH h rho delta z).backward = 0

/-- The nonzero-divisor hypothesis is applied to the coefficient of Q.
The two free coordinates multiply `K=(1-ρ)P+Q` and `J=ΔP+B+C`. -/
theorem kernel_iff (h rho delta : R) (z : Coefficients R)
    (cancelH : ∀ x : R, x * h = 0 → x = 0) :
    InKernel h rho delta z ↔
      z.forward = z.backward ∧ z.p = (1 - rho) * z.q + delta * z.forward := by
  simp only [InKernel, adH]
  constructor
  · rintro ⟨_, hq, hb, _⟩
    have hp : (z.forward - z.backward) * h = 0 := by grind
    have hz := cancelH _ hp
    exact ⟨by grind, by grind⟩
  · rintro ⟨heq, hp⟩
    rw [← heq, hp]
    exact ⟨by grind, by grind, by grind, by grind⟩

end Kernel

end RankThree

#print axioms RankThree.zero_weight_shapes
#print axioms RankThree.kernel_iff
