import SpectralIncidenceJacobian

/-! First-order equation for a mixed-parity collision at infinity.
The pencil gradients are normalized by their nonzero slope derivatives. -/
namespace SpectralInfinityVelocity

open Lean.Grind

variable {K : Type} [Field K]

/-- Distinct normalized slopes give a nondegenerate linearized pair. -/
theorem transverse_linear_map (p q : K) (transverse : p≠q) :
    ∀ l w : K, l+p*w=0 → l+q*w=0 → l=0 ∧ w=0 := by
  have det : (1 : K)*q-p*1≠0 := by
    intro eq
    apply transverse
    grind
  have test := (SpectralIncidenceJacobian.jacobian_zero_kernel 1 p 1 q).mp det
  simpa only [Semiring.one_mul] using test

/-- At the common point at infinity, the normalized first-order
equations are \(l+p v=u_i\) and \(l+q v=u_j\). -/
theorem projective_velocity (u v p q l w : K) (transverse : p≠q)
    (first : l+p*w=u) (second : l+q*w=v) :
    w=(u-v)/(p-q) ∧ l=u-p*w := by
  have nonzero : p-q≠0 := by
    intro eq
    apply transverse
    grind
  have inv : ((u-v)/(p-q))*(p-q)=u-v := Field.div_mul_cancel nonzero
  have eq : (w-(u-v)/(p-q))*(p-q)=0 := by grind
  have solved := (Field.of_mul_eq_zero eq).resolve_right nonzero
  exact ⟨by grind,by grind⟩

/-- Distinct velocities of the colliding slopes force nonzero velocity
of the local coordinate transverse to the line at infinity. -/
theorem simple_pole (u v p q l w : K) (transverse : p≠q) (distinct : u≠v)
    (first : l+p*w=u) (second : l+q*w=v) :
    w≠0 ∧ w*(p-q)=u-v := by
  have solved := (projective_velocity u v p q l w transverse first second).1
  constructor
  · intro zero
    apply distinct
    grind
  · grind

end SpectralInfinityVelocity

#print axioms SpectralInfinityVelocity.transverse_linear_map
#print axioms SpectralInfinityVelocity.projective_velocity
#print axioms SpectralInfinityVelocity.simple_pole
