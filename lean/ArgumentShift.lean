import Lean

namespace ArgumentShift

open Lean.Grind

section Pencil

variable {R : Type} [CommRing R]

/-- The two evaluations of a Poisson pencil whose bracket values lie in `R`.
For superpolynomials the scalar action is by the ground field. A nonzero
scalar is invertible there, even when `R` itself has zero divisors. -/
theorem pencil_pair (s t b c : R)
    (cancel : ∀ x : R, (s - t) * x = 0 → x = 0)
    (atS : b + s * c = 0) (atT : b + t * c = 0) : b = 0 ∧ c = 0 := by
  have difference : (s - t) * c = (b + s * c) - (b + t * c) := by grind
  have zeroProduct : (s - t) * c = 0 := by
    rw [difference, atS, atT]
    grind
  have hc := cancel c zeroProduct
  constructor
  · grind
  · exact hc

end Pencil

section Centralizer

variable {R I : Type} [CommRing R]

/-- The identities needed for the differential argument in the project.
`next g` represents the polynomial `z * g'`. The bracket identities are
hypotheses to be proved for the concrete Poisson superalgebra. -/
structure DifferentialData (R I : Type) [CommRing R] where
  diff : R → R
  bracket : R → R → R
  frozen : R → R → R
  linear : I → R
  quadratic : I → R
  next : I → I
  diff_zero : diff 0 = 0
  diff_bracket : ∀ f g,
    diff (bracket f g) = bracket (diff f) g + bracket f (diff g) + frozen f g
  diff_linear : ∀ i f, bracket (diff (linear i)) f = 0
  frozen_linear : ∀ i f, frozen (linear i) f = 0
  diff_quadratic : ∀ i f, bracket (diff (quadratic i)) f = 2 * bracket (linear (next i)) f
  frozen_quadratic : ∀ i f, frozen (quadratic i) f = -(2 * bracket (linear i) f)

def InCentralizer (d : DifferentialData R I) (f : R) : Prop :=
  (∀ i, d.bracket (d.linear i) f = 0) ∧ (∀ i, d.bracket (d.quadratic i) f = 0)

theorem diff_mem_centralizer (d : DifferentialData R I) {f : R}
    (hf : InCentralizer d f) : InCentralizer d (d.diff f) := by
  constructor
  · intro i
    have h := d.diff_bracket (d.linear i) f
    rw [hf.1 i, d.diff_zero, d.diff_linear, d.frozen_linear] at h
    grind
  · intro i
    have h := d.diff_bracket (d.quadratic i) f
    rw [hf.2 i, d.diff_zero, d.diff_quadratic, d.frozen_quadratic, hf.1 (d.next i), hf.1 i] at h
    grind

def shiftDerivative (d : DifferentialData R I) (f : R) : Nat → R
  | 0 => f
  | n + 1 => d.diff (shiftDerivative d f n)

theorem iterates_mem_centralizer (d : DifferentialData R I) {f : R}
    (hf : InCentralizer d f) (n : Nat) : InCentralizer d (shiftDerivative d f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact diff_mem_centralizer d ih

end Centralizer

section Filtered

variable {A : Type} [Sub A]

/-- Filtered lifting as used in the PBW comparison. Here `lower` supplies
the lift of the leading symbol; all PBW-specific facts are in its hypotheses. -/
theorem inclusion_of_leading_lifts (B C : A → Prop) (degree : A → Nat)
    (atZero : ∀ x, C x → degree x = 0 → B x)
    (lower : ∀ x, C x → 0 < degree x → ∃ y, B y ∧ C (x - y) ∧ degree (x - y) < degree x)
    (restore : ∀ x y, B y → B (x - y) → B x)
    (x : A) (hx : C x) : B x := by
  have byDegree (n : Nat) : ∀ t, degree t ≤ n → C t → B t := by
    induction n with
    | zero =>
      intro t ht hC
      exact atZero t hC (by omega)
    | succ k ih =>
      intro t ht hC
      by_cases hz : degree t = 0
      · exact atZero t hC hz
      · obtain ⟨y, hB, hdiff, hlt⟩ := lower t hC (by omega)
        exact restore t y hB (ih (t - y) (by omega) hdiff)
  exact byDegree (degree x) x (Nat.le_refl _) hx

end Filtered

end ArgumentShift

#print axioms ArgumentShift.pencil_pair
#print axioms ArgumentShift.iterates_mem_centralizer
#print axioms ArgumentShift.inclusion_of_leading_lifts
