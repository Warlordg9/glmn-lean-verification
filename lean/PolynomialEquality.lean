import Lean

/-! Algebraic steps of the polynomial centralizer proof. The planar Procesi
bundle and the concrete Poisson bracket are supplied by the written proof. -/
namespace PolynomialEquality
open Lean.Grind

section Pairing
variable {P A : Type} [Ring P] [Zero A]

/-- The factorisation of a partial sign component and a perfect full sign
pairing make the invariant action on the first sign component faithful. -/
theorem faithful_from_sign_pairing
    (project : P → A) (firstSign : P → Prop) (partialSign : P → P)
    (a : P)
    (perfect : (∀ b, project (a * b) = 0) → a = 0)
    (fullSign : ∀ b, project (a * b) = project (a * partialSign b))
    (factorisation : ∀ b, ∃ l : List (P × P),
      (∀ z ∈ l, firstSign z.1) ∧ partialSign b = (l.map fun z => z.1*z.2).sum)
    (annihilates : ∀ x, firstSign x → a * x = 0)
    (projectZero : project 0 = 0) : a = 0 := by
  have kills : ∀ l : List (P × P), (∀ z ∈ l, firstSign z.1) →
      a * (l.map fun z => z.1*z.2).sum = 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact Semiring.mul_zero a
    | cons h t ih =>
      intro hl
      have hh := annihilates h.1 (hl h (by simp))
      have ht := ih (fun z hz => hl z (by simp [hz]))
      simp only [List.map_cons, List.sum_cons, Semiring.left_distrib, ← Semiring.mul_assoc,
        hh, Semiring.zero_mul, ht, AddCommMonoid.zero_add]
  apply perfect
  intro b
  obtain ⟨l, hl, heq⟩ := factorisation b
  rw [fullSign b, heq, kills l hl, projectZero]

end Pairing

section Weights
variable {I K : Type} [Field K]

/-- A commuting matrix entry between two different joint weights is zero. -/
theorem joint_weight_entry_zero (J : Type) (w : J → I → K)
    (separates : ∀ i j, i ≠ j → ∃ t, w t i ≠ w t j)
    (x : I → I → K)
    (commutes : ∀ t i j, w t i * x i j = x i j * w t j) :
    ∀ i j, i ≠ j → x i j = 0 := by
  intro i j h
  obtain ⟨t, ht⟩ := separates i j h
  have nonzero : w t i - w t j ≠ 0 := by grind
  have inv := Field.mul_inv_cancel nonzero
  have equation := commutes t i j
  grind

end Weights

section PolynomialLift
variable {R : Type}

/-- A saturation proof: a submodule with torsion-free quotient contains
an element whenever it contains a nonzero scalar multiple. Here `q` is
an additive quotient with its scalar action given by `acts`. -/
theorem membership_of_generic_membership {K M : Type} [Zero K] [Zero M]
    (q : R → M) (acts : K → M → M) (B : R → Prop) (smul : K → R → R)
    (ker : ∀ x, B x ↔ q x = 0)
    (linear : ∀ a x, q (smul a x) = acts a (q x))
    (torsionFree : ∀ a y, a ≠ 0 → acts a y = 0 → y = 0)
    (x : R) (generic : ∃ a : K, a ≠ 0 ∧ B (smul a x)) : B x := by
  obtain ⟨a, ha, hx⟩ := generic
  have z := (ker _).1 hx
  rw [linear] at z
  exact (ker x).2 (torsionFree a (q x) ha z)

variable [Ring R]

/-- Lifting each successive lowest piece of a bounded filtration suffices
for equality. No completion or inversion of coefficients is needed. -/
theorem equality_from_nilpotent_filtration
    (A C : R → Prop) (F : Nat → R → Prop) (bound : Nat)
    (zero : A 0) (add : ∀ a b, A a → A b → A (a+b))
    (contained : ∀ a, A a → C a)
    (sub : ∀ a b, C a → C b → C (a-b))
    (atZero : ∀ f, F 0 f) (ends : ∀ f, F bound f → f = 0)
    (lift : ∀ k, k < bound → ∀ f, C f → F k f → ∃ p, A p ∧ F (k+1) (f-p)) :
    ∀ f, C f ↔ A f := by
  intro f
  refine ⟨?_, contained f⟩
  intro hf
  have approximate : ∀ k, k ≤ bound → ∃ p, A p ∧ C (f-p) ∧ F k (f-p) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, zero, sub f 0 hf (contained 0 zero), atZero _⟩
    | succ k ih =>
      intro le
      obtain ⟨p, hp, hcp, hfp⟩ := ih (by omega)
      obtain ⟨q, hq, hfq⟩ := lift k (by omega) (f-p) hcp hfp
      have plus := add p q hp hq
      have same : f-(p+q) = f-p-q := by grind
      exact ⟨p+q, plus, sub f _ hf (contained _ plus), same ▸ hfq⟩
  obtain ⟨p, hp, _, hfp⟩ := approximate bound (Nat.le_refl _)
  have diff := ends (f-p) hfp
  have same : f = p := by grind
  exact same ▸ hp

end PolynomialLift
end PolynomialEquality

#print axioms PolynomialEquality.faithful_from_sign_pairing
#print axioms PolynomialEquality.joint_weight_entry_zero
#print axioms PolynomialEquality.membership_of_generic_membership
#print axioms PolynomialEquality.equality_from_nilpotent_filtration
