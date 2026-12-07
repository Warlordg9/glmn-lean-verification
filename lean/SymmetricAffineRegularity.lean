import ConcretePoissonShiftCoefficients

/-! A nontrivial scalar translation makes a symmetric-algebra element
left regular, even when the algebra contains odd nilpotents. -/
namespace SymmetricAffineRegularity

open Lean.Grind TensorPresentation
open SymmetricTranslation (Offset shift shift_mul shift_coeff shift_zero)
open PoissonShiftCoefficients (eval coefficients_zero_off)
open ConcretePoissonShiftCoefficients (polynomial_shift)
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => Symmetric K m n

private def timesLinear (L : 𝒮) (c : K) (previous : 𝒮) : List 𝒮 → List 𝒮
  | [] => [(coeff c : 𝒮)*previous]
  | x::xs => (L*x+(coeff c : 𝒮)*previous)::timesLinear L c x xs

private theorem eval_timesLinear (t : K) (L : 𝒮) (c : K) (xs : List 𝒮) (previous : 𝒮) :
    eval t (timesLinear L c previous xs)=
      (coeff c : 𝒮)*previous + (L+coeff (t*c))*eval t xs := by
  induction xs generalizing previous with
  | nil =>
    simp only [timesLinear,eval,Semiring.mul_zero,AddCommMonoid.add_zero]
  | cons x xs ih =>
    rw [timesLinear,eval,ih x,eval]
    simp only [coeff_mul,Semiring.left_distrib,Semiring.right_distrib,Semiring.mul_assoc]
    have commute (z : 𝒮) : L*(coeff t*z)=coeff t*(L*z) := by
      rw [← Semiring.mul_assoc L,← TensorPresentation.coeff_central _ t L,Semiring.mul_assoc]
    have commute' (z : 𝒮) : coeff c*(coeff t*z)=coeff t*(coeff c*z) := by
      rw [← Semiring.mul_assoc (coeff c : 𝒮),← TensorPresentation.coeff_central _ t (coeff c : 𝒮),
        Semiring.mul_assoc]
    rw [commute,commute']
    grind

private theorem cancel_scalar (c : K) (hc : c≠0) (x : 𝒮)
    (zero : (coeff c : 𝒮)*x=0) : x=0 := by
  have e := congrArg (fun y : 𝒮 => (coeff c⁻¹ : 𝒮)*y) zero
  rw [← Semiring.mul_assoc,← coeff_mul,Field.inv_mul_cancel hc,coeff_one,
    Semiring.one_mul,Semiring.mul_zero] at e
  exact e

private theorem timesLinear_zero (L : 𝒮) (c : K) (hc : c≠0) (xs : List 𝒮) (previous : 𝒮)
    (all : ∀ a ∈ timesLinear L c previous xs, a=0) :
    previous=0 ∧ ∀ x ∈ xs, x=0 := by
  induction xs generalizing previous with
  | nil =>
    have zero := all ((coeff c : 𝒮)*previous) (by simp [timesLinear])
    exact ⟨cancel_scalar c hc previous zero, by simp⟩
  | cons x xs ih =>
    obtain ⟨xz,tail⟩ := ih x (fun y hy => all y (List.mem_cons.2 (.inr hy)))
    have z := all (L*x+(coeff c : 𝒮)*previous) (List.mem_cons.2 (.inl rfl))
    rw [xz,Semiring.mul_zero,AddCommMonoid.zero_add] at z
    refine ⟨cancel_scalar c hc previous z, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with eql | ht
    · exact eql.trans xz
    · exact tail _ ht

private theorem eval_zero_list (t : K) (xs : List 𝒮) (h : ∀ x ∈ xs, x=0) : eval t xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [eval,h a (by simp),ih (fun x hx => h x (by simp [hx])),
      Semiring.mul_zero,AddCommMonoid.zero_add]

variable [IsCharP K 0]

theorem regular_of_affine_shift (L : 𝒮) (c : K) (cNonzero : c≠0) (offset : Offset K m n)
    (shifted : ∀ t, shift (fun i => t*offset i) L = L+coeff (t*c))
    {x : 𝒮} (hx : L*x=0) : x=0 := by
  obtain ⟨xs,hxs⟩ := polynomial_shift offset x
  have vanishes (t : K) : eval t (timesLinear L c 0 xs)=0 := by
    rw [eval_timesLinear,Semiring.mul_zero,AddCommMonoid.zero_add,hxs,← shifted,← shift_mul,hx]
    exact shift_coeff _ 0
  have z := coefficients_zero_off (0 : K) _ (fun t _ => vanishes t)
  have terms := (timesLinear_zero L c cNonzero xs 0 z).2
  have out := eval_zero_list 0 xs terms
  rw [hxs] at out
  have e : (fun i => (0 : K)*offset i) = fun _ => 0 :=
    funext (fun _ => Semiring.zero_mul _)
  rw [e,shift_zero] at out
  exact out

end SymmetricAffineRegularity

#print axioms SymmetricAffineRegularity.regular_of_affine_shift
