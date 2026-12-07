import SymmetricKernelCommutativity
import ClassicalShiftPoisson

/-! The common quadratic kernel commutes with the classical
shift-of-argument algebra for the frozen bracket as well. This uses
the translated Casimir identity and coefficient separation. -/
namespace SymmetricKernelFrozenShift

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open SymmetricPoissonPencil
open SymmetricPoissonLaws (Homogeneous)
open SymmetricTranslation (Offset diagonalOffset shift shift_coeff)
open ShiftCentralizerAssembly (ClassicalKernel)
open QuasiderivativeShiftAlgebra (ClassicalGenerated classicalIterate)
open PoissonShiftCommutation (Invariant)
open PoissonShiftCoefficients (eval coefficients_zero_off)
open TraceCoefficientEvaluation (descending classical_shift_trace member_descending)
open SugawaraLeadingSymbol (classicalTraceCoefficient)
open SymmetricKernelCommutativity (classical_kernel_poisson_commutative)
open ClassicalShiftPoisson (inside_classical_kernel classical_generated_even)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

omit [IsCharP K 0] in
private theorem scalar_regular (t : K) (hn : t ≠ 0) (y : S K m n)
    (ann : (coeff t : S K m n)*y = 0) : y = 0 := by
  have eq := congrArg (fun z : S K m n => (coeff t⁻¹ : S K m n)*z) ann
  change (coeff t⁻¹ : S K m n)*((coeff t : S K m n)*y) = (coeff t⁻¹ : S K m n)*0 at eq
  rwa [← Semiring.mul_assoc,← coeff_mul,CommSemiring.mul_comm t⁻¹ t,
    Field.mul_inv_cancel hn,coeff_one,Semiring.one_mul,Semiring.mul_zero] at eq

omit [IsCharP K 0] in
private theorem eval_map (f : S K m n → S K m n) (zero : f 0 = 0)
    (add : ∀ a b, f (a+b) = f a+f b)
    (scale : ∀ (t : K) a, f ((coeff t : S K m n)*a) = (coeff t : S K m n)*f a)
    (t : K) (xs : List (S K m n)) : f (eval t xs) = eval t (xs.map f) := by
  induction xs with
  | nil => exact zero
  | cons a xs ih =>
    rw [eval,add,scale,ih]
    rfl

omit [IsCharP K 0] in
private theorem eval_zero_at_every_coefficient (t : K) (xs : List (S K m n))
    (all : ∀ a ∈ xs, a = 0) : eval t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [eval,all a List.mem_cons_self,ih (fun u hu => all u (List.mem_cons_of_mem _ hu)),
      Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem frozen_coefficient_right (c : Offset K m n) (x : S K m n) (q : K) :
    frozen c x (coeff q) = 0 := by
  unfold frozen translated
  rw [shift_coeff,poisson_coeff_right,poisson_coeff_right]
  have zero : shift c (0 : S K m n) = 0 := shift_coeff c 0
  rw [zero,AddCommGroup.sub_self]

/-- If an element commutes with each ordinary coefficient of a
translated homogeneous invariant, it commutes with every coefficient
for the frozen bracket too. -/
theorem frozen_shifted_invariant_coefficients (c : Offset K m n) (x z : S K m n) (p : Bool)
    (parity : Homogeneous p z) (invariant : Invariant z)
    (xs : List (S K m n)) (translation : ∀ t, eval t xs = shift (fun i => t*c i) z)
    (ordinary : ∀ a ∈ xs, poisson x a = 0) : ∀ a ∈ xs, frozen c x a = 0 := by
  intro a ha
  apply coefficients_zero_off (0 : K) (xs.map fun y => frozen c x y) ?_ _
    (List.mem_map.2 ⟨a,ha,rfl⟩)
  intro t tNZ
  have ordinary_eval : poisson x (eval t xs) = 0 := by
    rw [eval_map (poisson x) (poisson_coeff_right 0 x) (poisson_add_right x)
      (fun r y => poisson_scale_right r x y)]
    apply eval_zero_at_every_coefficient
    intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hb
    exact ordinary u hu
  rw [← eval_map (frozen c x) (frozen_coefficient_right c x 0)
    (frozen_add_right c x) (fun r y => frozen_scale_right c r x y)]
  have translated_zero : translated (fun i => t*c i) x (eval t xs) = 0 := by
    rw [translation t]
    exact PoissonShiftCommutation.shifted_invariant_right _ p parity invariant x
  rw [AffinePoissonPencil.affine_pencil,ordinary_eval,AddCommMonoid.zero_add] at translated_zero
  exact scalar_regular t tNZ _ translated_zero

private theorem factorial_positive (r : Nat) : 0 < PBWDeletion.factorial r := by
  induction r with
  | zero => decide
  | succ r ih => simp only [PBWDeletion.factorial]; exact Nat.mul_pos (Nat.zero_lt_succ _) ih

private theorem factorial_nonzero (r : Nat) : (Nat.cast (PBWDeletion.factorial r) : K) ≠ 0 :=
  Field.natCast_ne_zero (Nat.ne_of_gt (factorial_positive r))

omit [IsCharP K 0] in
private theorem index_of_descending (f : Nat → S K m n) (k : Nat) {a : S K m n}
    (mem : a ∈ descending f k) : ∃ d, d ≤ k ∧ f d = a := by
  induction k with
  | zero =>
    have eq : a = f 0 := List.mem_singleton.1 mem
    exact ⟨0,Nat.le_refl _,eq.symm⟩
  | succ k ih =>
    change a ∈ f (k+1) :: descending f k at mem
    rcases List.mem_cons.1 mem with eq | tail
    · exact ⟨k+1,Nat.le_refl _,eq.symm⟩
    · obtain ⟨d,hd,eq⟩ := ih tail
      exact ⟨d,Nat.le_trans hd (Nat.le_succ k),eq⟩

private theorem ordinary_trace_coefficient (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (hx : ClassicalKernel mu x) (k d : Nat) (hd : d≤k) :
    poisson x (classicalTraceCoefficient mu k d) = 0 := by
  let r := k-d
  have degree : d+r=k := by dsimp [r]; omega
  have gen : ClassicalGenerated mu d (classicalIterate mu d r) := .differentiate d r
  have h := classical_kernel_poisson_commutative mu simple hx (inside_classical_kernel mu simple gen)
  rw [SupertraceTaylor.derivative_taylor,degree] at h
  change poisson x ((coeff (Nat.cast (PBWDeletion.factorial r)) : S K m n)*
    classicalTraceCoefficient mu k d) = 0 at h
  rw [poisson_scale_right] at h
  exact scalar_regular _ (factorial_nonzero r) _ h

theorem frozen_trace_coefficient (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (hx : ClassicalKernel mu x) (k d : Nat) (hd : d≤k) :
    frozen (diagonalOffset mu) x (classicalTraceCoefficient mu k d) = 0 := by
  let cs := descending (classicalTraceCoefficient mu k) k
  apply frozen_shifted_invariant_coefficients (diagonalOffset mu) x
    (FiniteSupertraceCenter.classicalCasimir k) false
    (PoissonShiftCommutation.classical_supertrace_homogeneous k)
    (fun a => FiniteSupertraceCenter.classical_hamiltonian_casimir a k) cs
    (fun t => classical_shift_trace t mu k) _ _
    (member_descending _ hd)
  intro a ha
  obtain ⟨e,he,rfl⟩ := index_of_descending _ k ha
  exact ordinary_trace_coefficient mu simple hx k e he

/-- All generated shifts commute with the quadratic kernel for both
Poisson brackets of the argument-shift pencil. -/
theorem classical_kernel_with_generated (mu : I → K) (simple : Function.Injective mu)
    {d : Nat} {x y : S K m n} (hx : ClassicalKernel mu x) (hy : ClassicalGenerated mu d y) :
    poisson x y = 0 ∧ frozen (diagonalOffset mu) x y = 0 := by
  refine ⟨classical_kernel_poisson_commutative mu simple hx (inside_classical_kernel mu simple hy),?_⟩
  let c := diagonalOffset mu
  have xEven := SymmetricKernelOddBalance.classical_kernel_even mu simple hx
  induction hy with
  | scalar b => exact frozen_coefficient_right c x b
  | differentiate d r =>
    rw [SupertraceTaylor.derivative_taylor]
    change frozen c x ((coeff (Nat.cast (PBWDeletion.factorial r)) : S K m n)*
      classicalTraceCoefficient mu (d+r) d) = 0
    rw [frozen_scale_right,frozen_trace_coefficient mu simple hx (d+r) d (by omega),Semiring.mul_zero]
  | add h₁ h₂ ih₁ ih₂ =>
    rw [frozen_add_right,ih₁,ih₂,AddCommMonoid.zero_add]
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [AffinePoissonPencil.frozen_super_leibniz c false false _ xEven
      (classical_generated_even mu h₁),ih₁,ih₂,Semiring.zero_mul,Semiring.mul_zero]
    exact AddCommMonoid.zero_add _

/-- Arbitrary finite sums of generated homogeneous elements satisfy
the same two centralizing identities. -/
theorem classical_kernel_with_generated_sum (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (hx : ClassicalKernel mu x) (ys : List (S K m n))
    (generated : ∀ y ∈ ys, ∃ d, ClassicalGenerated mu d y) :
    poisson x ys.sum = 0 ∧ frozen (diagonalOffset mu) x ys.sum = 0 := by
  induction ys with
  | nil => exact ⟨poisson_coeff_right 0 x,frozen_coefficient_right _ x 0⟩
  | cons y ys ih =>
    obtain ⟨d,hd⟩ := generated y List.mem_cons_self
    have head := classical_kernel_with_generated mu simple hx hd
    have tail := ih (fun u hu => generated u (List.mem_cons_of_mem _ hu))
    change poisson x (y+ys.sum) = 0 ∧ frozen (diagonalOffset mu) x (y+ys.sum) = 0
    rw [poisson_add_right,frozen_add_right,head.1,head.2,tail.1,tail.2,AddCommMonoid.zero_add]
    exact ⟨rfl,rfl⟩

end SymmetricKernelFrozenShift

#print axioms SymmetricKernelFrozenShift.frozen_shifted_invariant_coefficients
#print axioms SymmetricKernelFrozenShift.frozen_trace_coefficient
#print axioms SymmetricKernelFrozenShift.classical_kernel_with_generated
#print axioms SymmetricKernelFrozenShift.classical_kernel_with_generated_sum
