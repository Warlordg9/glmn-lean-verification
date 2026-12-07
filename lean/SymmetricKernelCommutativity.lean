import SymmetricSupertransposeKernel
import SymmetricKernelOddBalance
import SymmetricBalancedWords
import GeneralRank

/-! The quadratic common kernel in S(gl(m|n)) is Poisson
commutative for a simple diagonal shift. The lowest off-diagonal
degree excludes a negative eigenvector of supertranspose. -/
namespace SymmetricKernelCommutativity

open Lean.Grind TensorPresentation HamiltonianPBWComparison PBWFiltration
open SymmetricOffDiagonal SymmetricSupertranspose
open SymmetricKernelWeights (lowest_word_paired)
open SymmetricKernelOddBalance (classical_kernel_even)
open SymmetricBalancedWords (theta_paired_word)
open SymmetricPoissonPencil (poisson poisson_coeff_left poisson_coeff_right)
open ShiftCentralizerAssembly (ClassicalKernel classical_kernel_iff classical_quadratics_commute)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

private theorem eq_zero_of_eq_neg (x : S K m n) (eq : x = -x) : x = 0 := by
  let c : K := (1 : K)+1
  have nz : c ≠ 0 := by
    intro impossible
    have e := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at e
    exact (by decide : ¬ (2 % 0 = 0)) (e.1 impossible)
  have doubled : x+x = 0 :=
    (congrArg (fun y : S K m n => y+x) eq).trans (AddCommGroup.neg_add_cancel _)
  have killed : (coeff c : S K m n)*x = 0 := by
    change (coeff ((1 : K)+1) : S K m n)*x = 0
    rw [coeff_add,Semiring.right_distrib,coeff_one,Semiring.one_mul,doubled]
  have result := congrArg (fun y : S K m n => (coeff c⁻¹ : S K m n)*y) killed
  change (coeff c⁻¹ : S K m n)*((coeff c : S K m n)*x) = (coeff c⁻¹ : S K m n)*0 at result
  rwa [← Semiring.mul_assoc,← coeff_mul,CommSemiring.mul_comm c⁻¹ c,
    Field.mul_inv_cancel nz,coeff_one,Semiring.one_mul,Semiring.mul_zero] at result

omit [IsCharP K 0] in
private theorem combination_zero_of_term_zero (xs : List (K × RootWord m n))
    (h : ∀ t ∈ xs, t.1=0) : combination false xs = 0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change (coeff t.1 : S K m n)*sWord t.2.val + combination false xs = 0
    rw [h t List.mem_cons_self,coeff_zero,Semiring.zero_mul,AddCommMonoid.zero_add,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

omit [IsCharP K 0] in
private theorem combination_fixed_of_paired (xs : List (K × RootWord m n))
    (paired : ∀ t ∈ xs, t.1 ≠ 0 → ∀ i j : I, t.2.val.count (i,j) = t.2.val.count (j,i)) :
    theta (combination false xs) = combination false xs := by
  induction xs with
  | nil => exact theta_coeff 0
  | cons t xs ih =>
    change theta ((coeff t.1 : S K m n)*sWord t.2.val + combination false xs) =
      (coeff t.1 : S K m n)*sWord t.2.val + combination false xs
    rw [theta_add,theta_scalar,ih (fun u hu => paired u (List.mem_cons_of_mem _ hu))]
    by_cases zero : t.1 = 0
    · simp [zero,coeff_zero,Semiring.zero_mul]
    · rw [theta_paired_word _ (paired t List.mem_cons_self zero)]

/-- A nonzero negative eigenvector would have a nonzero, paired
lowest-degree projection. That projection is fixed, a contradiction. -/
theorem kernel_no_negative_eigenvector (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (kernel : ClassicalKernel mu x) (neg : theta x = -x) : x = 0 := by
  classical
  apply Classical.byContradiction
  intro nz
  obtain ⟨xs,distinct,value⟩ := PBWBasisCoordinates.finite_combination false x
  have one : ∃ t ∈ xs, t.1 ≠ 0 := by
    apply Classical.byContradiction
    intro none
    apply nz
    rw [← value]
    apply combination_zero_of_term_zero
    intro i hi
    apply Classical.byContradiction
    intro nonzero
    exact none ⟨i,hi,nonzero⟩
  let support := xs.filter (fun t => decide (t.1 ≠ 0))
  have mem_support (t : K × RootWord m n) : t ∈ support ↔ t ∈ xs ∧ t.1 ≠ 0 := by
    simp [support,List.mem_filter]
  have nonempty : support ≠ [] := by
    intro empty
    obtain ⟨t,mt,nt⟩ := one
    have found := (mem_support t).2 ⟨mt,nt⟩
    simp only [empty,List.not_mem_nil] at found
  let measure := fun t : K × RootWord m n => degree t.2.val
  let t := support.minOn measure nonempty
  have live := (mem_support t).1 (List.minOn_mem (h := nonempty))
  have minDegree (u : K × RootWord m n) (hu : u ∈ xs) (nu : u.1 ≠ 0) :
      degree t.2.val ≤ degree u.2.val :=
    List.apply_minOn_le_of_mem (f := measure) ((mem_support u).2 ⟨hu,nu⟩)
  let d := degree t.2.val
  let layer := xs.filter (fun t => decide (degree t.2.val = d))
  have selected (u : K × RootWord m n) : u ∈ layer ↔ u ∈ xs ∧ degree u.2.val = d := by
    simp [layer,List.mem_filter]
  have tLayer := (selected t).2 ⟨live.1,rfl⟩
  have distinct_layer : (layer.map Prod.snd).Nodup :=
    List.Sublist.nodup (List.filter_sublist.map Prod.snd) distinct
  have ker : ClassicalKernel mu (combination false xs) := value ▸ kernel
  have paired : ∀ u ∈ layer, u.1 ≠ 0 →
      ∀ i j : I, u.2.val.count (i,j) = u.2.val.count (j,i) := by
    intro u hu nu
    have s := (selected u).1 hu
    apply lowest_word_paired mu simple xs distinct s.1 nu _ ker
    intro v hv nv
    rw [s.2]
    exact minDegree v hv nv
  have project_value : degreeProject d x = combination false layer := by
    rw [← value,degreeProject_combination]
  have plus : theta (degreeProject d x) = degreeProject d x := by
    rw [project_value]
    exact combination_fixed_of_paired layer paired
  have minus : theta (degreeProject d x) = -(degreeProject d x) := by
    rw [theta_degreeProject,neg,degreeProject_neg]
  have zero := eq_zero_of_eq_neg _ (plus.symm.trans minus)
  rw [project_value] at zero
  have tZero := MatrixPBWTheorem.independent false layer distinct_layer zero t tLayer
  exact live.2 tZero

theorem theta_fixed_kernel (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (kernel : ClassicalKernel mu x) : theta x = x := by
  apply GeneralRank.fixed_by_filtered_involution
    (ClassicalKernel mu) theta (fun _ _ => classicalKernel_sub mu)
    (fun _ => theta_classicalKernel mu) theta_sub _ _ x kernel
  · intro y hy
    rw [theta_square]
    exact SymmetricPoissonParity.twist_homogeneous true false (classical_kernel_even mu simple hy)
  · intro y hy
    exact kernel_no_negative_eigenvector mu simple hy

theorem kernel_closed_poisson (mu : I → K) (simple : Function.Injective mu)
    {x y : S K m n} (hx : ClassicalKernel mu x) (hy : ClassicalKernel mu y) :
    ClassicalKernel mu (poisson x y) := by
  have xEven := classical_kernel_even mu simple hx
  rw [classical_kernel_iff] at hx hy ⊢
  intro i
  let G := QuadraticShiftSymbols.G mu i
  have gKer : ClassicalKernel mu G := (classical_kernel_iff mu G).2
    (fun j => classical_quadratics_commute mu simple j i)
  have gEven := classical_kernel_even mu simple gKer
  have jacobi := SymmetricPoissonLaws.poisson_super_jacobi false false y gEven xEven
  have kx : poisson G x = 0 := hx i
  have ky : poisson G y = 0 := hy i
  rw [kx,ky] at jacobi
  change poisson G (poisson x y) = poisson (coeff (0 : K)) y + poisson x (coeff (0 : K)) at jacobi
  rwa [poisson_coeff_left,poisson_coeff_right,AddCommMonoid.zero_add] at jacobi

/-- Exact Poisson commutativity of the actual simultaneous kernel of
the quadratic Hamiltonians, including every polynomial degree. -/
theorem classical_kernel_poisson_commutative (mu : I → K) (simple : Function.Injective mu)
    {x y : S K m n} (hx : ClassicalKernel mu x) (hy : ClassicalKernel mu y) :
    poisson x y = 0 :=
  GeneralRank.commutative_of_fixed (ClassicalKernel mu) theta poisson
    (fun _ _ => kernel_closed_poisson mu simple) theta_poisson
    (fun _ => theta_fixed_kernel mu simple) eq_zero_of_eq_neg x y hx hy

end SymmetricKernelCommutativity

#print axioms SymmetricKernelCommutativity.kernel_no_negative_eigenvector
#print axioms SymmetricKernelCommutativity.theta_fixed_kernel
#print axioms SymmetricKernelCommutativity.classical_kernel_poisson_commutative
