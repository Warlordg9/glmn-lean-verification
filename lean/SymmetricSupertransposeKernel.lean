import SymmetricSupertransposePoisson
import SymmetricOffDiagonal
import ShiftCentralizerAssembly

/-! Compatibility of the concrete supertranspose with off-diagonal
degree projections and the quadratic Hamiltonian kernel. -/
namespace SymmetricSupertranspose

open Lean.Grind TensorPresentation HamiltonianPBWComparison PBWFiltration
open SymmetricOffDiagonal
open SymmetricPoissonPencil (poisson poisson_coeff_right poisson_add_right poisson_scale_right)
open ShiftCentralizerAssembly (ClassicalKernel classical_kernel_iff)
open SuperTensorTrace (summation)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "sg" => PBWSpanning.signed

noncomputable def degreeProject (d : Nat) (x : S K m n) : S K m n :=
  project (fun w => decide (degree w.val = d)) x

theorem degreeProject_combination (d : Nat) (xs : List (K × RootWord m n)) :
    degreeProject d (combination false xs) =
      combination false (xs.filter fun t => decide (degree t.2.val = d)) :=
  project_combination _ _

theorem degreeProject_add (d : Nat) (x y : S K m n) :
    degreeProject d (x+y) = degreeProject d x+degreeProject d y := project_add _ _ _

theorem degreeProject_scale (d : Nat) (c : K) (x : S K m n) :
    degreeProject d ((coeff c : S K m n)*x) = (coeff c : S K m n)*degreeProject d x :=
  project_scale _ _ _

omit [IsCharP K 0] in
private theorem scale_neg_one (x : S K m n) : (coeff (-(1 : K)) : S K m n)*x = -x := by
  rw [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul]

theorem degreeProject_neg (d : Nat) (x : S K m n) :
    degreeProject d (-x) = -degreeProject d x := by
  rw [← scale_neg_one x,degreeProject_scale,scale_neg_one]

private theorem degreeProject_sign (d : Nat) (bit : Bool) (x : S K m n) :
    degreeProject d (sg bit x) = sg bit (degreeProject d x) := by
  cases bit
  · rfl
  · exact degreeProject_neg d x

private theorem degreeProject_word (d : Nat) (w : List (Root m n)) :
    degreeProject d (sWord (K := K) w) = if degree w = d then sWord w else 0 := by
  have eq := project_word (K := K)
    (fun u : RootWord m n => decide (degree u.val = d)) (fun v => decide (degree v = d))
    (fun _ => rfl) (fun u v perm => by rw [degree_perm perm]) w
  simpa only [degreeProject,decide_eq_true_eq] using eq

private theorem theta_degreeProject_word (d : Nat) (w : List (Root m n)) :
    theta (degreeProject d (sWord (K := K) w)) = degreeProject d (theta (sWord w)) := by
  rw [degreeProject_word,theta_word,degreeProject_sign,degreeProject_word]
  have deg : degree (w.map transpose) = degree w := theta_word_degree w
  rw [deg]
  by_cases same : degree w = d
  · rw [ite_eq_left same,ite_eq_left same,theta_word]
  · rw [ite_eq_right same,ite_eq_right same]
    exact (theta_coeff (0 : K)).trans (SuperTensorTrace.signed_zero _).symm

theorem theta_degreeProject (d : Nat) (x : S K m n) :
    theta (degreeProject d x) = degreeProject d (theta x) := by
  obtain ⟨xs,distinct,rfl⟩ := PBWBasisCoordinates.finite_combination false x
  clear distinct
  induction xs with
  | nil =>
    change theta (project _ (0 : S K m n)) = project _ (theta (0 : S K m n))
    have z : theta (0 : S K m n) = 0 := theta_coeff 0
    rw [project_zero, z, project_zero]
  | cons t xs ih =>
    let W := sWord (K := K) t.2.val
    let V : S K m n := combination false xs
    change theta (degreeProject d ((coeff t.1 : S K m n)*W+V)) =
      degreeProject d (theta ((coeff t.1 : S K m n)*W+V))
    rw [degreeProject_add,degreeProject_scale,theta_add,theta_scalar,theta_add,
      theta_scalar,degreeProject_add,degreeProject_scale,
      theta_degreeProject_word,ih]

omit [IsCharP K 0] in
theorem theta_G (mu : I → K) (i : I) :
    theta (QuadraticShiftSymbols.G mu i) = QuadraticShiftSymbols.G mu i := by
  let term (j : I) : S K m n :=
    (coeff ((QuantumDefect.signed
      (MatrixSuperalgebra.coordinateParity (m := m) (n := n) j) (1 : K))/(mu i-mu j)) : S K m n) *
        (sGen (i,j)*sGen (j,i))
  change theta (summation (QuadraticShiftSymbols.offDiagonal i) term) =
    summation (QuadraticShiftSymbols.offDiagonal i) term
  have termFixed (j : I) : theta (term j) = term j := by
    unfold term
    rw [theta_scalar]
    exact congrArg (fun x : S K m n => coeff _ * x) (theta_pair (K := K) (m := m) (n := n) (i,j))
  generalize QuadraticShiftSymbols.offDiagonal i = js
  induction js with
  | nil => exact theta_coeff 0
  | cons j js ih =>
    change theta (term j+summation js term) = term j+summation js term
    rw [theta_add,termFixed,ih]

theorem theta_classicalKernel (mu : I → K) {x : S K m n} (h : ClassicalKernel mu x) :
    ClassicalKernel mu (theta x) := by
  rw [classical_kernel_iff] at h ⊢
  intro i
  have reversed := theta_poisson (QuadraticShiftSymbols.G mu i) x
  have zero : theta (0 : S K m n) = 0 := theta_coeff 0
  rw [h i,zero,theta_G] at reversed
  have eq := congrArg Neg.neg reversed
  rwa [AddCommGroup.neg_zero,AddCommGroup.neg_neg,eq_comm] at eq

theorem classicalKernel_sub (mu : I → K) {x y : S K m n}
    (hx : ClassicalKernel mu x) (hy : ClassicalKernel mu y) : ClassicalKernel mu (x-y) := by
  rw [classical_kernel_iff] at hx hy ⊢
  intro i
  rw [AddCommGroup.sub_eq_add_neg, ← scale_neg_one y,poisson_add_right,
    poisson_scale_right,hx i,hy i,Semiring.mul_zero,AddCommMonoid.zero_add]

end SymmetricSupertranspose

#print axioms SymmetricSupertranspose.theta_degreeProject
#print axioms SymmetricSupertranspose.theta_G
#print axioms SymmetricSupertranspose.theta_classicalKernel
