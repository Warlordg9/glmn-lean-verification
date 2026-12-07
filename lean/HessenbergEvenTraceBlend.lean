import HessenbergWeightedRestriction
import HessenbergTraceGradient
import HessenbergSlice

/-! A homogeneous blend of actual trace coefficients has exactly one
prescribed lower-matrix-unit derivative at the Hessenberg origin. -/
namespace HessenbergEvenTraceBlend

open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal
open QuasiderivativeShiftAlgebra HessenbergBlockPoint HessenbergWeightedRestriction
open HessenbergTraceGradient SymmetricCoordinateDetection MatrixTraceAtPoint
open HessenbergPowerProfiles
open SugawaraLeadingSymbol (classicalTraceCoefficient)
open SpectralCoefficients (prefixSum)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations
variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

noncomputable def blend (mu : I → K) (r : Nat) (weights : Nat → K) : Nat → S K m n
  | 0 => 0
  | s+1 => blend mu r weights s+
      (coeff (weights s/(((r+s+1 : Nat) : K))) : S K m n)*classicalTraceCoefficient mu (r+s+1) (r+1)

theorem blend_generated (mu : I → K) (r : Nat) (weights : Nat → K) (size : Nat) :
    ClassicalGenerated mu (r+1) (blend mu r weights size) := by
  induction size with
  | zero =>
    have h := ClassicalGenerated.mul (.scalar (mu := mu) (0 : K)) (.differentiate (mu := mu) (r+1) 0)
    rw [Nat.zero_add] at h
    change ClassicalGenerated mu (r+1) ((coeff (0 : K) : S K m n)*classicalIterate mu (r+1) 0) at h
    rwa [coeff_zero,Semiring.zero_mul] at h
  | succ s ih =>
    have gen' : ClassicalGenerated mu (r+1) (classicalTraceCoefficient mu (r+s+1) (r+1)) := by
      have eq : r+1+s=r+s+1 := by omega
      simpa only [eq] using TraceMomentsAssembly.trace_coefficient_generated mu (r+1) s
    have h := ClassicalGenerated.mul (.scalar (mu := mu) (weights s/(((r+s+1 : Nat) : K)))) gen'
    rw [Nat.zero_add] at h
    exact .add ih h

omit [IsCharP K 0] in
private theorem blend_eval (mu : I → K) (r : Nat) (weights : Nat → K)
    (size : Nat) (b : Root m n) :
    point hessenbergPoint (derivative b (blend mu r weights size)) =
      prefixSum (fun s => weights s/(((r+s+1 : Nat) : K))*gradientCoeff mu b (r+s+1) (r+1)) size := by
  induction size with
  | zero =>
    change point hessenbergPoint (derivative b (coeff (0 : K)))=0
    rw [derivative_coeff]
    exact point_coeff _ (0 : K)
  | succ s ih =>
    rw [blend,derivative_add,derivative_scale,point_add,point_mul,point_coeff,ih,prefixSum,gradientCoeff]

/-- All retained even derivatives can be prescribed as coordinate units
at the origin in the fixed appropriate weight of the actual generators. -/
theorem coordinate_gradient (mu : I → K) (simple : Function.Injective mu) (a : Root m n)
    (keep : retained a=true) : ∃ h : S K m n,
    ClassicalGenerated mu (weight a) h ∧ ∀ b : Root m n, retained b=true →
      point hessenbergPoint (derivative b h) = if b=a then 1 else 0 := by
  have ha := (retained_iff a).1 keep |>.2
  let r := a.1.val-a.2.val
  let rows := m+n-r
  have rankEq : r+rows=m+n := by have v := a.1.isLt; dsimp [r,rows]; omega
  have nr : ∀ i j, i<r+rows → j<r+rows → extend mu i=extend mu j → i=j := by
    intro i j hi hj e
    rw [rankEq] at hi hj
    have eql : mu ⟨i,hi⟩=mu ⟨j,hj⟩ :=
      (extend_finite mu ⟨i,hi⟩).symm.trans (e.trans (extend_finite mu ⟨j,hj⟩))
    exact congrArg Fin.val (simple eql)
  let target (i : Nat) := if i=a.2.val then (1 : K) else 0
  obtain ⟨weights,profileTargets⟩ := profile_span (extend mu) r rows nr target
  have degree : weight a=r+1 := by unfold weight; omega
  rw [degree]
  refine ⟨blend mu r weights rows,blend_generated mu r weights rows,?_⟩
  intro b kept
  obtain ⟨even,hb⟩ := (retained_iff b).1 kept
  rw [blend_eval]
  by_cases band : b.1.val-b.2.val=r
  · have row : b.2.val<rows := by
      have bd := b.1.isLt
      dsimp [rows]
      omega
    have ee : ∀ s, s<rows → weights s/(((r+s+1 : Nat) : K))*gradientCoeff mu b (r+s+1) (r+1) =
        weights s*profile (extend mu) b.2.val r s := by
      intro s _
      have h := gradient_coefficient_profile mu b even (r+s) (r+1) (by omega)
      dsimp only at h
      rw [band] at h
      rw [h]
      have p : r+s-r=s := by omega
      simp only [hb,Nat.le_add_right r s,eq_self,and_self,ite_true,p]
      have nz : (((r+s+1 : Nat) : K))≠0 := Field.natCast_ne_zero (by omega)
      have norm := Field.div_mul_cancel (x := weights s) nz
      rw [← Semiring.mul_assoc,norm]
    rw [HessenbergSlice.sum_congr ee,profileTargets _ row]
    by_cases same : b.2.val=a.2.val
    · have eq : b=a := by
        apply Prod.ext _ (Fin.ext same)
        apply Fin.ext
        dsimp [r] at band
        omega
      simp [target,eq]
    · have ne : b≠a := fun e => same (congrArg (fun b : Root m n => b.2.val) e)
      simp [target,same,ne]
  · have ne : b≠a := fun e => band (congrArg (fun a : Root m n => a.1.val-a.2.val) e)
    rw [ite_eq_right ne]
    apply HessenbergSlice.sum_zero
    intro s _
    have h := gradient_coefficient_profile mu b even (r+s) (r+1) (by omega)
    dsimp only at h
    have no : ¬(b.2.val≤b.1.val ∧ b.1.val-b.2.val≤r+s ∧ r+1=b.1.val-b.2.val+1) := by
      intro contra
      exact band (by omega)
    rw [h,ite_eq_right no,Semiring.mul_zero]

end HessenbergEvenTraceBlend

#print axioms HessenbergEvenTraceBlend.coordinate_gradient
