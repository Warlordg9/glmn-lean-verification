import HessenbergEvenGradient
import HessenbergEvenTraceBlend
import HessenbergWeightedLinearPart
import FiniteHessenbergArgumentShift

/-! Lift the ordinary restrictions by triangular induction on the
positive weights of lower Hessenberg coordinates. -/
namespace HessenbergEvenLifting

open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal
open ShiftCentralizerAssembly QuasiderivativeShiftAlgebra
open HessenbergWeightedRestriction HessenbergEvenReduction HessenbergEvenGradient
open HessenbergWeightedLinearPart HessenbergEvenTraceBlend

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations
variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

omit [IsCharP K 0] in
private theorem generated_zero (mu : I → K) (d : Nat) : ClassicalGenerated mu d (0 : S K m n) := by
  have h := ClassicalGenerated.mul (.scalar (mu := mu) (0 : K)) (.differentiate (mu := mu) d 0)
  rw [Nat.zero_add] at h
  change ClassicalGenerated mu d ((coeff (0 : K) : S K m n)*classicalIterate mu d 0) at h
  rwa [coeff_zero,Semiring.zero_mul] at h

omit [IsCharP K 0] in
private theorem generated_scale (mu : I → K) {d : Nat} {x : S K m n}
    (hx : ClassicalGenerated mu d x) (c : K) : ClassicalGenerated mu d ((coeff c : S K m n)*x) := by
  have h := ClassicalGenerated.mul (.scalar (mu := mu) c) hx
  rwa [Nat.zero_add] at h

omit [IsCharP K 0] in
private theorem generated_sub (mu : I → K) {d : Nat} {x y : S K m n}
    (hx : ClassicalGenerated mu d x) (hy : ClassicalGenerated mu d y) :
    ClassicalGenerated mu d (x-y) := by
  have h := generated_scale mu hy (-1 : K)
  rw [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul] at h
  rw [AddCommGroup.sub_eq_add_neg]
  exact .add hx h

private theorem ordinary_zero : ordinary (0 : S K m n)=0 := ordinary_coeff (0 : K)

private theorem lift_word (mu : I → K) (w : RootList m n)
    (lifts : ∀ a∈w,∃ h : S K m n,ClassicalGenerated mu (weight a) h ∧ ordinary h=sGen a) :
    ∃ h : S K m n, ClassicalGenerated mu (wordWeight w) h ∧ ordinary h=sWord w := by
  induction w with
  | nil => exact ⟨coeff (1 : K),.scalar 1,ordinary_coeff 1⟩
  | cons a w ih =>
    obtain ⟨x,gx,ex⟩ := lifts a (by simp)
    obtain ⟨y,gy,ey⟩ := ih (fun b hb => lifts b (by simp [hb]))
    refine ⟨x*y,.mul gx gy,?_⟩
    rw [ordinary_mul,ex,ey,sWord_cons]

private theorem lifted_term (mu : I → K) (c : K) (w : RootList m n)
    (lifts : ∀ a∈w,∃ h : S K m n,ClassicalGenerated mu (weight a) h ∧ ordinary h=sGen a) :
    ∃ h : S K m n, ClassicalGenerated mu (wordWeight w) h ∧ ordinary h=(coeff c : S K m n)*sWord w := by
  obtain ⟨y,gy,ey⟩ := lift_word mu w lifts
  exact ⟨(coeff c : S K m n)*y,generated_scale mu gy c,by rw [ordinary_mul,ordinary_coeff,ey]⟩

private theorem higher_lift (mu : I → K) (d : Nat) {x : S K m n} (hx : Higher d x)
    (lower : ∀ a : Root m n, retained a=true → weight a<d →
      ∃ h : S K m n, ClassicalGenerated mu (weight a) h ∧ ordinary h=sGen a) :
    ∃ h : S K m n, ClassicalGenerated mu d h ∧ ordinary h=x := by
  induction hx with
  | zero => exact ⟨0,generated_zero mu d,ordinary_zero⟩
  | term c w keep wt len =>
    obtain ⟨y,gy,ey⟩ := lifted_term mu c w (fun a ha => lower a (keep a ha)
      (by rw [← wt]; exact letter_lt_total w len a ha))
    exact ⟨y,wt ▸ gy,ey⟩
  | add hx hy ix iy =>
    obtain ⟨U,gu,eu⟩ := ix
    obtain ⟨V,gv,ev⟩ := iy
    exact ⟨U+V,.add gu gv,by rw [ordinary_add,eu,ev]⟩

/-- Every retained coordinate lifts to a homogeneous expression in
argument-shift supertraces of the same weighted degree. -/
theorem coordinate_lift (mu : I → K) (simple : Function.Injective mu) (a : Root m n)
    (keep : retained a=true) : ∃ h : S K m n,
    ClassicalGenerated mu (weight a) h ∧ ordinary h=sGen a := by
  let P (d : Nat) : Prop := ∀ b : Root m n, retained b=true → weight b=d →
    ∃ h : S K m n, ClassicalGenerated mu (weight b) h ∧ ordinary h=sGen b
  suffices all : ∀ d, P d from all (weight a) a keep rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b hb wb
    obtain ⟨x,gx,gradient⟩ := coordinate_gradient mu simple b hb
    have H := SymmetricOddSymbolDescent.generated_homogeneous mu (weight b) gx
    have ker := ClassicalShiftPoisson.inside_classical_kernel mu simple gx
    have W := weighted_kernel mu simple (weight b) ker H
    obtain ⟨r,hr,er⟩ := higher_remainder_of_delta (weight_pos b) W b hb rfl (1 : K) (by
      intro c hc _
      change MatrixTraceAtPoint.point chartOrigin (SymmetricCoordinateDetection.derivative c (ordinary x))=_
      rw [derivative_ordinary_at_zero c hc,gradient c hc]
      by_cases same : c=b
      · subst c; rfl
      · rw [ite_eq_right same,ite_eq_right (Ne.symm same)])
    obtain ⟨z,gz,ez⟩ := higher_lift mu (weight b) hr (fun c hc lt =>
      ih (weight c) (wb ▸ lt) c hc rfl)
    refine ⟨x-z,generated_sub mu gx gz,?_⟩
    rw [ordinary_sub,er,ez,coeff_one,Semiring.one_mul]
    grind

private theorem weighted_lift (mu : I → K) (simple : Function.Injective mu) (d : Nat)
    {x : S K m n} (W : Weighted d x) :
    ∃ y : S K m n, ClassicalGenerated mu d y ∧ ordinary y=x := by
  induction W with
  | zero => exact ⟨0,generated_zero mu d,ordinary_zero⟩
  | term c w keep wt =>
    obtain ⟨y,gy,ey⟩ := lifted_term mu c w (fun a ha => coordinate_lift mu simple a (keep a ha))
    exact ⟨y,wt ▸ gy,ey⟩
  | add hx hy ix iy =>
    obtain ⟨U,gu,eu⟩ := ix
    obtain ⟨V,gv,ev⟩ := iy
    exact ⟨U+V,.add gu gv,by rw [ordinary_add,eu,ev]⟩

/-- The entire even reduction of a homogeneous kernel element lifts
on the literal section, with the original symmetric degree. -/
theorem lift_odd_degree_zero (mu : I → K) (simple : Function.Injective mu) (d : Nat)
    {x : S K m n} (kernel : ClassicalKernel mu x) (hom : SymmetricHomogeneousPieces.Homogeneous d x) :
    ∃ y : S K m n, ClassicalGenerated mu d y ∧ ordinary x=ordinary y := by
  obtain ⟨y,gy,ey⟩ := weighted_lift mu simple d (weighted_kernel mu simple d kernel hom)
  exact ⟨y,gy,ey.symm⟩

/-- The outstanding lift at positive even degree in the odd filtration. -/
def PositiveHessenbergLift (mu : I → K) : Prop :=
  ∀ d q x, 0<q → q%2=0 → q≤2*m*n → ClassicalKernel mu x →
    SymmetricHomogeneousPieces.Homogeneous d x → OddFiltration.OddSpan q x →
    ∃ y, ClassicalGenerated mu d y ∧ OddFiltration.OddSpan q y ∧
      SymmetricAffineSliceDetection.affineRestrict HessenbergTraceTransverse.upperCut
        HessenbergBlockPoint.hessenbergPoint (SymmetricOddSymbolDescent.oddSymbol q x)=
      SymmetricAffineSliceDetection.affineRestrict HessenbergTraceTransverse.upperCut
        HessenbergBlockPoint.hessenbergPoint (SymmetricOddSymbolDescent.oddSymbol q y)

/-- Only the positive even layers remain to prove in the literal
Hessenberg lifting criterion. -/
theorem hessenbergLift_of_positive (mu : I → K) (simple : Function.Injective mu)
    (liftPositive : PositiveHessenbergLift mu) : FiniteHessenbergArgumentShift.HessenbergLift mu := by
  intro d q x even bound kernel homogeneous span
  cases q with
  | zero =>
    obtain ⟨y,gy,ey⟩ := lift_odd_degree_zero mu simple d kernel homogeneous
    exact ⟨y,gy,OddFiltration.exhaustive_at_zero y,ey⟩
  | succ q => exact liftPositive d (q+1) x (by omega) even bound kernel homogeneous span

/-- For either unmixed block, the literal lifting criterion is proved
in every possible odd layer. -/
theorem hessenbergLift_of_unmixed (mu : I → K) (simple : Function.Injective mu)
    (unmixed : m*n=0) : FiniteHessenbergArgumentShift.HessenbergLift mu := by
  apply hessenbergLift_of_positive mu simple
  intro d q x pos _ bound
  rw [show 2*m*n=0 from by rw [Nat.mul_assoc,unmixed,Nat.mul_zero]] at bound
  omega

/-- The classical equality, equality of both quantum constructions with
   the ordinary quadratic commutant, and maximality of that algebra. -/
def Comparison (mu : I → K) : Prop :=
  (∀ d (x : S K m n), (ClassicalKernel mu x ∧ SymmetricHomogeneousPieces.Homogeneous d x) ↔
    ClassicalGenerated mu d x) ∧
  (∀ x : Enveloping K m n, QuantumGenerated mu x ↔ EvaluatedTraceAlgebra.Generated mu x) ∧
  (∀ x : Enveloping K m n, EvaluatedTraceAlgebra.Generated mu x ↔ QuantumKernel mu x) ∧
  (∀ (B : Enveloping K m n → Prop), (∀ x, EvaluatedTraceAlgebra.Generated mu x → B x) →
    (∀ a b, B a → B b → a*b=b*a) → ∀ x, B x → EvaluatedTraceAlgebra.Generated mu x)

/-- The finite comparison and maximality under lifting in positive even
layers of the odd filtration on the concrete Hessenberg section. -/
theorem comparison_of_positive_hessenberg_lift (mu : I → K) (simple : Function.Injective mu)
    (lift : PositiveHessenbergLift mu) : Comparison mu :=
  FiniteHessenbergArgumentShift.comparison_of_hessenberg_lift mu simple
    (hessenbergLift_of_positive mu simple lift)

/-- The finite comparison and maximality with no geometric lift
hypothesis for either unmixed block of arbitrary rank. -/
theorem comparison_unmixed (mu : I → K) (simple : Function.Injective mu) (unmixed : m*n=0) : Comparison mu :=
  FiniteHessenbergArgumentShift.comparison_of_hessenberg_lift mu simple
    (hessenbergLift_of_unmixed mu simple unmixed)

end HessenbergEvenLifting

#print axioms HessenbergEvenLifting.coordinate_lift
#print axioms HessenbergEvenLifting.lift_odd_degree_zero
#print axioms HessenbergEvenLifting.hessenbergLift_of_positive
#print axioms HessenbergEvenLifting.hessenbergLift_of_unmixed
#print axioms HessenbergEvenLifting.comparison_of_positive_hessenberg_lift
#print axioms HessenbergEvenLifting.comparison_unmixed
