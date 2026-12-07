import HessenbergEvenReduction

/-! Differentiation in a retained entry and evaluation at the origin
of the literal Hessenberg chart give differentiation at the original
Hessenberg point. -/
namespace HessenbergEvenGradient

open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal
open HessenbergEvenReduction HessenbergWeightedRestriction HessenbergBlockPoint
open SymmetricCoordinateDetection MatrixTraceAtPoint
open SymmetricTranslation (evenOffset)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations
variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n

def chartOrigin : SymmetricTranslation.Offset K m n := fun _ => 0

omit [IsCharP K 0] in
private theorem hessenberg_zero (b : Root m n) (keep : retained b=true) :
    hessenbergPoint (K := K) b=0 := by
  have le := (retained_iff b).mp keep |>.2
  have ne : b.2.val≠b.1.val+1 := by omega
  simp [hessenbergPoint,ne]

omit [IsCharP K 0] in
private theorem point_origin_gen (b : Root m n) : point chartOrigin (sGen (K := K) b)=0 := by
  rw [point_gen]
  cases p : rootParity b <;> simp [evenOffset,p,chartOrigin]

omit [IsCharP K 0] in
private theorem point_hessenberg_gen (b : Root m n) :
    point hessenbergPoint (sGen (K := K) b)=hessenbergPoint b := by
  rw [point_gen]
  unfold evenOffset
  by_cases odd' : rootParity b=true
  · rw [ite_eq_left odd']
    have no : coordinateParity b.1≠coordinateParity b.2 := by
      intro eq
      change xor (coordinateParity b.1) (coordinateParity b.2)=true at odd'
      rw [eq] at odd'
      cases p : coordinateParity b.2 <;> simp_all
    simp [hessenbergPoint,no]
  · rw [ite_eq_right odd']

theorem point_ordinary_at_zero (x : S K m n) : point chartOrigin (ordinary x)=point hessenbergPoint x := by
  refine Quot.inductionOn x ?_
  intro e
  change point chartOrigin (ordinary (mk (S := 𝒮) e))=point hessenbergPoint (mk (S := 𝒮) e)
  induction e with
  | scalar c => rw [mk_scalar,ordinary_coeff,point_coeff,point_coeff]
  | generator b =>
    change point chartOrigin (ordinary (sGen b))=point hessenbergPoint (sGen b)
    rw [ordinary_gen,point_hessenberg_gen]
    by_cases keep : retained b=true
    · rw [ite_eq_left keep,point_origin_gen,hessenberg_zero b keep]
    · rw [ite_eq_right keep,point_coeff]
  | add a b ih₁ ih₂ => rw [mk_add,ordinary_add,point_add,point_add,ih₁,ih₂]
  | mul a b ih₁ ih₂ => rw [mk_mul,ordinary_mul,point_mul,point_mul,ih₁,ih₂]
  | neg a ih => rw [mk_neg,ordinary_neg,point_neg,point_neg,ih]

omit [IsCharP K 0] in
private theorem derivative_neg (a : Root m n) (x : S K m n) : derivative a (-x)=-derivative a x := by
  have h := derivative_add a x (-x)
  rw [AddCommGroup.add_neg_cancel,← coeff_zero (K := K),derivative_coeff] at h
  grind

theorem derivative_ordinary_at_zero (a : Root m n) (keep : retained a=true) (x : S K m n) :
    point chartOrigin (derivative a (ordinary x))=point hessenbergPoint (derivative a x) := by
  have ae : rootParity a=false := (retained_iff a).mp keep |>.1
  refine Quot.inductionOn x ?_
  intro e
  change point chartOrigin (derivative a (ordinary (mk (S := 𝒮) e)))=
    point hessenbergPoint (derivative a (mk (S := 𝒮) e))
  induction e with
  | scalar c =>
    rw [mk_scalar,ordinary_coeff,derivative_coeff]
    change point chartOrigin (coeff (0 : K) : S K m n)=point hessenbergPoint (coeff (0 : K))
    rw [point_coeff,point_coeff]
  | generator b =>
    change point chartOrigin (derivative a (ordinary (sGen b)))=point hessenbergPoint (derivative a (sGen b))
    rw [ordinary_gen,derivative_gen a b ae,point_coeff]
    by_cases kept : retained b=true
    · rw [ite_eq_left kept,derivative_gen a b ae,point_coeff]
    · have ne : b≠a := by intro e; subst b; exact kept keep
      rw [ite_eq_right kept,derivative_coeff,ite_eq_right ne]
      exact point_coeff _ (0 : K)
  | add a b ih₁ ih₂ => rw [mk_add,ordinary_add,derivative_add,derivative_add,point_add,point_add,ih₁,ih₂]
  | mul a b ih₁ ih₂ =>
    rw [mk_mul,ordinary_mul,derivative_mul,derivative_mul,point_add,point_add]
    simp only [point_mul,ih₁,ih₂,point_ordinary_at_zero]
  | neg a ih => rw [mk_neg,ordinary_neg,derivative_neg,derivative_neg,point_neg,point_neg,ih]

end HessenbergEvenGradient

#print axioms HessenbergEvenGradient.point_ordinary_at_zero
#print axioms HessenbergEvenGradient.derivative_ordinary_at_zero
