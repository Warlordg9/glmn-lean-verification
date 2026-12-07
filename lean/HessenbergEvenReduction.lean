import HessenbergWeightedRestriction

/-! The even reduction followed by literal Hessenberg restriction is
an algebra map, and its values on matrix units are explicit. -/
namespace HessenbergEvenReduction

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open HessenbergWeightedRestriction HessenbergTraceTransverse HessenbergBlockPoint
open SymmetricOddSymbolDescent SymmetricSliceCoordinates SymmetricOffDiagonal
open SymmetricAffineSliceDetection
open SymmetricTranslation (shift shift_coeff shift_gen shift_add shift_mul evenOffset)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations
variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

theorem oddSymbol_zero_eq_cut (x : S K m n) : oddSymbol 0 x=cut rootParity x := by
  obtain ⟨xs,_,rfl⟩ := PBWBasisCoordinates.finite_combination false x
  unfold oddSymbol
  rw [project_combination,cut_combination]
  apply congrArg (combination false)
  apply List.filter_congr
  intro t _
  change (t.2.val.countP rootParity==0) = !t.2.val.any rootParity
  have e : t.2.val.countP rootParity=0 ↔ t.2.val.any rootParity=false :=
    List.countP_eq_zero.trans List.any_eq_false.symm
  cases h : t.2.val.any rootParity
  · simp [e.mpr h]
  · have ne : t.2.val.countP rootParity≠0 := by
      intro z
      have no := e.mp z
      rw [h] at no
      exact Bool.noConfusion no
    simp [ne]

theorem ordinary_coeff (c : K) : ordinary (coeff c : S K m n)=coeff c := by
  rw [ordinary,oddSymbol_zero_eq_cut,cut_coeff]
  unfold affineRestrict
  rw [shift_coeff,cut_coeff]

theorem ordinary_add (x y : S K m n) : ordinary (x+y)=ordinary x+ordinary y := by
  simp only [ordinary,oddSymbol_zero_eq_cut,cut_add,HessenbergWeightedRestriction.affine_add]

theorem ordinary_mul (x y : S K m n) : ordinary (x*y)=ordinary x*ordinary y := by
  simp only [ordinary,oddSymbol_zero_eq_cut,cut_mul,affineRestrict,shift_mul]

theorem ordinary_neg (x : S K m n) : ordinary (-x)=-ordinary x := by
  have add := ordinary_add x (-x)
  rw [AddCommGroup.add_neg_cancel,← coeff_zero (K := K),ordinary_coeff,coeff_zero] at add
  grind

theorem ordinary_sub (x y : S K m n) : ordinary (x-y)=ordinary x-ordinary y := by
  simp only [AddCommGroup.sub_eq_add_neg,ordinary_add,ordinary_neg]

theorem ordinary_gen (a : Root m n) : ordinary (sGen (K := K) a) =
    if retained a=true then sGen a else coeff (hessenbergPoint a) := by
  have g : shift (hessenbergPoint (K := K)) (sGen a)=sGen a+coeff (evenOffset hessenbergPoint a) := shift_gen _ a
  rw [ordinary,oddSymbol_zero_eq_cut,cut_gen,affineRestrict]
  cases even : rootParity a with
  | true =>
    have no : retained a≠true := fun tr => Bool.noConfusion (even.symm.trans ((retained_iff a).mp tr |>.1))
    have z : hessenbergPoint (K := K) a=0 := by
      by_cases good : a.2.val=a.1.val+1 ∧ coordinateParity a.1=coordinateParity a.2
      · have absurd : rootParity a=false := by
          change xor (coordinateParity a.1) (coordinateParity a.2)=false
          rw [good.2]
          cases coordinateParity a.2 <;> rfl
        exact False.elim (Bool.noConfusion (even.symm.trans absurd))
      · simp [hessenbergPoint,good]
    rw [ite_eq_left rfl,ite_eq_right no,z]
    change cut _ (shift _ (coeff (0 : K)))=coeff (0 : K)
    rw [shift_coeff,cut_coeff]
  | false =>
    have off : evenOffset (hessenbergPoint (K := K)) a=hessenbergPoint a := by simp [evenOffset,even]
    rw [ite_eq_right Bool.false_ne_true,g,off,cut_add,cut_gen,cut_coeff]
    by_cases le : a.2.val≤a.1.val
    · have yes := (retained_iff a).2 ⟨even,le⟩
      have no : upperCut a=false := by
        cases h : upperCut a
        · rfl
        · have := (upperCut_true a).1 h |>.2; omega
      have ne : a.2.val ≠ a.1.val+1 := by omega
      simp [yes,no,hessenbergPoint,ne,AddCommMonoid.add_zero]
    · have yes := (upperCut_true a).2 ⟨even,by omega⟩
      have no : retained a≠true := fun h => le ((retained_iff a).1 h |>.2)
      simp [yes,no,AddCommMonoid.zero_add]

end HessenbergEvenReduction

#print axioms HessenbergEvenReduction.oddSymbol_zero_eq_cut
#print axioms HessenbergEvenReduction.ordinary_gen
