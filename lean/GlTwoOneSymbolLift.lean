import TraceMomentsAssembly
import ConcreteHessenbergDetection

/-! The fourth odd symbol in the one-parameter Hessenberg example for
gl(2|1) has a literal polynomial lift: half the square of the third
quadratic Hamiltonian for the spectrum (-1, 1 | 0). -/
namespace GlTwoOneSymbolLift

open Lean.Grind TensorPresentation HamiltonianPBWComparison PBWFiltration
open SymmetricOddSymbolDescent SymmetricOddTranslation QuasiderivativeShiftAlgebra

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0]
local notation "𝒮" => MatrixPBWSpanning.MatAlgebra K 2 1 false

def spectrum : Fin 3 → K
  | 0 => -1
  | 1 => 1
  | _ => 0

private theorem two_ne_zero : (1 : K) + 1 ≠ 0 := by
  have two : (OfNat.ofNat 2 : K) ≠ 0 := by grind
  have eq : (1 : K) + 1 = OfNat.ofNat 2 := by grind
  exact eq ▸ two

theorem spectrum_injective : Function.Injective (spectrum (K := K)) := by
  intro i j h
  have two := two_ne_zero (K := K)
  have one : (1 : K) ≠ 0 := by grind
  have negative : (-1 : K) ≠ 0 := by grind
  have differ : (-1 : K) ≠ 1 := by grind
  have cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
    have := k.isLt
    omega
  rcases cases i with rfl | rfl | rfl <;> rcases cases j with rfl | rfl | rfl <;>
    first | rfl | (change _ at h; simp only [spectrum] at h; grind)

abbrev xi1 : 𝒮 := sGen (0,2)
abbrev xi2 : 𝒮 := sGen (1,2)
abbrev eta1 : 𝒮 := sGen (2,0)
abbrev eta2 : 𝒮 := sGen (2,1)

def firstPair : 𝒮 := xi1 * eta1
def secondPair : 𝒮 := xi2 * eta2

/-- B₁ B₂ C₁ C₂ in the manuscript conventions. The two signs on
B₁ and B₂ cancel in this product. -/
def topSymbol : 𝒮 := xi1 * xi2 * eta1 * eta2

def quadratic : 𝒮 := QuadraticShiftSymbols.G (spectrum (K := K)) 2

omit [IsCharP K 0] in
private theorem commute_odd (a b : Root 2 1)
    (pa : rootParity a=true) (pb : rootParity b=true) :
    (sGen (K := K) a) * sGen b = -(sGen b * sGen a) := by
  have rel := defining_relation (symmetricRelations (K := K) 2 1) a b
  simp only [symmetricRelations, pa, pb] at rel
  first | exact rel.trans (AddCommMonoid.add_zero _) | exact rel

private theorem square_odd (a : Root 2 1) (pa : rootParity a=true) :
    (sGen (K := K) a) * sGen a = 0 :=
  MatrixPBWSpanning.odd_square_zero false a pa

private theorem quadratic_formula :
    quadratic (K := K) = secondPair - firstPair := by
  have pair₀ : (eta1 : 𝒮)*xi1 = -firstPair := commute_odd (2,0) (0,2) (by decide) (by decide)
  have pair₁ : (eta2 : 𝒮)*xi2 = -secondPair := commute_odd (2,1) (1,2) (by decide) (by decide)
  unfold quadratic QuadraticShiftSymbols.G
  have indices : QuadraticShiftSymbols.offDiagonal (m := 2) (n := 1) 2 = [0,1] := by decide
  rw [indices]
  change ((coeff ((1 : K) / (0 - -1)) : 𝒮) * ((eta1 : 𝒮) * xi1) +
    ((coeff ((1 : K) / (0 - 1)) : 𝒮) * ((eta2 : 𝒮) * xi2) + (0 : 𝒮))) = _
  have c₀ : (1 : K) / (0 - -1) = 1 := by grind
  have c₁ : (1 : K) / (0 - 1) = -1 := by grind
  rw [c₀,c₁,pair₀,pair₁]
  simp only [AddCommGroup.sub_eq_add_neg,AddCommMonoid.add_zero,coeff_one,coeff_neg,
    Semiring.one_mul,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg]
  exact AddCommMonoid.add_comm _ _

/-- The two off-diagonal pairs square to zero. -/
private theorem pair_square (a b : Root 2 1)
    (pa : rootParity a=true) (pb : rootParity b=true) :
    (sGen (K := K) a * sGen b) * (sGen a * sGen b) = 0 := by
  rw [← Semiring.mul_assoc, Semiring.mul_assoc (sGen a) (sGen b) (sGen a),
    commute_odd b a pb pa, Ring.mul_neg, ← Semiring.mul_assoc (sGen a) (sGen a),
    square_odd a pa, Semiring.zero_mul, AddCommGroup.neg_zero, Semiring.zero_mul]

theorem quadratic_square : quadratic (K := K) * quadratic = topSymbol + topSymbol := by
  have p := pair_square (K := K) (0,2) (2,0) (by decide) (by decide)
  have q := pair_square (K := K) (1,2) (2,1) (by decide) (by decide)
  have cross₀ : firstPair (K := K)*secondPair = -topSymbol := by
    unfold firstPair secondPair topSymbol
    rw [← Semiring.mul_assoc, Semiring.mul_assoc (xi1 : 𝒮) eta1 xi2,
      commute_odd (2,0) (1,2) (by decide) (by decide),Ring.mul_neg,
      ← Semiring.mul_assoc (xi1 : 𝒮) xi2 eta1, Ring.neg_mul]
  have cross₁ : secondPair (K := K)*firstPair = -topSymbol := by
    unfold firstPair secondPair topSymbol
    rw [← Semiring.mul_assoc, Semiring.mul_assoc (xi2 : 𝒮) eta2 xi1,
      commute_odd (2,1) (0,2) (by decide) (by decide),Ring.mul_neg,
      ← Semiring.mul_assoc (xi2 : 𝒮) xi1 eta2,
      commute_odd (1,2) (0,2) (by decide) (by decide),Ring.neg_mul,
      Ring.neg_mul]
    simp only [Ring.neg_mul, AddCommGroup.neg_neg]
    rw [Semiring.mul_assoc ((xi1 : 𝒮)*xi2),
      commute_odd (2,1) (2,0) (by decide) (by decide), Ring.mul_neg,
      ← Semiring.mul_assoc]
  simp only [quadratic_formula, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib,
    Semiring.left_distrib, Ring.mul_neg, Ring.neg_mul]
  rw [show secondPair (K := K)*secondPair=0 from q,show firstPair (K := K)*firstPair=0 from p,
    cross₀,cross₁]
  simp only [AddCommGroup.neg_neg,AddCommGroup.neg_zero,AddCommMonoid.zero_add,
    AddCommMonoid.add_zero]

theorem topSymbol_generated : ClassicalGenerated (spectrum (K := K)) 4 (topSymbol (K := K)) := by
  have g : ClassicalGenerated (spectrum (K := K)) 2 (quadratic (K := K)) :=
    TraceMomentsAssembly.quadratic_generated (m := 2) (n := 1) spectrum spectrum_injective 2
  have half := ClassicalGenerated.mul (m := 2) (n := 1)
    (.scalar (m := 2) (n := 1) (mu := spectrum (K := K)) ((1 + 1 : K)⁻¹)) (.mul g g)
  change ClassicalGenerated (spectrum (K := K)) 4
    ((coeff ((1 + 1 : K)⁻¹) : 𝒮) * (quadratic*quadratic)) at half
  rw [quadratic_square] at half
  have cancel : ((coeff ((1+1 : K)⁻¹) : 𝒮) * (topSymbol+topSymbol)) = topSymbol := by
    calc
      _ = (coeff ((1+1 : K)⁻¹) : 𝒮) * ((coeff (1+1 : K) : 𝒮) * topSymbol) := by
        simp only [coeff_add,coeff_one,Semiring.right_distrib,Semiring.one_mul]
      _ = topSymbol := by
        rw [← Semiring.mul_assoc, ← coeff_mul, Field.inv_mul_cancel two_ne_zero,coeff_one,
          Semiring.one_mul]
  exact cancel ▸ half

omit [IsCharP K 0] in
private theorem topSymbol_is_word :
    topSymbol (K := K) = sWord [(0,2),(1,2),(2,0),(2,1)] := by
  simp only [topSymbol, sWord, PBWFiltration.wordValue, PBWSpanning.wordValue, MatrixPBWSpanning.unit, sGen,
    Semiring.mul_one, Semiring.mul_assoc]

/-- The four odd matrix units occur once each, so PBW detects this word. -/
theorem topSymbol_nonzero : topSymbol (K := K) ≠ 0 := by
  let w : RootWord 2 1 := ⟨[(0,2),(1,2),(2,0),(2,1)], by
    simp [PBWSpanning.Ordered, PBWSpanning.admissible,
      MatrixPBWSpanning.position, rootParity, MatrixSuperalgebra.coordinateParity] <;> decide⟩
  intro zero
  have sumZero : combination (K := K) false [(1, w)] = 0 := by
    simp only [combination, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, coeff_one, Semiring.one_mul, AddCommMonoid.add_zero]
    exact topSymbol_is_word.symm.trans zero
  have test := (PBWBasisCoordinates.combination_eq_zero_iff_sumAt false
    (MatrixPBWTheorem.independent (K := K) (m := 2) (n := 1) false) [((1 : K), w)]).mp sumZero w
  simp only [PBWBasisCoordinates.sumAt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    AddCommMonoid.add_zero] at test
  exact (by grind : (1 : K) ≠ 0) test

/-- Every term of the explicit lift already has odd degree four. -/
theorem topSymbol_is_its_own_symbol :
    oddSymbol 4 (topSymbol (K := K)) = topSymbol := by
  rw [topSymbol_is_word]
  have h := symbol_of_exact 4 4 (exact_word (K := K) (m := 2) (n := 1)
    [(0,2),(1,2),(2,0),(2,1)])
  rw [ite_eq_left (show (4 : Nat)=4 by rfl)] at h
  exact h

/-- The literal lift meets both conditions in the positive-layer
criterion, and its equality holds before restricting to the slice. -/
theorem topSymbol_lift :
    ClassicalGenerated (m := 2) (n := 1) (spectrum (K := K)) 4 (topSymbol (K := K)) ∧
    OddFiltration.OddSpan 4 (topSymbol (K := K)) ∧
    oddSymbol 4 (topSymbol (K := K)) = topSymbol := by
  refine ⟨topSymbol_generated, ?_, topSymbol_is_its_own_symbol⟩
  rw [topSymbol_is_word]
  exact .word _ (by decide)

/-- Restricting to the Hessenberg section leaves the odd generators
unchanged, so the certificate represents a nonzero restricted symbol. -/
theorem restricted_topSymbol :
    SymmetricAffineSliceDetection.affineRestrict HessenbergTraceTransverse.upperCut
      HessenbergBlockPoint.hessenbergPoint (oddSymbol 4 (topSymbol (K := K))) =
      topSymbol (K := K) := by
  rw [topSymbol_is_its_own_symbol]
  unfold SymmetricAffineSliceDetection.affineRestrict
  have fix (a : Root 2 1) (odd : rootParity a=true) :
      SymmetricSliceCoordinates.cut HessenbergTraceTransverse.upperCut
        (SymmetricTranslation.shift HessenbergBlockPoint.hessenbergPoint (sGen (K := K) a)) =
        sGen a := by
    have keep : HessenbergTraceTransverse.upperCut a=false := by
      cases h : HessenbergTraceTransverse.upperCut a with
      | false => rfl
      | true =>
        have even := (HessenbergTraceTransverse.upperCut_true a).mp h
        simp [odd] at even
    have translate : SymmetricTranslation.shift HessenbergBlockPoint.hessenbergPoint
        (sGen (K := K) a) = sGen a +
          coeff (SymmetricTranslation.evenOffset HessenbergBlockPoint.hessenbergPoint a) :=
      SymmetricTranslation.shift_gen _ a
    rw [translate]
    simp only [SymmetricTranslation.evenOffset, odd, ite_true, coeff_zero,
      AddCommMonoid.add_zero, SymmetricSliceCoordinates.cut_gen, keep, Bool.false_eq_true, ite_false]
  simp only [topSymbol, SymmetricTranslation.shift_mul, SymmetricSliceCoordinates.cut_mul]
  rw [fix (0,2) (by decide), fix (1,2) (by decide),
    fix (2,0) (by decide), fix (2,1) (by decide)]

end GlTwoOneSymbolLift

#print axioms GlTwoOneSymbolLift.spectrum_injective
#print axioms GlTwoOneSymbolLift.quadratic_square
#print axioms GlTwoOneSymbolLift.topSymbol_generated
#print axioms GlTwoOneSymbolLift.topSymbol_lift
#print axioms GlTwoOneSymbolLift.topSymbol_nonzero
#print axioms GlTwoOneSymbolLift.restricted_topSymbol
