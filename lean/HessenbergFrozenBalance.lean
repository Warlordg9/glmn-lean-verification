import HessenbergOddCoordinateBasis
import SpectralFactorGenerators
import FrozenSecantContractions

/-! The two frozen balance equations for the actual spectral quotient.
Both left and right equations are obtained by projecting the literal
Hessenberg matrix identities to the quotient. -/
namespace HessenbergFrozenBalance

open Lean.Grind
open RectangleCoordinateAlgebra (CoefficientMap)
open BivariateTotalDegree
open SpectralAlgebraIdeal
open SpectralFactorGenerators
open HessenbergSpectralFactor
open HessenbergAdjugateOperator (contract leftVector)
open HessenbergLeftContinuant (left_column)
open SpectralBezoutian (hessenberg continuant)
open FrozenSecantContractions (sumOn frozen)
open SpectralOddMultiplication (Dual)
open MatrixSuperalgebra (sumAdd sumNeg sumPoint)

variable {K R : Type} [Field K] [IsCharP K 0] [CommRing R]

theorem spectralLine_eq (a : R) :
    spectralLine a = lambdaPolynomial-scalar a*timePolynomial := by
  have two : List.range 2=[0,1] := by decide
  unfold spectralLine BivariateDehomogenization.homogenize BivariateDehomogenization.homogenizeRaw
  rw [two]
  change monomial (-a) 0 1+lambdaPolynomial =
    lambdaPolynomial-scalar a*timePolynomial
  have re : monomial (-a) 0 1=scalar (-a)*timePolynomial := by
    rw [scalar_monomial,timePolynomial,monomial_mul,Semiring.mul_one]
  rw [re]
  have negative : scalar (-a) = -scalar a := SuperMonomials.scalar_poly_neg a |>.symm
  rw [negative,Ring.neg_mul]
  grind only

def constantMatrix (x : Nat → Nat → R) (i j : Nat) : R :=
  if j≤i then x i j else if j=i+1 then 1 else 0

omit [IsCharP K 0] in
private theorem hess_entry (φ : CoefficientMap K R) (μ : Nat → K)
    (x : Nat → Nat → R) (i j : Nat) :
    hessenberg (lower φ μ x) i j =
      (if i=j then lambdaPolynomial-timePolynomial*scalar (φ.run (μ i)) else 0) -
        scalar (constantMatrix x i j) := by
  unfold hessenberg constantMatrix
  by_cases same : i=j
  · subst j
    simp only [Nat.le_refl,ite_true,lower,spectralLine_eq]
    rw [CommSemiring.mul_comm timePolynomial]
  · have off : ¬ i=j := same
    by_cases lowerPart : j≤i
    · simp only [lowerPart,ite_true,lower,off,ite_false,Ring.sub_eq_add_neg,AddCommMonoid.zero_add]
    · by_cases next : j=i+1
      · rw [ite_eq_right lowerPart,ite_eq_right lowerPart,ite_eq_right off,
          ite_eq_left next,ite_eq_left next,Ring.sub_eq_add_neg,AddCommMonoid.zero_add]
        rfl
      · simp only [lowerPart,next,off,ite_false,Ring.sub_eq_add_neg,AddCommMonoid.zero_add]
        have h : (scalar (0 : R) : Poly R)=0 := rfl
        rw [h,AddCommGroup.neg_zero]

variable (D : Data K R)

private theorem project_sum {I : Type} (ls : List I) (f : I → Poly R) :
    D.equations.project (sumOn ls f) = sumOn ls (fun i => D.equations.project (f i)) := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    change D.equations.project (f i+sumOn ls f) = D.equations.project (f i)+sumOn ls _
    change D.equations.project (f i)+D.equations.project (sumOn ls f)=_
    rw [ih]

private theorem projected_entry (μ : Nat → K) (x : Nat → Nat → R) (i j : Nat) :
    D.equations.project (hessenberg (lower D.scalarMap μ x) i j) =
      (if i=j then lambdaClass D-timeClass D*(coefficientMap D).run (D.scalarMap.run (μ i)) else 0) -
        (coefficientMap D).run (constantMatrix x i j) := by
  rw [hess_entry]
  change TwoSidedIdealQuotient.mk _ (_-_) = _
  rw [TwoSidedIdealQuotient.mk_sub]
  by_cases h : i=j
  · simp only [h,ite_true]
    change TwoSidedIdealQuotient.mk D.equations.equationsIdeal
        (lambdaPolynomial-timePolynomial*scalar (D.scalarMap.run (μ j))) - _ = _
    rw [TwoSidedIdealQuotient.mk_sub,TwoSidedIdealQuotient.mk_mul]
    rfl
  · simp only [h,ite_false]
    rfl

private theorem finRange_values (n : Nat) : (List.finRange n).map Fin.val=List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.range_succ_eq_map,← ih]
    simp only [List.map_cons,List.map_map,Function.comp_def,Fin.val_zero,Fin.val_succ]

private theorem finRange_sum {A : Type} [CommRing A] (n : Nat) (f : Nat → A) :
    sumOn (List.finRange n) (fun i => f i.val)=sumOn (List.range n) f := by
  unfold sumOn
  rw [← finRange_values n,List.map_map]
  rfl

private theorem raw_right (lower : Nat → Nat → Poly R) (last i : Nat) (hi : i<last+1) :
    contract (last+1) (fun j => hessenberg lower i j*continuant lower j) =
      if i=last then continuant lower (last+1) else 0 := by
  by_cases h : i=last
  · subst i
    simp only [ite_true]
    have eq := SpectralBezoutian.hessenberg_last_row lower (continuant lower) last
    exact eq.trans (SpectralBezoutian.continuant_succ lower last).symm
  · rw [ite_eq_right h]
    have row := SpectralBezoutian.hessenberg_interior_row lower (continuant lower) (last+1) i (by omega)
    have con := SpectralBezoutian.continuant_succ lower i
    change contract (last+1) (fun j => hessenberg lower i j*continuant lower j) =
      contract (i+1) (fun j => lower i j*continuant lower j)-continuant lower (i+1) at row
    change continuant lower (i+1)=contract (i+1) (fun j => lower i j*continuant lower j) at con
    rw [row,← con,AddCommGroup.sub_self]

noncomputable def leftNull (μ : Nat → K) (x : Nat → Nat → R) (last : Nat) (i : Fin (last+1)) :
    D.SpectralFactor :=
  D.equations.project (leftVector (lower D.scalarMap μ x) last i.val)

noncomputable def rightNull (μ : Nat → K) (x : Nat → Nat → R) (last : Nat) (i : Fin (last+1)) :
    D.SpectralFactor :=
  D.equations.project (continuant (lower D.scalarMap μ x) i.val)

private theorem sum_sub {A I : Type} [CommRing A] (ls : List I) (f g : I → A) :
    sumOn ls (fun i => f i-g i)=sumOn ls f-sumOn ls g := by
  simp only [sumOn,Ring.sub_eq_add_neg,sumAdd,sumNeg]

theorem right_null_equation (μ : Nat → K) (x : Nat → Nat → R) (last : Nat)
    (vanish : D.equations.project (pencil D.scalarMap μ x (last+1))=0)
    (i : Fin (last+1)) :
    sumOn (List.finRange (last+1)) (fun j =>
      (coefficientMap D).run (constantMatrix x i.val j.val)*rightNull D μ x last j) =
        (lambdaClass D-timeClass D*(coefficientMap D).run (D.scalarMap.run (μ i.val)))*
          rightNull D μ x last i := by
  let L := lower D.scalarMap μ x
  have eq := congrArg D.equations.project (raw_right L last i.val i.isLt)
  have zero : D.equations.project (continuant L (last+1))=0 := by
    have result := vanish
    rw [pencil,HessenbergDeterminant.determinant_eq_continuant] at result
    exact result
  have rowZero : sumOn (List.finRange (last+1)) (fun j =>
      D.equations.project (hessenberg L i.val j.val)*rightNull D μ x last j)=0 := by
    change sumOn (List.finRange (last+1)) (fun j =>
      D.equations.project (hessenberg L i.val j.val*continuant L j.val))=0
    rw [finRange_sum (last+1) (fun j => D.equations.project (hessenberg L i.val j*continuant L j)),
      ← project_sum D]
    change D.equations.project (contract (last+1) (fun j => hessenberg L i.val j*continuant L j))=0
    rw [eq]
    split <;> first | exact zero | rfl
  let c := lambdaClass D-timeClass D*(coefficientMap D).run (D.scalarMap.run (μ i.val))
  have point (j : Fin (last+1)) :
      D.equations.project (hessenberg L i.val j.val)*rightNull D μ x last j =
        (if j=i then c*rightNull D μ x last i else 0) -
          (coefficientMap D).run (constantMatrix x i.val j.val)*rightNull D μ x last j := by
    change D.equations.project (hessenberg (lower D.scalarMap μ x) i.val j.val)*_ = _
    rw [projected_entry D]
    by_cases same : j=i
    · subst j
      simp only [ite_true,c]
      grind only
    · have nv : i.val≠j.val := fun e => same (Fin.ext e.symm)
      simp only [nv,same,ite_false]
      grind only
  simp only [point,sum_sub] at rowZero
  have delta : sumOn (List.finRange (last+1)) (fun j : Fin (last+1) =>
      if j=i then c*rightNull D μ x last i else 0)=c*rightNull D μ x last i :=
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)
  rw [delta] at rowZero
  grind only

theorem left_null_equation (μ : Nat → K) (x : Nat → Nat → R) (last : Nat)
    (vanish : D.equations.project (pencil D.scalarMap μ x (last+1))=0)
    (j : Fin (last+1)) :
    sumOn (List.finRange (last+1)) (fun i =>
      leftNull D μ x last i*(coefficientMap D).run (constantMatrix x i.val j.val)) =
        (lambdaClass D-timeClass D*(coefficientMap D).run (D.scalarMap.run (μ j.val)))*
          leftNull D μ x last j := by
  let L := lower D.scalarMap μ x
  have eq := congrArg D.equations.project (left_column L last j.val j.isLt)
  have zero : D.equations.project (continuant L (last+1))=0 := by
    have result := vanish
    rw [pencil,HessenbergDeterminant.determinant_eq_continuant] at result
    exact result
  have rowZero : sumOn (List.finRange (last+1)) (fun i =>
      D.equations.project (hessenberg L i.val j.val)*leftNull D μ x last i)=0 := by
    change sumOn (List.finRange (last+1)) (fun i =>
      D.equations.project (hessenberg L i.val j.val*leftVector L last i.val))=0
    rw [finRange_sum (last+1) (fun i => D.equations.project (hessenberg L i j.val*leftVector L last i)),
      ← project_sum D]
    change D.equations.project (contract (last+1) (fun i => hessenberg L i j.val*leftVector L last i))=0
    rw [eq]
    split <;> first | exact zero | rfl
  let c := lambdaClass D-timeClass D*(coefficientMap D).run (D.scalarMap.run (μ j.val))
  have point (i : Fin (last+1)) :
      D.equations.project (hessenberg L i.val j.val)*leftNull D μ x last i =
        (if i=j then c*leftNull D μ x last j else 0) -
          leftNull D μ x last i*(coefficientMap D).run (constantMatrix x i.val j.val) := by
    change D.equations.project (hessenberg (lower D.scalarMap μ x) i.val j.val)*_ = _
    rw [projected_entry D]
    by_cases same : i=j
    · subst i
      simp only [ite_true,c]
      grind only
    · have nv : i.val≠j.val := fun e => same (Fin.ext e)
      simp only [nv,same,ite_false]
      grind only
  simp only [point,sum_sub] at rowZero
  have delta : sumOn (List.finRange (last+1)) (fun i : Fin (last+1) =>
      if i=j then c*leftNull D μ x last j else 0)=c*leftNull D μ x last j :=
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)
  rw [delta] at rowZero
  grind only

open HessenbergOddCoordinateBasis (Pair)

variable (H : Pair K R) (rl rr : Bool)

noncomputable def frozenOperator (ℓ : Dual (coefficientMap (H.data rl rr))) :
    (H.data rl rr).SpectralFactor :=
  let D := H.data rl rr
  frozen (coefficientMap D) (List.finRange (H.leftLast+1)) (List.finRange (H.rightLast+1))
    (fun i => H.scalarMap.run (H.μ i.val)) (fun j => H.scalarMap.run (H.ν j.val))
    (leftNull D H.μ H.x H.leftLast) (rightNull D H.μ H.x H.leftLast)
    (rightNull D H.ν H.y H.rightLast) (leftNull D H.ν H.y H.rightLast) ℓ

/-- Literal balance of the two frozen spectral generators. -/
theorem frozen_coordinates_balance (ℓ : Dual (coefficientMap (H.data rl rr))) :
    frozenOperator H rl rr (ℓ.dualMul (lambdaClass (H.data rl rr))) =
      lambdaClass (H.data rl rr)*frozenOperator H rl rr ℓ ∧
    frozenOperator H rl rr (ℓ.dualMul (timeClass (H.data rl rr))) =
      timeClass (H.data rl rr)*frozenOperator H rl rr ℓ := by
  let D := H.data rl rr
  have leftVanishing : D.equations.project (pencil D.scalarMap H.μ H.x (H.leftLast+1))=0 :=
    D.equations.equation_p_vanishes
  have rightVanishing : D.equations.project (pencil D.scalarMap H.ν H.y (H.rightLast+1))=0 :=
    D.equations.equation_q_vanishes
  apply FrozenSecantContractions.frozen_balanced (coefficientMap D) _ _
    (fun i j => constantMatrix H.x i.val j.val) (fun i j => constantMatrix H.y j.val i.val) _
    _ _ _ _ _ _ _ ℓ
  · exact left_null_equation D H.μ H.x H.leftLast leftVanishing
  · exact right_null_equation D H.μ H.x H.leftLast leftVanishing
  · intro j
    calc
      _ = sumOn (List.finRange (H.rightLast+1)) (fun i =>
          (coefficientMap D).run (constantMatrix H.y j.val i.val)*
            rightNull D H.ν H.y H.rightLast i) := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        exact CommSemiring.mul_comm _ _
      _ = _ := right_null_equation D H.ν H.y H.rightLast rightVanishing j
  · intro i
    calc
      _ = sumOn (List.finRange (H.rightLast+1)) (fun j =>
          leftNull D H.ν H.y H.rightLast j*
            (coefficientMap D).run (constantMatrix H.y j.val i.val)) := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro j _
        exact CommSemiring.mul_comm _ _
      _ = _ := left_null_equation D H.ν H.y H.rightLast rightVanishing i

end HessenbergFrozenBalance

#print axioms HessenbergFrozenBalance.right_null_equation
#print axioms HessenbergFrozenBalance.left_null_equation
#print axioms HessenbergFrozenBalance.frozen_coordinates_balance
