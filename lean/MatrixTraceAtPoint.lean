import ScalarSupertraceVariation
import SymmetricAffineSliceDetection
import TraceCoefficientEvaluation

/-! Scalar evaluation of the concrete symmetric matrix algebra and
the evaluation of its ordinary derivatives on the finite supertraces. -/
namespace MatrixTraceAtPoint

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open SymmetricAffineSliceDetection SymmetricSliceCoordinates SymmetricCoordinateDetection
open SymmetricDirectionalDerivative (differentiate differentiate_add differentiate_mul
  differentiate_coeff differentiate_gen)
open SymmetricTranslation (Offset evenOffset shift shift_coeff shift_gen shift_add shift_mul shift_neg)
open QuasiderivativeSymbols (coordinateOffset)
open MatrixSuperalgebra (Matrix mAdd mMul sumAdd sumPoint)
open SugawaraLeadingSymbol (matrixPower)
open ScalarSupertraceVariation (trace variation)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "𝒮" => symmetricRelations (K := K) m n
private abbrev p (i : I) := coordinateParity (m := m) (n := n) i
private abbrev sg := @PBWSupercommutator.signed

private def pointModel (c : Offset K m n) : Model 𝒮 K where
  c := id
  g := evenOffset c
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_mul := fun _ _ => rfl
  central := CommSemiring.mul_comm
  equations a b := by
    change evenOffset c a*evenOffset c b =
      sg (rootParity a && rootParity b) (evenOffset c b*evenOffset c a)+0
    cases ea : rootParity a <;> cases eb : rootParity b <;>
      simp [ea,eb,evenOffset,PBWSupercommutator.signed,Semiring.mul_zero,
        AddCommGroup.neg_zero,AddCommMonoid.add_zero,CommSemiring.mul_comm]

def point (c : Offset K m n) (x : S K m n) : K := realize 𝒮 (pointModel c) x

theorem point_coeff (c : Offset K m n) (k : K) :
    point c (coeff k : S K m n)=k := rfl

theorem point_gen (c : Offset K m n) (a : Root m n) :
    point c (sGen a)=evenOffset c a := rfl

theorem point_add (c : Offset K m n) (x y : S K m n) :
    point c (x+y)=point c x+point c y := realize_add _ _ _ _

theorem point_mul (c : Offset K m n) (x y : S K m n) :
    point c (x*y)=point c x*point c y := realize_mul _ _ _ _

theorem point_neg (c : Offset K m n) (x : S K m n) :
    point c (-x)= -point c x := realize_neg _ _ _

private theorem point_sign (c : Offset K m n) (p' : Bool) (x : S K m n) :
    point c (sg p' x)=sg p' (point c x) := by
  cases p' <;> simp [PBWSupercommutator.signed,point_neg]

private theorem cut_neg (x : S K m n) :
    cut (fun _ => true) (-x)=-cut (fun _ => true) x := by
  have h := cut_add (fun _ => true) x (-x)
  rw [AddCommGroup.add_neg_cancel] at h
  have z : cut (fun _ => true) (0 : S K m n)=0 := cut_coeff _ (0 : K)
  rw [z] at h
  grind

theorem valueAt_eq_point (c : Offset K m n) (x : S K m n) :
    valueAt c x=coeff (point c x) := by
  refine Quot.inductionOn x ?_
  intro e
  change valueAt c (mk (S := 𝒮) e)=coeff (point c (mk (S := 𝒮) e))
  induction e with
  | scalar k =>
    change cut (fun _ => true) (shift c (coeff k : S K m n))=coeff (point c (coeff k))
    rw [shift_coeff,cut_coeff,point_coeff]
  | generator a =>
    change cut (fun _ => true) (shift c (sGen (K := K) a))=coeff (point c (sGen a))
    have h : shift c (sGen (K := K) a)=sGen a+coeff (evenOffset c a) := shift_gen _ _
    rw [h,cut_add,cut_gen,cut_coeff,point_gen]
    exact AddCommMonoid.zero_add _
  | add a b ha hb =>
    simp only [valueAt,constantPart,mk_add,shift_add,cut_add,point_add,coeff_add] at ha hb ⊢
    rw [ha,hb]
  | neg a ha =>
    simp only [valueAt,constantPart,mk_neg,shift_neg,cut_neg,point_neg,coeff_neg] at ha ⊢
    rw [ha]
  | mul a b ha hb =>
    simp only [valueAt,constantPart,mk_mul,shift_mul,cut_mul,point_mul,coeff_mul] at ha hb ⊢
    rw [ha,hb]

private theorem point_sum {A : Type} (c : Offset K m n) (xs : List A) (f : A → S K m n) :
    point c (SuperTensorTrace.summation xs f)=SuperTensorTrace.summation xs (fun a => point c (f a)) := by
  induction xs with
  | nil => exact point_coeff _ (0 : K)
  | cons a xs ih =>
    change point c (f a+SuperTensorTrace.summation xs f)=
      point c (f a)+SuperTensorTrace.summation xs (fun a => point c (f a))
    rw [point_add,ih]

private theorem d_neg (v : Offset K m n) (x : S K m n) :
    differentiate v (-x)=-differentiate v x := Quot.inductionOn x (fun _ => rfl)

private theorem d_sign (v : Offset K m n) (p' : Bool) (x : S K m n) :
    differentiate v (sg p' x)=sg p' (differentiate v x) := by
  cases p' <;> simp [PBWSupercommutator.signed,d_neg]

private theorem d_sum {A : Type} (v : Offset K m n) (xs : List A) (f : A → S K m n) :
    differentiate v (SuperTensorTrace.summation xs f)=
      SuperTensorTrace.summation xs (fun a => differentiate v (f a)) := by
  induction xs with
  | nil => exact differentiate_coeff _ (0 : K)
  | cons a xs ih =>
    change differentiate v (f a+SuperTensorTrace.summation xs f)=
      differentiate v (f a)+SuperTensorTrace.summation xs (fun a => differentiate v (f a))
    rw [differentiate_add,ih]

def matrixAt (c : Offset K m n) : Matrix m n K := fun i j => sg (p j) (evenOffset c (i,j))

theorem matrixAt_even (c : Offset K m n) : ScalarSupertraceVariation.Even (matrixAt c) := by
  intro i j h
  change p i≠p j at h
  have root : rootParity ((i,j) : Root m n)=true := by
    change xor (p i) (p j)=true
    cases hi : p i <;> cases hj : p j <;> simp_all
  unfold matrixAt
  simp only [evenOffset,root,ite_true]
  cases p j <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_zero]

variable [IsCharP K 0]
local notation "E" => FiniteSupertraceCenter.classicalMatrix (F := K) (m := m) (n := n)

omit [IsCharP K 0] in
private theorem point_E (c : Offset K m n) (i j : I) :
    point c (E i j)=matrixAt c i j := by
  change point c (sg (p j) (sGen (i,j)))=_
  rw [point_sign,point_gen]
  rfl

omit [IsCharP K 0] in
private theorem d_E (v : Offset K m n) (i j : I) :
    differentiate v (E i j) = coeff (matrixAt v i j) := by
  change differentiate v (sg (p j) (sGen (i,j)))=_
  have h : differentiate v (sGen (K := K) (i,j))=coeff (evenOffset v (i,j)) := differentiate_gen _ _
  rw [d_sign,h]
  unfold matrixAt
  cases p j <;> simp [PBWSupercommutator.signed,coeff_neg]

omit [IsCharP K 0] in
theorem point_power (c : Offset K m n) (k : Nat) (i j : I) :
    point c (matrixPower E k i j)=matrixPower (matrixAt c) k i j := by
  induction k generalizing i j with
  | zero =>
    change point c (if i=j then 1 else 0) = if i=j then 1 else 0
    by_cases h : i=j
    · simp [h,← coeff_one,point_coeff]
    · simp [h,← coeff_zero,point_coeff]
  | succ k ih =>
    change point c (SuperTensorTrace.summation (List.finRange (m+n))
      (fun z => E i z * matrixPower E k z j))=_
    rw [point_sum]
    simp only [point_mul,point_E,ih]
    rfl

omit [IsCharP K 0] in
theorem derivative_power_at (c v : Offset K m n) (k : Nat) (i j : I) :
    point c (differentiate v (matrixPower E k i j)) =
      variation (matrixAt c) (matrixAt v) k i j := by
  induction k generalizing i j with
  | zero =>
    change point c (differentiate v (if i=j then 1 else 0))=0
    by_cases h : i=j
    · simp [h,← coeff_one,← coeff_zero,differentiate_coeff,point_coeff]
    · simp [h,← coeff_zero,differentiate_coeff,point_coeff]
  | succ k ih =>
    change point c (differentiate v (SuperTensorTrace.summation (List.finRange (m+n))
      (fun z => E i z * matrixPower E k z j)))=_
    rw [d_sum,point_sum]
    simp only [differentiate_mul,point_add,point_mul,d_E,point_coeff,point_power,point_E,ih]
    unfold SuperTensorTrace.summation
    rw [sumAdd]
    rfl

omit [IsCharP K 0] in
/-- Scalar evaluation of the derivative of the actual finite
supertrace is the scalar matrix supertrace of its variation. -/
theorem derivative_casimir_at (c v : Offset K m n) (k : Nat) :
    point c (differentiate v (FiniteSupertraceCenter.classicalCasimir k)) =
      trace (variation (matrixAt c) (matrixAt v) k) := by
  change point c (differentiate v (SuperTensorTrace.weightedTrace (fun _ => 1) (matrixPower E k)))=_
  unfold SuperTensorTrace.weightedTrace
  simp only [Semiring.one_mul,d_sum,point_sum]
  unfold trace SuperTensorTrace.summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change point c (differentiate v (sg (p i) (matrixPower E k i i)))=_
  rw [d_sign,point_sign,derivative_power_at]
  let X := variation (matrixAt c) (matrixAt v) k i i
  change sg (p i) X=sg (p i) (1 : K)*X
  cases p i <;> simp [PBWSupercommutator.signed,Semiring.one_mul,Ring.neg_mul]

omit [IsCharP K 0] in
theorem coordinateMatrix (a : Root m n) (even : rootParity a=false) (i j : I) :
    matrixAt (coordinateOffset (K := K) a) i j =
      if i=a.1 ∧ j=a.2 then sg (p j) (1 : K) else 0 := by
  by_cases ea : (i,j)=a
  · have ea₁ : i=a.1 := congrArg Prod.fst ea
    have ea₂ : j=a.2 := congrArg Prod.snd ea
    unfold matrixAt
    simp [coordinateOffset,evenOffset,ea₁,ea₂,even]
  · have hn : ¬(i=a.1 ∧ j=a.2) := fun h => ea (Prod.ext h.1 h.2)
    unfold matrixAt
    cases rootParity ((i,j) : Root m n) <;>
      simp [coordinateOffset,evenOffset,ea,hn,PBWSupercommutator.signed,AddCommGroup.neg_zero]

omit [IsCharP K 0] in
private theorem trace_coordinate (A : Matrix m n K) (a : Root m n) (even : rootParity a=false) :
    trace (mMul A (matrixAt (coordinateOffset (K := K) a)))= A a.2 a.1 := by
  have entry (i : I) : mMul A (matrixAt (coordinateOffset (K := K) a)) i i =
      if i=a.2 then A a.2 a.1*sg (p a.2) (1 : K) else 0 := by
    unfold mMul
    by_cases same : i=a.2
    · subst i
      rw [ite_eq_left rfl]
      rw [List.map_congr_left (g := fun j => if j=a.1 then A a.2 a.1*sg (p a.2) (1 : K) else 0)]
      · exact sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange a.1)
      · intro j _
        by_cases h : j=a.1
        · simp [coordinateMatrix a even,h]
        · simp [coordinateMatrix a even,h,Semiring.mul_zero]
    · rw [ite_eq_right same]
      rw [List.map_congr_left (g := fun _ => (0 : K))]
      · exact MatrixSuperalgebra.sumZeros _
      · intro j _
        simp [coordinateMatrix a even,same,Semiring.mul_zero]
  unfold trace
  simp only [entry]
  rw [List.map_congr_left (g := fun i => if i=a.2 then A a.2 a.1 else 0)]
  · exact sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange a.2)
  · intro i _
    by_cases h : i=a.2
    · subst i
      rw [ite_eq_left rfl,ite_eq_left rfl]
      change sg (p a.2) (1 : K)*(A a.2 a.1*sg (p a.2) (1 : K))=A a.2 a.1
      cases p a.2 <;> simp [PBWSupercommutator.signed,Semiring.one_mul,Semiring.mul_one,
        Ring.mul_neg,Ring.neg_mul,AddCommGroup.neg_neg]
    · simp [h,Semiring.mul_zero]

omit [IsCharP K 0] in
/-- At every scalar even point, the partial derivative of a supertrace
in an even coordinate is the transposed entry of a matrix power. -/
theorem coordinate_derivative_casimir_at (c : Offset K m n) (a : Root m n)
    (even : rootParity a=false) (k : Nat) :
    point c (derivative a (FiniteSupertraceCenter.classicalCasimir (k+1))) =
      ((k+1 : Nat) : K)*matrixPower (matrixAt c) k a.2 a.1 := by
  unfold derivative
  rw [derivative_casimir_at,ScalarSupertraceVariation.trace_variation _ _ (matrixAt_even c),
    trace_coordinate _ a even]

end MatrixTraceAtPoint

#print axioms MatrixTraceAtPoint.valueAt_eq_point
#print axioms MatrixTraceAtPoint.coordinate_derivative_casimir_at
