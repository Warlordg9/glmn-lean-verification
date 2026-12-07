import LaurentCurrentOperators
import MatrixPowerCommutator

/-! Passing from the bilateral operator commutator to each evaluated
coefficient uses right linearity over the entire enveloping algebra. -/
namespace LaurentTraceCommutant

open Lean.Grind TensorPresentation CurrentSeriesOperators
open LaurentCurrentOperators (Agrees agrees_monomial agrees_translation agrees_entry
  agrees_trace agrees_vacuum agrees_mul traceOperator trace_coefficient)
open SugawaraLeadingSymbol (Index matrixPower quantumTraceCoefficient)
open MatrixPowerCommutator (comm)
open SugawaraZeroMode (supertrace)

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Index m n
local notation "𝒰" => Enveloping K m n
local notation "𝒫" => envelopingRelations (K := K) m n
local notation "𝒪" => Operator 𝒫
local notation "𝒮" => Series 𝒫
local notation "π" => MatrixSuperalgebra.coordinateParity (m := m) (n := n)
local notation "sg" => PBWSupercommutator.signed

/-- The operator respects right multiplication by any coefficient,
including those outside the scalar field. -/
def RightLinear (A : 𝒪) : Prop := ∀ (f : 𝒮) (x : 𝒰) (d : Nat),
  A.apply (fun i => f i*x) d=A.apply f d*x

private theorem right_monomial (r : Nat) (a : 𝒰) : RightLinear (monomial r a) := by
  intro f x d
  change (if r≤d then a*(f (d-r)*x) else 0)=(if r≤d then a*f (d-r) else 0)*x
  by_cases h : r≤d <;> simp [h,Semiring.mul_assoc,Semiring.zero_mul]

private theorem right_translation : RightLinear (translation (P := 𝒫)) := by
  intro f x d
  change coeff _*(f (d-1)*x)=(coeff _*f (d-1))*x
  exact (Semiring.mul_assoc _ _ _).symm

private theorem right_zero : RightLinear (0 : 𝒪) :=
  (monomial_zero (P := 𝒫) 0) ▸ right_monomial 0 (0 : 𝒰)

private theorem right_one : RightLinear (1 : 𝒪) := right_monomial 0 1

private theorem right_add {A B : 𝒪} (a : RightLinear A) (b : RightLinear B) : RightLinear (A+B) := by
  intro f x d
  rw [apply_add,apply_add,a f x d,b f x d,Semiring.right_distrib]

private theorem right_neg {A : 𝒪} (a : RightLinear A) : RightLinear (-A) := by
  intro f x d
  rw [apply_neg,apply_neg,a f x d,Ring.neg_mul]

private theorem right_signed (b : Bool) {A : 𝒪} (a : RightLinear A) : RightLinear (sg b A) := by
  cases b
  · exact a
  · exact right_neg a

private theorem right_mul {A B : 𝒪} (a : RightLinear A) (b : RightLinear B) : RightLinear (A*B) := by
  intro f x d
  rw [apply_mul,apply_mul,funext (b f x),a]

private theorem right_sum {X : Type} (ls : List X) (F : X → 𝒪) (h : ∀ a ∈ ls, RightLinear (F a)) :
    RightLinear (ls.map F).sum := by
  induction ls with
  | nil => exact right_zero
  | cons a ls ih =>
    exact right_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private abbrev ordinaryMatrix (mu : I → K) : MatrixSuperalgebra.Matrix m n 𝒪 :=
  SugawaraLeadingSymbol.operatorMatrix mu translation
private abbrev ordinaryTrace (mu : I → K) (k : Nat) : 𝒪 :=
  supertrace (matrixPower (ordinaryMatrix mu) k)

private theorem right_entry (mu : I → K) (i j : I) : RightLinear (ordinaryMatrix mu i j) := by
  unfold ordinaryMatrix SugawaraLeadingSymbol.operatorMatrix MatrixSuperalgebra.mAdd BerezinianReduction.diagonal
  apply right_add _ (right_monomial _ _)
  by_cases h : i=j
  · rw [ite_eq_left h]
    exact right_add (right_monomial _ _) right_translation
  · rw [ite_eq_right h]
    exact right_zero

private theorem right_power (mu : I → K) (k : Nat) (i j : I) :
    RightLinear (matrixPower (ordinaryMatrix mu) k i j) := by
  induction k generalizing i j with
  | zero =>
    change RightLinear (if i=j then 1 else 0)
    by_cases h : i=j
    · rw [ite_eq_left h]
      exact right_one
    · rw [ite_eq_right h]
      exact right_zero
  | succ k ih =>
    unfold matrixPower MatrixSuperalgebra.mMul
    exact right_sum _ _ (fun b _ => right_mul (right_entry mu i b) (ih b j))

private theorem right_trace (mu : I → K) (k : Nat) : RightLinear (ordinaryTrace mu k) :=
  right_sum _ _ (fun i _ => right_signed (π i) (right_power mu k i i))

private theorem agrees_constant (a : 𝒰) : Agrees (constant a) (constant a) := by
  have h := agrees_monomial (P := 𝒫) 0 a
  change Agrees (LaurentCurrentOperators.monomial 0 a) (constant a) at h
  rw [LaurentCurrentOperators.constant_eq] at h
  exact h

private theorem agrees_eq {A C D : 𝒪} (h : Agrees A C) (h' : Agrees A D) : C=D := by
  apply Operator.ext
  intro f q
  have e := (h f).symm.trans (h' f)
  have get := congrArg (fun x : 𝒮 => LaurentCurrentOperators.restrict x q) e
  simpa only [LaurentCurrentOperators.restrict_extend] using get

/-- A constant operator commuting with the Laurent trace commutes with
every coefficient recovered in the original power-series realization. -/
theorem coefficient_commutes_of_operator (mu : I → K) (k d : Nat) (a : 𝒰)
    (h : comm (constant a) (traceOperator mu k)=0) :
    a*quantumTraceCoefficient mu k d=quantumTraceCoefficient mu k d*a := by
  have he : constant a*traceOperator mu k=traceOperator mu k*constant a :=
    AddCommGroup.sub_eq_zero_iff.mp h
  have hA : Agrees (constant a*traceOperator mu k) (constant a*ordinaryTrace mu k) :=
    agrees_mul (agrees_constant a) (agrees_trace mu k)
  have hB : Agrees (traceOperator mu k*constant a) (ordinaryTrace mu k*constant a) :=
    agrees_mul (agrees_trace mu k) (agrees_constant a)
  have equation := agrees_eq hA (he.symm ▸ hB)
  have evaluated := congrArg (fun X : 𝒪 => X.apply (vacuum (P := 𝒫)) d) equation
  have shape : (constant a).apply (vacuum (P := 𝒫)) = fun i => (vacuum (P := 𝒫)) i*a := by
    funext i
    change a*(if i=0 then (1:𝒰) else 0)=(if i=0 then (1:𝒰) else 0)*a
    by_cases e : i=0 <;> simp [e,Semiring.one_mul,Semiring.mul_one,Semiring.zero_mul,Semiring.mul_zero]
  rw [apply_mul,apply_mul,apply_constant,shape,right_trace mu k] at evaluated
  have value : (ordinaryTrace mu k).apply (vacuum (P := 𝒫)) d=quantumTraceCoefficient mu k d :=
    (agrees_vacuum (agrees_trace mu k) d).symm.trans (trace_coefficient mu k d)
  rwa [value] at evaluated

end LaurentTraceCommutant

#print axioms LaurentTraceCommutant.coefficient_commutes_of_operator
