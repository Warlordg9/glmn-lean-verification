import QuadraticLaxLaurent
import LaurentCurrentManin
import ManinLaxTrace
import LaurentTraceCommutant
import QuadraticLaxTraceBridge
import QuantumKernelCommutativity

/-! Commutation of the actual one-point trace coefficients with every
ordered quadratic Hamiltonian, through the Laurent Lax identity. -/
namespace EvaluatedTraceQuadratic

open Lean.Grind TensorPresentation
open QuadraticBraidRelations (I U)
open QuadraticLaxFinite (H B D)
open QuadraticLaxLaurent (lift M Z projector)
open CurrentSeriesOperators (Operator constant)
open ManinLaxTrace (tr power_entry)
open LaurentCurrentOperators (traceOperator)
open SugawaraLeadingSymbol (quantumTraceCoefficient)
open QuantumDefect (bracket)

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒱" => U K m n
local notation "𝒫" => envelopingRelations (K := K) m n
local notation "𝒪" => Operator 𝒫
local notation "sg" => PBWSupercommutator.signed
private abbrev p (a : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) a

omit [IsCharP K 0] in
private theorem trace_power (mu : I m n → K) (k : Nat) :
    tr ((M mu)^k)=traceOperator mu k := by
  unfold tr
  rw [power_entry]
  rfl

omit [IsCharP K 0] in
private theorem operator_trace_zero (mu : I m n → K) (a : 𝒱) :
    bracket (constant a) (traceOperator mu 0)=0 := by
  change MatrixPowerCommutator.comm (constant a) (((List.finRange (m+n)).map (fun i =>
    sg (p i) (SugawaraLeadingSymbol.matrixPower (LaurentCurrentOperators.operatorMatrix mu) 0 i i))).sum)=0
  rw [MatrixPowerCommutator.comm_sum]
  have term (i : I m n) : MatrixPowerCommutator.comm (constant a) (sg (p i)
      (SugawaraLeadingSymbol.matrixPower (LaurentCurrentOperators.operatorMatrix mu) 0 i i))=0 := by
    change bracket (constant a) (sg (p i) (if i=i then (1:𝒪) else 0))=0
    rw [ite_eq_left rfl]
    cases p i
    · exact PBWSupercommutator.bracket_one_right false _
    · change PBWSupercommutator.bracket false false (constant a) (-(1:𝒪))=0
      rw [PBWSupercommutator.bracket_neg_right,PBWSupercommutator.bracket_one_right,
        AddCommGroup.neg_zero]
  simp only [term,MatrixSuperalgebra.sumZeros]

theorem normalized_operator_commutes (mu : I m n → K) (simple : Function.Injective mu)
    (i : I m n) (k : Nat)
    (offDiagonal : ∀ r : Nat, tr (bracket (lift (B mu i)) ((M mu)^(r+1))) =
      ((List.finRange (r+1)).map fun a => sg (p i)
        (bracket (((M mu)^a.val).entry i i) (tr ((M mu)^(r-a.val))))).sum) :
    bracket (constant (H mu i)) (traceOperator mu k)=0 := by
  cases k with
  | zero => exact operator_trace_zero mu _
  | succ r =>
    rw [← trace_power]
    exact ManinLaxTrace.trace_commutes_of_manin_lax (M mu) (lift (B mu i)) (lift (D mu i)) i
      (constant (H mu i)) Z LaurentCurrentManin.half r
      (LaurentCurrentManin.matrix_manin mu) LaurentCurrentManin.half_doubles LaurentCurrentManin.half_central
      (QuadraticLaxLaurent.lax mu simple i) (QuadraticLaxLaurent.spectral_bracket mu)
      (QuadraticLaxLaurent.diagonal_commutator_trace _ mu i) (offDiagonal r)

theorem coefficient_commutes_of_contraction (mu : I m n → K) (simple : Function.Injective mu)
    (i : I m n) (k d : Nat)
    (offDiagonal : ∀ r : Nat, tr (bracket (lift (B mu i)) ((M mu)^(r+1))) =
      ((List.finRange (r+1)).map fun a => sg (p i)
        (bracket (((M mu)^a.val).entry i i) (tr ((M mu)^(r-a.val))))).sum) :
    QuadraticShiftSymbols.T mu i * quantumTraceCoefficient mu k d =
      quantumTraceCoefficient mu k d * QuadraticShiftSymbols.T mu i := by
  have act := LaurentTraceCommutant.coefficient_commutes_of_operator mu k d (H mu i)
    (normalized_operator_commutes mu simple i k offDiagonal)
  rw [QuadraticLaxFinite.T_eq]
  let a := sg (p i) (1:K)
  let f := quantumTraceCoefficient mu k d
  change (coeff a*H mu i)*f=f*(coeff a*H mu i)
  rw [Semiring.mul_assoc,act,← Semiring.mul_assoc,coeff_central _ a,Semiring.mul_assoc]

/-- Every actual evaluated trace coefficient commutes with every
ordered quadratic Hamiltonian for a simple diagonal shift. -/
theorem coefficient_commutes_T (mu : I m n → K) (simple : Function.Injective mu)
    (i : I m n) (k d : Nat) :
    QuadraticShiftSymbols.T mu i * quantumTraceCoefficient mu k d =
      quantumTraceCoefficient mu k d * QuadraticShiftSymbols.T mu i := by
  apply coefficient_commutes_of_contraction mu simple i k d
  intro r
  have formula := QuadraticLaxTraceBridge.B_trace_power mu simple i (r+1)
  unfold tr bracket
  rw [formula,← SugawaraZeroMode.signed_sum]
  simp only [Nat.add_sub_cancel]

/-- The actual one-point coefficients form a commuting family. -/
theorem trace_commutation (mu : I m n → K) (simple : Function.Injective mu) (k d l e : Nat) :
    quantumTraceCoefficient mu k d*quantumTraceCoefficient mu l e =
      quantumTraceCoefficient mu l e*quantumTraceCoefficient mu k d :=
  QuantumKernelCommutativity.quantum_kernel_commutative mu simple
    (fun i => coefficient_commutes_T mu simple i k d)
    (fun i => coefficient_commutes_T mu simple i l e)

end EvaluatedTraceQuadratic

#print axioms EvaluatedTraceQuadratic.coefficient_commutes_of_contraction

#print axioms EvaluatedTraceQuadratic.coefficient_commutes_T
#print axioms EvaluatedTraceQuadratic.trace_commutation
