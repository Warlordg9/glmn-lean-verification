import ArgumentShiftComparison
import EvaluatedTraceQuadratic

/-! The finite quantum comparison with its remaining classical geometric
inputs. Both families lie in the same actual commutative commutant. -/
namespace FiniteArgumentShift

open Lean.Grind TensorPresentation ShiftCentralizerAssembly QuasiderivativeShiftAlgebra
open OddFiltration (OddSpan)
open SymmetricOddSymbolDescent (oddSymbol)
open SymmetricHomogeneousPieces (Homogeneous)
open SugawaraLeadingSymbol (Index quantumTraceCoefficient)

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒮" => Symmetric K m n
local notation "𝒰" => Enveloping K m n
local notation "I" => Index m n

/-- Every evaluated coefficient belongs to the ordinary quadratic commutant. -/
theorem coefficient_inside (mu : I → K) (simple : Function.Injective mu) (k d : Nat) :
    QuantumKernel mu (quantumTraceCoefficient mu k d) :=
  fun i => EvaluatedTraceQuadratic.coefficient_commutes_T mu simple i k d

/-- Every element from the finite current evaluation commutes with every
element obtained by iterated quasiderivation of the finite center. -/
theorem evaluated_quasiderivative_commute (mu : I → K) (simple : Function.Injective mu)
    {x y : 𝒰} (hx : EvaluatedTraceAlgebra.Generated mu x) (hy : QuantumGenerated mu y) :
    x*y=y*x :=
  QuantumKernelCommutativity.quantum_kernel_commutative mu simple
    (EvaluatedTraceAlgebra.inside_quantum_kernel mu simple
      (EvaluatedTraceQuadratic.trace_commutation mu simple) hx)
    (QuasiderivativeShiftAlgebra.inside_quantum_kernel mu simple hy)

/-- The comparison of the two presentations and their maximality follows
from homogeneous classical generation. The quantum commutation is proved
for the actual evaluated operators. -/
theorem comparison_of_classical_generation (mu : I → K) (simple : Function.Injective mu)
    (generate : EvaluatedTraceAlgebra.HomogeneousClassicalEquality mu) :
    (∀ x : 𝒰, QuantumGenerated mu x ↔ EvaluatedTraceAlgebra.Generated mu x) ∧
    (∀ x : 𝒰, EvaluatedTraceAlgebra.Generated mu x ↔ QuantumKernel mu x) ∧
    (∀ (B : 𝒰 → Prop), (∀ x, EvaluatedTraceAlgebra.Generated mu x → B x) →
      (∀ a b, B a → B b → a*b=b*a) → ∀ x, B x → EvaluatedTraceAlgebra.Generated mu x) :=
  EvaluatedTraceAlgebra.equality_and_maximality mu simple generate
    (EvaluatedTraceQuadratic.trace_commutation mu simple)

/-- Classical detection and lifting after restriction of the odd symbols
suffice for the full algebra comparison. -/
theorem comparison_from_restricted_symbols (mu : I → K) (simple : Function.Injective mu)
    {A : Type} [AddCommGroup A] (restrict : 𝒮 → A)
    (sub : ∀ x y, restrict (x-y)=restrict x-restrict y)
    (detect : ∀ d k x, k%2=0 → ClassicalKernel mu x → Homogeneous d x → OddSpan k x →
      restrict (oddSymbol k x)=0 → oddSymbol k x=0)
    (lift : ∀ d k x, k%2=0 → k≤2*m*n → ClassicalKernel mu x → Homogeneous d x → OddSpan k x →
      ∃ y, ClassicalGenerated mu d y ∧ OddSpan k y ∧
        restrict (oddSymbol k x)=restrict (oddSymbol k y)) :
    (∀ d (x : 𝒮), (ClassicalKernel mu x ∧ Homogeneous d x) ↔ ClassicalGenerated mu d x) ∧
    (∀ x : 𝒰, QuantumGenerated mu x ↔ EvaluatedTraceAlgebra.Generated mu x) ∧
    (∀ x : 𝒰, EvaluatedTraceAlgebra.Generated mu x ↔ QuantumKernel mu x) ∧
    (∀ (B : 𝒰 → Prop), (∀ x, EvaluatedTraceAlgebra.Generated mu x → B x) →
      (∀ a b, B a → B b → a*b=b*a) → ∀ x, B x → EvaluatedTraceAlgebra.Generated mu x) :=
  ArgumentShiftComparison.comparison_from_restricted_symbols mu simple restrict sub detect lift
    (EvaluatedTraceQuadratic.trace_commutation mu simple)

end FiniteArgumentShift

#print axioms FiniteArgumentShift.coefficient_inside
#print axioms FiniteArgumentShift.evaluated_quasiderivative_commute
#print axioms FiniteArgumentShift.comparison_of_classical_generation
#print axioms FiniteArgumentShift.comparison_from_restricted_symbols
