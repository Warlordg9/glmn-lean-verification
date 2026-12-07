import SymmetricOddSymbolDescent
import EvaluatedTraceAlgebra
import EnvelopingKernelWeights

/-! The concrete comparison after restriction to the odd symbols.
All conclusions here use the actual PBW symbols and the two actual
quantum algebras. The geometric inputs remain visible as hypotheses. -/
namespace ArgumentShiftComparison

open Lean.Grind TensorPresentation
open ShiftCentralizerAssembly QuasiderivativeShiftAlgebra
open OddFiltration (OddSpan)
open SymmetricOddSymbolDescent (oddSymbol eq_classicalKernel_from_restricted_lifts)
open SymmetricHomogeneousPieces (Homogeneous)

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒮" => Symmetric K m n
local notation "𝒰" => Enveloping K m n

theorem quantum_kernel_even (mu : Fin (m+n) → K) (simple : Function.Injective mu)
    {x : 𝒰} (hx : QuantumKernel mu x) : EnvelopingParity.parityAutomorphism x=x :=
  EnvelopingCenterParity.even_of_commuting_diagonal x
    (EnvelopingKernelWeights.quantum_kernel_commutes_diagonal mu simple hx)

theorem comparison_from_restricted_symbols (mu : Fin (m+n) → K)
    (simple : Function.Injective mu) {A : Type} [AddCommGroup A] (restrict : 𝒮 → A)
    (sub : ∀ x y, restrict (x-y)=restrict x-restrict y)
    (detect : ∀ d k x, k%2=0 → ClassicalKernel mu x → Homogeneous d x → OddSpan k x →
      restrict (oddSymbol k x)=0 → oddSymbol k x=0)
    (lift : ∀ d k x, k%2=0 → k≤2*m*n → ClassicalKernel mu x → Homogeneous d x → OddSpan k x →
      ∃ y, ClassicalGenerated mu d y ∧ OddSpan k y ∧
        restrict (oddSymbol k x)=restrict (oddSymbol k y))
    (trace_commutes : EvaluatedTraceAlgebra.TraceCommutation mu) :
    (∀ d (x : 𝒮), (ClassicalKernel mu x ∧ Homogeneous d x) ↔ ClassicalGenerated mu d x) ∧
    (∀ x : 𝒰, QuantumGenerated mu x ↔ EvaluatedTraceAlgebra.Generated mu x) ∧
    (∀ x : 𝒰, EvaluatedTraceAlgebra.Generated mu x ↔ QuantumKernel mu x) ∧
    (∀ (B : 𝒰 → Prop), (∀ x, EvaluatedTraceAlgebra.Generated mu x → B x) →
      (∀ a b, B a → B b → a*b=b*a) → ∀ x, B x → EvaluatedTraceAlgebra.Generated mu x) := by
  have classical : ∀ d (x : 𝒮),
      (ClassicalKernel mu x ∧ Homogeneous d x) ↔ ClassicalGenerated mu d x :=
    fun d => eq_classicalKernel_from_restricted_lifts mu simple d restrict sub (detect d) (lift d)
  have generate : EvaluatedTraceAlgebra.HomogeneousClassicalEquality mu :=
    fun d x hx hk => (classical d x).1 ⟨hk,hx⟩
  exact ⟨classical,EvaluatedTraceAlgebra.equality_and_maximality mu simple generate trace_commutes⟩

end ArgumentShiftComparison

#print axioms ArgumentShiftComparison.quantum_kernel_even
#print axioms ArgumentShiftComparison.comparison_from_restricted_symbols
