import FiniteArgumentShift
import ConcreteHessenbergDetection

/-! The finite argument-shift comparison on the literal affine
Hessenberg section, with the remaining restricted-symbol lift stated
in the concrete symmetric matrix algebra. -/
namespace FiniteHessenbergArgumentShift

open Lean.Grind TensorPresentation ShiftCentralizerAssembly QuasiderivativeShiftAlgebra
open OddFiltration (OddSpan)
open SymmetricOddSymbolDescent (oddSymbol)
open SymmetricHomogeneousPieces (Homogeneous)
open SymmetricAffineSliceDetection (affineRestrict)
open HessenbergTraceTransverse (upperCut)
open HessenbergBlockPoint (hessenbergPoint)

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒮" => Symmetric K m n
local notation "𝒰" => Enveloping K m n
local notation "I" => Fin (m+n)

/-- After restriction to the actual Hessenberg coordinate slice, a symbol
of a classical centralizer element is the symbol of a generated element. -/
def HessenbergLift (mu : I → K) : Prop :=
  ∀ d q x, q%2=0 → q≤2*m*n → ClassicalKernel mu x → Homogeneous d x → OddSpan q x →
    ∃ y, ClassicalGenerated mu d y ∧ OddSpan q y ∧
      affineRestrict upperCut hessenbergPoint (oddSymbol q x)=
      affineRestrict upperCut hessenbergPoint (oddSymbol q y)

/-- For every simple diagonal spectrum, the restricted-symbol lift on the
literal Hessenberg slice implies classical equality, equality of both
quantizations and maximality in the ordinary associative sense. -/
theorem comparison_of_hessenberg_lift (mu : I → K) (simple : Function.Injective mu)
    (lift : HessenbergLift mu) :
    (∀ d (x : 𝒮), (ClassicalKernel mu x ∧ Homogeneous d x) ↔ ClassicalGenerated mu d x) ∧
    (∀ x : 𝒰, QuantumGenerated mu x ↔ EvaluatedTraceAlgebra.Generated mu x) ∧
    (∀ x : 𝒰, EvaluatedTraceAlgebra.Generated mu x ↔ QuantumKernel mu x) ∧
    (∀ (B : 𝒰 → Prop), (∀ x, EvaluatedTraceAlgebra.Generated mu x → B x) →
      (∀ a b, B a → B b → a*b=b*a) → ∀ x, B x → EvaluatedTraceAlgebra.Generated mu x) := by
  have classical : ∀ d (x : 𝒮), (ClassicalKernel mu x ∧ Homogeneous d x) ↔ ClassicalGenerated mu d x :=
    fun d => ConcreteHessenbergDetection.eq_kernel_of_hessenberg_lifts mu simple d (lift d)
  exact ⟨classical,FiniteArgumentShift.comparison_of_classical_generation mu simple
    (fun d x hx hk => (classical d x).1 ⟨hk,hx⟩)⟩

end FiniteHessenbergArgumentShift

#print axioms FiniteHessenbergArgumentShift.comparison_of_hessenberg_lift
