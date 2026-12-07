import EnvelopingTransposeKernel
import SymmetricOrdinaryTranspose
import QuasiderivativeShiftAlgebra

/-! Pointwise transposition invariance of the full quadratic commutant
implies ordinary commutativity and maximality in the enveloping algebra. -/
namespace QuantumKernelCommutativity

open Lean.Grind TensorPresentation ShiftCentralizerAssembly
open EnvelopingTranspose EnvelopingTransposeKernel

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒰" => Enveloping K m n
local notation "I" => Fin (m+n)

theorem transpose_fixed_quantumKernel (mu : I → K) (simple : Function.Injective mu)
    {x : 𝒰} (hx : QuantumKernel mu x) : transposition true x=x :=
  transpose_fixed_of_classical_fixed mu
    (fun hs => SymmetricOrdinaryTranspose.transpose_classicalKernel_fixed mu simple hs) hx

/-- The entire ordinary commutant of the quadratic shifts is commutative
for every simple diagonal shift over a field of characteristic zero. -/
theorem quantum_kernel_commutative (mu : I → K) (simple : Function.Injective mu)
    {x y : 𝒰} (hx : QuantumKernel mu x) (hy : QuantumKernel mu y) : x*y=y*x := by
  have closed : QuantumKernel mu (x*y) := by
    intro i
    rw [← Semiring.mul_assoc,hx i,Semiring.mul_assoc,hy i,← Semiring.mul_assoc]
  have fixed := transpose_fixed_quantumKernel mu simple closed
  rw [transpose_mul true x y,transpose_fixed_quantumKernel mu simple hx,
    transpose_fixed_quantumKernel mu simple hy] at fixed
  exact fixed.symm

omit [IsCharP K 0] in
/-- Maximality here concerns the actual full commutant and needs no
assumption on a choice of its homogeneous or quantum generators. -/
theorem quantum_kernel_maximal (mu : I → K) (simple : Function.Injective mu) :
    ∀ B : 𝒰 → Prop, (∀ x, QuantumKernel mu x → B x) →
      (∀ a b, B a → B b → a*b=b*a) → ∀ x, B x → QuantumKernel mu x := by
  apply FilteredCentralizer.maximal_of_eq_commutant (QuadraticShiftSymbols.T mu) (QuantumKernel mu)
  · intro i j
    have h := QuadraticShiftCommutativity.T_commute mu simple j i
    change QuadraticShiftSymbols.T mu j * QuadraticShiftSymbols.T mu i-
      QuadraticShiftSymbols.T mu i * QuadraticShiftSymbols.T mu j=0 at h
    grind
  · intro x
    rfl

theorem quasiderivative_algebra_commutative (mu : I → K) (simple : Function.Injective mu)
    {x y : 𝒰} (hx : QuasiderivativeShiftAlgebra.QuantumGenerated mu x)
    (hy : QuasiderivativeShiftAlgebra.QuantumGenerated mu y) : x*y=y*x :=
  quantum_kernel_commutative mu simple
    (QuasiderivativeShiftAlgebra.inside_quantum_kernel mu simple hx)
    (QuasiderivativeShiftAlgebra.inside_quantum_kernel mu simple hy)

end QuantumKernelCommutativity

#print axioms QuantumKernelCommutativity.transpose_fixed_quantumKernel
#print axioms QuantumKernelCommutativity.quantum_kernel_commutative
#print axioms QuantumKernelCommutativity.quantum_kernel_maximal
#print axioms QuantumKernelCommutativity.quasiderivative_algebra_commutative
