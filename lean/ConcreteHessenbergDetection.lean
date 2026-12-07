import HessenbergTraceTransverse
import HessenbergBlockPoint
import SymmetricOddSymbolDescent

/-! At the concrete two-block Hessenberg slice, the odd symbols of the
quadratic centralizer are detected by the restricted polynomial. -/
namespace ConcreteHessenbergDetection

open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal
open SymmetricOddSymbolDescent HessenbergTraceTransverse HessenbergBlockPoint
open SymmetricAffineSliceDetection QuasiderivativeShiftAlgebra ShiftCentralizerAssembly
open OddFiltration (OddSpan)

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

/-- The actual Hessenberg point has all required transverse Hamiltonians. -/
theorem concrete_transverse (mu : I → K) (simple : Function.Injective mu) :
    Transverse mu upperCut hessenbergPoint := by
  apply transverse_of_profile mu simple hessenbergPoint (extend mu) (extend_finite mu)
  intro t k b even
  apply HessenbergBlockPoint.matrix_power_entry
  change xor (MatrixSuperalgebra.coordinateParity (m := m) (n := n) b.1)
    (MatrixSuperalgebra.coordinateParity (m := m) (n := n) b.2)=false at even
  cases h1 : MatrixSuperalgebra.coordinateParity (m := m) (n := n) b.1 <;>
    cases h2 : MatrixSuperalgebra.coordinateParity (m := m) (n := n) b.2 <;> simp_all

/-- Injectivity on every exact odd layer of the actual quadratic kernel. -/
theorem detect_hessenberg (mu : I → K) (simple : Function.Injective mu) (q : Nat)
    {x : S K m n} (kernel : ClassicalKernel mu x) (hx : OddSpan q x)
    (zero : affineRestrict upperCut hessenbergPoint (oddSymbol q x)=0) :
    oddSymbol q x=0 :=
  detects_kernel_on_affine_slice mu simple upperCut (fun a h => (upperCut_true a).mp h |>.1)
    hessenbergPoint (concrete_transverse mu simple) q kernel hx zero

/-- The remaining classical reverse inclusion is the lifting of the
restricted symbols from the Hessenberg coordinate ring. -/
theorem eq_kernel_of_hessenberg_lifts (mu : I → K) (simple : Function.Injective mu) (d : Nat)
    (lift : ∀ q x, q%2=0 → q≤2*m*n → ClassicalKernel mu x →
      SymmetricHomogeneousPieces.Homogeneous d x → OddSpan q x →
      ∃ y, ClassicalGenerated mu d y ∧ OddSpan q y ∧
        affineRestrict upperCut hessenbergPoint (oddSymbol q x)=
        affineRestrict upperCut hessenbergPoint (oddSymbol q y)) :
    ∀ x, (ClassicalKernel mu x ∧ SymmetricHomogeneousPieces.Homogeneous d x) ↔
      ClassicalGenerated mu d x :=
  eq_classicalKernel_from_restricted_lifts mu simple d (affineRestrict upperCut hessenbergPoint)
    (affineRestrict_sub upperCut hessenbergPoint)
    (fun q _ _ ker _ hx zero => detect_hessenberg mu simple q ker hx zero) lift

end ConcreteHessenbergDetection

#print axioms ConcreteHessenbergDetection.concrete_transverse
#print axioms ConcreteHessenbergDetection.detect_hessenberg
#print axioms ConcreteHessenbergDetection.eq_kernel_of_hessenberg_lifts
