import HamiltonianPBWComparison
import FilteredCentralizer
import SymmetricHomogeneousPieces
import QuadraticPoissonComparison
import QuadraticShiftCommutativity

/-! The descending-symbol argument specialized to the actual families
G_i and T_i. The remaining input is homogeneous lifts in the intended
shift-of-argument subalgebra. -/
namespace ShiftCentralizerAssembly
open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

abbrev Spectrum (K : Type) (m n : Nat) := Fin (m+n) → K

def QuantumKernel (mu : Spectrum K m n) (x : Enveloping K m n) : Prop :=
  FilteredCentralizer.centralizes (QuadraticShiftSymbols.T mu) x

def ClassicalKernel (mu : Spectrum K m n) (x : Symmetric K m n) : Prop :=
  ∀ i, SymmetricHamiltonian.shiftedHamiltonian mu i x = 0

theorem classical_kernel_iff (mu : Spectrum K m n) (x : Symmetric K m n) :
    ClassicalKernel mu x ↔ ∀ i, SymmetricPoissonPencil.poisson (QuadraticShiftSymbols.G mu i) x = 0 := by
  simp only [ClassicalKernel, QuadraticPoissonComparison.poisson_G]

theorem classical_quadratics_commute (mu : Spectrum K m n) (simple : Function.Injective mu)
    (i j : Fin (m+n)) :
    SymmetricPoissonPencil.poisson (QuadraticShiftSymbols.G mu i) (QuadraticShiftSymbols.G mu j) = 0 := by
  let T := QuadraticShiftSymbols.T mu j
  let G := QuadraticShiftSymbols.G mu i
  have bounded : Span true 2 T := QuadraticShiftSymbols.T_degree mu j
  have action : adT mu i T = 0 := QuadraticShiftCommutativity.T_commute mu simple i j
  have h := (QuadraticPoissonComparison.poisson_G mu i (σ 2 T bounded)).trans
    (T_centralizing_symbol mu i bounded action)
  let bit := MatrixSuperalgebra.coordinateParity (m := m) (n := n) j
  have top : σ 2 T bounded =
      (coeff (QuantumDefect.signed bit (1 : K)) : Symmetric K m n) * QuadraticShiftSymbols.G mu j :=
    QuadraticShiftSymbols.T_gradedSymbol mu j
  rw [top, SymmetricPoissonPencil.poisson_scale_right] at h
  change (coeff (QuantumDefect.signed bit (1 : K)) : Symmetric K m n) *
    SymmetricPoissonPencil.poisson G (QuadraticShiftSymbols.G mu j) = 0 at h
  cases e : bit with
  | false => simpa only [e, QuantumDefect.signed, Bool.false_eq_true, ite_false, coeff_one,
                Semiring.one_mul] using h
  | true =>
    have hn : -(SymmetricPoissonPencil.poisson G (QuadraticShiftSymbols.G mu j)) = 0 := by
      simpa only [e, QuantumDefect.signed, ite_true, coeff_neg, coeff_one, Ring.neg_mul,
        Semiring.one_mul] using h
    exact (congrArg Neg.neg hn |> fun q =>
      (AddCommGroup.neg_neg _).symm.trans (q.trans AddCommGroup.neg_zero))

theorem symbol_in_classical_kernel (mu : Spectrum K m n) {d : Nat} {x : Enveloping K m n}
    (bounded : Span true d x) (h : QuantumKernel mu x) :
    ClassicalKernel mu (σ d x bounded) := by
  intro i
  have hd : adT mu i x = 0 := by
    change QuadraticShiftSymbols.T mu i * x - x * QuadraticShiftSymbols.T mu i = 0
    rw [h i, AddCommGroup.sub_self]
  exact T_centralizing_symbol mu i bounded hd

theorem difference_below_of_symbol_eq (d : Nat) (x y : Enveloping K m n)
    (hx : Span true d x) (hy : Span true d y)
    (h : σ d x hx = σ d y hy) : Below true d (x-y) :=
  (PBWGradedPieces.symbol_eq_iff true d ⟨x,hx⟩ ⟨y,hy⟩).mp
    (MatrixPBWTheorem.gradedSymbol_injective d h)

theorem eq_of_homogeneous_lifts (mu : Spectrum K m n) (A : Enveloping K m n → Prop)
    (add : ∀ x y, A x → A y → A (x+y))
    (inside : ∀ x, A x → QuantumKernel mu x)
    (lift : ∀ d (s : Symmetric K m n), SymmetricHomogeneousPieces.Homogeneous d s →
      ClassicalKernel mu s → ∃ (y : Enveloping K m n) (hy : Span true d y),
        A y ∧ σ d y hy = s) :
    ∀ x, A x ↔ QuantumKernel mu x := by
  have descend : ∀ d (x : Enveloping K m n), Span true d x → QuantumKernel mu x → A x := by
    intro d
    induction d with
    | zero =>
      intro x hx central
      let s := σ 0 x hx
      have degree : SymmetricHomogeneousPieces.Homogeneous 0 s :=
        (MatrixPBWTheorem.gradedSymbol_range _ _).mp ⟨_,rfl⟩
      obtain ⟨y,hy,hA,hs⟩ := lift 0 s degree (symbol_in_classical_kernel mu hx central)
      have delta : x-y=0 := difference_below_of_symbol_eq 0 x y hx hy hs.symm
      have eq : x=y := by grind
      exact eq ▸ hA
    | succ d ih =>
      intro x hx central
      let s := σ (d+1) x hx
      have degree : SymmetricHomogeneousPieces.Homogeneous (d+1) s :=
        (MatrixPBWTheorem.gradedSymbol_range _ _).mp ⟨_,rfl⟩
      obtain ⟨y,hy,hA,hs⟩ := lift (d+1) s degree (symbol_in_classical_kernel mu hx central)
      have lower : Span true d (x-y) := difference_below_of_symbol_eq (d+1) x y hx hy hs.symm
      have hxy := ih (x-y) lower
        (FilteredCentralizer.centralizes_sub _ central (inside y hA))
      have eq : (x-y)+y=x := by grind
      exact eq ▸ add (x-y) y hxy hA
  intro x
  constructor
  · exact inside x
  · intro central
    obtain ⟨d,hx⟩ := MatrixPBWSpanning.exhaustive true x
    exact descend d x hx central

end ShiftCentralizerAssembly

#print axioms ShiftCentralizerAssembly.symbol_in_classical_kernel
#print axioms ShiftCentralizerAssembly.eq_of_homogeneous_lifts
#print axioms ShiftCentralizerAssembly.classical_kernel_iff
#print axioms ShiftCentralizerAssembly.classical_quadratics_commute
