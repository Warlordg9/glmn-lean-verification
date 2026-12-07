import SymmetricPoissonIdentities

/-! Identification of the quadratic Hamiltonian in the centralizer
argument with the checked Poisson operation on the actual symmetric
superalgebra. -/
namespace QuadraticPoissonComparison

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonIdentities

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

omit [IsCharP K 0] in
private theorem summation_even (js : List (Fin (m+n))) (f : Fin (m+n) → U K m n)
    (h : ∀ j ∈ js, PBWPoissonBracket.Homogeneous false (f j)) :
    PBWPoissonBracket.Homogeneous false (SuperTensorTrace.summation js f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    let Ju : U K m n := f j
    let V : U K m n := SuperTensorTrace.summation js f
    have hj : EnvelopingParity.parityAutomorphism Ju = Ju := h j (by simp)
    have hv : EnvelopingParity.parityAutomorphism V = V := ih (fun i hi => h i (by simp [hi]))
    change EnvelopingParity.parityAutomorphism (Ju+V) = Ju+V
    rw [EnvelopingParity.parity_add, hj, hv]

omit [IsCharP K 0] in
private theorem opposite_even (i j : Fin (m+n)) :
    PBWPoissonBracket.Homogeneous false (oppositePair (K := K) i j) := by
  have b : xor (rootParity ((i,j) : Root m n)) (rootParity ((j,i) : Root m n)) = false := by
    have e : rootParity ((i,j) : Root m n) = rootParity ((j,i) : Root m n) := Bool.xor_comm _ _
    rw [e, Bool.xor_self]
  have h := product_parity (rootParity ((i,j) : Root m n)) (rootParity ((j,i) : Root m n))
    (generator_parity (K := K) (i,j)) (generator_parity (K := K) (j,i))
  rw [b] at h
  exact h

omit [IsCharP K 0] in
theorem T_even (mu : Fin (m+n) → K) (i : Fin (m+n)) :
    PBWPoissonBracket.Homogeneous false (QuadraticShiftSymbols.T mu i) := by
  let weight (i : Fin (m+n)) := QuantumDefect.signed
    (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (1 : K)
  change PBWPoissonBracket.Homogeneous false (SuperTensorTrace.summation
    (QuadraticShiftSymbols.offDiagonal i) (fun j => (coeff ((weight i*weight j)/(mu i-mu j)) : U K m n)
      * oppositePair i j))
  apply summation_even
  intro j _
  let k := (weight i*weight j)/(mu i-mu j)
  have he : EnvelopingParity.parityAutomorphism (oppositePair (K := K) i j) = oppositePair i j :=
    opposite_even i j
  change EnvelopingParity.parityAutomorphism ((coeff k : U K m n)*oppositePair i j) =
    (coeff k : U K m n)*oppositePair i j
  rw [EnvelopingParity.parity_mul, EnvelopingParity.parity_coeff, he]

omit [IsCharP K 0] in
private theorem symbol_at {d e : Nat} {x : U K m n} (same : d=e)
    (hx : Span true d x) (he : Span true e x) : σ d x hx = σ e x he := by
  subst e
  rfl

private theorem poisson_T_word (mu : Fin (m+n) → K) (i : Fin (m+n)) (w : List (Root m n)) :
    poisson (σ 2 (QuadraticShiftSymbols.T mu i) (QuadraticShiftSymbols.T_degree mu i)) (sWord w) =
      TAction mu i (sWord w) := by
  rw [← symbol_word w, poisson_symbol_lifts false (PBWSupercommutator.wordParity w)
    (QuadraticShiftSymbols.T_degree mu i) (uWord_span w) (T_even mu i) (PBWSupercommutator.parity_word w)]
  have he : 2+w.length-1 = w.length+1 := by omega
  calc
    _ = σ (w.length+1) (TCommutator mu i w) (TCommutator_span mu i w) :=
      symbol_at he _ _
    _ = _ := (T_commutator_symbol mu i w).trans (congrArg (TAction mu i) (symbol_word w)).symm

/-- The actual Poisson bracket with the principal symbol of (T_i)
agrees on all elements with its checked quadratic Hamiltonian action. -/
theorem poisson_T_symbol (mu : Fin (m+n) → K) (i : Fin (m+n)) (x : S K m n) :
    poisson (σ 2 (QuadraticShiftSymbols.T mu i) (QuadraticShiftSymbols.T_degree mu i)) x = TAction mu i x := by
  obtain ⟨xs, distinct, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  clear distinct
  let T : S K m n := σ 2 (QuadraticShiftSymbols.T mu i) (QuadraticShiftSymbols.T_degree mu i)
  induction xs with
  | nil =>
    change poisson T (coeff (0 : K)) = TAction mu i 0
    rw [poisson_coeff_right, TAction_zero]
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let Y : S K m n := combination false xs
    change poisson T ((coeff a.1 : S K m n)*W+Y) =
      TAction mu i ((coeff a.1 : S K m n)*W+Y)
    have left : poisson T W = TAction mu i W := poisson_T_word mu i a.2.val
    have rest : poisson T Y = TAction mu i Y := ih
    rw [poisson_add_right, poisson_scale_right, TAction_add, TAction_scale, left, rest]

/-- The quadratic operator used to characterize the classical centralizer
is exactly the Poisson bracket with (G_i), without parity restrictions
on the second operand. -/
theorem poisson_G (mu : Fin (m+n) → K) (i : Fin (m+n)) (x : S K m n) :
    poisson (QuadraticShiftSymbols.G mu i) x = SymmetricHamiltonian.shiftedHamiltonian mu i x := by
  have h := poisson_T_symbol mu i x
  have hT : σ 2 (QuadraticShiftSymbols.T mu i) (QuadraticShiftSymbols.T_degree mu i) =
      (coeff (scalarSign K i) : S K m n)*QuadraticShiftSymbols.G mu i :=
    QuadraticShiftSymbols.T_gradedSymbol mu i
  rw [hT, poisson_scale_left, TAction] at h
  unfold scalarSign at h
  cases hpar : MatrixSuperalgebra.coordinateParity (m := m) (n := n) i <;>
    simp [hpar, PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] at h
  · exact h
  · have h' := congrArg (fun z : S K m n => -z) h
    simpa only [AddCommGroup.neg_neg] using h'

end QuadraticPoissonComparison

#print axioms QuadraticPoissonComparison.poisson_T_symbol
#print axioms QuadraticPoissonComparison.poisson_G
