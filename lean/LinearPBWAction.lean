import HamiltonianPBWComparison

/-! The adjoint action of any matrix unit has the expected PBW symbol
on all filtration stages, including mixed-parity representatives. -/
namespace LinearPBWAction

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open HamiltonianPBWComparison

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

def adjoint (a : Root m n) (x : U K m n) : U K m n :=
  uGen a*x - EnvelopingParity.parityPower (rootParity a) x * uGen a

omit [IsCharP K 0] in
theorem adjoint_add (a : Root m n) (x y : U K m n) :
    adjoint a (x+y) = adjoint a x + adjoint a y := by
  unfold adjoint EnvelopingParity.parityPower
  by_cases h : rootParity a
  · simp [h, EnvelopingParity.parity_add, Semiring.left_distrib, Semiring.right_distrib]
    grind
  · simp [h, Semiring.left_distrib, Semiring.right_distrib]
    grind

omit [IsCharP K 0] in
theorem adjoint_zero (a : Root m n) : adjoint (K := K) a 0 = 0 := by
  have eq : EnvelopingParity.parityAutomorphism (0 : U K m n) = 0 := rfl
  unfold adjoint EnvelopingParity.parityPower
  by_cases h : rootParity a <;>
    simp [h, eq, Semiring.mul_zero, Semiring.zero_mul, AddCommGroup.sub_self]

omit [IsCharP K 0] in
theorem adjoint_sub (a : Root m n) (x y : U K m n) :
    adjoint a (x-y) = adjoint a x - adjoint a y := by
  unfold adjoint EnvelopingParity.parityPower
  by_cases h : rootParity a <;>
    simp [h, EnvelopingParity.parity_add, EnvelopingParity.parity_neg, AddCommGroup.sub_eq_add_neg, Semiring.left_distrib,
      Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg] <;> grind

omit [IsCharP K 0] in
theorem adjoint_scale (a : Root m n) (c : K) (x : U K m n) :
    adjoint a ((coeff c : U K m n)*x) = (coeff c : U K m n)*adjoint a x := by
  have central (u : U K m n) : coeff c*u = u*coeff c := coeff_central _ c u
  unfold adjoint EnvelopingParity.parityPower
  by_cases h : rootParity a <;>
    simp only [h, ite_true, ite_false, Bool.false_eq_true, EnvelopingParity.parity_mul,
      EnvelopingParity.parity_coeff, AddCommGroup.sub_eq_add_neg, Semiring.left_distrib,
      Ring.mul_neg, ← Semiring.mul_assoc] <;>
    rw [← central (uGen a)]

omit [IsCharP K 0] in
theorem adjoint_word (a : Root m n) (w : List (Root m n)) :
    adjoint a (uWord (K := K) w) = linearCommutator a w := by
  unfold adjoint linearCommutator PBWSupercommutator.bracket EnvelopingParity.parityPower
  have p := PBWSupercommutator.parity_word (K := K) w
  change EnvelopingParity.parityAutomorphism (uWord (K := K) w) =
    PBWSupercommutator.signed (PBWSupercommutator.wordParity w) (uWord w) at p
  have signMul (s : Bool) (x y : U K m n) : usigned s x * y = usigned s (x*y) := by
    cases s <;> simp [PBWSupercommutator.signed, Ring.neg_mul]
  by_cases h : rootParity a
  · simp only [h, ite_true, Bool.true_and, p]
    rw [signMul]
  · simp [h, PBWSupercommutator.signed]

private theorem combination_adjoint_span (a : Root m n) (d : Nat)
    (xs : List (K × RootWord m n)) (bounded : ∀ t ∈ xs, t.2.val.length ≤ d) :
    Span true d (adjoint a (combination true xs)) := by
  induction xs with
  | nil =>
    change Span true d (adjoint (K := K) a 0)
    rw [adjoint_zero]
    exact .zero
  | cons t xs ih =>
    change Span true d (adjoint a ((coeff t.1 : U K m n)*uWord t.2.val + combination true xs))
    rw [adjoint_add, adjoint_scale, adjoint_word]
    exact .add (.smul ⟨_,rfl⟩ ((linearCommutator_span (K := K) a t.2.val).mono
      (bounded t (by simp)))) (ih fun t ht => bounded t (by simp [ht]))

theorem adjoint_span (a : Root m n) {d : Nat} {x : U K m n} (hx : Span true d x) :
    Span true d (adjoint a x) := by
  obtain ⟨xs, bounded, rfl⟩ := (span_iff_combination true d x).1 hx
  exact combination_adjoint_span a d xs bounded

theorem adjoint_below (a : Root m n) {d : Nat} {x : U K m n} (hx : Below true d x) :
    Below true d (adjoint a x) := by
  cases d with
  | zero =>
    change x = 0 at hx
    rw [hx, adjoint_zero]
    exact below_zero true _
  | succ d => exact adjoint_span a (d := d) hx

omit [IsCharP K 0] in
private theorem hamiltonian_scale (a : Root m n) (c : K) (s : S K m n) :
    SymmetricHamiltonian.hamiltonian a ((coeff c : S K m n)*s) =
      (coeff c : S K m n)*SymmetricHamiltonian.hamiltonian a s := by
  rw [SymmetricHamiltonian.hamiltonian_leibniz, SymmetricHamiltonian.hamiltonian_coeff,
    SymmetricHamiltonian.twist_coeff, Semiring.zero_mul, AddCommMonoid.zero_add]

private theorem exact_word_adjoint (a : Root m n) (d : Nat) (w : List (Root m n))
    (len : w.length = d) (h : Span true d (adjoint a (uWord (K := K) w))) :
    σ d (adjoint a (uWord w)) h = SymmetricHamiltonian.hamiltonian a (sWord w) := by
  subst d
  rw [symbol_congr h (linearCommutator_span a w) (adjoint_word a w)]
  exact linear_commutator_symbol a w

private theorem exact_combination_adjoint (a : Root m n) (d : Nat)
    (xs : List (K × RootWord m n)) (len : ∀ t ∈ xs, t.2.val.length = d)
    (h : Span true d (adjoint a (combination true xs))) :
    σ d (adjoint a (combination true xs)) h = SymmetricHamiltonian.hamiltonian a (combination false xs) := by
  induction xs with
  | nil =>
    have zero : adjoint a (combination true ([] : List (K × RootWord m n))) = 0 := adjoint_zero a
    rw [symbol_congr h .zero zero, symbol_zero]
    exact (SymmetricHamiltonian.hamiltonian_coeff a (0 : K)).symm
  | cons t xs ih =>
    let x := adjoint a (uWord (K := K) t.2.val)
    let y := adjoint a (combination true xs)
    have h₁ : Span true d x := by
      have hh := linearCommutator_span (K := K) a t.2.val
      rw [len t (by simp)] at hh
      change Span true d (adjoint a (uWord (K := K) t.2.val))
      rw [adjoint_word]
      exact hh
    have h₂ : Span true d y :=
      combination_adjoint_span a d xs (fun v hv => Nat.le_of_eq (len v (by simp [hv])))
    have h₁' : Span true d ((coeff t.1 : U K m n)*x) := .smul ⟨_,rfl⟩ h₁
    have split : adjoint a (combination true (t::xs)) = (coeff t.1 : U K m n)*x+y := by
      change adjoint a ((coeff t.1 : U K m n)*uWord t.2.val + combination true xs) = _
      rw [adjoint_add, adjoint_scale]
    rw [symbol_congr h (.add h₁' h₂) split, symbol_add h₁' h₂, symbol_scale t.1 h₁,
      exact_word_adjoint a d t.2.val (len t (by simp)) h₁,
      ih (fun v hv => len v (by simp [hv])) h₂]
    change _ = SymmetricHamiltonian.hamiltonian a ((coeff t.1 : S K m n)*sWord t.2.val + combination false xs)
    rw [SymmetricHamiltonian.hamiltonian_add, hamiltonian_scale]

theorem adjoint_symbol (a : Root m n) {d : Nat} {x : U K m n} (hx : Span true d x) :
    σ d (adjoint a x) (adjoint_span a hx) = SymmetricHamiltonian.hamiltonian a (σ d x hx) := by
  let X := PBWGradedPieces.symbol (K := K) (m := m) (n := n) true d ⟨x,hx⟩
  obtain ⟨xs, len, same⟩ := PBWGradedPieces.symbol_represented true d X
  let y : U K m n := combination true xs
  have lower : Below true d (x-y) := (PBWGradedPieces.symbol_eq_iff true d _ _).1 same.symm
  have adLower := adjoint_below a lower
  rw [adjoint_sub] at adLower
  have bound : Span true d (adjoint a y) :=
    combination_adjoint_span a d xs (fun t ht => Nat.le_of_eq (len t ht))
  have top : σ d x hx = combination false xs :=
    (congrArg (MatrixPBWTheorem.gradedSymbol d) same.symm).trans
      (MatrixPBWTheorem.gradedSymbol_top d xs len)
  have compare : σ d (adjoint a y) bound = SymmetricHamiltonian.hamiltonian a (combination false xs) :=
    exact_combination_adjoint a d xs len bound
  rw [symbol_congr_below (adjoint_span a hx) bound adLower, compare, top]

theorem diagonal_commutator_symbol (i : Fin (m+n)) {d : Nat} {x : U K m n}
    (hx : Span true d x) :
    σ d (adjoint (i,i) x) (adjoint_span (i,i) hx) = SymmetricCartan.cartan i (σ d x hx) :=
  (adjoint_symbol (i,i) hx).trans (SymmetricHamiltonian.hamiltonian_diagonal_eq_cartan i _)

omit [IsCharP K 0] in
theorem diagonal_adjoint_eq_commutator (i : Fin (m+n)) (x : U K m n) :
    adjoint (i,i) x = uGen (i,i) * x - x * uGen (i,i) := by
  unfold adjoint EnvelopingParity.parityPower
  have p : rootParity ((i,i) : Root m n) = false := Bool.xor_self _
  rw [p]
  rfl

end LinearPBWAction

#print axioms LinearPBWAction.adjoint_symbol
#print axioms LinearPBWAction.diagonal_commutator_symbol
