import AffinePoissonPencil
import FiniteSupertraceCenter

/-! Classical argument shift on the concrete matrix symmetric
superalgebra. Translated invariants are Casimirs of the translated
bracket and commute pairwise at distinct parameters. -/
namespace PoissonShiftCommutation

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonLaws SymmetricPoissonParity AffinePoissonPencil
open SymmetricTranslation (Offset shift shift_compose shift_zero shift_coeff)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

/-- A principal symbol inherits the super parity of its lift. -/
theorem symbol_homogeneous (p : Bool) {d : Nat} {u : U K m n}
    (hu : Span true d u) (pu : PBWPoissonBracket.Homogeneous p u) :
    Homogeneous p (σ d u hu) := by
  obtain ⟨xs, exactX, lower⟩ := top_representation p hu pu
  have bound : Span true d (combination true xs) :=
    (span_iff_combination true d _).2 ⟨xs, fun t ht => Nat.le_of_eq (exactX t ht).1, rfl⟩
  have eq := symbol_congr_below hu bound lower
  have top : σ d (combination true xs) bound = combination false xs :=
    MatrixPBWTheorem.gradedSymbol_top d xs (fun t ht => (exactX t ht).1)
  exact ⟨xs, (eq.trans top).symm, fun t ht => (exactX t ht).2⟩

omit [IsCharP K 0] in
private theorem zero_signed (p : Bool) : Signed p (0 : S K m n) = 0 := by
  cases p <;> simp [Signed, PBWSupercommutator.signed, AddCommGroup.neg_zero]

abbrev Invariant (x : S K m n) : Prop := ∀ a : Root m n, SymmetricHamiltonian.hamiltonian a x = 0

private theorem invariant_poisson_word (p : Bool) {x : S K m n}
    (parity : Homogeneous p x) (inv : Invariant x) (w : List (Root m n)) :
    poisson x (sWord w) = 0 := by
  induction w with
  | nil => exact poisson_coeff_right (1 : K) x
  | cons a w ih =>
    let A : S K m n := sGen a
    let W : S K m n := sWord w
    have pa : Homogeneous (rootParity a) A := homogeneous_generator a
    have first : poisson x A = 0 := by
      rw [poisson_super_skew p (rootParity a) parity pa]
      have h : poisson A x = 0 := (poisson_generator_left a x).trans (inv a)
      rw [h, zero_signed]
    have rest : poisson x W = 0 := ih
    change poisson x (A*W) = 0
    rw [poisson_super_leibniz p (rootParity a) W parity pa, first, rest,
      Semiring.zero_mul, Semiring.mul_zero, zero_signed, AddCommMonoid.zero_add]

/-- Every homogeneous element killed by all linear Hamiltonians is
central for the full Poisson operation. -/
theorem invariant_poisson_left (p : Bool) {x : S K m n}
    (parity : Homogeneous p x) (inv : Invariant x) (y : S K m n) : poisson x y = 0 := by
  obtain ⟨ys, distinct, rfl⟩ := PBWBasisCoordinates.finite_combination false y
  clear distinct
  induction ys with
  | nil => exact poisson_coeff_right (0 : K) x
  | cons a ys ih =>
    let A : S K m n := sWord a.2.val
    let Y : S K m n := combination false ys
    have hA : poisson x A = 0 := invariant_poisson_word p parity inv a.2.val
    have hY : poisson x Y = 0 := ih
    change poisson x ((coeff a.1 : S K m n)*A+Y) = 0
    rw [poisson_add_right, poisson_scale_right, hA, hY, Semiring.mul_zero, AddCommMonoid.zero_add]

theorem invariant_poisson_right (p : Bool) {x : S K m n}
    (parity : Homogeneous p x) (inv : Invariant x) (y : S K m n) : poisson y x = 0 := by
  obtain ⟨ys, _, eval⟩ := PBWBasisCoordinates.finite_combination false y
  let A : S K m n := combination false (parityWords false ys)
  let B : S K m n := combination false (parityWords true ys)
  have he : y = A+B := eval.symm.trans (split_parity ys)
  have ha : Homogeneous false A := ⟨_, rfl, fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  have hb : Homogeneous true B := ⟨_, rfl, fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  have a : poisson A x = 0 := by
    rw [poisson_super_skew false p ha parity, invariant_poisson_left p parity inv A, zero_signed]
  have b : poisson B x = 0 := by
    rw [poisson_super_skew true p hb parity, invariant_poisson_left p parity inv B, zero_signed]
  rw [he, poisson_add_left, a, b, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem unshift (c : Offset K m n) (x : S K m n) :
    shift (fun i => -c i) (shift c x) = x := by
  rw [shift_compose]
  simpa only [AddCommGroup.neg_add_cancel] using shift_zero x

theorem shifted_invariant_left (c : Offset K m n) (p : Bool) {x : S K m n}
    (parity : Homogeneous p x) (inv : Invariant x) (y : S K m n) :
    translated c (shift c x) y = 0 := by
  unfold translated
  rw [unshift, invariant_poisson_left p parity inv]
  exact shift_coeff _ (0 : K)

theorem shifted_invariant_right (c : Offset K m n) (p : Bool) {x : S K m n}
    (parity : Homogeneous p x) (inv : Invariant x) (y : S K m n) :
    translated c y (shift c x) = 0 := by
  unfold translated
  rw [unshift, invariant_poisson_right p parity inv]
  exact shift_coeff _ (0 : K)

omit [IsCharP K 0] in
private theorem eliminate_scalar (r : K) (nz : r ≠ 0) (v : S K m n)
    (h : (coeff r : S K m n)*v = 0) : v = 0 := by
  have he := congrArg (fun z : S K m n => (coeff r⁻¹ : S K m n)*z) h
  change (coeff r⁻¹ : S K m n)*((coeff r : S K m n)*v) = (coeff r⁻¹ : S K m n)*0 at he
  rw [← Semiring.mul_assoc, ← coeff_mul, CommSemiring.mul_comm r⁻¹ r,
    Field.mul_inv_cancel nz, coeff_one, Semiring.one_mul, Semiring.mul_zero] at he
  exact he

omit [IsCharP K 0] in
private theorem eliminate_two_values (t s : K) (distinct : t ≠ s) (a b : S K m n)
    (ht : a + (coeff t : S K m n)*b = 0) (hs : a + (coeff s : S K m n)*b = 0) : a = 0 ∧ b = 0 := by
  have ne : t-s ≠ 0 := by
    intro hz
    exact distinct (AddCommGroup.sub_eq_zero_iff.mp hz)
  have hc : (coeff (t-s) : S K m n)*b = 0 := by
    have eq : (coeff (t-s) : S K m n) = coeff t + -(coeff s : S K m n) := by
      rw [AddCommGroup.sub_eq_add_neg, coeff_add, coeff_neg]
    rw [eq, Semiring.right_distrib, Ring.neg_mul]
    grind
  have bz : b = 0 := eliminate_scalar (t-s) ne b hc
  rw [bz, Semiring.mul_zero, AddCommMonoid.add_zero] at ht
  exact ⟨ht, bz⟩

/-- At distinct parameter values the translated invariants commute for
both the ordinary and frozen brackets, hence for the full pencil. -/
theorem shifted_invariants_commute (c : Offset K m n) (t s : K) (distinct : t ≠ s)
    (p q : Bool) {x y : S K m n} (px : Homogeneous p x) (py : Homogeneous q y)
    (ix : Invariant x) (iy : Invariant y) :
    let X := shift (fun i => t*c i) x
    let Y := shift (fun i => s*c i) y
    poisson X Y = 0 ∧ frozen c X Y = 0 := by
  let X := shift (fun i => t*c i) x
  let Y := shift (fun i => s*c i) y
  have hX : translated (fun i => t*c i) X Y = 0 := shifted_invariant_left _ p px ix Y
  have hY : translated (fun i => s*c i) X Y = 0 := shifted_invariant_right _ q py iy X
  rw [affine_pencil t c X Y] at hX
  rw [affine_pencil s c X Y] at hY
  exact eliminate_two_values t s distinct _ _ hX hY

theorem classical_supertrace_homogeneous (k : Nat) :
    Homogeneous false (FiniteSupertraceCenter.classicalCasimir (F := K) (m := m) (n := n) k) := by
  obtain ⟨h,hs⟩ := FiniteSupertraceCenter.casimir_symbol (F := K) (m := m) (n := n) k
  rw [← hs]
  exact symbol_homogeneous false h (FiniteSupertraceCenter.casimir_even k)

theorem shifted_supertraces_commute (c : Offset K m n) (t s : K) (distinct : t ≠ s) (k l : Nat) :
    let X := shift (fun i => t*c i) (FiniteSupertraceCenter.classicalCasimir k)
    let Y := shift (fun i => s*c i) (FiniteSupertraceCenter.classicalCasimir l)
    poisson X Y = 0 ∧ frozen c X Y = 0 :=
  shifted_invariants_commute c t s distinct false false
    (classical_supertrace_homogeneous k) (classical_supertrace_homogeneous l)
    (fun a => FiniteSupertraceCenter.classical_hamiltonian_casimir a k)
    (fun a => FiniteSupertraceCenter.classical_hamiltonian_casimir a l)

end PoissonShiftCommutation

#print axioms PoissonShiftCommutation.shifted_invariants_commute
#print axioms PoissonShiftCommutation.shifted_supertraces_commute
