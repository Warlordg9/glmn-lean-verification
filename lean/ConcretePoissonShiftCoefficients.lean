import PoissonShiftCoefficients

/-! Every concrete symmetric element has a finite polynomial translation.
The resulting coefficient lists yield Poisson-commuting families for
linear invariants, in particular the finite supertraces. -/
namespace ConcretePoissonShiftCoefficients

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonLaws PoissonShiftCommutation
open PoissonShiftCoefficients (eval shifted_invariant_coefficients_commute)
open SymmetricTranslation (Offset shift shift_coeff shift_gen shift_add shift_neg shift_mul evenOffset)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

def addCoefficients : List (S K m n) → List (S K m n) → List (S K m n)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: addCoefficients xs ys

omit [IsCharP K 0] in
theorem eval_add (t : K) (xs ys : List (S K m n)) :
    eval t (addCoefficients xs ys) = eval t xs + eval t ys := by
  induction xs generalizing ys with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a xs ih =>
    cases ys with
    | nil => exact (AddCommMonoid.add_zero _).symm
    | cons b ys =>
      simp only [addCoefficients, eval, ih, Semiring.left_distrib]
      grind

omit [IsCharP K 0] in
theorem eval_neg (t : K) (xs : List (S K m n)) :
    eval t (xs.map fun a => -a) = -eval t xs := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons a xs ih =>
    simp only [List.map_cons, eval, ih, Ring.mul_neg, AddCommGroup.neg_add]

def mulCoefficients : List (S K m n) → List (S K m n) → List (S K m n)
  | [], _ => []
  | a :: xs, ys => addCoefficients (ys.map fun b => a*b) (0 :: mulCoefficients xs ys)

omit [IsCharP K 0] in
private theorem eval_left_mul (t : K) (a : S K m n) (xs : List (S K m n)) :
    eval t (xs.map fun b => a*b) = a*eval t xs := by
  induction xs with
  | nil => exact (Semiring.mul_zero _).symm
  | cons b xs ih =>
    simp only [List.map_cons, eval, ih, Semiring.left_distrib]
    rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, coeff_central _ t a]

omit [IsCharP K 0] in
theorem eval_mul (t : K) (xs ys : List (S K m n)) :
    eval t (mulCoefficients xs ys) = eval t xs * eval t ys := by
  induction xs with
  | nil => exact (Semiring.zero_mul _).symm
  | cons a xs ih =>
    simp only [mulCoefficients, eval_add, eval_left_mul, eval, ih, AddCommMonoid.zero_add,
      Semiring.right_distrib, Semiring.mul_assoc]

omit [IsCharP K 0] in
theorem eval_singleton (t : K) (a : S K m n) : eval t [a] = a := by
  simp only [eval, Semiring.mul_zero, AddCommMonoid.add_zero]

omit [IsCharP K 0] in
private theorem evenOffset_scale (c : Offset K m n) (t : K) (a : Root m n) :
    evenOffset (fun i => t*c i) a = t*evenOffset c a := by
  cases h : rootParity a <;> simp [evenOffset, h, Semiring.mul_zero]

def expressionCoefficients (c : Offset K m n) :
    Expr K (Root m n) → List (S K m n)
  | .scalar a => [coeff a]
  | .generator a => [sGen a, coeff (evenOffset c a)]
  | .add e f => addCoefficients (expressionCoefficients c e) (expressionCoefficients c f)
  | .neg e => (expressionCoefficients c e).map fun a => -a
  | .mul e f => mulCoefficients (expressionCoefficients c e) (expressionCoefficients c f)

omit [IsCharP K 0] in
theorem eval_expressionCoefficients (c : Offset K m n) (t : K) (e : Expr K (Root m n)) :
    eval t (expressionCoefficients c e) =
      shift (fun i => t*c i) (mk (S := symmetricRelations m n) e) := by
  induction e with
  | scalar a => rw [expressionCoefficients, eval_singleton, mk_scalar, shift_coeff]
  | generator a =>
    have ht : shift (fun i => t*c i) (sGen (K := K) a) =
        sGen a + coeff (evenOffset (fun i => t*c i) a) := shift_gen _ _
    change eval t [sGen a, coeff (evenOffset c a)] = shift (fun i => t*c i) (sGen a)
    simp only [eval, Semiring.mul_zero, AddCommMonoid.add_zero, ht, evenOffset_scale, coeff_mul]
  | add e f he hf =>
    simp only [expressionCoefficients, eval_add, he, hf, mk_add, shift_add]
  | neg e he => simp only [expressionCoefficients, eval_neg, he, mk_neg, shift_neg]
  | mul e f he hf => simp only [expressionCoefficients, eval_mul, he, hf, mk_mul, shift_mul]

omit [IsCharP K 0] in
theorem polynomial_shift (c : Offset K m n) (x : S K m n) :
    ∃ xs : List (S K m n), ∀ t, eval t xs = shift (fun i => t*c i) x := by
  refine Quot.inductionOn x ?_
  intro e
  exact ⟨expressionCoefficients c e, fun t => eval_expressionCoefficients c t e⟩

noncomputable def shiftCoefficients (c : Offset K m n) (x : S K m n) : List (S K m n) :=
  Classical.choose (polynomial_shift c x)

omit [IsCharP K 0] in
theorem eval_shiftCoefficients (c : Offset K m n) (x : S K m n) (t : K) :
    eval t (shiftCoefficients c x) = shift (fun i => t*c i) x :=
  Classical.choose_spec (polynomial_shift c x) t

theorem concrete_shift_coefficients_commute (c : Offset K m n) (p q : Bool) {x y : S K m n}
    (px : Homogeneous p x) (py : Homogeneous q y) (ix : Invariant x) (iy : Invariant y) :
    ∀ a ∈ shiftCoefficients c x, ∀ b ∈ shiftCoefficients c y,
      poisson a b = 0 ∧ frozen c a b = 0 :=
  shifted_invariant_coefficients_commute c p q px py ix iy _ _
    (eval_shiftCoefficients c x) (eval_shiftCoefficients c y)

/-- Every ordinary polynomial coefficient of each shifted classical
supertrace commutes with every coefficient of each other shifted
supertrace, for both brackets of the concrete pencil. -/
theorem supertrace_shift_coefficients_commute (c : Offset K m n) (k l : Nat) :
    ∀ a ∈ shiftCoefficients c (FiniteSupertraceCenter.classicalCasimir k),
      ∀ b ∈ shiftCoefficients c (FiniteSupertraceCenter.classicalCasimir l),
        poisson a b = 0 ∧ frozen c a b = 0 :=
  concrete_shift_coefficients_commute c false false
    (classical_supertrace_homogeneous k) (classical_supertrace_homogeneous l)
    (fun a => FiniteSupertraceCenter.classical_hamiltonian_casimir a k)
    (fun a => FiniteSupertraceCenter.classical_hamiltonian_casimir a l)

end ConcretePoissonShiftCoefficients

#print axioms ConcretePoissonShiftCoefficients.polynomial_shift
#print axioms ConcretePoissonShiftCoefficients.supertrace_shift_coefficients_commute
