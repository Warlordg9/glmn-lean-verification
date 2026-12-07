import LinearPBWAction
import SymmetricTranslation
import PBWPoissonBracket

/-!
The bilinear Lie--Poisson operation on the concrete symmetric
presentation, obtained from the principal symbols of commutators of
ordered words. Transport by translation gives its frozen operation.
-/
namespace SymmetricPoissonPencil

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open HamiltonianPBWComparison
open PBWBasisCoordinates (sumAt representative)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

section LinearEvaluation

variable {W : Type}

def evaluate (f : W → S K m n) (xs : List (K × W)) : S K m n :=
  (xs.map fun (c,w) => coeff c * f w).sum

omit [IsCharP K 0] in
theorem evaluate_append (f : W → S K m n) (xs ys : List (K × W)) :
    evaluate f (xs++ys) = evaluate f xs + evaluate f ys := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [evaluate, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, AddCommMonoid.add_assoc]

omit [IsCharP K 0] in
theorem evaluate_scale (f : W → S K m n) (c : K) (xs : List (K × W)) :
    evaluate f (xs.map fun x => (c*x.1,x.2)) = (coeff c : S K m n) * evaluate f xs := by
  induction xs with
  | nil => exact (Semiring.mul_zero _).symm
  | cons x xs ih =>
    simp only [evaluate, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, coeff_mul, Semiring.left_distrib, Semiring.mul_assoc]

omit [IsCharP K 0] in
theorem evaluate_neg (f : W → S K m n) (xs : List (K × W)) :
    evaluate f (xs.map fun x => (-x.1,x.2)) = -evaluate f xs := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons x xs ih =>
    simp only [evaluate, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, coeff_neg, Ring.neg_mul, AddCommGroup.neg_add]

omit [IsCharP K 0] in
theorem evaluate_add_fun (f g : W → S K m n) (xs : List (K × W)) :
    evaluate (fun w => f w + g w) xs = evaluate f xs + evaluate g xs := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [evaluate, List.map_cons, List.sum_cons] at ih ⊢
    rw [Semiring.left_distrib, ih]
    grind

omit [IsCharP K 0] in
theorem evaluate_scale_fun (f : W → S K m n) (c : K) (xs : List (K × W)) :
    evaluate (fun w => (coeff c : S K m n)*f w) xs = (coeff c : S K m n)*evaluate f xs := by
  induction xs with
  | nil => exact (Semiring.mul_zero _).symm
  | cons x xs ih =>
    simp only [evaluate, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Semiring.left_distrib, ← Semiring.mul_assoc, ← Semiring.mul_assoc,
      coeff_central _ x.1 (coeff c)]

omit [IsCharP K 0] in
theorem evaluate_congr_fun (f g : W → S K m n) (xs : List (K × W))
    (same : ∀ t ∈ xs, f t.2 = g t.2) : evaluate f xs = evaluate g xs := by
  unfold evaluate
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  obtain ⟨c,w⟩ := t
  exact congrArg (fun x : S K m n => coeff c * x) (same (c,w) ht)

variable [DecidableEq W]

omit [IsCharP K 0] in
private theorem evaluate_insert (f : W → S K m n) (x : K × W) (ys : List (K × W)) :
    evaluate f (PBWBasisCoordinates.insert x ys) = (coeff x.1 : S K m n)*f x.2 + evaluate f ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x.2 = y.2
    · simp [PBWBasisCoordinates.insert, h, evaluate, coeff_add, Semiring.right_distrib,
        AddCommMonoid.add_assoc]
    · simp only [PBWBasisCoordinates.insert, h, ite_false, evaluate, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
      grind

omit [IsCharP K 0] in
private theorem evaluate_collect (f : W → S K m n) (xs : List (K × W)) :
    evaluate f (PBWBasisCoordinates.collect xs) = evaluate f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [PBWBasisCoordinates.collect, evaluate_insert, ih]
    rfl

omit [IsCharP K 0] [DecidableEq W] in
private theorem evaluate_zero_of_term_zero (f : W → S K m n) (xs : List (K × W))
    (h : ∀ t ∈ xs, t.1 = 0) : evaluate f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change (coeff t.1 : S K m n)*f t.2 + evaluate f xs = 0
    rw [h t (by simp), coeff_zero, Semiring.zero_mul, AddCommMonoid.zero_add]
    exact ih fun t ht => h t (by simp [ht])

omit [IsCharP K 0] in
theorem evaluate_respects_coefficients (f : W → S K m n) (xs ys : List (K × W))
    (same : ∀ w, sumAt xs w = sumAt ys w) : evaluate f xs = evaluate f ys := by
  let diff := xs ++ ys.map (fun x => (-x.1,x.2))
  have hz : evaluate f diff = 0 := by
    rw [← evaluate_collect]
    apply evaluate_zero_of_term_zero
    intro t ht
    rw [← PBWBasisCoordinates.sumAt_distinct_entry _ _ (PBWBasisCoordinates.collect_distinct diff) ht,
      PBWBasisCoordinates.sumAt_collect]
    simp only [diff, PBWBasisCoordinates.sumAt_append, PBWBasisCoordinates.sumAt_neg,
      same, AddCommGroup.add_neg_cancel]
  have hd : evaluate f diff = evaluate f xs - evaluate f ys := by
    simp only [diff, evaluate_append, evaluate_neg, AddCommGroup.sub_eq_add_neg]
  rw [hd] at hz
  grind

end LinearEvaluation

omit [IsCharP K 0] in
private theorem preceding_span {d : Nat} {x : U K m n} (h : Below true d x) :
    Span true (d-1) x := by
  cases d
  · change x = 0 at h
    rw [h]
    exact .zero
  · exact h

private def commutatorValue (x y : RootWord m n) : U K m n :=
  PBWSupercommutator.bracket
    (PBWSupercommutator.wordParity x.val) (PBWSupercommutator.wordParity y.val)
      (uWord x.val) (uWord y.val)

private theorem commutatorValue_span (x y : RootWord m n) :
    Span true (x.val.length+y.val.length-1) (commutatorValue (K := K) x y) :=
  preceding_span (PBWSupercommutator.word_commutator_below x.val y.val)

noncomputable def onWords (x y : RootWord m n) : S K m n :=
  σ (x.val.length+y.val.length-1) (commutatorValue x y) (commutatorValue_span x y)

noncomputable def bracketLists (xs ys : List (K × RootWord m n)) : S K m n :=
  evaluate (fun x => evaluate (onWords x) ys) xs

/-- Bilinear operation on the actual symmetric presentation, computed
from any finite ordered-monomial expansions of both inputs. -/
noncomputable def poisson (x y : S K m n) : S K m n :=
  bracketLists (representative false x) (representative false y)

theorem poisson_of_expansions (xs ys : List (K × RootWord m n)) :
    poisson (combination false xs) (combination false ys) = bracketLists xs ys := by
  unfold poisson bracketLists
  have xsEq := (PBWBasisCoordinates.combination_eq_iff_sumAt false (MatrixPBWTheorem.independent false) _ _).1
    (PBWBasisCoordinates.representative_combination false (combination false xs))
  have ysEq := (PBWBasisCoordinates.combination_eq_iff_sumAt false (MatrixPBWTheorem.independent false) _ _).1
    (PBWBasisCoordinates.representative_combination false (combination false ys))
  rw [evaluate_respects_coefficients _ _ xs xsEq]
  apply evaluate_congr_fun
  intro t _
  exact evaluate_respects_coefficients (onWords t.2) _ _ ysEq

theorem poisson_add_left (x y z : S K m n) :
    poisson (x+y) z = poisson x z + poisson y z := by
  obtain ⟨xs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  obtain ⟨ys, _, rfl⟩ := PBWBasisCoordinates.finite_combination false y
  obtain ⟨zs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false z
  rw [← combination_append, poisson_of_expansions, poisson_of_expansions, poisson_of_expansions]
  exact evaluate_append _ _ _

theorem poisson_add_right (x y z : S K m n) :
    poisson x (y+z) = poisson x y + poisson x z := by
  obtain ⟨xs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  obtain ⟨ys, _, rfl⟩ := PBWBasisCoordinates.finite_combination false y
  obtain ⟨zs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false z
  rw [← combination_append, poisson_of_expansions, poisson_of_expansions, poisson_of_expansions]
  unfold bracketLists
  simp only [evaluate_append, evaluate_add_fun]

theorem poisson_scale_left (c : K) (x y : S K m n) :
    poisson ((coeff c : S K m n)*x) y = (coeff c : S K m n)*poisson x y := by
  obtain ⟨xs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  obtain ⟨ys, _, rfl⟩ := PBWBasisCoordinates.finite_combination false y
  let X : S K m n := combination false xs
  have eq : (coeff c : S K m n) * X =
      combination false (xs.map fun x => (c*x.1,x.2)) := (combination_scale false c xs).symm
  change poisson ((coeff c : S K m n)*X) (combination false ys) = (coeff c : S K m n)*poisson X (combination false ys)
  rw [eq]
  dsimp only [X]
  rw [poisson_of_expansions, poisson_of_expansions]
  exact evaluate_scale _ _ _

theorem poisson_scale_right (c : K) (x y : S K m n) :
    poisson x ((coeff c : S K m n)*y) = (coeff c : S K m n)*poisson x y := by
  obtain ⟨xs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  obtain ⟨ys, _, rfl⟩ := PBWBasisCoordinates.finite_combination false y
  let Y : S K m n := combination false ys
  have eq : (coeff c : S K m n) * Y =
      combination false (ys.map fun x => (c*x.1,x.2)) := (combination_scale false c ys).symm
  change poisson (combination false xs) ((coeff c : S K m n)*Y) = (coeff c : S K m n)*poisson (combination false xs) Y
  rw [eq]
  dsimp only [Y]
  rw [poisson_of_expansions, poisson_of_expansions]
  unfold bracketLists
  simp only [evaluate_scale, evaluate_scale_fun]

def emptyWord : RootWord m n := ⟨[], by simp [PBWSpanning.Ordered]⟩
def singletonWord (a : Root m n) : RootWord m n := ⟨[a], by simp [PBWSpanning.Ordered]⟩

omit [IsCharP K 0] in
private theorem combination_singleton (c : K) (w : RootWord m n) :
    combination false [(c,w)] = (coeff c : S K m n) * sWord w.val := by
  simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    AddCommMonoid.add_zero, sWord]

omit [IsCharP K 0] in
private theorem combination_coeff (c : K) :
    combination false [(c, emptyWord (m := m) (n := n))] = (coeff c : S K m n) := by
  rw [combination_singleton]
  exact Semiring.mul_one _

omit [IsCharP K 0] in
private theorem sWord_singleton (a : Root m n) :
    sWord (K := K) (singletonWord a).val = sGen a := Semiring.mul_one _

omit [IsCharP K 0] in
private theorem combination_generator (a : Root m n) :
    combination false [((1 : K), singletonWord a)] = sGen a := by
  rw [combination_singleton, coeff_one, Semiring.one_mul, sWord_singleton]

private theorem onWords_empty_left (w : RootWord m n) :
    onWords (K := K) emptyWord w = 0 := by
  have h : commutatorValue (K := K) emptyWord w = 0 := PBWSupercommutator.bracket_one_left _ _
  unfold onWords
  rw [symbol_congr _ .zero h, symbol_zero]

private theorem onWords_empty_right (w : RootWord m n) :
    onWords (K := K) w emptyWord = 0 := by
  have h : commutatorValue (K := K) w emptyWord = 0 := PBWSupercommutator.bracket_one_right _ _
  unfold onWords
  rw [symbol_congr _ .zero h, symbol_zero]

omit [IsCharP K 0] in
private theorem evaluate_zero_fun (xs : List (K × RootWord m n)) (f : RootWord m n → S K m n)
    (h : ∀ w, f w = 0) : evaluate f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [evaluate, h, Semiring.mul_zero] at ih ⊢
    rw [AddCommMonoid.zero_add]
    exact ih

theorem poisson_coeff_left (c : K) (x : S K m n) :
    poisson (coeff c) x = 0 := by
  obtain ⟨xs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  rw [← combination_coeff c, poisson_of_expansions]
  have eval := evaluate_zero_fun xs _ (onWords_empty_left (K := K) (m := m) (n := n))
  change (coeff c : S K m n)*evaluate (onWords emptyWord) xs + 0 = 0
  rw [eval, Semiring.mul_zero, AddCommMonoid.zero_add]

theorem poisson_coeff_right (c : K) (x : S K m n) :
    poisson x (coeff c) = 0 := by
  obtain ⟨xs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  rw [← combination_coeff c, poisson_of_expansions]
  unfold bracketLists
  apply evaluate_zero_fun
  intro w
  change (coeff c : S K m n)*onWords w emptyWord + 0 = 0
  rw [onWords_empty_right, Semiring.mul_zero, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem symbol_degree {d e : Nat} {u : U K m n} (same : d=e)
    (hd : Span true d u) (he : Span true e u) : σ d u hd = σ e u he := by
  subst e
  rfl


private theorem onWords_singleton_left (a : Root m n) (w : RootWord m n) :
    onWords (K := K) (singletonWord a) w =
      SymmetricHamiltonian.hamiltonian a (sWord w.val) := by
  have h : commutatorValue (K := K) (singletonWord a) w = linearCommutator a w.val := by
    unfold commutatorValue linearCommutator
    change PBWSupercommutator.bracket (xor (rootParity a) false)
      (PBWSupercommutator.wordParity w.val) (uGen a * 1) (uWord w.val) = _
    rw [Bool.xor_false, Semiring.mul_one]
  unfold onWords
  have d : (singletonWord a).val.length + w.val.length - 1 = w.val.length := by
    change 1 + w.val.length - 1 = w.val.length
    omega
  have eq : σ ((singletonWord a).val.length+w.val.length-1)
      (commutatorValue (K := K) (singletonWord a) w) (commutatorValue_span _ _) =
      σ w.val.length (linearCommutator a w.val) (linearCommutator_span a w.val) := by
    have old := commutatorValue_span (K := K) (singletonWord a) w
    have hσ := symbol_congr (d := (singletonWord a).val.length+w.val.length-1)
      old (d.symm ▸ linearCommutator_span a w.val) h
    exact hσ.trans (symbol_degree d _ _)
  exact eq.trans (linear_commutator_symbol a w.val)

omit [IsCharP K 0] in
private theorem eval_hamiltonian (a : Root m n) (xs : List (K × RootWord m n)) :
    evaluate (fun w => SymmetricHamiltonian.hamiltonian a (sWord w.val)) xs =
      SymmetricHamiltonian.hamiltonian a (combination false xs) := by
  induction xs with
  | nil => exact (SymmetricHamiltonian.hamiltonian_coeff a (0 : K)).symm
  | cons t xs ih =>
    let tail : S K m n := combination false xs
    let x : S K m n := sWord t.2.val
    let h : S K m n := (coeff t.1 : S K m n)*x
    change (coeff t.1 : S K m n)*SymmetricHamiltonian.hamiltonian a x +
      evaluate (fun w => SymmetricHamiltonian.hamiltonian a (sWord w.val)) xs =
      SymmetricHamiltonian.hamiltonian a (h + tail)
    rw [ih, SymmetricHamiltonian.hamiltonian_add]
    unfold h
    rw [SymmetricHamiltonian.hamiltonian_leibniz, SymmetricHamiltonian.hamiltonian_coeff,
      SymmetricHamiltonian.twist_coeff, Semiring.zero_mul, AddCommMonoid.zero_add]

theorem poisson_generator_left (a : Root m n) (x : S K m n) :
    poisson (sGen a) x = SymmetricHamiltonian.hamiltonian a x := by
  obtain ⟨xs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false x
  rw [← combination_generator a, poisson_of_expansions]
  change ((coeff (1 : K) : S K m n)*evaluate (onWords (singletonWord a)) xs + 0) = _
  rw [coeff_one, Semiring.one_mul, AddCommMonoid.add_zero]
  have same : onWords (K := K) (singletonWord a) =
      fun w => SymmetricHamiltonian.hamiltonian a (sWord w.val) :=
    funext (onWords_singleton_left a)
  rw [same, eval_hamiltonian]

theorem poisson_generators (a b : Root m n) :
    poisson (sGen (K := K) a) (sGen b) = SymmetricHamiltonian.linearBracket a b :=
  (poisson_generator_left a (sGen b)).trans (SymmetricHamiltonian.hamiltonian_generator a b)


/-- Transport the bilinear operation by an even translation. -/
noncomputable def translated (c : SymmetricTranslation.Offset K m n) (x y : S K m n) : S K m n :=
  SymmetricTranslation.shift c
    (poisson (SymmetricTranslation.shift (fun a => -c a) x)
      (SymmetricTranslation.shift (fun a => -c a) y))

/-- The frozen contribution on arbitrary elements of the symmetric
presentation, defined as a difference of bilinear operations. -/
noncomputable def frozen (c : SymmetricTranslation.Offset K m n) (x y : S K m n) : S K m n :=
  translated c x y - poisson x y

theorem frozen_add_left (c : SymmetricTranslation.Offset K m n) (x y z : S K m n) :
    frozen c (x+y) z = frozen c x z + frozen c y z := by
  simp only [frozen, translated, SymmetricTranslation.shift_add, poisson_add_left]
  grind

theorem frozen_add_right (c : SymmetricTranslation.Offset K m n) (x y z : S K m n) :
    frozen c x (y+z) = frozen c x y + frozen c x z := by
  simp only [frozen, translated, SymmetricTranslation.shift_add, poisson_add_right]
  grind

theorem frozen_scale_left (c : SymmetricTranslation.Offset K m n) (k : K) (x y : S K m n) :
    frozen c ((coeff k : S K m n)*x) y = (coeff k : S K m n)*frozen c x y := by
  simp only [frozen, translated, SymmetricTranslation.shift_mul, SymmetricTranslation.shift_coeff,
    poisson_scale_left, AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

theorem frozen_scale_right (c : SymmetricTranslation.Offset K m n) (k : K) (x y : S K m n) :
    frozen c x ((coeff k : S K m n)*y) = (coeff k : S K m n)*frozen c x y := by
  simp only [frozen, translated, SymmetricTranslation.shift_mul, SymmetricTranslation.shift_coeff,
    poisson_scale_right, AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

/-- Compatibility with the previously constructed translation on
linear Hamiltonians, for arbitrary second input. -/
theorem frozen_generator_left (c : SymmetricTranslation.Offset K m n) (a : Root m n) (x : S K m n) :
    frozen c (sGen a) x = SymmetricTranslation.frozen c a x := by
  have shift : SymmetricTranslation.shift (fun b => -c b) (sGen (K := K) a) =
      sGen a + coeff (SymmetricTranslation.evenOffset (fun b => -c b) a) :=
    SymmetricTranslation.shift_gen _ _
  unfold frozen translated SymmetricTranslation.frozen SymmetricTranslation.transported
  rw [shift, poisson_add_left, poisson_coeff_left, AddCommMonoid.add_zero, poisson_generator_left,
    poisson_generator_left]

theorem frozen_generators (c : SymmetricTranslation.Offset K m n) (a b : Root m n) :
    frozen c (sGen (K := K) a) (sGen b) = coeff (SymmetricTranslation.bracketConstant c a b) :=
  (frozen_generator_left c a (sGen b)).trans (SymmetricTranslation.frozen_generator c a b)

theorem frozen_diagonal_opposite (mu : Fin (m+n) → K) (i j : Fin (m+n)) :
    frozen (SymmetricTranslation.diagonalOffset mu) (sGen (i,j)) (sGen (j,i)) =
      (coeff (usigned (coordinateParity i) (mu i-mu j)) : S K m n) := by
  rw [frozen_generators, SymmetricTranslation.diagonal_frozen_opposite]
  rfl


abbrev Exact (p : Bool) (d : Nat) (xs : List (K × RootWord m n)) : Prop :=
  ∀ t ∈ xs, t.2.val.length = d ∧ PBWSupercommutator.wordParity t.2.val = p

def topCommutator (p q : Bool) (xs ys : List (K × RootWord m n)) : U K m n :=
  PBWSupercommutator.bracket p q (combination true xs) (combination true ys)

private theorem topCommutator_span (p q : Bool) (d e : Nat)
    (xs ys : List (K × RootWord m n)) (hx : Exact p d xs) (hy : Exact q e ys) :
    Span true (d+e-1) (topCommutator p q xs ys) :=
  preceding_span (PBWSupercommutator.combination_commutator_below p q d e xs ys
    (fun t ht => ⟨Nat.le_of_eq (hx t ht).1, (hx t ht).2⟩)
    (fun t ht => ⟨Nat.le_of_eq (hy t ht).1, (hy t ht).2⟩))

private theorem onWords_at (p q : Bool) (d e : Nat) (a b : RootWord m n)
    (ad : a.val.length = d) (bd : b.val.length = e)
    (pa : PBWSupercommutator.wordParity a.val = p) (pb : PBWSupercommutator.wordParity b.val = q)
    (h : Span true (d+e-1) (PBWSupercommutator.bracket p q (uWord (K := K) a.val) (uWord b.val))) :
    σ (d+e-1) (PBWSupercommutator.bracket p q (uWord a.val) (uWord b.val)) h = onWords a b := by
  subst p
  subst q
  subst d
  subst e
  rfl

private theorem leftWord_bracket_span (p q : Bool) (d e : Nat) (a : RootWord m n)
    (ha : a.val.length = d ∧ PBWSupercommutator.wordParity a.val = p)
    (ys : List (K × RootWord m n)) (hy : Exact q e ys) :
    Span true (d+e-1)
      (PBWSupercommutator.bracket p q (uWord (K := K) a.val) (combination true ys)) := by
  have bracket := topCommutator_span p q d e [((1 : K),a)] ys (by simpa) hy
  have comb : combination true [((1 : K),a)] = uWord a.val := by
    simp [combination, coeff_one, Semiring.one_mul, AddCommMonoid.add_zero, uWord]
  unfold topCommutator at bracket
  rwa [comb] at bracket

private theorem leftWord_bracket_symbol (p q : Bool) (d e : Nat) (a : RootWord m n)
    (ha : a.val.length = d ∧ PBWSupercommutator.wordParity a.val = p)
    (ys : List (K × RootWord m n)) (hy : Exact q e ys) :
    σ (d+e-1) (PBWSupercommutator.bracket p q (uWord (K := K) a.val) (combination true ys))
      (leftWord_bracket_span p q d e a ha ys hy) =
      evaluate (onWords a) ys := by
  induction ys with
  | nil =>
    have zero : PBWSupercommutator.bracket p q (uWord (K := K) a.val)
        (combination true ([] : List (K × RootWord m n))) = 0 :=
      PBWSupercommutator.bracket_zero_right _ _ _
    rw [symbol_congr (leftWord_bracket_span p q d e a ha [] hy) .zero zero, symbol_zero]
    rfl
  | cons b ys ih =>
    let A : U K m n := uWord a.val
    let B : U K m n := uWord b.2.val
    let Y : U K m n := combination true ys
    let X := PBWSupercommutator.bracket p q A B
    let Z := PBWSupercommutator.bracket p q A Y
    have pb := hy b (by simp)
    have tail : Exact q e ys := fun t ht => hy t (by simp [ht])
    have hX : Span true (d+e-1) X := by
      have hh := PBWSupercommutator.word_commutator_below (K := K) a.val b.2.val
      rw [ha.1, pb.1, ha.2, pb.2] at hh
      exact preceding_span hh
    have hZ : Span true (d+e-1) Z := leftWord_bracket_span p q d e a ha ys tail
    have hXc : Span true (d+e-1) ((coeff b.1 : U K m n)*X) := .smul ⟨_,rfl⟩ hX
    have split : PBWSupercommutator.bracket p q A (combination true (b::ys)) =
        (coeff b.1 : U K m n)*X+Z := by
      change PBWSupercommutator.bracket p q A ((coeff b.1 : U K m n)*B + Y) = _
      rw [PBWSupercommutator.bracket_add_right, PBWSupercommutator.bracket_central_right
        _ _ _ _ _ (coeff_central _ _)]
    have sx : σ (d+e-1) X hX = onWords a b.2 :=
      onWords_at p q d e a b.2 ha.1 pb.1 ha.2 pb.2 hX
    have sz : σ (d+e-1) Z hZ = evaluate (onWords a) ys := ih tail
    rw [symbol_congr (leftWord_bracket_span p q d e a ha (b::ys) hy) (.add hXc hZ) split,
      symbol_add hXc hZ, symbol_scale b.1 hX, sx, sz]
    rfl

theorem poisson_exact_expansions (p q : Bool) (d e : Nat)
    (xs ys : List (K × RootWord m n)) (hx : Exact p d xs) (hy : Exact q e ys) :
    poisson (combination false xs) (combination false ys) =
      σ (d+e-1) (topCommutator p q xs ys) (topCommutator_span p q d e xs ys hx hy) := by
  rw [poisson_of_expansions]
  induction xs with
  | nil =>
    have zero : topCommutator p q ([] : List (K × RootWord m n)) ys = 0 :=
      PBWSupercommutator.bracket_zero_left _ _ _
    rw [symbol_congr (topCommutator_span p q d e [] ys hx hy) .zero zero, symbol_zero]
    rfl
  | cons a xs ih =>
    let W : U K m n := uWord a.2.val
    let Y : U K m n := combination true ys
    let X : U K m n := combination true xs
    let A := PBWSupercommutator.bracket p q W Y
    let B := topCommutator p q xs ys
    have hWord := hx a (by simp)
    have hTail : Exact p d xs := fun t ht => hx t (by simp [ht])
    have hA := leftWord_bracket_span p q d e a.2 hWord ys hy
    have hB := topCommutator_span p q d e xs ys hTail hy
    have hAc : Span true (d+e-1) ((coeff a.1 : U K m n)*A) := .smul ⟨_,rfl⟩ hA
    have split : topCommutator p q (a::xs) ys = (coeff a.1 : U K m n)*A+B := by
      change PBWSupercommutator.bracket p q ((coeff a.1 : U K m n)*W+X) Y = _
      rw [PBWSupercommutator.bracket_add_left, PBWSupercommutator.bracket_central_left
        _ _ _ _ _ (coeff_central _ _)]
      rfl
    have hs : σ (d+e-1) A hA = evaluate (onWords a.2) ys :=
      leftWord_bracket_symbol p q d e a.2 hWord ys hy
    rw [symbol_congr (topCommutator_span p q d e (a::xs) ys hx hy) (.add hAc hB) split,
      symbol_add hAc hB, symbol_scale a.1 hA, hs, ← ih hTail]
    rfl


omit [IsCharP K 0] in
theorem parity_combination (p : Bool) (xs : List (K × RootWord m n))
    (parity : ∀ t ∈ xs, PBWSupercommutator.wordParity t.2.val = p) :
    PBWPoissonBracket.Homogeneous p (combination true xs) := by
  induction xs with
  | nil =>
    have zero := EnvelopingParity.parity_coeff (m := m) (n := n) (0 : K)
    change EnvelopingParity.parityAutomorphism (coeff (0 : K) : U K m n) =
      PBWSupercommutator.signed p (coeff (0 : K) : U K m n)
    rw [zero, coeff_zero]
    cases p <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_zero]
  | cons a xs ih =>
    let W : U K m n := uWord a.2.val
    let V : U K m n := combination true xs
    have head : EnvelopingParity.parityAutomorphism W = PBWSupercommutator.signed p W :=
      (PBWSupercommutator.parity_word a.2.val).trans
        (congrArg (fun q => PBWSupercommutator.signed q W) (parity a (by simp)))
    have tail : EnvelopingParity.parityAutomorphism V = PBWSupercommutator.signed p V :=
      ih (fun t ht => parity t (by simp [ht]))
    change EnvelopingParity.parityAutomorphism ((coeff a.1 : U K m n)*W+V) =
      PBWSupercommutator.signed p ((coeff a.1 : U K m n)*W+V)
    rw [EnvelopingParity.parity_add, EnvelopingParity.parity_mul,
      EnvelopingParity.parity_coeff, head, tail]
    cases p <;> simp [PBWSupercommutator.signed, Ring.mul_neg, AddCommGroup.neg_add]

abbrev topWords (d : Nat) (xs : List (K × RootWord m n)) :=
  xs.filter fun t => t.2.val.length == d

abbrev lowerWords (d : Nat) (xs : List (K × RootWord m n)) :=
  xs.filter fun t => t.2.val.length != d

omit [IsCharP K 0] in
private theorem combination_split (d : Nat) (xs : List (K × RootWord m n)) :
    combination true xs = combination true (topWords d xs) + combination true (lowerWords d xs) := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a xs ih =>
    by_cases h : a.2.val.length = d
    · simp only [topWords, lowerWords, List.filter_cons, h, beq_self_eq_true, bne_self_eq_false,
        Bool.false_eq_true, ite_true, ite_false, combination, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, AddCommMonoid.add_assoc]
    · have cmp : (a.2.val.length == d) = false := beq_eq_false_iff_ne.mpr h
      have ncmp : (a.2.val.length != d) = true := by simp [bne, cmp]
      simp only [topWords, lowerWords, List.filter_cons, cmp, ncmp, Bool.false_eq_true, ite_true,
        ite_false, combination, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      grind

theorem top_representation (p : Bool) {d : Nat} {x : U K m n}
    (hx : Span true d x) (px : PBWPoissonBracket.Homogeneous p x) :
    ∃ (xs : List (K × RootWord m n)), Exact p d xs ∧
      (let y : U K m n := combination true xs; Below true d (x-y)) := by
  obtain ⟨xs, info, value⟩ := PBWSupercommutator.homogeneous_span_combination p hx px
  refine ⟨topWords d xs, ?_, ?_⟩
  · intro t ht
    obtain ⟨source, len⟩ := List.mem_filter.mp ht
    exact ⟨beq_iff_eq.mp len, (info t source).2⟩
  · let top : U K m n := combination true (topWords d xs)
    let lower : U K m n := combination true (lowerWords d xs)
    have residual : Below true d lower := by
      apply (below_iff_combination true d _).2
      refine ⟨lowerWords d xs, ?_, rfl⟩
      intro t ht
      obtain ⟨source, ne⟩ := List.mem_filter.mp ht
      have le := (info t source).1
      have ne := bne_iff_ne.mp ne
      omega
    have eq : x - top = lower := by
      have value' : x = top + lower := value.symm.trans (combination_split d xs)
      rw [value']
      grind
    change Below true d (x-top)
    rwa [eq]

omit [IsCharP K 0] in
private theorem combination_span_exact (p : Bool) (d : Nat)
    (xs : List (K × RootWord m n)) (hx : Exact p d xs) :
    Span true d (combination true xs) :=
  (span_iff_combination true d _).2 ⟨xs, fun t ht => Nat.le_of_eq (hx t ht).1, rfl⟩

private theorem symbol_exact (p : Bool) (d : Nat) (xs : List (K × RootWord m n))
    (hx : Exact p d xs) :
    σ d (combination true xs) (combination_span_exact p d xs hx) = combination false xs :=
  MatrixPBWTheorem.gradedSymbol_top d xs (fun t ht => (hx t ht).1)

theorem bracket_span (p q : Bool) {d e : Nat} {x y : U K m n}
    (hx : Span true d x) (hy : Span true e y)
    (px : PBWPoissonBracket.Homogeneous p x) (py : PBWPoissonBracket.Homogeneous q y) :
    Span true (d+e-1) (PBWSupercommutator.bracket p q x y) :=
  preceding_span (PBWSupercommutator.span_commutator_below p q hx hy px py)

/-- The bilinear operator on the symmetric presentation is the PBW symbol
of the signed commutator of arbitrary homogeneous filtered lifts. -/
theorem poisson_symbol_lifts (p q : Bool) {d e : Nat} {x y : U K m n}
    (hx : Span true d x) (hy : Span true e y)
    (px : PBWPoissonBracket.Homogeneous p x) (py : PBWPoissonBracket.Homogeneous q y) :
    poisson (σ d x hx) (σ e y hy) =
      σ (d+e-1) (PBWSupercommutator.bracket p q x y) (bracket_span p q hx hy px py) := by
  obtain ⟨xs, xExact, xLower⟩ := top_representation p hx px
  obtain ⟨ys, yExact, yLower⟩ := top_representation q hy py
  have xBound := combination_span_exact p d xs xExact
  have yBound := combination_span_exact q e ys yExact
  have xTop := (symbol_congr_below hx xBound xLower).trans (symbol_exact p d xs xExact)
  have yTop := (symbol_congr_below hy yBound yLower).trans (symbol_exact q e ys yExact)
  rw [xTop, yTop, poisson_exact_expansions p q d e xs ys xExact yExact]
  symm
  apply symbol_congr_below
  let a : PBWPoissonBracket.Representative (K := K) (m := m) (n := n) p d := ⟨x, hx, px⟩
  let b : PBWPoissonBracket.Representative (K := K) (m := m) (n := n) q e := ⟨y, hy, py⟩
  let a' : PBWPoissonBracket.Representative (K := K) (m := m) (n := n) p d :=
    ⟨_, xBound, parity_combination p xs (fun t ht => (xExact t ht).2)⟩
  let b' : PBWPoissonBracket.Representative (K := K) (m := m) (n := n) q e :=
    ⟨_, yBound, parity_combination q ys (fun t ht => (yExact t ht).2)⟩
  exact PBWPoissonBracket.bracket_respects (x := a) (y := b) (x' := a') (y' := b') xLower yLower


end SymmetricPoissonPencil

#print axioms SymmetricPoissonPencil.poisson_of_expansions
#print axioms SymmetricPoissonPencil.poisson_add_left
#print axioms SymmetricPoissonPencil.poisson_add_right
#print axioms SymmetricPoissonPencil.poisson_scale_left
#print axioms SymmetricPoissonPencil.poisson_scale_right

#print axioms SymmetricPoissonPencil.poisson_generator_left
#print axioms SymmetricPoissonPencil.poisson_generators

#print axioms SymmetricPoissonPencil.frozen_add_left
#print axioms SymmetricPoissonPencil.frozen_add_right
#print axioms SymmetricPoissonPencil.frozen_scale_left
#print axioms SymmetricPoissonPencil.frozen_scale_right
#print axioms SymmetricPoissonPencil.frozen_generator_left
#print axioms SymmetricPoissonPencil.frozen_diagonal_opposite

#print axioms SymmetricPoissonPencil.poisson_exact_expansions

#print axioms SymmetricPoissonPencil.poisson_symbol_lifts
