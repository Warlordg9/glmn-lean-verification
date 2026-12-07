import MatrixPBWTheorem

/-!
Filtered transfer of monomial and module bases. The filtration and its
principal symbols are the concrete PBW constructions of the matrix
presentation. Classical independence and homogeneous generation of
the chosen symbols are explicit hypotheses of the transfer.
-/
namespace FilteredFreeness

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open PBWGradedPieces MatrixPBWTheorem

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

abbrev U (K : Type) [Field K] (m n : Nat) := MatAlgebra K m n true
abbrev S (K : Type) [Field K] (m n : Nat) := MatAlgebra K m n false

noncomputable def principal (d : Nat) (x : U K m n) (bound : Span true d x) : S K m n :=
  gradedSymbol d (symbol true d ⟨x, bound⟩)

theorem principal_zero (d : Nat) :
    principal (K := K) (m := m) (n := n) d 0 .zero = 0 :=
  gradedSymbol_zero d

theorem principal_add (d : Nat) (x y : U K m n) (hx : Span true d x) (hy : Span true d y) :
    principal d (x+y) (.add hx hy) = principal d x hx + principal d y hy :=
  gradedSymbol_add d (symbol true d ⟨x,hx⟩) (symbol true d ⟨y,hy⟩)

theorem principal_scale (d : Nat) (c : K) (x : U K m n) (bound : Span true d x) :
    principal d (coeff c * x) (.smul ⟨c,rfl⟩ bound) = coeff c * principal d x bound :=
  gradedSymbol_smul d c (symbol true d ⟨x,bound⟩)

theorem principal_mul (d e : Nat) (x y : U K m n) (hx : Span true d x) (hy : Span true e y) :
    principal (d+e) (x*y) (span_mul true hx hy) = principal d x hx * principal e y hy :=
  gradedSymbol_mul d e (symbol true d ⟨x,hx⟩) (symbol true e ⟨y,hy⟩)

theorem principal_eq_iff (d : Nat) (x y : U K m n) (hx : Span true d x) (hy : Span true d y) :
    principal d x hx = principal d y hy ↔ Below true d (x-y) :=
  ⟨fun h => (symbol_eq_iff true d _ _).1 (gradedSymbol_injective d h),
    fun h => congrArg (gradedSymbol d) ((symbol_eq_iff true d _ _).2 h)⟩

theorem principal_zero_iff (d : Nat) (x : U K m n) (bound : Span true d x) :
    principal d x bound = 0 ↔ Below true d x := by
  have eq := principal_eq_iff d x 0 bound .zero
  rwa [principal_zero, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero,
    AddCommMonoid.add_zero] at eq

omit [IsCharP K 0] in
private theorem below_of_span_lt {d e : Nat} {x : U K m n}
    (lt : d < e) (h : Span true d x) : Below true e x := by
  cases e with
  | zero => omega
  | succ e => exact PBWSpanning.InOrderedSpan.mono h (Nat.lt_succ_iff.mp lt)

/-- A specified principal symbol of a bounded quantum element. -/
structure Lift (K : Type) [Field K] [IsCharP K 0] (m n : Nat) where
  degree : Nat
  quantum : U K m n
  classical : S K m n
  bound : Span true degree quantum
  symbol_eq : principal degree quantum bound = classical

def Lift.mul (x y : Lift K m n) : Lift K m n where
  degree := x.degree+y.degree
  quantum := x.quantum*y.quantum
  classical := x.classical*y.classical
  bound := span_mul true x.bound y.bound
  symbol_eq := by
    rw [principal_mul x.degree y.degree x.quantum y.quantum x.bound y.bound,
      x.symbol_eq, y.symbol_eq]

def Lift.one : Lift K m n where
  degree := 0
  quantum := 1
  classical := 1
  bound := .word [] (by simp) (by simp [PBWSpanning.Ordered])
  symbol_eq := by
    let xs : List (K × RootWord m n) := [(1, ⟨[], by simp [PBWSpanning.Ordered]⟩)]
    have len : PBWGradedComparison.Exact 0 xs := by simp [xs]
    have same (q : Bool) : combination q xs = 1 := by
      simp [xs, combination, wordValue, PBWSpanning.wordValue, Semiring.one_mul,
        AddCommMonoid.add_zero]
    have hb : Span (K := K) (m := m) (n := n) true 0 1 :=
      .word [] (by simp) (by simp [PBWSpanning.Ordered])
    have eq : PBWGradedComparison.top true 0 xs len = symbol true 0 ⟨1, hb⟩ := by
      apply congrArg (symbol true 0)
      exact Subtype.ext (same true)
    change gradedSymbol 0 (symbol true 0 ⟨1, hb⟩) = (1 : S K m n)
    rw [← eq, gradedSymbol_top, same false]

def Lift.pow (x : Lift K m n) : Nat → Lift K m n
  | 0 => Lift.one
  | e+1 => (x.pow e).mul x

theorem Lift.pow_degree (x : Lift K m n) (e : Nat) : (x.pow e).degree = e*x.degree := by
  induction e with
  | zero => simp [Lift.pow, Lift.one]
  | succ e ih => simp [Lift.pow, Lift.mul, ih, Nat.succ_mul]

variable {W : Type}

def evaluate (q : Bool) (basis : W → MatAlgebra K m n q) (xs : List (K × W)) :
    MatAlgebra K m n q :=
  (xs.map (fun x => coeff x.1 * basis x.2)).sum

omit [IsCharP K 0] in
theorem evaluate_append (q : Bool) (basis : W → MatAlgebra K m n q) (xs ys : List (K × W)) :
    evaluate q basis (xs ++ ys) = evaluate q basis xs + evaluate q basis ys := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [evaluate, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, AddCommMonoid.add_assoc]

abbrev quantumValues (L : W → Lift K m n) := fun w => (L w).quantum
abbrev classicalValues (L : W → Lift K m n) := fun w => (L w).classical

theorem span_evaluate (L : W → Lift K m n) (d : Nat) (xs : List (K × W))
    (bound : ∀ x ∈ xs, (L x.2).degree ≤ d) : Span true d (evaluate true (quantumValues L) xs) := by
  induction xs with
  | nil => exact .zero
  | cons x xs ih =>
    exact .add (.smul ⟨x.1,rfl⟩
      (PBWSpanning.InOrderedSpan.mono (L x.2).bound (bound x (by simp))))
      (ih fun y hy => bound y (by simp [hy]))

theorem principal_evaluate (L : W → Lift K m n) (d : Nat) (xs : List (K × W))
    (bound : ∀ x ∈ xs, (L x.2).degree ≤ d) :
    principal d (evaluate true (quantumValues L) xs) (span_evaluate L d xs bound) =
      evaluate false (classicalValues L) (xs.filter fun x => (L x.2).degree == d) := by
  induction xs with
  | nil => exact principal_zero d
  | cons x xs ih =>
    have hd := bound x (by simp)
    have htail : ∀ y ∈ xs, (L y.2).degree ≤ d := fun y hy => bound y (by simp [hy])
    let b : Span true d (L x.2).quantum :=
      PBWSpanning.InOrderedSpan.mono (L x.2).bound hd
    change principal d (coeff x.1 * (L x.2).quantum + evaluate true (quantumValues L) xs)
      (.add (.smul ⟨x.1,rfl⟩ b) (span_evaluate L d xs htail)) = _
    rw [principal_add d (coeff x.1 * (L x.2).quantum)
      (evaluate true (quantumValues L) xs) (.smul ⟨x.1,rfl⟩ b)
      (span_evaluate L d xs htail), principal_scale d x.1 _ b, ih htail]
    by_cases exactDegree : (L x.2).degree = d
    · have h : principal d (L x.2).quantum b = (L x.2).classical := by
        subst d
        exact (L x.2).symbol_eq
      rw [h]
      simp only [List.filter_cons, exactDegree, beq_self_eq_true, ite_true, evaluate,
        List.map_cons, List.sum_cons]
    · have h : principal d (L x.2).quantum b = 0 :=
        (principal_zero_iff _ _ _).2 (below_of_span_lt
          (Nat.lt_of_le_of_ne hd exactDegree) (L x.2).bound)
      rw [h, Semiring.mul_zero, AddCommMonoid.zero_add]
      simp [beq_eq_false_iff_ne.mpr exactDegree]

theorem principal_exact_evaluate (L : W → Lift K m n) (d : Nat) (xs : List (K × W))
    (exactDegree : ∀ x ∈ xs, (L x.2).degree = d) :
    principal d (evaluate true (quantumValues L) xs)
      (span_evaluate L d xs fun x hx => Nat.le_of_eq (exactDegree x hx)) =
      evaluate false (classicalValues L) xs := by
  have allKeep : (xs.filter (fun x => (L x.2).degree == d)) = xs :=
    List.filter_eq_self.2 (fun x hx => beq_iff_eq.2 (exactDegree x hx))
  simpa only [allKeep] using
    (principal_evaluate L d xs fun x hx => Nat.le_of_eq (exactDegree x hx))

abbrev Independent (q : Bool) (basis : W → MatAlgebra K m n q) : Prop :=
  ∀ xs : List (K × W), (xs.map Prod.snd).Nodup →
    evaluate q basis xs = 0 → ∀ x ∈ xs, x.1 = 0

private theorem evaluate_nonzero_support (L : W → Lift K m n) (xs : List (K × W))
    [DecidableEq K] :
    evaluate true (quantumValues L) (xs.filter fun x => decide (x.1 ≠ 0)) =
      evaluate true (quantumValues L) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = 0
    · have kept : decide (x.1 ≠ 0) = false := by simp [h]
      simp only [List.filter_cons, kept, Bool.false_eq_true, ite_false, ih]
      simp only [evaluate, List.map_cons, List.sum_cons, h, coeff_zero,
        Semiring.zero_mul, AddCommMonoid.zero_add]
    · simp only [List.filter_cons, decide_eq_true h, ite_true,
        evaluate, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- Any finite relation of the lifts has a highest-degree relation of
their prescribed classical symbols. This proves independence. -/
theorem lifts_independent (L : W → Lift K m n)
    (classical : Independent false (classicalValues L)) :
    Independent true (quantumValues L) := by
  classical
  intro xs distinct equation x hx
  by_cases isZero : x.1 = 0
  · exact isZero
  exfalso
  let support := xs.filter (fun t => decide (t.1 ≠ 0))
  have support_nonempty : support ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true isZero⟩)
  let pivot := support.maxOn (fun t => (L t.2).degree) support_nonempty
  let d := (L pivot.2).degree
  have hp : pivot ∈ support := List.maxOn_mem (h := support_nonempty)
  have bound (t : K × W) (mem : t ∈ support) : (L t.2).degree ≤ d :=
    List.le_apply_maxOn_of_mem (f := fun t : K × W => (L t.2).degree) mem
  let top := support.filter (fun t => (L t.2).degree == d)
  have topDistinct : (top.map Prod.snd).Nodup :=
    (List.filter_sublist.map Prod.snd).nodup
      ((List.filter_sublist.map Prod.snd).nodup distinct)
  have valueZero : evaluate true (quantumValues L) support = 0 := by
    rw [evaluate_nonzero_support L xs, equation]
  have symbolZero : principal d (evaluate true (quantumValues L) support)
      (span_evaluate L d support bound) = 0 := by
    have same : symbol true d ⟨evaluate true (quantumValues L) support,
        span_evaluate L d support bound⟩ = zero true d :=
      congrArg (symbol true d) (Subtype.ext valueZero)
    rw [principal, same, gradedSymbol_zero]
    rfl
  have topZero : evaluate false (classicalValues L) top = 0 :=
    (principal_evaluate L d support bound).symm.trans symbolZero
  have hyp := classical top topDistinct topZero pivot
    (List.mem_filter.2 ⟨hp, by simp [d]⟩)
  exact (_root_.of_decide_eq_true (List.mem_filter.1 hp).2) hyp

/-- Lift of a homogeneous spanning system. The supplied symbol
representatives use only words of the current weighted degree. -/
theorem lifts_span (L : W → Lift K m n) (inside : U K m n → Prop)
    (sub : ∀ x y, inside x → inside y → inside (x-y))
    (inside_combination : ∀ xs, inside (evaluate true (quantumValues L) xs))
    (symbol_span : ∀ d x (bound : Span true d x), inside x →
      ∃ xs : List (K × W), (∀ t ∈ xs, (L t.2).degree = d) ∧
        principal d x bound = evaluate false (classicalValues L) xs)
    (d : Nat) (x : U K m n) (bound : Span true d x) (mem : inside x) :
    ∃ xs : List (K × W), (∀ t ∈ xs, (L t.2).degree ≤ d) ∧
      evaluate true (quantumValues L) xs = x := by
  induction d generalizing x with
  | zero =>
    obtain ⟨xs, terms, cover⟩ := symbol_span 0 x bound mem
    have spans := span_evaluate L 0 xs (fun t ht => Nat.le_of_eq (terms t ht))
    have eq := cover.trans (principal_exact_evaluate L 0 xs terms).symm
    have h := (principal_eq_iff 0 _ _ bound spans).1 eq
    change x - evaluate true (quantumValues L) xs = 0 at h
    exact ⟨xs, fun t ht => Nat.le_of_eq (terms t ht), by grind⟩
  | succ d ih =>
    obtain ⟨xs, terms, cover⟩ := symbol_span (d+1) x bound mem
    let y := evaluate true (quantumValues L) xs
    have spans := span_evaluate L (d+1) xs (fun t ht => Nat.le_of_eq (terms t ht))
    have eq := cover.trans (principal_exact_evaluate L (d+1) xs terms).symm
    have below := (principal_eq_iff (d+1) x y bound spans).1 eq
    have boundDiff : Span true d (x-y) := below
    obtain ⟨ys, lowerTerms, evalLower⟩ := ih (x-y) boundDiff (sub x y mem (inside_combination xs))
    refine ⟨xs ++ ys, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with h | h
      · exact Nat.le_of_eq (terms t h)
      · exact Nat.le_succ_of_le (lowerTerms t h)
    · rw [evaluate_append, evalLower]
      change y + (x-y) = x
      grind

end FilteredFreeness

#print axioms FilteredFreeness.principal_eq_iff
#print axioms FilteredFreeness.Lift.mul
#print axioms FilteredFreeness.principal_evaluate
#print axioms FilteredFreeness.lifts_independent
#print axioms FilteredFreeness.lifts_span
