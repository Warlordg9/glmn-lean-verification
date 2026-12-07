import FilteredFreeness

/-!
For a linearly independent system of classical symbols, the chosen
nonzero leading weight is the actual filtration degree of an expression
in the lifts. Consequently the principal-symbol image of the span of
the lifts is exactly the homogeneous span of their classical symbols.
-/
namespace FilteredLiftCoefficients
open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open FilteredFreeness PBWBasisCoordinates

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat} {W : Type}

section Collect
variable [DecidableEq W]

omit [IsCharP K 0] in
private theorem evaluate_insert (q : Bool) (basis : W → MatAlgebra K m n q)
    (x : K × W) (ys : List (K × W)) :
    FilteredFreeness.evaluate q basis (PBWBasisCoordinates.insert x ys) =
      coeff x.1 * basis x.2 + FilteredFreeness.evaluate q basis ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x.2 = y.2
    · simp [PBWBasisCoordinates.insert, h, FilteredFreeness.evaluate, Semiring.right_distrib,
        AddCommMonoid.add_assoc]
    · simp only [PBWBasisCoordinates.insert, h, ite_false, FilteredFreeness.evaluate, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
      grind

omit [IsCharP K 0] in
theorem evaluate_collect (q : Bool) (basis : W → MatAlgebra K m n q) (xs : List (K × W)) :
    FilteredFreeness.evaluate q basis (collect xs) = FilteredFreeness.evaluate q basis xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, evaluate_insert, ih]
    rfl

end Collect

omit [IsCharP K 0] in
private theorem evaluate_drop_zero (q : Bool) (basis : W → MatAlgebra K m n q)
    [DecidableEq K] (xs : List (K × W)) :
    FilteredFreeness.evaluate q basis (xs.filter fun x => decide (x.1 ≠ 0)) =
      FilteredFreeness.evaluate q basis xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = 0
    · have kept : decide (x.1 ≠ 0) = false := by simp [h]
      simp only [List.filter_cons, kept, Bool.false_eq_true, ite_false, ih]
      simp only [FilteredFreeness.evaluate, List.map_cons, List.sum_cons, h, coeff_zero,
        Semiring.zero_mul, AddCommMonoid.zero_add]
    · simp only [List.filter_cons, decide_eq_true h, ite_true,
        FilteredFreeness.evaluate, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

theorem principal_ne_zero (L : W → Lift K m n)
    (independent : FilteredFreeness.Independent false (classicalValues L))
    (d : Nat) (xs : List (K × W)) (bound : ∀ t ∈ xs, (L t.2).degree ≤ d)
    (distinct : (xs.map Prod.snd).Nodup)
    (witness : ∃ t ∈ xs, (L t.2).degree = d ∧ t.1 ≠ 0) :
    principal d (FilteredFreeness.evaluate true (quantumValues L) xs)
      (span_evaluate L d xs bound) ≠ 0 := by
  intro symbolZero
  let top := xs.filter (fun t => (L t.2).degree == d)
  have topDistinct : (top.map Prod.snd).Nodup :=
    (List.filter_sublist.map Prod.snd).nodup distinct
  have evalZero := (principal_evaluate L d xs bound).symm.trans symbolZero
  obtain ⟨t, mem, deg, nz⟩ := witness
  have topMem : t ∈ top := List.mem_filter.2 ⟨mem, beq_iff_eq.2 deg⟩
  exact nz (independent top topDistinct evalZero t topMem)

omit [IsCharP K 0] in
private theorem strict_bound_of_truncated_span {x : U K m n} {d e : Nat}
    (h : Span true d x) (lt : d < e) : Below true e x := by
  cases e with
  | zero => omega
  | succ e => exact PBWSpanning.InOrderedSpan.mono h (Nat.lt_succ_iff.mp lt)

/-- Every expression in the lifts of a filtration-bounded element
has a collected representative with the same bound on each term. -/
theorem bounded_evaluation (L : W → Lift K m n)
    (independent : FilteredFreeness.Independent false (classicalValues L))
    (d : Nat) (x : U K m n) (bound : Span true d x) (xs : List (K × W))
    (eq : FilteredFreeness.evaluate true (quantumValues L) xs = x) :
    ∃ ys : List (K × W), (ys.map Prod.snd).Nodup ∧ (∀ t ∈ ys, (L t.2).degree ≤ d) ∧
      FilteredFreeness.evaluate true (quantumValues L) ys = x := by
  classical
  let ys := (collect xs).filter (fun t => decide (t.1 ≠ 0))
  have dist : (ys.map Prod.snd).Nodup :=
    (List.filter_sublist.map Prod.snd).nodup (collect_distinct xs)
  have evalEq : FilteredFreeness.evaluate true (quantumValues L) ys = x := by
    unfold ys
    rw [evaluate_drop_zero, evaluate_collect]
    exact eq
  refine ⟨ys,dist,?_,evalEq⟩
  intro t ht
  by_cases small : (L t.2).degree ≤ d
  · exact small
  exfalso
  have ne : ys ≠ [] := List.ne_nil_of_mem ht
  let pivot := ys.maxOn (fun u => (L u.2).degree) ne
  let e := (L pivot.2).degree
  have hp : pivot ∈ ys := List.maxOn_mem (h := ne)
  have weights (u : K × W) (hu : u ∈ ys) : (L u.2).degree ≤ e :=
    List.le_apply_maxOn_of_mem (f := fun u : K × W => (L u.2).degree) hu
  have eHigh : d < e := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge small) (weights t ht)
  have hNZ : pivot.1 ≠ 0 := _root_.of_decide_eq_true (List.mem_filter.1 hp).2
  have noDrop := principal_ne_zero L independent e ys weights dist ⟨pivot,hp,rfl,hNZ⟩
  have below : Below true e (FilteredFreeness.evaluate true (quantumValues L) ys) := by
    rw [evalEq]
    exact strict_bound_of_truncated_span bound eHigh
  exact noDrop ((principal_zero_iff _ _ _).2 below)

abbrev WeightedSpan (L : W → Lift K m n) (d : Nat) (y : S K m n) : Prop :=
  ∃ xs : List (K × W), (∀ t ∈ xs, (L t.2).degree = d) ∧
    FilteredFreeness.evaluate false (classicalValues L) xs = y

/-- Degreewise symbol range, applicable to polynomial monomials or
polynomial multiples of any homogeneous module basis. -/
theorem principal_range (L : W → Lift K m n)
    (independent : FilteredFreeness.Independent false (classicalValues L))
    (d : Nat) (y : S K m n) :
    (∃ (x : U K m n) (bound : Span true d x),
      (∃ xs, FilteredFreeness.evaluate true (quantumValues L) xs = x) ∧
      principal d x bound = y) ↔ WeightedSpan L d y := by
  constructor
  · rintro ⟨x,bd,⟨xs,eq⟩,symbolEq⟩
    obtain ⟨ys,_,bounds,rep⟩ := bounded_evaluation L independent d x bd xs eq
    let top := ys.filter (fun t => (L t.2).degree == d)
    have symEq : principal d (FilteredFreeness.evaluate true (quantumValues L) ys)
        (span_evaluate L d ys bounds) = principal d x bd := by
      unfold principal
      apply congrArg (MatrixPBWTheorem.gradedSymbol d)
      apply congrArg (PBWGradedPieces.symbol true d)
      exact Subtype.ext rep
    exact ⟨top,fun _ ht => beq_iff_eq.1 (List.mem_filter.1 ht).2,
      (principal_evaluate L d ys bounds).symm.trans (symEq.trans symbolEq)⟩
  · rintro ⟨xs,degrees,evalEq⟩
    exact ⟨FilteredFreeness.evaluate true (quantumValues L) xs,
      span_evaluate L d xs (fun t ht => Nat.le_of_eq (degrees t ht)),
      ⟨xs,rfl⟩,(principal_exact_evaluate L d xs degrees).trans evalEq⟩

end FilteredLiftCoefficients

#print axioms FilteredLiftCoefficients.principal_ne_zero
#print axioms FilteredLiftCoefficients.bounded_evaluation
#print axioms FilteredLiftCoefficients.principal_range
