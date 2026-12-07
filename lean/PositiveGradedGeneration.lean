import Lean

/-!
The degree-descent part of graded Nakayama. The supplied homogeneous
decomposition modulo positive-degree coefficients has all remaining
module factors in lower degrees. The code constructs a finite
linear combination of the chosen lifts. Local freeness, rank and
the identification of the positive ideal are separate inputs in an
application to polynomial coefficient rings.
-/
namespace PositiveGradedGeneration
open Lean.Grind

variable {R M I : Type} [Ring R] [AddCommGroup M]

/-- Only these properties of scalar multiplication are needed to
build finite linear combinations. -/
structure Action (R M : Type) [Ring R] [AddCommGroup M] where
  run : R → M → M
  run_zero : ∀ c, run c 0 = 0
  run_add : ∀ c x y, run c (x+y) = run c x + run c y
  run_mul : ∀ a b x, run (a*b) x = run a (run b x)

def combination (a : Action R M) (b : I → M) (xs : List (R × I)) : M :=
  (xs.map (fun x => a.run x.1 (b x.2))).sum

def InSpan (a : Action R M) (b : I → M) (x : M) : Prop :=
  ∃ xs : List (R × I), combination a b xs = x

theorem combination_append (a : Action R M) (b : I → M) (xs ys : List (R × I)) :
    combination a b (xs ++ ys) = combination a b xs + combination a b ys := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [combination, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, AddCommMonoid.add_assoc]

theorem combination_scale (a : Action R M) (b : I → M) (c : R) (xs : List (R × I)) :
    combination a b (xs.map fun x => (c*x.1, x.2)) = a.run c (combination a b xs) := by
  induction xs with
  | nil => exact (a.run_zero c).symm
  | cons x xs ih =>
    simp only [combination, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, a.run_mul, a.run_add]

theorem inSpan_zero (a : Action R M) (b : I → M) : InSpan a b 0 := ⟨[], rfl⟩

theorem inSpan_add (a : Action R M) (b : I → M) {x y : M}
    (hx : InSpan a b x) (hy : InSpan a b y) : InSpan a b (x+y) := by
  obtain ⟨xs, rfl⟩ := hx
  obtain ⟨ys, rfl⟩ := hy
  exact ⟨xs ++ ys, combination_append a b xs ys⟩

theorem inSpan_scale (a : Action R M) (b : I → M) (c : R) {x : M}
    (hx : InSpan a b x) : InSpan a b (a.run c x) := by
  obtain ⟨xs, rfl⟩ := hx
  exact ⟨xs.map fun x => (c*x.1,x.2), combination_scale a b c xs⟩

theorem inSpan_sum {T : Type} (a : Action R M) (b : I → M)
    (xs : List T) (f : T → M) (terms : ∀ x ∈ xs, InSpan a b (f x)) :
    InSpan a b ((xs.map f).sum) := by
  induction xs with
  | nil => exact inSpan_zero a b
  | cons x xs ih =>
    exact inSpan_add a b (terms x (by simp))
      (ih fun y hy => terms y (by simp [hy]))

structure LowerTerm (R M : Type) where
  scalar : R
  degree : Nat
  value : M

/-- Suppose the equality modulo positive degree has been resolved
homogeneously: the remainder is a list of scalar multiples of
homogeneous factors of strictly smaller degree. Then the proposed
generators span each homogeneous piece. -/
theorem homogeneous_span (a : Action R M) (b : I → M) (homogeneous : Nat → M → Prop)
    (reduce : ∀ d x, homogeneous d x →
      ∃ (xs : List (R × I)) (rem : List (LowerTerm R M)),
        (∀ t ∈ rem, t.degree < d ∧ homogeneous t.degree t.value) ∧
        x = combination a b xs + (rem.map (fun t => a.run t.scalar t.value)).sum) :
    ∀ d x, homogeneous d x → InSpan a b x := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x hx
    obtain ⟨xs, rem, lower, eq⟩ := reduce d x hx
    rw [eq]
    apply inSpan_add a b ⟨xs,rfl⟩
    apply inSpan_sum
    intro t ht
    obtain ⟨small, grade⟩ := lower t ht
    exact inSpan_scale a b t.scalar (ih t.degree small t.value grade)

theorem span_of_homogeneous_decomposition (a : Action R M) (b : I → M)
    (homogeneous : Nat → M → Prop)
    (spanEach : ∀ d x, homogeneous d x → InSpan a b x)
    (decompose : ∀ x : M, ∃ pieces : List (Nat × M),
      (∀ t ∈ pieces, homogeneous t.1 t.2) ∧ x = (pieces.map Prod.snd).sum) :
    ∀ x, InSpan a b x := by
  intro x
  obtain ⟨pieces, parts, eq⟩ := decompose x
  rw [eq]
  exact inSpan_sum a b pieces Prod.snd (fun t ht => spanEach t.1 t.2 (parts t ht))

end PositiveGradedGeneration

#print axioms PositiveGradedGeneration.combination_scale
#print axioms PositiveGradedGeneration.homogeneous_span
#print axioms PositiveGradedGeneration.span_of_homogeneous_decomposition
