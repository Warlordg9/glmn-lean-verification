import Lean

/-!
Separating the highest-degree ordered words proves independence in the
finite-combination convention used by the symmetric PBW module. The
functionals may come from different representations for different
degrees. Each one needs to vanish on the lower degrees and on the
other basis candidates of its own degree.
-/

namespace PBWSeparation
open Lean.Grind

variable {K A W : Type} [Field K] [Ring A]

/-- Candidate basis words and the linear coefficient tests on them. -/
structure SeparatingFunctionals (scalar : K → A) (basis : W → A)
    (degree : W → Nat) where
  read : W → A → K
  map_zero : ∀ w, read w 0 = 0
  map_add : ∀ w x y, read w (x + y) = read w x + read w y
  map_scale : ∀ w c x, read w (scalar c * x) = c * read w x
  lower_zero : ∀ w v, degree v < degree w → read w (basis v) = 0
  off_diagonal_zero : ∀ w v, degree v = degree w → v ≠ w → read w (basis v) = 0
  diagonal_ne_zero : ∀ w, read w (basis w) ≠ 0

def combination (scalar : K → A) (basis : W → A)
    (xs : List (K × W)) : A :=
  (xs.map (fun x => scalar x.1 * basis x.2)).sum

theorem read_combination {scalar : K → A} {basis : W → A} {degree : W → Nat}
    (tests : SeparatingFunctionals scalar basis degree) (w : W) (xs : List (K × W)) :
    tests.read w (combination scalar basis xs) =
      (xs.map (fun x => x.1 * tests.read w (basis x.2))).sum := by
  induction xs with
  | nil => exact tests.map_zero w
  | cons x tail ih =>
    simp only [combination, List.map_cons, List.sum_cons] at ih ⊢
    rw [tests.map_add, tests.map_scale, ih]

private theorem sum_zero_of_pointwise (xs : List (K × W)) (f : K × W → K)
    (vanishes : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have headZero := vanishes x (List.mem_cons_self ..)
    have tailZero := ih (fun y hy => vanishes y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.sum_cons, headZero, tailZero, AddCommMonoid.zero_add]

private theorem sum_at_pivot (xs : List (K × W)) (f : K × W → K) (pivot : K × W)
    (mem : pivot ∈ xs) (distinct : (xs.map Prod.snd).Nodup)
    (vanishes : ∀ x ∈ xs, x.2 ≠ pivot.2 → f x = 0) :
    (xs.map f).sum = f pivot := by
  classical
  induction xs with
  | nil => simp at mem
  | cons x tail ih =>
    have distinct' := List.nodup_cons.mp (by simpa only [List.map_cons] using distinct)
    by_cases same : x = pivot
    · subst x
      have tailZero : (tail.map f).sum = 0 := by
        apply sum_zero_of_pointwise
        intro y hy
        apply vanishes y (List.mem_cons_of_mem _ hy)
        intro eq
        exact distinct'.1 (List.mem_map.mpr ⟨y, hy, eq⟩)
      rw [List.map_cons, List.sum_cons, tailZero, AddCommMonoid.add_zero]
    · have hp : pivot ∈ tail := by simpa [same, Ne.symm same] using mem
      have headDifferent : x.2 ≠ pivot.2 := by
        intro eq
        exact distinct'.1 (List.mem_map.mpr ⟨pivot, hp, eq.symm⟩)
      have tailValue := ih hp distinct'.2 (fun y hy => vanishes y (List.mem_cons_of_mem _ hy))
      rw [List.map_cons, List.sum_cons, vanishes x (List.mem_cons_self ..) headDifferent,
        tailValue, AddCommMonoid.zero_add]

/-- Apply a coefficient test indexed by a word of maximal degree in the
nonzero support. Terms of larger degree in the original list have zero
scalar coefficient, so evaluation never needs a vanishing hypothesis
on words of larger degree. -/
theorem ordered_words_independent {scalar : K → A} {basis : W → A}
    {degree : W → Nat} (tests : SeparatingFunctionals scalar basis degree)
    (xs : List (K × W)) (distinct : (xs.map Prod.snd).Nodup)
    (zero : combination scalar basis xs = 0) :
    ∀ x ∈ xs, x.1 = 0 := by
  classical
  intro x hx
  by_cases xnz : x.1 = 0
  · exact xnz
  exfalso
  let support := xs.filter (fun y => decide (y.1 ≠ 0))
  have support_mem (y : K × W) : y ∈ support ↔ y ∈ xs ∧ y.1 ≠ 0 := by
    simp [support]
  have nonempty : support ≠ [] :=
    List.ne_nil_of_mem ((support_mem x).mpr ⟨hx, xnz⟩)
  let pivot := support.maxOn (fun y => degree y.2) nonempty
  have hp := (support_mem pivot).mp (List.maxOn_mem (h := nonempty))
  have equation := congrArg (tests.read pivot.2) zero
  rw [read_combination, tests.map_zero] at equation
  rw [sum_at_pivot xs _ pivot hp.1 distinct] at equation
  · have witness := tests.diagonal_ne_zero pivot.2
    have inverse := Field.mul_inv_cancel witness
    grind
  · intro y hy hdiff
    by_cases ynz : y.1 = 0
    · rw [ynz, Semiring.zero_mul]
    · have ys := (support_mem y).mpr ⟨hy, ynz⟩
      have le : degree y.2 ≤ degree pivot.2 :=
        List.le_apply_maxOn_of_mem (f := fun z : K × W => degree z.2) ys
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · rw [tests.lower_zero _ _ lt, Semiring.mul_zero]
      · rw [tests.off_diagonal_zero _ _ eq hdiff, Semiring.mul_zero]

end PBWSeparation

#print axioms PBWSeparation.read_combination
#print axioms PBWSeparation.ordered_words_independent
