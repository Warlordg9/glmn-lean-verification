import PositiveGradedGeneration

/-!
Assembly of bases of the successive quotients of a finite descending
filtration. Coordinate vectors in each quotient are given, but
both existence and uniqueness of the combined coordinates are proved.
-/
namespace FiniteFilteredBasis
open Lean.Grind PositiveGradedGeneration

variable {R M : Type} [Ring R] [AddCommGroup M]

def LayerVector (R : Type) (rank : Nat → Nat) (k : Nat) := Fin (rank k) → R

def Coefficients (R : Type) (rank : Nat → Nat) (start : Nat) : Nat → Type
  | 0 => PUnit
  | count+1 => LayerVector R rank start × Coefficients R rank (start+1) count

/-- All the data lie in the original module. The symbol records a
quotient element in a previously established finite basis. -/
structure Data (a : Action R M) (rank : Nat → Nat) where
  level : Nat → M → Prop
  zero : ∀ k, level k 0
  nested : ∀ k x, level (k+1) x → level k x
  add : ∀ k x y, level k x → level k y → level k (x+y)
  sub : ∀ k x y, level k x → level k y → level k (x-y)
  scale : ∀ k c x, level k x → level k (a.run c x)
  lift : ∀ k, Fin (rank k) → M
  lift_level : ∀ k i, level k (lift k i)
  symbol : ∀ k, {x : M // level k x} → LayerVector R rank k
  symbol_add : ∀ k x y (hx : level k x) (hy : level k y),
    symbol k ⟨x+y,add k x y hx hy⟩ = fun i => symbol k ⟨x,hx⟩ i + symbol k ⟨y,hy⟩ i
  symbol_eq_zero_iff_next : ∀ k x (hx : level k x),
    symbol k ⟨x,hx⟩ = (fun _ => 0) ↔ level (k+1) x

namespace Data

variable {a : Action R M} {rank : Nat → Nat} (D : Data a rank)

def evaluateLayer (k : Nat) (c : LayerVector R rank k) : M :=
  ((List.finRange (rank k)).map (fun i => a.run (c i) (D.lift k i))).sum

theorem evaluateLayer_level (k : Nat) (c : LayerVector R rank k) :
    D.level k (D.evaluateLayer k c) := by
  have supported (ls : List (Fin (rank k))) :
      D.level k ((ls.map (fun i => a.run (c i) (D.lift k i))).sum) := by
    induction ls with
    | nil => exact D.zero k
    | cons i ls ih => exact D.add k _ _ (D.scale k _ _ (D.lift_level k i)) ih
  exact supported _

/-- The selected lifts represent the coordinate vectors in the
quotient. This says nothing about linear independence in M. -/
def LiftsCorrect : Prop :=
  ∀ k c, D.symbol k ⟨D.evaluateLayer k c,D.evaluateLayer_level k c⟩ = c

def evaluate : ∀ start count, Coefficients R rank start count → M
  | _,0,_ => 0
  | start,count+1,c => D.evaluateLayer start c.1 + evaluate (start+1) count c.2

theorem evaluate_level : ∀ start count c, D.level start (D.evaluate start count c)
  | start,0,_ => D.zero start
  | start,count+1,c => D.add start _ _ (D.evaluateLayer_level start c.1)
      (D.nested start _ (evaluate_level (start+1) count c.2))

private theorem symbol_eq_sub (k : Nat) (x y : M) (hx : D.level k x) (hy : D.level k y) :
    D.symbol k ⟨x-y,D.sub k x y hx hy⟩ =
      fun i => D.symbol k ⟨x,hx⟩ i - D.symbol k ⟨y,hy⟩ i := by
  funext i
  have sum := congrFun (D.symbol_add k (x-y) y (D.sub k x y hx hy) hy) i
  have recovered : (⟨x-y+y,D.add k (x-y) y (D.sub k x y hx hy) hy⟩ :
      {x : M // D.level k x}) = ⟨x,hx⟩ := Subtype.ext AddCommGroup.sub_add_cancel
  rw [recovered] at sum
  rw [sum,AddCommGroup.add_sub_cancel]

theorem symbol_of_evaluate_succ (correct : D.LiftsCorrect) (k count : Nat)
    (c : Coefficients R rank k (count+1)) :
    D.symbol k ⟨D.evaluate k (count+1) c,D.evaluate_level k (count+1) c⟩ = c.1 := by
  let x := D.evaluateLayer k c.1
  let y := D.evaluate (k+1) count c.2
  have hyNext := D.evaluate_level (k+1) count c.2
  have hy := D.nested k y hyNext
  have ys := (D.symbol_eq_zero_iff_next k y hy).2 hyNext
  change D.symbol k ⟨x+y,D.add k x y (D.evaluateLayer_level k c.1) hy⟩ = c.1
  rw [D.symbol_add k x y (D.evaluateLayer_level k c.1) hy,correct k c.1,ys]
  exact funext (fun i => AddCommMonoid.add_zero (c.1 i))

/-- The combined ordered family is linearly independent. Inspecting
the first quotient separates its coefficient vector, then repeat. -/
theorem evaluate_injective (correct : D.LiftsCorrect) :
    ∀ start count, Function.Injective (D.evaluate start count) := by
  intro start count
  induction count generalizing start with
  | zero =>
    intro c d _
    cases c
    cases d
    rfl
  | succ count ih =>
    intro c d eq
    have same : (⟨D.evaluate start (count+1) c,D.evaluate_level start (count+1) c⟩ :
        {x : M // D.level start x}) =
        ⟨D.evaluate start (count+1) d,D.evaluate_level start (count+1) d⟩ :=
      Subtype.ext eq
    have head : c.1=d.1 :=
      (D.symbol_of_evaluate_succ correct start count c).symm.trans
        ((congrArg (D.symbol start) same).trans (D.symbol_of_evaluate_succ correct start count d))
    change D.evaluateLayer start c.1 + D.evaluate (start+1) count c.2 =
      D.evaluateLayer start d.1 + D.evaluate (start+1) count d.2 at eq
    rw [head] at eq
    have tail : c.2=d.2 := ih (start+1) ((AddCommGroup.add_right_inj _ _ _).1 eq)
    exact Prod.ext head tail

/-- Every element of the initial filtration level is a combination
of the lifts when the filtration ends in zero. -/
theorem evaluate_surjective_onto_level (correct : D.LiftsCorrect) (start count : Nat)
    (end_zero : ∀ x, D.level (start+count) x → x=0) :
    ∀ x, D.level start x → ∃ c : Coefficients R rank start count, D.evaluate start count c = x := by
  induction count generalizing start with
  | zero =>
    intro x hx
    exact ⟨PUnit.unit,(end_zero x hx).symm⟩
  | succ count ih =>
    intro x hx
    let c := D.symbol start ⟨x,hx⟩
    let lift := D.evaluateLayer start c
    have lift_level := D.evaluateLayer_level start c
    have rem := D.sub start x lift hx lift_level
    have resid : D.level (start+1) (x-lift) := by
      apply (D.symbol_eq_zero_iff_next start (x-lift) rem).1
      rw [D.symbol_eq_sub start x lift hx lift_level]
      have same : D.symbol start ⟨lift,lift_level⟩ = c := correct start c
      rw [same]
      exact funext (fun i => AddCommGroup.sub_self (c i))
    have end_next : ∀ y, D.level (start+1+count) y → y=0 := by
      intro y hy
      have index : start+1+count = start+(count+1) := by omega
      exact end_zero y (index ▸ hy)
    obtain ⟨rest,eq⟩ := ih (start+1) end_next (x-lift) resid
    refine ⟨(c,rest),?_⟩
    change lift + D.evaluate (start+1) count rest = x
    rw [eq,AddCommMonoid.add_comm lift,AddCommGroup.sub_add_cancel]

theorem evaluate_basis (correct : D.LiftsCorrect) (count : Nat)
    (starts : ∀ x, D.level 0 x) (ends : ∀ x, D.level count x → x=0) :
    Function.Injective (D.evaluate 0 count) ∧ Function.Surjective (D.evaluate 0 count) := by
  refine ⟨D.evaluate_injective correct 0 count,?_⟩
  intro x
  exact D.evaluate_surjective_onto_level correct 0 count
    (by simpa only [Nat.zero_add] using ends) x (starts x)

end Data

end FiniteFilteredBasis

#print axioms FiniteFilteredBasis.Data.symbol_of_evaluate_succ
#print axioms FiniteFilteredBasis.Data.evaluate_injective
#print axioms FiniteFilteredBasis.Data.evaluate_surjective_onto_level
#print axioms FiniteFilteredBasis.Data.evaluate_basis
