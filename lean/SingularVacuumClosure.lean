import AffineRaisingMode

/-! Algebraic operations on singular representatives in the critical
vacuum, and the positive-mode induction through a singular raising image. -/
namespace SingularVacuumClosure

open Lean.Grind TensorPresentation CriticalAffineVacuum
open SugawaraModeReduction (Kills kills_iff)
open AffineRaisingMode (raiseMode kills_succ)

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒱" => Affine K m n

abbrev SingularRep (x : 𝒱) : Prop :=
  ∀ (a : Root m n) (r : Int), 0 ≤ r → Kills (current a r) x

theorem singular_iff (x : 𝒱) : Singular (vacuumClass x) ↔ SingularRep x := by
  constructor
  · intro h a r hr
    exact (kills_iff _ _).2 (h a r hr)
  · intro h a r hr
    exact (kills_iff _ _).1 (h a r hr)

theorem ideal_mul_singular {x y : 𝒱} (hx : VacuumIdeal x) (hy : SingularRep y) :
    VacuumIdeal (x*y) := by
  induction hx with
  | zero =>
    rw [Semiring.zero_mul]
    exact .zero
  | generator a r hr => exact hy a r hr
  | add hx hx' ih ih' =>
    rw [Semiring.right_distrib]
    exact .add ih ih'
  | neg hx ih =>
    rw [Ring.neg_mul]
    exact .neg ih
  | leftMul c hx ih =>
    rw [Semiring.mul_assoc]
    exact .leftMul c ih

theorem mul_singular {x y : 𝒱} (hx : SingularRep x) (hy : SingularRep y) :
    SingularRep (x*y) := by
  intro a r hr
  change VacuumIdeal (current a r*(x*y))
  rw [← Semiring.mul_assoc]
  exact ideal_mul_singular (hx a r hr) hy

theorem add_singular {x y : 𝒱} (hx : SingularRep x) (hy : SingularRep y) :
    SingularRep (x+y) := by
  intro a r hr
  change VacuumIdeal (current a r*(x+y))
  rw [Semiring.left_distrib]
  exact .add (hx a r hr) (hy a r hr)

theorem neg_singular {x : 𝒱} (hx : SingularRep x) : SingularRep (-x) := by
  intro a r hr
  change VacuumIdeal (current a r*(-x))
  rw [Ring.mul_neg]
  exact .neg (hx a r hr)

theorem coeff_singular (c : K) :
    SingularRep (coeff (S := CriticalAffineVacuum.relations K m n) c) := by
  intro a r hr
  change VacuumIdeal (current a r*coeff c)
  rw [← coeff_central]
  exact .leftMul _ (.generator _ _ hr)

theorem sum_singular {J : Type} (ls : List J) (f : J → 𝒱)
    (h : ∀ j ∈ ls, SingularRep (f j)) : SingularRep (ls.map f).sum := by
  induction ls with
  | nil => exact coeff_singular 0
  | cons j rest ih =>
    exact add_singular (h j (by simp)) (ih (fun l hl => h l (List.mem_cons_of_mem _ hl)))

/-- Once the raising image is known to be singular, the original
candidate needs only the zero and degree-one mode checks. -/
theorem singular_of_raising_singular {F : Type} [Field F] [IsCharP F 0]
    (x : Affine F m n)
    (zero : ∀ a : Root m n, Kills (current a 0) x)
    (one : ∀ a : Root m n, Kills (current a 1) x)
    (raised : SingularRep (raiseMode x)) :
    SingularRep x := by
  have positive (r : Nat) (a : Root m n) : Kills (current a (Int.ofNat (r+1))) x := by
    induction r with
    | zero => exact one a
    | succ r ih =>
      apply kills_succ a r x ih
      apply raised
      exact Int.natCast_nonneg _
  intro a r hr
  cases r with
  | negSucc r => omega
  | ofNat r =>
    cases r with
    | zero => exact zero a
    | succ r => exact positive r a

end SingularVacuumClosure

#print axioms SingularVacuumClosure.mul_singular
#print axioms SingularVacuumClosure.singular_of_raising_singular
