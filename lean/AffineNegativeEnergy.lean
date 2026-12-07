import CriticalAffineVacuum

/-! A finite energy bound on the positive-mode tests in the critical
vacuum. The bound is uniform in the ranks and includes the trace
direction at zero superdimension. -/
namespace AffineNegativeEnergy

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open CriticalAffineVacuum (Affine current VacuumIdeal vacuumClass act)
attribute [local instance] Semiring.natCast

variable {K : Type} [CommRing K] {m n : Nat}

abbrev Letter (m n : Nat) := Root m n × Nat
local notation "𝒱" => Affine K m n
local notation "sg" => PBWSupercommutator.signed

/-- A letter with index `a` and stored index `d` means the current
`E_a[-d-1]`. -/
def letter (a : Letter m n) : 𝒱 := current a.1 (-((a.2+1 : Nat) : Int))

def word (letters : List (Letter m n)) : 𝒱 :=
  PBWSpanning.wordValue letter letters

def energy : List (Letter m n) → Nat
  | [] => 0
  | a :: xs => (a.2+1) + energy xs

private theorem ideal_signed (b : Bool) {x : 𝒱} (hx : VacuumIdeal x) :
    VacuumIdeal (sg b x) := by
  cases b
  · exact hx
  · exact .neg hx

private theorem sub_mul (x y z : 𝒱) : (x-y)*z = x*z-y*z := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]

private theorem signed_mul (b : Bool) (x y : 𝒱) : sg b x*y = sg b (x*y) := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.neg_mul]

private theorem bracket_eq_order {R : Type} [Ring R] (p q : Bool) (x y : R) :
    x*y = sg (p && q) (y*x)+bracket p q x y := by
  unfold bracket
  grind

/-- Commute a sufficiently high positive current past a negative word.
All created loop modes are still positive after all remaining letters,
and no affine central term can occur. -/
theorem word_high_mode_in_ideal (a : Root m n) (r : Int) (xs : List (Letter m n))
    (hr : (energy xs : Int) < r) :
    VacuumIdeal (current (K := K) a r * word xs) := by
  induction xs generalizing a r with
  | nil =>
    change VacuumIdeal (current a r * 1)
    rw [Semiring.mul_one]
    exact .generator a r (by simp [energy] at hr; omega)
  | cons b tail ih =>
    rcases a with ⟨u,v⟩
    rcases b with ⟨⟨i,j⟩,d⟩
    let s : Int := -((d+1 : Nat) : Int)
    have hsmall : (energy tail : Int) < r+s := by
      simp only [energy] at hr
      dsimp [s]
      omega
    have hbig : (energy tail : Int) < r := by
      simp only [energy] at hr
      omega
    have nonzero : r+s ≠ 0 := by omega
    have hc : CriticalAffineVacuum.cocycle K (((u,v),r) : CriticalAffineVacuum.Mode m n)
        ((i,j),s) = 0 := by
      unfold CriticalAffineVacuum.cocycle
      exact ite_eq_right nonzero
    change VacuumIdeal (current (u,v) r * (current (i,j) s * word tail))
    rw [← Semiring.mul_assoc, bracket_eq_order (rootParity ((u,v) : Root m n))
      (rootParity ((i,j) : Root m n)) (current (u,v) r : 𝒱) (current (i,j) s),
      Semiring.right_distrib, signed_mul, Semiring.mul_assoc]
    apply VacuumIdeal.add (ideal_signed _ (.leftMul _ (ih _ _ hbig)))
    rw [CriticalAffineVacuum.bracket_current_expanded, hc, coeff_zero, Semiring.add_zero,
      sub_mul, signed_mul, AddCommGroup.sub_eq_add_neg]
    apply VacuumIdeal.add
    · by_cases h : i=v
      · simp only [h, ite_true]
        exact ih _ _ hsmall
      · rw [ite_eq_right h, Semiring.zero_mul]
        exact .zero
    · apply VacuumIdeal.neg
      apply ideal_signed
      by_cases h : j=u
      · simp only [h, ite_true]
        exact ih _ _ hsmall
      · rw [ite_eq_right h, Semiring.zero_mul]
        exact .zero

/-- A candidate of energy at most `bound` can be tested using only
nonnegative current modes of index at most `bound`. -/
def Bounded (bound : Nat) (x : 𝒱) : Prop :=
  ∃ terms : List (K × List (Letter m n)),
    (∀ t ∈ terms, energy t.2 ≤ bound) ∧
      (terms.map (fun t => coeff t.1 * word t.2)).sum = x

theorem bounded_high_mode_in_ideal (a : Root m n) (r : Int) (bound : Nat) (x : 𝒱)
    (hx : Bounded bound x) (hr : (bound : Int) < r) :
    VacuumIdeal (current a r*x) := by
  obtain ⟨terms, ht, rfl⟩ := hx
  induction terms with
  | nil =>
    change VacuumIdeal (current a r * 0)
    rw [Semiring.mul_zero]
    exact .zero
  | cons t terms ih =>
    simp only [List.map_cons, List.sum_cons, Semiring.left_distrib]
    apply VacuumIdeal.add _ (ih fun u hu => ht u (by simp [hu]))
    rw [← Semiring.mul_assoc, ← coeff_central _ t.1 (current a r), Semiring.mul_assoc]
    exact .leftMul _ (word_high_mode_in_ideal a r _ (by have := ht t (by simp); omega))

theorem bounded_high_mode_annihilates (a : Root m n) (r : Int) (bound : Nat) (x : 𝒱)
    (hx : Bounded bound x) (hr : (bound : Int) < r) :
    act (current a r) (vacuumClass x) = vacuumClass 0 := by
  change vacuumClass (current a r*x) = vacuumClass 0
  apply Quotient.sound
  change VacuumIdeal (current a r*x - 0)
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero]
  exact bounded_high_mode_in_ideal a r bound x hx hr

theorem singular_of_bounded_modes (bound : Nat) (x : 𝒱) (hx : Bounded bound x)
    (low : ∀ a : Root m n, ∀ r : Int, 0 ≤ r → r ≤ (bound : Int) →
      act (current a r) (vacuumClass x) = vacuumClass 0) :
    CriticalAffineVacuum.Singular (vacuumClass x) := by
  intro a r hr
  by_cases h : r ≤ (bound : Int)
  · exact low a r hr h
  · exact bounded_high_mode_annihilates a r bound x hx (by omega)

end AffineNegativeEnergy

#print axioms AffineNegativeEnergy.word_high_mode_in_ideal
#print axioms AffineNegativeEnergy.bounded_high_mode_annihilates
#print axioms AffineNegativeEnergy.singular_of_bounded_modes
