import CriticalAffineVacuum

/-! Bilateral current-mode arrays satisfy the two-point locality
identity with exponent two, including the affine scalar term. -/
namespace AffineCurrentLocality

open Lean.Grind TensorPresentation
open CriticalAffineVacuum (Affine current criticalPairing cocycle bracket_current_expanded)
open PBWSupercommutator (bracket signed)

attribute [local instance] Ring.intCast

/-- Coefficientwise multiplication by (z-w), for the convention
that mode (r) is the coefficient of (z^{-r-1}). -/
def difference {A : Type} [Sub A] (C : Int → Int → A) (r s : Int) : A :=
  C (r+1) s-C r (s+1)

/-- Coefficientwise multiplication by ((z-w)^N). -/
def differences {A : Type} [Sub A] : Nat → (Int → Int → A) → Int → Int → A
  | 0, C => C
  | N+1, C => difference (differences N C)

def Local {A : Type} [Sub A] [Zero A] (C : Int → Int → A) : Prop :=
  ∃ N : Nat, ∀ r s : Int, differences N C r s = 0

private theorem differences_out {A : Type} [Sub A] (N : Nat) (C : Int → Int → A) :
    differences (N+1) C = differences N (difference C) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change difference (differences (N+1) C) = difference (differences N (difference C))
    rw [ih]

private theorem difference_regular_right {A : Type} [AddCommGroup A]
    (C : Int → Int → A) (bound : Int) (regular : ∀ r s, bound≤s → C r s=0) :
    ∀ r s, bound≤s → difference C r s = 0 := by
  intro r s hs
  rw [difference,regular _ _ hs,regular _ _ (by omega),AddCommGroup.sub_self]

/-- A series regular in one variable (or bounded below in that
variable) has no torsion under multiplication by (z-w). -/
theorem eq_zero_of_local_of_right_bound {A : Type} [AddCommGroup A]
    (C : Int → Int → A) (bound : Int) (regular : ∀ r s, bound≤s → C r s=0)
    (locality : Local C) : ∀ r s, C r s=0 := by
  obtain ⟨N,hN⟩ := locality
  induction N generalizing C with
  | zero => exact hN
  | succ N ih =>
    have erased : ∀ r s, differences N (difference C) r s = 0 := by
      simpa only [← differences_out] using hN
    have changeZero := ih (difference C) (difference_regular_right C bound regular) erased
    have shift (r s : Int) : C r s = C (r-1) (s+1) := by
      have h := changeZero (r-1) s
      unfold difference at h
      rw [show r-1+1=r from by omega] at h
      exact AddCommGroup.sub_eq_zero_iff.mp h
    have move (t : Nat) (r s : Int) : C r s = C (r-(t : Int)) (s+(t : Int)) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [ih,shift (r-(t : Int))]
        congr 1 <;> omega
    intro r s
    let t := (bound-s).toNat
    rw [move t r s,regular]
    omega

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒜" => Affine K m n

private def centralMode (a b : Root m n) (r s : Int) : K :=
  cocycle K (a,r) (b,s)

private def commutatorModes (a b : Root m n) (r s : Int) : 𝒜 :=
  bracket (rootParity a) (rootParity b) (current a r) (current b s)

private theorem mode_first_difference (a b : Root m n) (r s : Int) :
    difference (commutatorModes (K := K) a b) r s =
      coeff (if r+s+1=0 then criticalPairing K a b else 0) := by
  rcases a with ⟨u,v⟩
  rcases b with ⟨i,j⟩
  let da : Root m n := (u,v)
  let db : Root m n := (i,j)
  let h (t : Int) : 𝒜 := (if i=v then current (u,j) t else 0) -
    signed (rootParity da && rootParity db) (if j=u then current (i,v) t else 0)
  have expression (x y : Int) : commutatorModes (K := K) da db x y =
      h (x+y)+coeff (centralMode da db x y) :=
    bracket_current_expanded u v i j x y
  change commutatorModes (K := K) da db (r+1) s - commutatorModes da db r (s+1)=_
  rw [expression,expression,show r+1+s=r+(s+1) from by omega]
  have cancel (x a b : 𝒜) : (x+a)-(x+b)=a-b := by grind
  rw [cancel,AddCommGroup.sub_eq_add_neg,← coeff_neg,← coeff_add,← AddCommGroup.sub_eq_add_neg]
  unfold centralMode cocycle
  by_cases same : r+s+1=0
  · have x : (da,r+1).2 + (db,s).2 = 0 := by omega
    have y : (da,r).2 + (db,s+1).2 = 0 := by omega
    rw [ite_eq_left x,ite_eq_left y,ite_eq_left same,Ring.intCast_add,Ring.intCast_one]
    congr 1
    change ((Int.cast (R := K) r+1)*criticalPairing K da db)-
      Int.cast (R := K) r*criticalPairing K da db=criticalPairing K da db
    grind
  · have x : (da,r+1).2 + (db,s).2 ≠ 0 := by omega
    have y : (da,r).2 + (db,s+1).2 ≠ 0 := by omega
    rw [ite_eq_right x,ite_eq_right y,ite_eq_right same,AddCommGroup.sub_self]

/-- The supercommutator of two affine current fields is killed by
((z-w)^2) in the actual critical presentation. -/
theorem current_locality_order_two (a b : Root m n) (r s : Int) :
    differences 2 (fun x y => bracket (rootParity a) (rootParity b)
      (current (K := K) a x) (current b y)) r s = 0 := by
  change difference (difference (commutatorModes (K := K) a b)) r s=0
  change difference (commutatorModes (K := K) a b) (r+1) s -
    difference (commutatorModes (K := K) a b) r (s+1)=0
  rw [mode_first_difference,mode_first_difference,
    show r+1+s+1=r+(s+1)+1 from by omega,AddCommGroup.sub_self]

theorem currents_local (a b : Root m n) : Local (fun r s =>
    bracket (rootParity a) (rootParity b) (current (K := K) a r) (current b s)) :=
  ⟨2,current_locality_order_two a b⟩

end AffineCurrentLocality

#print axioms AffineCurrentLocality.eq_zero_of_local_of_right_bound
#print axioms AffineCurrentLocality.current_locality_order_two
