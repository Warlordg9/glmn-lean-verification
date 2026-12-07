import OrdinaryMatrixRing
import AffineManinRelations
import ManinResolventSymmetry

/-! Two ordinary matrix copies with the graded signs inserted into
the first embedding. This identifies the coordinate Manin relation
with the antisymmetric-row condition for the two-copy resolvent. -/
namespace ManinTwoCopies

open Lean.Grind
open MatrixSuperalgebra (mMul leftSum rightSum sumPoint sumZeros)
open OrdinaryMatrixRing (Square entry_add entry_mul entry_sub entry_one entry_zero scalar)
open AffineManinRelations (Index entryParity coordinateParity maninSign)
attribute [local instance] Semiring.natCast

variable {m n : Nat} {R : Type} [Ring R]

abbrev PairSquare (m n : Nat) (R : Type) := Square m n (Square m n R)
local notation "π" => coordinateParity
local notation "ε" => entryParity
local notation "sg" => PBWSupercommutator.signed
local notation "𝓛" => List.finRange (m+n)

def entry (A : PairSquare m n R) (i j k l : Index m n) : R :=
  (A.entry i j).entry k l

private theorem entry_sum {T : Type} (ls : List T) (f : T → Square m n R) (i j : Index m n) :
    (ls.map f).sum.entry i j = (ls.map (fun x => (f x).entry i j)).sum := by
  induction ls with
  | nil => exact entry_zero i j
  | cons x ls ih => simp only [List.map_cons, List.sum_cons, entry_add, ih]

private theorem pair_entry_sum {T : Type} (ls : List T) (f : T → PairSquare m n R)
    (i j k l : Index m n) :
    entry (ls.map f).sum i j k l = (ls.map (fun x => entry (f x) i j k l)).sum := by
  unfold entry
  rw [entry_sum, entry_sum]

private theorem pair_entry_mul (A B : PairSquare m n R) (i j k l : Index m n) :
    entry (A*B) i j k l =
      ((𝓛).map (fun a => ((𝓛).map fun b => entry A i a k b * entry B a j b l).sum)).sum := by
  unfold entry
  simp only [entry_mul, mMul, entry_sum]

private theorem pair_entry_sub (A B : PairSquare m n R) (i j k l : Index m n) :
    entry (A-B) i j k l = entry A i j k l-entry B i j k l := by
  simp only [entry, entry_sub]

omit [Ring R] in
private theorem pair_ext {A B : PairSquare m n R} (h : ∀ i j k l, entry A i j k l = entry B i j k l) :
    A=B := Square.ext fun i j => Square.ext (h i j)

private theorem sign_zero (b : Bool) : sg b (0 : R)=0 := by
  cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_zero]

private theorem sign_once (a b : Bool) (x : R) : sg a (sg b x) = sg (xor a b) x := by
  cases a <;> cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]

private theorem sign_mul (a b : Bool) (x y : R) :
    sg a x*sg b y = sg (xor a b) (x*y) := by
  cases a <;> cases b <;>
    simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

private theorem sign_left_one (b : Bool) (x : R) : sg b (1 : R)*x = sg b x := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.neg_mul, Semiring.one_mul]

private theorem sign_right_one (b : Bool) (x : R) : x*sg b (1 : R) = sg b x := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.mul_neg, Semiring.mul_one]

private theorem sign_sub (b : Bool) (x y : R) : sg b (x-y)=sg b x-sg b y := by
  cases b <;>
    simp [PBWSupercommutator.signed, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]

def first (A : Square m n R) : PairSquare m n R :=
  ⟨fun i j => ⟨fun k l => if k=l then sg (ε i j && π k) (A.entry i j) else 0⟩⟩

def second (A : Square m n R) : PairSquare m n R :=
  ⟨fun i j => if i=j then A else 0⟩

def swap : PairSquare m n R :=
  ⟨fun i j => ⟨fun k l => if k=j ∧ i=l then sg (π i && π k) 1 else 0⟩⟩

private theorem entry_first (A : Square m n R) (i j k l : Index m n) :
    entry (first A) i j k l = if k=l then sg (ε i j && π k) (A.entry i j) else 0 := rfl

private theorem entry_second (A : Square m n R) (i j k l : Index m n) :
    entry (second A) i j k l = if i=j then A.entry k l else 0 := by
  by_cases h : i=j <;> simp [h, entry, second]

private theorem entry_swap (i j k l : Index m n) :
    entry (swap : PairSquare m n R) i j k l = if k=j ∧ i=l then sg (π i && π k) 1 else 0 := rfl

private theorem sum_unique (u : Index m n) (x : R) :
    ((𝓛).map (fun a => if a=u then x else 0)).sum = x :=
  sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)

theorem swap_left (A : PairSquare m n R) (i j k l : Index m n) :
    entry (swap*A) i j k l = sg (π i && π k) (entry A k j i l) := by
  rw [pair_entry_mul]
  have line (a : Index m n) :
      ((𝓛).map (fun b => entry swap i a k b*entry A a j b l)).sum =
        if a=k then sg (π i && π k) (entry A k j i l) else 0 := by
    by_cases h : a=k
    · subst a
      rw [ite_eq_left rfl, ← sum_unique i (sg (π i && π k) (entry A k j i l))]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      by_cases h' : b=i
      · subst b
        simp [entry_swap, sign_left_one]
      · simp [entry_swap, h', Ne.symm h', Semiring.zero_mul]
    · simp [entry_swap, h, Ne.symm h, Semiring.zero_mul, sumZeros]
  rw [List.map_congr_left (fun a _ => line a), sum_unique]

theorem swap_right (A : PairSquare m n R) (i j k l : Index m n) :
    entry (A*swap) i j k l = sg (π j && π l) (entry A i l k j) := by
  rw [pair_entry_mul]
  have line (a : Index m n) :
      ((𝓛).map (fun b => entry A i a k b*entry swap a j b l)).sum =
        if a=l then sg (π j && π l) (entry A i l k j) else 0 := by
    by_cases h : a=l
    · subst a
      rw [ite_eq_left rfl, ← sum_unique j (sg (π j && π l) (entry A i l k j))]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      by_cases h' : b=j
      · subst b
        simp [entry_swap, sign_right_one, Bool.and_comm (π l)]
      · simp [entry_swap, h', Semiring.mul_zero]
    · simp [entry_swap, h, Semiring.mul_zero, sumZeros]
  rw [List.map_congr_left (fun a _ => line a), sum_unique]

theorem swap_square : (swap : PairSquare m n R)*swap=1 := by
  apply pair_ext
  intro i j k l
  rw [swap_left, entry_swap]
  by_cases h : i=j <;> by_cases h' : k=l
  · subst j
    subst l
    simp only [eq_self, and_self, ite_true, sign_once, entry, entry_one]
    rw [Bool.and_comm (π k) (π i), Bool.xor_self]
    rfl
  · simp [entry, h, h', sign_zero]
  · simp [entry, h, h', sign_zero]
  · simp [entry, h, h', sign_zero]

theorem swap_first (A : Square m n R) : swap*first A=second A*swap := by
  apply pair_ext
  intro i j k l
  rw [swap_left, swap_right, entry_first, entry_second]
  by_cases h : i=l
  · subst l
    simp only [eq_self, ite_true, sign_once]
    change sg (xor (π i && π k) (xor (π k) (π j) && π i)) (A.entry k j) =
      sg (π j && π i) (A.entry k j)
    cases π i <;> cases π k <;> cases π j <;> rfl
  · simp [h, sign_zero]

theorem swap_second (A : Square m n R) : swap*second A=first A*swap := by
  apply pair_ext
  intro i j k l
  rw [swap_left, swap_right, entry_first, entry_second]
  by_cases h : k=j
  · subst k
    simp only [eq_self, ite_true, sign_once]
    change sg (π i && π j) (A.entry i l) =
      sg (xor (π j && π l) (xor (π i) (π l) && π j)) (A.entry i l)
    cases π i <;> cases π j <;> cases π l <;> rfl
  · simp [h, sign_zero]

theorem first_one : first (1 : Square m n R)=1 := by
  apply pair_ext
  intro i j k l
  rw [entry_first]
  by_cases h : i=j <;> by_cases h' : k=l
  · subst j
    subst l
    simp [entry, show ε i i=false from Bool.xor_self _, PBWSupercommutator.signed]
  · simp [entry, h, h']
  · simp [entry, h, h', sign_zero]
  · simp [entry, h, h']

theorem second_one : second (1 : Square m n R)=1 := by
  apply pair_ext
  intro i j k l
  rw [entry_second]
  by_cases h : i=j <;> simp [entry, h]

theorem first_mul (A B : Square m n R) : first (A*B)=first A*first B := by
  apply pair_ext
  intro i j k l
  rw [entry_first, pair_entry_mul]
  by_cases h : k=l
  · subst l
    simp only [ite_true, eq_self, entry_mul, mMul, ← SugawaraZeroMode.signed_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [← sum_unique k (sg (ε i j && π k) (A.entry i a*B.entry a j))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    by_cases e : b=k
    · subst b
      simp only [entry_first, eq_self, ite_true, sign_mul]
      change sg (xor (π i) (π j) && π k) (A.entry i a*B.entry a j) =
        sg (xor (xor (π i) (π a) && π k) (xor (π a) (π j) && π k)) (A.entry i a*B.entry a j)
      cases π i <;> cases π a <;> cases π j <;> cases π k <;> rfl
    · simp [entry_first, e, Ne.symm e, Semiring.zero_mul]
  · rw [ite_eq_right h]
    symm
    apply Eq.trans ?_ (sumZeros (K := R) (𝓛))
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    apply Eq.trans ?_ (sumZeros (K := R) (𝓛))
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    by_cases e : b=k
    · subst b
      simp [entry_first, h, Semiring.mul_zero]
    · simp [entry_first, Ne.symm e, Semiring.zero_mul]

theorem second_mul (A B : Square m n R) : second (A*B)=second A*second B := by
  apply pair_ext
  intro i j k l
  rw [entry_second, pair_entry_mul]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl, entry_mul, mMul, ← sum_unique i ((𝓛).map (fun b => A.entry k b*B.entry b l)).sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases e : a=i
    · subst a
      simp [entry_second]
    · simp [entry_second, e, Ne.symm e, Semiring.mul_zero, sumZeros]
  · rw [ite_eq_right h]
    symm
    apply Eq.trans ?_ (sumZeros (K := R) (𝓛))
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases e : a=i
    · subst a
      simp [entry_second, h, Semiring.mul_zero, sumZeros]
    · simp [entry_second, Ne.symm e, Semiring.zero_mul, sumZeros]

theorem first_pow (A : Square m n R) (r : Nat) : first (A^r)=first A^r := by
  induction r with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, first_one]
  | succ r ih => rw [Semiring.pow_succ, first_mul, ih, Semiring.pow_succ]

theorem second_pow (A : Square m n R) (r : Nat) : second (A^r)=second A^r := by
  induction r with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, second_one]
  | succ r ih => rw [Semiring.pow_succ, second_mul, ih, Semiring.pow_succ]

theorem first_second (A B : Square m n R) (i j k l : Index m n) :
    entry (first A*second B) i j k l =
      sg (ε i j && π k) (A.entry i j)*B.entry k l := by
  rw [pair_entry_mul, ← sum_unique j (sg (ε i j && π k) (A.entry i j)*B.entry k l)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases e : a=j
  · subst a
    rw [ite_eq_left rfl, ← sum_unique k (sg (ε i j && π k) (A.entry i j)*B.entry k l)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    by_cases h : b=k
    · subst b
      simp [entry_first, entry_second]
    · simp [entry_first, entry_second, h, Ne.symm h, Semiring.zero_mul]
  · simp [entry_second, e, Semiring.mul_zero, sumZeros]

theorem second_first (A B : Square m n R) (i j k l : Index m n) :
    entry (second B*first A) i j k l =
      B.entry k l*sg (ε i j && π l) (A.entry i j) := by
  rw [pair_entry_mul, ← sum_unique i (B.entry k l*sg (ε i j && π l) (A.entry i j))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases e : a=i
  · subst a
    rw [ite_eq_left rfl, ← sum_unique l (B.entry k l*sg (ε i j && π l) (A.entry i j))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    by_cases h : b=l <;> simp [entry_first, entry_second, h, Semiring.mul_zero]
  · simp [entry_second, e, Ne.symm e, Semiring.zero_mul, sumZeros]

theorem commutator_entry (A B : Square m n R) (i j k l : Index m n) :
    entry (first A*second B-second B*first A) i j k l =
      sg (ε i j && π k) (PBWSupercommutator.bracket (ε i j) (ε k l) (A.entry i j) (B.entry k l)) := by
  rw [pair_entry_sub, first_second, second_first]
  unfold PBWSupercommutator.bracket
  rw [sign_sub, sign_once]
  change sg (xor (π i) (π j) && π k) (A.entry i j)*B.entry k l -
    (B.entry k l*sg (xor (π i) (π j) && π l) (A.entry i j)) =
      sg (xor (π i) (π j) && π k) (A.entry i j*B.entry k l) -
        sg (xor (xor (π i) (π j) && π k) (xor (π i) (π j) && xor (π k) (π l))) (B.entry k l*A.entry i j)
  cases π i <;> cases π j <;> cases π k <;> cases π l <;>
    simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg]

/-- The supercommutator row-exchange identity in entries. -/
def Manin (A : Square m n R) : Prop :=
  ∀ i j k l : Index m n,
    PBWSupercommutator.bracket (ε i j) (ε k l) (A.entry i j) (A.entry k l) =
      sg (maninSign i j k)
        (PBWSupercommutator.bracket (ε k j) (ε i l) (A.entry k j) (A.entry i l))

private theorem sign_swap (i j k : Index m n) (x : R) :
    sg (ε i j && π k) (sg (maninSign i j k) x) =
      sg (π i && π k) (sg (ε k j && π i) x) := by
  rw [sign_once, sign_once]
  change sg (xor (xor (π i) (π j) && π k) (maninSign i j k)) x =
    sg (xor (π i && π k) (xor (π k) (π j) && π i)) x
  unfold maninSign
  cases π i <;> cases π j <;> cases π k <;> rfl

private theorem left_mul_sub (x y z : R) : x*(y-z) = x*y-x*z := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

private theorem right_mul_sub (x y z : R) : (x-y)*z = x*z-y*z := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]

theorem manin_pair (A : Square m n R) (h : Manin A) :
    (1-swap)*(first A*second A-second A*first A) = 0 := by
  let C := first A*second A-second A*first A
  have same : C = swap*C := by
    apply pair_ext
    intro i j k l
    unfold C
    rw [swap_left, commutator_entry, commutator_entry, h i j k l, sign_swap]
  change (1-swap)*C=0
  rw [right_mul_sub, Semiring.one_mul, ← same, AddCommGroup.sub_self]

private def halfPair (m n : Nat) (half : R) : PairSquare m n R :=
  scalar (scalar half)

private theorem halfPair_doubles (half : R) (hd : half*(1+1)=1) :
    halfPair m n half * (1+1) = 1 := by
  unfold halfPair
  rw [← OrdinaryMatrixRing.scalar_one, ← OrdinaryMatrixRing.scalar_of_add,
    ← OrdinaryMatrixRing.scalar_of_mul]
  congr 1
  rw [← OrdinaryMatrixRing.scalar_one, ← OrdinaryMatrixRing.scalar_of_add,
    ← OrdinaryMatrixRing.scalar_of_mul, hd]

private theorem halfPair_central (half : R) (h : ∀ x : R, half*x=x*half)
    (A : PairSquare m n R) : halfPair m n half * A = A * halfPair m n half :=
  OrdinaryMatrixRing.scalar_central _ (OrdinaryMatrixRing.scalar_central half h) A

/-- Component version of Manin symmetry for the full power sum. -/
theorem powers_manin (A : Square m n R) (h : Manin A) (half : R)
    (hd : half*(1+1)=1) (hc : ∀ x : R, half*x=x*half) (r : Nat) (i j k l : Index m n) :
    ((List.finRange (r+1)).map (fun a =>
      PBWSupercommutator.bracket (ε i j) (ε k l) ((A^a.val).entry i j) ((A^(r-a.val)).entry k l))).sum =
    sg (maninSign i j k)
      (((List.finRange (r+1)).map (fun a =>
        PBWSupercommutator.bracket (ε k j) (ε i l) ((A^a.val).entry k j) ((A^(r-a.val)).entry i l))).sum) := by
  let C := ((List.finRange (r+1)).map fun a =>
    first A^a.val * second A^(r-a.val)-second A^(r-a.val)*first A^a.val).sum
  have zero : (1-swap)*C=0 :=
    ManinResolventSymmetry.manin_commutator_sum swap (first A) (second A) (halfPair m n half)
      swap_square (halfPair_doubles half hd) (halfPair_central half hc)
      (swap_first A) (swap_second A) (manin_pair A h) r
  have same : C=swap*C := by
    rw [right_mul_sub, Semiring.one_mul] at zero
    have hh := congrArg (· + swap*C) zero
    simpa only [AddCommGroup.sub_add_cancel, AddCommMonoid.zero_add] using hh
  have hh := congrArg (fun M => entry M i j k l) same
  rw [swap_left] at hh
  unfold C at hh
  simp only [pair_entry_sum, ← first_pow, ← second_pow, commutator_entry, SugawaraZeroMode.signed_sum] at hh
  rw [← sign_swap] at hh
  have eq := congrArg (sg (ε i j && π k)) hh
  cases hb : ε i j && π k <;>
    simpa [hb, PBWSupercommutator.signed, AddCommGroup.neg_neg] using eq

section Affine

open TensorPresentation
open AffineTranslation (Extended currentMatrix)

variable {K : Type} [Field K]

private def T : Square m n (Extended K m n) := ⟨currentMatrix⟩

private theorem T_manin : Manin (T (K := K) (m := m) (n := n)) :=
  AffineManinRelations.currentMatrix_manin

private theorem T_power (r : Nat) :
    ((T (K := K) (m := m) (n := n))^r).entry = SugawaraLeadingSymbol.matrixPower currentMatrix r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Semiring.pow_succ, ManinResolventSymmetry.pow_mul_comm]
    funext i j
    rw [entry_mul, ih]
    rfl

variable [IsCharP K 0] in
theorem affine_powers_manin (r : Nat) (i j k l : Index m n) :
    let A := SugawaraLeadingSymbol.matrixPower (currentMatrix (K := K))
    ((List.finRange (r+1)).map (fun a =>
      PBWSupercommutator.bracket (ε i j) (ε k l) (A a.val i j) (A (r-a.val) k l))).sum =
    sg (maninSign i j k)
      (((List.finRange (r+1)).map (fun a =>
        PBWSupercommutator.bracket (ε k j) (ε i l) (A a.val k j) (A (r-a.val) i l))).sum) := by
  have htwo : (1 : K)+1 ≠ 0 := by
    have hh := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at hh
    intro hz
    exact (by decide : ¬ (2 % 0 = 0)) (hh.mp hz)
  let half : Extended K m n := coeff (((1 : K)+1)⁻¹)
  have hd : half*(1+1)=1 := by
    change coeff (S := AffineTranslation.relations K m n) (((1 : K)+1)⁻¹) *
        (coeff (1 : K) + coeff (1 : K)) = coeff (1 : K)
    rw [← coeff_add, ← coeff_mul, CommSemiring.mul_comm, Field.mul_inv_cancel htwo]
  have hc : ∀ x : Extended K m n, half*x=x*half := coeff_central _ _
  have h := powers_manin (T (K := K)) T_manin half hd hc r i j k l
  simp only [T_power] at h
  exact h

end Affine

end ManinTwoCopies

#print axioms ManinTwoCopies.swap_square
#print axioms ManinTwoCopies.first_mul
#print axioms ManinTwoCopies.commutator_entry

#print axioms ManinTwoCopies.powers_manin
#print axioms ManinTwoCopies.affine_powers_manin
