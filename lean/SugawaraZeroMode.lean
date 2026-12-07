import CriticalAffineVacuum
import SugawaraLeadingSymbol

/-! Covariance of the ordinary column-signed matrix powers under an
affine zero mode. These identities apply to arbitrary powers, and
allow a diagonal translation term commuting with the zero mode. -/
namespace SugawaraZeroMode

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open CriticalAffineVacuum (bracket_sum_right)
open MatrixSuperalgebra (Matrix mMul mAdd sumAdd sumNeg sumZeros sumPoint)
open BerezinianReduction (diagonal identity)

variable {m n : Nat} {R : Type} [Ring R]

abbrev Index (m n : Nat) := Fin (m+n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev ep (i j : Index m n) := rootParity ((i,j) : Root m n)
local notation "sg" => PBWSupercommutator.signed

private theorem parity_path (i k j : Index m n) : xor (ep i k) (ep k j) = ep i j := by
  change xor (xor (p i) (p k)) (xor (p k) (p j)) = xor (p i) (p j)
  cases p i <;> cases p k <;> cases p j <;> rfl

private theorem signed_zero (b : Bool) : sg b (0 : R) = 0 := by
  cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_zero]

private theorem signed_add (b : Bool) (x y : R) : sg b (x+y) = sg b x + sg b y := by
  cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_add]

private theorem signed_sub (b : Bool) (x y : R) : sg b (x-y) = sg b x - sg b y := by
  cases b <;>
    simp [PBWSupercommutator.signed, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]

private theorem signed_mul_left (b : Bool) (x y : R) : sg b x * y = sg b (x*y) := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.neg_mul]

private theorem signed_mul_right (b : Bool) (x y : R) : x * sg b y = sg b (x*y) := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.mul_neg]

private theorem signed_comp (b p q : Bool) (x : R) :
    sg (b && p) (sg (b && q) x) = sg (b && xor p q) x := by
  cases b <;> cases p <;> cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]

private theorem mul_sub (x y z : R) : x*(y-z) = x*y-x*z := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

private theorem sub_mul (x y z : R) : (x-y)*z = x*z-y*z := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]

/-- Covariance with respect to the root `(u,v)`: both matrix indices
transform, and transformation of the column carries its Koszul sign. -/
def Covariant (X : R) (u v : Index m n) (A : Matrix m n R) : Prop :=
  ∀ i j, bracket (ep u v) (ep i j) X (A i j) =
    (if i=v then A u j else 0) - (if j=u then sg (ep u v && ep i v) (A i v) else 0)

private theorem local_product (X : R) (u v : Index m n) (A B : Matrix m n R)
    (hA : Covariant X u v A) (hB : Covariant X u v B) (i j k : Index m n) :
    bracket (ep u v) (ep i j) X (A i k * B k j) =
      ((if i=v then A u k * B k j else 0) -
        (if k=u then sg (ep u v && ep i v) (A i v * B u j) else 0)) +
      ((if k=v then sg (ep u v && ep i v) (A i v * B u j) else 0) -
        (if j=u then sg (ep u v && ep i v) (A i k * B k v) else 0)) := by
  rw [← parity_path i k j, PBWSupercommutator.bracket_product_right, hA i k, hB k j]
  rw [sub_mul, mul_sub, signed_sub (ep u v && ep i k) _ _]
  have first : (if i=v then A u k else 0)*B k j =
      (if i=v then A u k * B k j else 0) := by
    by_cases h : i=v <;> simp [h, Semiring.zero_mul]
  have second : (if k=u then sg (ep u v && ep i v) (A i v) else 0)*B k j =
      (if k=u then sg (ep u v && ep i v) (A i v * B u j) else 0) := by
    by_cases h : k=u <;> simp [h, signed_mul_left, Semiring.zero_mul]
  have third : sg (ep u v && ep i k) (A i k * (if k=v then B u j else 0)) =
      (if k=v then sg (ep u v && ep i v) (A i v * B u j) else 0) := by
    by_cases h : k=v <;> simp [h, Semiring.mul_zero, signed_zero]
  have fourth : sg (ep u v && ep i k) (A i k *
      (if j=u then sg (ep u v && ep k v) (B k v) else 0)) =
        (if j=u then sg (ep u v && ep i v) (A i k * B k v) else 0) := by
    by_cases h : j=u
    · simp only [h, ite_true, signed_mul_right, signed_comp, parity_path]
    · simp [h, Semiring.mul_zero, signed_zero]
  rw [first, second, third, fourth]

theorem sum_constIte {X : Type} (ls : List X) (h : Prop) [Decidable h] (f : X → R) :
    (ls.map (fun x => if h then f x else 0)).sum = if h then (ls.map f).sum else 0 := by
  by_cases hp : h <;> simp [hp, sumZeros]

theorem signed_sum {X : Type} (ls : List X) (b : Bool) (f : X → R) :
    (ls.map (fun i => sg b (f i))).sum = sg b (ls.map f).sum := by
  cases b <;> simp [PBWSupercommutator.signed, sumNeg]

theorem covariant_mul (X : R) (u v : Index m n) (A B : Matrix m n R)
    (hA : Covariant X u v A) (hB : Covariant X u v B) :
    Covariant X u v (mMul A B) := by
  intro i j
  unfold mMul
  rw [bracket_sum_right]
  have localEq := fun k : Index m n => local_product X u v A B hA hB i j k
  rw [List.map_congr_left (fun k _ => localEq k)]
  simp only [AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg, sum_constIte, signed_sum]
  rw [sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u),
    sumPoint _ v _ (List.nodup_finRange _) (List.mem_finRange v)]
  grind

theorem covariant_identity (X : R) (u v : Index m n) : Covariant X u v (identity : Matrix m n R) := by
  intro i j
  unfold identity diagonal
  have lhs : bracket (ep u v) (ep i j) X (if i=j then (1 : R) else 0) = 0 := by
    by_cases h : i=j
    · subst j
      simp only [eq_self, ite_true, show ep i i = false from Bool.xor_self _]
      exact PBWSupercommutator.bracket_one_right _ _
    · rw [ite_eq_right h]
      exact PBWSupercommutator.bracket_zero_right _ _ _
  rw [lhs]
  by_cases hi : i=v
  · subst i
    by_cases hj : j=u
    · subst j
      simp only [ite_true, eq_self, show ep v v = false from Bool.xor_self _,
        Bool.and_false]
      change (0 : R) = 1-1
      exact (AddCommGroup.sub_self _).symm
    · simp only [eq_self, ite_true, ite_eq_right hj, ite_eq_right (Ne.symm hj)]
      exact (AddCommGroup.sub_self _).symm
  · by_cases hj : j=u
    · subst j
      simp only [ite_eq_right hi, eq_self, ite_true, signed_zero]
      exact (AddCommGroup.sub_self _).symm
    · rw [ite_eq_right hi, ite_eq_right hj]
      exact (AddCommGroup.sub_self _).symm

theorem covariant_power (X : R) (u v : Index m n) (A : Matrix m n R)
    (hA : Covariant X u v A) (k : Nat) :
    Covariant X u v (SugawaraLeadingSymbol.matrixPower A k) := by
  induction k with
  | zero => exact covariant_identity X u v
  | succ k ih => exact covariant_mul X u v _ _ hA ih

/-- Supertrace of an even matrix in the same normalization as the
manuscript. The root formula uses ordinary matrix products. -/
def supertrace (A : Matrix m n R) : R :=
  ((List.finRange (m+n)).map (fun i => sg (p i) (A i i))).sum

private theorem bracket_signed_right (a b t : Bool) (x y : R) :
    bracket a b x (sg t y) = sg t (bracket a b x y) := by
  cases t
  · rfl
  · exact PBWSupercommutator.bracket_neg_right _ _ _ _

theorem supertrace_covariant_commutes (X : R) (u v : Index m n) (A : Matrix m n R)
    (hA : Covariant X u v A) : bracket (ep u v) false X (supertrace A) = 0 := by
  unfold supertrace
  rw [bracket_sum_right]
  have term (i : Index m n) :
      bracket (ep u v) false X (sg (p i) (A i i)) =
        (if i=v then sg (p v) (A u v) else 0) - (if i=u then sg (p v) (A u v) else 0) := by
    rw [bracket_signed_right]
    have en : ep i i = false := Bool.xor_self _
    rw [← en, hA, signed_sub]
    congr 1
    · by_cases hi : i=v <;> simp [hi, signed_zero]
    · by_cases hi : i=u
      · subst i
        simp only [ite_true, eq_self, Bool.and_self]
        change sg (p u) (sg (xor (p u) (p v)) (A u v)) = sg (p v) (A u v)
        cases p u <;> cases p v <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]
      · simp [hi, signed_zero]
  simp only [term, AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg]
  rw [sumPoint _ v _ (List.nodup_finRange _) (List.mem_finRange v),
    sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u), AddCommGroup.add_neg_cancel]

theorem covariant_add (X : R) (u v : Index m n) (A B : Matrix m n R)
    (hA : Covariant X u v A) (hB : Covariant X u v B) :
    Covariant X u v (mAdd A B) := by
  intro i j
  simp only [mAdd, PBWSupercommutator.bracket_add_right, hA i j, hB i j]
  by_cases hi : i=v <;> by_cases hj : j=u <;>
    simp [hi, hj, signed_add, AddCommGroup.sub_self] <;> grind

theorem covariant_scalar_diagonal (X t : R) (u v : Index m n)
    (h : bracket (ep u v) false X t = 0) :
    Covariant X u v (diagonal fun _ => t) := by
  intro i j
  unfold diagonal
  have lhs : bracket (ep u v) (ep i j) X (if i=j then t else 0) = 0 := by
    by_cases h' : i=j
    · subst j
      simp only [eq_self, ite_true, show ep i i = false from Bool.xor_self _, h]
    · simp [h', PBWSupercommutator.bracket_zero_right]
  rw [lhs]
  by_cases hi : i=v
  · subst i
    by_cases hj : j=u
    · subst j
      simp only [eq_self, ite_true, show ep v v = false from Bool.xor_self _, Bool.and_false]
      change (0 : R) = t-t
      exact (AddCommGroup.sub_self _).symm
    · simp [hj, Ne.symm hj, AddCommGroup.sub_self]
  · by_cases hj : j=u
    · subst j
      simp [hi, signed_zero, AddCommGroup.sub_self]
    · simp [hi, hj, AddCommGroup.sub_self]

section Affine

open CriticalAffineVacuum (Affine current bracket_current_expanded)
attribute [local instance] Ring.intCast

variable {K : Type} [CommRing K]

/-- Matrix of mode `s` in the column-sign convention. -/
def modeMatrix (s : Int) : Matrix m n (Affine K m n) :=
  fun i j => sg (p j) (current (i,j) s)

theorem covariant_modeMatrix (u v : Index m n) (s : Int) :
    Covariant (current (K := K) (u,v) 0) u v (modeMatrix s) := by
  intro i j
  simp only [modeMatrix, bracket_signed_right, bracket_current_expanded]
  have zero : CriticalAffineVacuum.cocycle K (((u,v),0) : CriticalAffineVacuum.Mode m n) ((i,j),s) = 0 := by
    unfold CriticalAffineVacuum.cocycle
    split <;> simp [Ring.intCast_zero, Semiring.zero_mul]
  rw [zero, coeff_zero, AddCommMonoid.add_zero, signed_sub, Int.zero_add]
  congr 1
  · by_cases h : i=v <;> simp [h, signed_zero]
  · by_cases h : j=u
    · subst j
      simp only [ite_true, eq_self]
      change sg (p u) (sg (xor (p u) (p v) && xor (p i) (p u)) (current (i,v) s)) =
        sg (xor (p u) (p v) && xor (p i) (p v)) (sg (p v) (current (i,v) s))
      cases p u <;> cases p v <;> cases p i <;>
        simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]
    · simp [h, signed_zero]

/-- Every trace power of the negative mode is invariant under the
zero-mode action on the actual critical affine presentation. -/
theorem affine_zero_mode_commutes (u v : Index m n) (s : Int) (k : Nat) :
    bracket (ep u v) false (current (K := K) (u,v) 0)
      (supertrace (SugawaraLeadingSymbol.matrixPower (modeMatrix s) k)) = 0 :=
  supertrace_covariant_commutes _ _ _ _
    (covariant_power _ _ _ _ (covariant_modeMatrix u v s) k)

end Affine

end SugawaraZeroMode

#print axioms SugawaraZeroMode.covariant_power
#print axioms SugawaraZeroMode.supertrace_covariant_commutes

#print axioms SugawaraZeroMode.covariant_scalar_diagonal
#print axioms SugawaraZeroMode.affine_zero_mode_commutes
