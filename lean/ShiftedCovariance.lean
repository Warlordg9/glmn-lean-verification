import OrdinaryMatrixRing
import SugawaraZeroMode
import ModeOneCurrent

/-!
For a column-signed even matrix, covariance under one root is
a twisted inner derivation. Subtracting the numerical root action
gives a derivation whose defect at diagonal shift is a single matrix unit.
-/
namespace ShiftedCovariance

open Lean.Grind
open TensorPresentation (rootParity Root)
open PBWSupercommutator (bracket)
open OrdinaryMatrixRing
open MatrixSuperalgebra (mMul sumPoint sumZeros rightSum)
open BerezinianReduction (diagonal)
open SugawaraZeroMode (Covariant signed_sum)
open ModeOneCurrent (signed_sub signed_zero bracket_signed_right signed_mul_left signed_mul_right)

attribute [local instance] Semiring.npow

variable {m n : Nat} {R : Type} [Ring R]
local notation "I" => Fin (m+n)
local notation "𝕄" => Square m n R
local notation "sg" => PBWSupercommutator.signed
private abbrev ep (a b : I) := rootParity ((a,b) : Root m n)
private abbrev p (a : I) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) a

def signTwist (bit : Bool) (A : 𝕄) : 𝕄 :=
  ⟨fun i j => sg (bit && ep i j) (A.entry i j)⟩

@[simp] theorem twist_entry (bit : Bool) (A : 𝕄) (i j : I) :
    (signTwist bit A).entry i j = sg (bit && ep i j) (A.entry i j) := rfl

theorem twist_one (bit : Bool) : signTwist bit (1 : 𝕄) = 1 := by
  ext i j
  rw [twist_entry,entry_one]
  by_cases same : i=j
  · subst j
    simp [rootParity,PBWSupercommutator.signed]
  · simp [same,PBWSupercommutator.signed,AddCommGroup.neg_zero]

theorem twist_add (bit : Bool) (A B : 𝕄) :
    signTwist bit (A+B) = signTwist bit A+signTwist bit B := by
  ext i j
  simp only [twist_entry,entry_add]
  cases bit && ep i j <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_add]

theorem twist_mul (bit : Bool) (A B : 𝕄) :
    signTwist bit (A*B) = signTwist bit A*signTwist bit B := by
  ext i j
  simp only [twist_entry,entry_mul,mMul]
  rw [← signed_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have sgProduct (a b : Bool) (x y : R) : sg a x*sg b y = sg (xor a b) (x*y) :=
    (SuperTensorTrace.sign_product a b x y).symm.trans (SuperTensorTrace.sign_composition a b _)
  rw [sgProduct]
  congr 1
  simp only [ep,rootParity]
  generalize MatrixSuperalgebra.coordinateParity (m := m) (n := n) i = u
  generalize MatrixSuperalgebra.coordinateParity (m := m) (n := n) j = v
  generalize MatrixSuperalgebra.coordinateParity (m := m) (n := n) k = w
  cases bit <;> cases u <;> cases v <;> cases w <;> rfl

def matrixUnit (u v : I) (c : R) : 𝕄 :=
  ⟨fun i j => if i=u ∧ j=v then c else 0⟩

theorem unit_left (u v : I) (c : R) (A : 𝕄) (i j : I) :
    (matrixUnit u v c*A).entry i j = if i=u then c*A.entry v j else 0 := by
  unfold matrixUnit
  rw [entry_mul]
  unfold mMul
  by_cases h : i=u
  · simp only [h,true_and,ite_true]
    have eq (k : I) :
        (if k=v then c else 0)*A.entry k j = if k=v then c*A.entry v j else 0 := by
      by_cases same : k=v <;> simp [same,Semiring.zero_mul]
    simp only [eq]
    exact sumPoint _ v _ (List.nodup_finRange _) (List.mem_finRange v)
  · simp [h,Semiring.zero_mul,sumZeros]

theorem unit_right (u v : I) (c : R) (A : 𝕄) (i j : I) :
    (A*matrixUnit u v c).entry i j = if j=v then A.entry i u*c else 0 := by
  unfold matrixUnit
  rw [entry_mul]
  unfold mMul
  by_cases h : j=v
  · simp only [h,and_true,ite_true]
    have eq (k : I) :
        A.entry i k*(if k=u then c else 0) = if k=u then A.entry i u*c else 0 := by
      by_cases same : k=u <;> simp [same,Semiring.mul_zero]
    simp only [eq]
    exact sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u)
  · simp [h,Semiring.mul_zero,sumZeros]

private def actingMatrix (x : R) (u v : I) : 𝕄 :=
  scalar x - matrixUnit v u 1

/-- Adjoint root action minus the numerical covariance action. -/
def defect (x : R) (u v : I) (Y : 𝕄) : 𝕄 :=
  actingMatrix x u v*Y - signTwist (ep u v) Y*actingMatrix x u v

private theorem mul_sub {A : Type} [Ring A] (a b c : A) : a*(b-c)=a*b-a*c := by
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]

private theorem sub_mul {A : Type} [Ring A] (a b c : A) : (a-b)*c=a*c-b*c := by
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]

theorem defect_entry (x : R) (u v : I) (Y : 𝕄) (a b : I) :
    (defect x u v Y).entry a b =
      bracket (ep u v) (ep a b) x (Y.entry a b) -
        ((if a=v then Y.entry u b else 0) -
          if b=u then sg (ep u v && ep a v) (Y.entry a v) else 0) := by
  unfold defect actingMatrix bracket
  rw [sub_mul,mul_sub,entry_sub,entry_sub,entry_sub,scalar_left,scalar_right,unit_left,unit_right]
  simp only [Semiring.one_mul,Semiring.mul_one,twist_entry]
  have pull (p : Bool) (a b : R) : sg p a*b = sg p (a*b) := by
    cases p <;> simp [PBWSupercommutator.signed,Ring.neg_mul]
  rw [pull]
  have group_change (q w y z : R) : (q-w)-(y-z) = (q-y)-(w-z) := by grind
  exact group_change _ _ _ _

theorem defect_one (x : R) (u v : I) : defect x u v (1 : 𝕄) = 0 := by
  rw [defect,twist_one,Semiring.mul_one,Semiring.one_mul,AddCommGroup.sub_self]

theorem defect_add (x : R) (u v : I) (A B : 𝕄) :
    defect x u v (A+B) = defect x u v A+defect x u v B := by
  simp only [defect,twist_add,Semiring.left_distrib,Semiring.right_distrib]
  grind

theorem defect_mul (x : R) (u v : I) (A B : 𝕄) :
    defect x u v (A*B) = defect x u v A*B + signTwist (ep u v) A * defect x u v B := by
  simp only [defect,twist_mul,sub_mul,mul_sub,Semiring.mul_assoc]
  grind

theorem defect_of_covariant (x : R) (u v : I) (A : 𝕄) (cov : Covariant x u v A.entry) :
    defect x u v A = 0 := by
  ext a b
  rw [defect_entry,cov a b,AddCommGroup.sub_self,entry_zero]

theorem defect_diagonal (x : R) (u v : I) (mu : I → R)
    (commute : ∀ i, x*mu i=mu i*x) :
    defect x u v (⟨diagonal mu⟩ : 𝕄) = matrixUnit v u (mu v-mu u) := by
  ext a b
  rw [defect_entry]
  have bc : bracket (ep u v) (ep a b) x (diagonal mu a b) = 0 := by
    by_cases h : a=b
    · subst b
      have even : ep a a=false := Bool.xor_self _
      simp [diagonal,even,bracket,PBWSupercommutator.signed,commute a,AddCommGroup.sub_self]
    · simp [diagonal,h,PBWSupercommutator.bracket_zero_right]
  rw [bc]
  by_cases h : a=v <;> by_cases q : b=u
  · subst a
    subst b
    have epv : ep v v = false := Bool.xor_self _
    simp [matrixUnit,diagonal,epv,PBWSupercommutator.signed,AddCommGroup.sub_eq_add_neg,
      AddCommGroup.neg_add,AddCommGroup.neg_neg,AddCommMonoid.add_comm,AddCommMonoid.add_zero]
  · subst a
    simp [matrixUnit,diagonal,q,Ne.symm q,AddCommGroup.sub_self]
  · subst b
    simp [matrixUnit,diagonal,h,AddCommGroup.sub_self,PBWSupercommutator.signed,AddCommGroup.neg_zero]
  · simp [matrixUnit,h,q,AddCommGroup.sub_self]

theorem shifted_matrix_defect (x : R) (u v : I) (A : 𝕄) (mu : I → R)
    (cov : Covariant x u v A.entry) (commute : ∀ i, x*mu i=mu i*x) :
    defect x u v (A+⟨diagonal mu⟩) = matrixUnit v u (mu v-mu u) := by
  rw [defect_add,defect_of_covariant x u v A cov,AddCommMonoid.zero_add,
    defect_diagonal x u v mu commute]

theorem covariant_column (E : I → I → R) (relations : CanonicalTensor.MatrixUnitRelations E)
    (u v : I) :
    Covariant (E u v) u v (fun a b => sg (p b) (E a b)) := by
  intro a b
  rw [bracket_signed_right]
  have rel : bracket (ep u v) (ep a b) (E u v) (E a b) =
      (if a=v then E u b else 0) - sg (ep u v && ep a b) (if b=u then E a v else 0) := by
    change (E u v * E a b-sg (ep u v && ep a b) (E a b*E u v)) = _
    have eq := relations u v a b
    change (E u v * E a b-sg (ep u v && ep a b) (E a b*E u v)) =
      (if v=a then E u b else 0) - sg (ep u v && ep a b) (if b=u then E a v else 0) at eq
    by_cases h : a=v
    · subst a
      exact eq
    · simpa only [h,Ne.symm h,ite_false] using eq
  rw [rel,signed_sub]
  congr 1
  · by_cases h : a=v <;> simp [h,signed_zero]
  · by_cases h : b=u
    · subst b
      simp only [eq_self,ite_true]
      change sg (p u) (sg (xor (p u) (p v) && xor (p a) (p u)) (E a v)) =
        sg (xor (p u) (p v) && xor (p a) (p v)) (sg (p v) (E a v))
      cases p u <;> cases p v <;> cases p a <;>
        simp [PBWSupercommutator.signed,AddCommGroup.neg_neg]
    · simp [h,signed_zero]

theorem covariant_scaled (x c : R) (u v : I) (A : 𝕄)
    (commute : x*c=c*x) (cov : Covariant x u v A.entry) :
    Covariant x u v (scalar c*A).entry := by
  intro a b
  simp only [scalar_left]
  have step := PBWSupercommutator.bracket_product_right (ep u v) false (ep a b)
    x c (A.entry a b)
  have zero : bracket (ep u v) false x c = 0 := by
    unfold bracket
    simp [PBWSupercommutator.signed,commute,AddCommGroup.sub_self]
  simp only [Bool.false_xor,Bool.and_false,PBWSupercommutator.signed,
    Bool.false_eq_true,ite_false,zero,Semiring.zero_mul,AddCommMonoid.zero_add] at step
  rw [step,cov a b,mul_sub]
  by_cases h : a=v <;> by_cases q : b=u <;> simp [h,q,Semiring.mul_zero,signed_mul_right]

private theorem sum_append {A : Type} [Ring A] (l r : List A) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a l ih =>
    simp only [List.cons_append,List.sum_cons,ih,AddCommMonoid.add_assoc]

/-- The defect of a k-th power is the sum of all single insertions
of the matrix defect, with the appropriate sign on the prefix. -/
theorem defect_power (x : R) (u v : I) (A : 𝕄) (k : Nat) :
    defect x u v (A^k) =
      ((List.finRange k).map fun l =>
        signTwist (ep u v) (A^l.val) * defect x u v A * A^(k-1-l.val)).sum := by
  induction k with
  | zero => rw [Semiring.pow_zero,defect_one,List.finRange_zero]; rfl
  | succ k ih =>
    rw [show A^(k+1)=A^k*A by exact Semiring.pow_succ A k,defect_mul,ih,
      List.finRange_succ_last,List.map_append,List.map_map]
    have h (l : Fin k) :
        signTwist (ep u v) (A^l.castSucc.val)*defect x u v A*A^(k+1-1-l.castSucc.val) =
          (signTwist (ep u v) (A^l.val)*defect x u v A*A^(k-1-l.val))*A := by
      have len : k+1-1-l.castSucc.val=(k-1-l.val)+1 := by
        simp only [Fin.val_castSucc]
        have := l.isLt
        omega
      rw [len,Semiring.pow_succ,← Semiring.mul_assoc,Fin.val_castSucc]
    simp only [Function.comp_def,h]
    have tail : signTwist (ep u v) (A^(Fin.last k).val)*defect x u v A*
        A^(k+1-1-(Fin.last k).val) = signTwist (ep u v) (A^k)*defect x u v A := by
      simp only [Fin.val_last,Nat.add_sub_cancel,Nat.sub_self,Semiring.pow_zero,Semiring.mul_one]
    rw [List.map_cons,List.map_nil,sum_append,List.sum_cons,List.sum_nil,tail,AddCommMonoid.add_zero,
      rightSum]

private theorem unit_insertion (u v : I) (c : R) (A B : 𝕄) (a b : I) :
    (A*matrixUnit v u c*B).entry a b = A.entry a v*c*B.entry u b := by
  rw [entry_mul]
  unfold mMul
  simp only [unit_right]
  have push (j : I) :
      (if j=u then A.entry a v*c else 0)*B.entry j b =
        if j=u then A.entry a v*c*B.entry u b else 0 := by
    by_cases h : j=u <;> simp [h,Semiring.zero_mul]
  simp only [push]
  exact sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u)

private theorem sum_entry (xs : List 𝕄) (a b : I) :
    xs.sum.entry a b = (xs.map (fun Y => Y.entry a b)).sum := by
  induction xs with
  | nil => exact entry_zero a b
  | cons Y xs ih => simp only [List.sum_cons,List.map_cons,entry_add,ih]

theorem defect_power_entry (x : R) (u v : I) (M : 𝕄) (c : R)
    (seed : defect x u v M = matrixUnit v u c) (central : ∀ a : R, c*a=a*c)
    (k : Nat) (a b : I) :
    (defect x u v (M^k)).entry a b =
      c*((List.finRange k).map (fun l =>
        sg (ep u v && ep a v) ((M^l.val).entry a v*(M^(k-1-l.val)).entry u b))).sum := by
  rw [defect_power,seed,sum_entry,List.map_map,← MatrixSuperalgebra.leftSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_def,unit_insertion,twist_entry]
  rw [← central _,Semiring.mul_assoc]
  have pull (p : Bool) (x y : R) : sg p x*y=sg p (x*y) := by
    cases p <;> simp [PBWSupercommutator.signed,Ring.neg_mul]
  rw [pull]

/-- In the transposed entry the sign on the prefix disappears. -/
theorem opposite_bracket_power (x : R) (u v : I) (M : 𝕄) (c : R)
    (seed : defect x u v M = matrixUnit v u c) (central : ∀ a : R, c*a=a*c)
    (k : Nat) :
    bracket (ep u v) (ep v u) x ((M^k).entry v u) =
      ((M^k).entry u u-(M^k).entry v v) +
        c*((List.finRange k).map (fun l =>
          (M^l.val).entry v v*(M^(k-1-l.val)).entry u u)).sum := by
  have eq := defect_power_entry x u v M c seed central k v u
  have parity : ep v v = false := Bool.xor_self _
  rw [defect_entry] at eq
  simp only [eq_self,ite_true,parity,Bool.and_false,PBWSupercommutator.signed,
    Bool.false_eq_true,ite_false] at eq
  have plus := congrArg (fun r : R => r+((M^k).entry u u-(M^k).entry v v)) eq
  rw [AddCommGroup.sub_add_cancel, AddCommMonoid.add_comm
    (c*((List.finRange k).map (fun l =>
      (M^l.val).entry v v*(M^(k-1-l.val)).entry u u)).sum)] at plus
  exact plus

end ShiftedCovariance

#print axioms ShiftedCovariance.defect_entry
#print axioms ShiftedCovariance.shifted_matrix_defect
#print axioms ShiftedCovariance.covariant_column
#print axioms ShiftedCovariance.defect_power
#print axioms ShiftedCovariance.defect_power_entry
#print axioms ShiftedCovariance.opposite_bracket_power
