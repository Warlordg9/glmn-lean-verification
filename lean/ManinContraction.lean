import ManinTwoCopies
import ModeOneCurrent

/-! A contraction of the summed Manin exchange identity at a fixed
diagonal matrix unit. The commutator term records noncyclicity of trace. -/
namespace ManinContraction

open Lean.Grind
open AffineManinRelations (Index entryParity coordinateParity maninSign)
open OrdinaryMatrixRing (Square entry_mul)
open MatrixSuperalgebra (mMul sumAdd sumNeg sumZeros)
open SugawaraZeroMode (supertrace signed_sum)
open ModeOneCurrent (signed_sub signed_signed bracket_signed_right)
open PBWSupercommutator (bracket)
attribute [local instance] Semiring.natCast

variable {m n : Nat} {R : Type} [Ring R]
local notation "p" => coordinateParity
local notation "ε" => entryParity
local notation "sg" => PBWSupercommutator.signed
local notation "I" => Index m n
local notation "ids" => List.finRange (m+n)

/-- The supertrace of `A e_ii B`, written entrywise. -/
def diagonalInsertion (i : I) (A B : Square m n R) : R :=
  ((ids).map (fun j => sg (p j) (A.entry j i*B.entry i j))).sum

/-- The diagonal insertion is the literal supertrace of the indicated
matrix product, without exchanging any noncommuting entries. -/
theorem diagonalInsertion_eq_supertrace (i : I) (A B : Square m n R) :
    diagonalInsertion i A B = supertrace
      ((A*⟨MatrixSuperalgebra.matrixUnit i i⟩*B).entry) := by
  let E : Square m n R := ⟨MatrixSuperalgebra.matrixUnit i i⟩
  have get (u v : I) : (A*E).entry u v = if v=i then A.entry u i else 0 := by
    rw [entry_mul]
    unfold mMul
    have point (j : I) : A.entry u j * E.entry j v =
        if j=i then (if v=i then A.entry u i else 0) else 0 := by
      change A.entry u j*MatrixSuperalgebra.matrixUnit i i j v = _
      by_cases hj : j=i
      · subst j
        by_cases hv : v=i
        · subst v
          simp [MatrixSuperalgebra.matrixUnit,Semiring.mul_one]
        · simp [MatrixSuperalgebra.matrixUnit,hv,Ne.symm hv,Semiring.mul_zero]
      · simp [MatrixSuperalgebra.matrixUnit,hj,Ne.symm hj,Semiring.mul_zero]
    rw [List.map_congr_left (fun j _ => point j),
      MatrixSuperalgebra.sumPoint _ i _ (List.nodup_finRange _) (List.mem_finRange _)]
  have getProduct (u : I) : (A*E*B).entry u u = A.entry u i*B.entry i u := by
    rw [entry_mul]
    unfold mMul
    have point (j : I) : (A*E).entry u j*B.entry j u = if j=i then A.entry u i*B.entry i u else 0 := by
      by_cases h : j=i
      · subst j
        simp [get]
      · simp [get,h,Semiring.zero_mul]
    rw [List.map_congr_left (fun j _ => point j),
      MatrixSuperalgebra.sumPoint _ i _ (List.nodup_finRange _) (List.mem_finRange _)]
  change diagonalInsertion i A B = supertrace ((A*E*B).entry)
  unfold diagonalInsertion supertrace
  simp only [getProduct]

private theorem sum_swap {α β R : Type} [Ring R] (ls : List α) (ms : List β) (f : α → β → R) :
    (ls.map (fun i => (ms.map (f i)).sum)).sum =
      (ms.map (fun j => (ls.map (fun i => f i j)).sum)).sum := by
  induction ls with
  | nil => simp only [List.map_nil,List.sum_nil,sumZeros]
  | cons i ls ih => simp only [List.map_cons,List.sum_cons,ih,sumAdd]

private theorem flags (i j : I) : xor (p j) (ε j i && ε i j)=p i := by
  change xor (p j) (xor (p j) (p i) && xor (p i) (p j))=p i
  cases p i <;> cases p j <;> rfl

private theorem flag_manin (i j : I) : maninSign j i i=p i := by
  unfold maninSign
  cases p i <;> cases p j <;> rfl

private theorem insertion_split (i : I) (A B : Square m n R) :
    diagonalInsertion i A B-sg (p i) ((B*A).entry i i) =
      ((ids).map (fun j => sg (p j) (bracket (ε j i) (ε i j) (A.entry j i) (B.entry i j)))).sum := by
  unfold diagonalInsertion
  rw [entry_mul]
  unfold mMul
  rw [← signed_sum]
  have t (j : I) : sg (p j) (bracket (ε j i) (ε i j) (A.entry j i) (B.entry i j)) =
      sg (p j) (A.entry j i*B.entry i j)-sg (p i) (B.entry i j*A.entry j i) := by
    unfold bracket
    rw [signed_sub,signed_signed,flags]
  simp only [t,AddCommGroup.sub_eq_add_neg,sumAdd,sumNeg]

/-- Diagonal contraction of the power-summed Manin identity. -/
theorem diagonal_flip_sum (M : Square m n R) (h : ManinTwoCopies.Manin M) (half : R)
    (hd : half*(1+1)=1) (hc : ∀ x : R, half*x=x*half) (r : Nat) (i : I) :
    ((List.finRange (r+1)).map (fun a =>
      diagonalInsertion i (M^a.val) (M^(r-a.val))-sg (p i) ((M^r).entry i i))).sum =
    ((List.finRange (r+1)).map (fun a =>
      sg (p i) (bracket false false ((M^a.val).entry i i) (supertrace ((M^(r-a.val)).entry))))).sum := by
  let ls := List.finRange (r+1)
  have step (a : Fin (r+1)) :
      diagonalInsertion i (M^a.val) (M^(r-a.val))-sg (p i) ((M^r).entry i i) =
      ((ids).map (fun j => sg (p j)
        (bracket (ε j i) (ε i j) ((M^a.val).entry j i) ((M^(r-a.val)).entry i j)))).sum := by
    have hp : (r-a.val)+a.val=r := by have := a.isLt; omega
    have e := insertion_split i (M^a.val) (M^(r-a.val))
    rwa [← Semiring.pow_add,hp] at e
  rw [List.map_congr_left (fun a _ => step a),sum_swap]
  simp only [signed_sum]
  have flip (j : I) :
      sg (p j) ((ls.map (fun a => bracket (ε j i) (ε i j) ((M^a.val).entry j i) ((M^(r-a.val)).entry i j))).sum) =
      sg (p i) (sg (p j) ((ls.map (fun a => bracket false false ((M^a.val).entry i i) ((M^(r-a.val)).entry j j))).sum)) := by
    have hm := ManinTwoCopies.powers_manin M h half hd hc r j i i j
    rw [flag_manin,show ε i i=false from Bool.xor_self _,show ε j j=false from Bool.xor_self _] at hm
    rw [hm,signed_signed,signed_signed,Bool.xor_comm (p j) (p i)]
  rw [List.map_congr_left (fun j _ => flip j)]
  dsimp only [ls]
  simp only [← signed_sum,← sum_swap (List.finRange (r+1)) ids]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold supertrace
  rw [CriticalAffineVacuum.bracket_sum_right]
  simp only [bracket_signed_right,signed_sum]

end ManinContraction

#print axioms ManinContraction.diagonal_flip_sum
