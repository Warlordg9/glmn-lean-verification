import SugawaraLeadingSymbol

/-! First variation of ordinary scalar matrix powers and their
supertrace on the block-diagonal even locus. -/
namespace ScalarSupertraceVariation

open Lean.Grind
open MatrixSuperalgebra (Matrix mAdd mMul mMul_assoc add_mMul coordinateParity
  sumAdd sumZeros leftSum rightSum)
open BerezinianReduction (identity diagonal_mul_entry mul_diagonal_entry)
open SugawaraLeadingSymbol (matrixPower)

attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)
private abbrev p (i : I) := coordinateParity (m := m) (n := n) i

def Even (A : Matrix m n K) : Prop := ∀ i j : I, p i≠p j → A i j=0

def trace (A : Matrix m n K) : K :=
  ((List.finRange (m+n)).map (fun i => (PBWSupercommutator.signed (p i) (1 : K))*A i i)).sum

def variation (A V : Matrix m n K) : Nat → Matrix m n K
  | 0 => fun _ _ => 0
  | k+1 => mAdd (mMul V (matrixPower A k)) (mMul A (variation A V k))

theorem matrix_add_right (x y z : Matrix m n K) :
    mMul x (mAdd y z) = mAdd (mMul x y) (mMul x z) := by
  funext i j
  simp only [mMul,mAdd,Semiring.left_distrib,sumAdd]

theorem identity_left (A : Matrix m n K) : mMul identity A=A := by
  funext i j
  simp [identity,diagonal_mul_entry,Semiring.one_mul]

theorem identity_right (A : Matrix m n K) : mMul A identity=A := by
  funext i j
  simp [identity,mul_diagonal_entry,Semiring.mul_one]

theorem matrix_zero_right (A : Matrix m n K) : mMul A (fun _ _ => 0)=(fun _ _ => 0) := by
  funext i j
  simp only [mMul,Semiring.mul_zero,sumZeros]

theorem power_add (A : Matrix m n K) (r s : Nat) :
    mMul (matrixPower A r) (matrixPower A s)=matrixPower A (r+s) := by
  induction r with
  | zero =>
    change mMul identity (matrixPower A s)=matrixPower A (0+s)
    rw [identity_left,Nat.zero_add]
  | succ r ih =>
    change mMul (mMul A (matrixPower A r)) (matrixPower A s)=matrixPower A (r+1+s)
    rw [mMul_assoc,ih,show r+1+s=(r+s)+1 by omega]
    rfl

theorem power_right_succ (A : Matrix m n K) (r : Nat) :
    mMul (matrixPower A r) A=matrixPower A (r+1) := by
  have one : matrixPower A 1=A := identity_right A
  exact (congrArg (mMul (matrixPower A r)) one.symm).trans (power_add A r 1)

theorem even_mul {A B : Matrix m n K} (ha : Even A) (hb : Even B) : Even (mMul A B) := by
  intro i j h
  unfold mMul
  rw [List.map_congr_left (g := fun _ => (0 : K))]
  · exact sumZeros _
  · intro l _
    by_cases q : p i=p l
    · have r : p l≠p j := fun r => h (q.trans r)
      rw [hb l j r,Semiring.mul_zero]
    · rw [ha i l q,Semiring.zero_mul]

theorem even_power {A : Matrix m n K} (h : Even A) (k : Nat) :
    Even (matrixPower A k) := by
  induction k with
  | zero =>
    intro i j neq
    have ne : i≠j := fun e => neq (congrArg p e)
    simp [matrixPower,identity,BerezinianReduction.diagonal,ne]
  | succ k ih => exact even_mul h ih

theorem trace_add (A B : Matrix m n K) : trace (mAdd A B)=trace A+trace B := by
  simp only [trace,mAdd,Semiring.left_distrib,sumAdd]

private theorem sum_swap {J L : Type} (js : List J) (ls : List L) (f : J → L → K) :
    (js.map (fun j => (ls.map (f j)).sum)).sum =
      (ls.map (fun l => (js.map (fun j => f j l)).sum)).sum := by
  induction js with
  | nil => simp only [List.map_nil,List.sum_nil,sumZeros]
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,ih,sumAdd]

/-- At least one even matrix suffices for supertrace cyclicity over
the scalar field. -/
theorem trace_cyclic {A : Matrix m n K} (even : Even A) (B : Matrix m n K) :
    trace (mMul A B)=trace (mMul B A) := by
  unfold trace mMul
  simp only [← leftSum]
  rw [sum_swap (List.finRange (m+n)) (List.finRange (m+n))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases q : p i=p j
  · rw [q,CommSemiring.mul_comm (A i j)]
  · rw [even i j q,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_zero,Semiring.mul_zero]

/-- The supertrace of the first variation has the usual power factor,
even when the variation matrix is supported off the even locus. -/
theorem trace_power_variation (A V : Matrix m n K) (even : Even A) (k r : Nat) :
    trace (mMul (matrixPower A r) (variation A V (k+1))) =
      ((k+1 : Nat) : K)*trace (mMul (matrixPower A (r+k)) V) := by
  induction k generalizing r with
  | zero =>
    change trace (mMul (matrixPower A r) (mAdd (mMul V identity)
      (mMul A (fun _ _ => 0)))) = _
    rw [identity_right,matrix_zero_right]
    have zero_add : mAdd V (fun _ _ => 0)=V := by
      funext i j
      exact AddCommMonoid.add_zero _
    rw [zero_add,Nat.add_zero,Semiring.natCast_one,Semiring.one_mul]
    rfl
  | succ k ih =>
    change trace (mMul (matrixPower A r) (mAdd (mMul V (matrixPower A (k+1)))
      (mMul A (variation A V (k+1))))) = _
    rw [matrix_add_right,trace_add,← mMul_assoc _ V _,← mMul_assoc _ A _,power_right_succ,ih (r+1)]
    rw [← trace_cyclic (even_power even (k+1)) (mMul (matrixPower A r) V),← mMul_assoc,
      power_add]
    have r₁ : k+1+r = r+(k+1) := by omega
    have r₂ : r+1+k = r+(k+1) := by omega
    rw [r₁,r₂,Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul,AddCommMonoid.add_comm]
    simp only [Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul]

theorem trace_variation (A V : Matrix m n K) (even : Even A) (k : Nat) :
    trace (variation A V (k+1)) =
      ((k+1 : Nat) : K)*trace (mMul (matrixPower A k) V) := by
  have h := trace_power_variation A V even k 0
  change trace (mMul identity (variation A V (k+1))) = _ at h
  rwa [identity_left,Nat.zero_add] at h

end ScalarSupertraceVariation

#print axioms ScalarSupertraceVariation.trace_variation
