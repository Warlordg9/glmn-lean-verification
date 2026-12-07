import ManinContraction
import MatrixPowerCommutator

/-! The exact trace cancellation in a Manin Lax equation with one
numerical diagonal insertion. The coefficient ring may be noncommutative. -/
namespace ManinLaxTrace

open Lean.Grind
open AffineManinRelations (Index coordinateParity)
open OrdinaryMatrixRing (Square scalar entry_add entry_mul entry_sub scalar_left scalar_right)
open MatrixPowerCommutator (comm comm_add comm_mul)
open SugawaraZeroMode (supertrace signed_sum)
open ModeOneCurrent (signed_sub)
open MatrixSuperalgebra (Matrix sumPoint sumNeg sumAdd leftSum)
open ManinContraction (diagonalInsertion diagonalInsertion_eq_supertrace diagonal_flip_sum)

variable {R : Type} [Ring R] {m n : Nat}
local notation "I" => Index m n
local notation "S" => Square m n R
local notation "p" => coordinateParity
local notation "sg" => PBWSupercommutator.signed

/-- The supertrace of an ordinary square wrapper. -/
def tr (A : S) : R := supertrace A.entry

/-- The ordinary diagonal matrix unit for the selected coordinate. -/
def diagonalUnit (i : I) : S := ⟨MatrixSuperalgebra.matrixUnit i i⟩

/-- Wrapper powers and the recursive entrywise powers coincide. -/
theorem power_entry (M : S) (k : Nat) : (M^k).entry=SugawaraLeadingSymbol.matrixPower M.entry k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Semiring.pow_succ,ManinResolventSymmetry.pow_mul_comm]
    funext i j
    rw [entry_mul,ih]
    rfl

private theorem comm_add_left {A : Type} [Ring A] (x y z : A) :
    comm (x+y) z=comm x z+comm y z :=
  PBWSupercommutator.bracket_add_left false false _ _ _

private theorem comm_sub_left {A : Type} [Ring A] (x y z : A) :
    comm (x-y) z=comm x z-comm y z :=
  PBWSupercommutator.bracket_sub_left false false _ _ _

/-- Finite commutator expansion with every split of the power exactly once. -/
theorem comm_pow_succ {A : Type} [Ring A] (x M : A) (r : Nat) :
    comm x (M^(r+1)) =
      ((List.finRange (r+1)).map (fun a => M^a.val*comm x M*M^(r-a.val))).sum := by
  induction r with
  | zero =>
    rw [List.finRange_succ,List.finRange_zero]
    simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,Fin.val_zero,Nat.sub_zero,
      Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one,AddCommMonoid.add_zero]
    unfold comm QuantumDefect.bracket
    rw [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  | succ r ih =>
    rw [Semiring.pow_succ,ManinResolventSymmetry.pow_mul_comm,comm_mul,ih,List.finRange_succ (n := r+1)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,Fin.val_zero,
      Nat.sub_zero,Semiring.pow_zero,Semiring.one_mul,← leftSum]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have he : r+1-(a.val+1)=r-a.val := by omega
    change M*(M^a.val*comm x M*M^(r-a.val))=M^(a.val+1)*comm x M*M^(r+1-(a.val+1))
    rw [he,Semiring.pow_succ,ManinResolventSymmetry.pow_mul_comm]
    simp only [Semiring.mul_assoc]

private theorem tr_add (A B : S) : tr (A+B)=tr A+tr B :=
  MatrixPowerCommutator.trace_entries_add A.entry B.entry

private theorem tr_sub (A B : S) : tr (A-B)=tr A-tr B := by
  unfold tr
  have he : (A-B).entry = fun i j => A.entry i j-B.entry i j := funext fun i => funext (entry_sub A B i)
  rw [he,MatrixPowerCommutator.trace_entries_sub]

private theorem tr_sum {X : Type} (ls : List X) (f : X → S) :
    tr (ls.map f).sum=(ls.map (fun x => tr (f x))).sum := by
  induction ls with
  | nil =>
    unfold tr supertrace
    simp only [List.map_nil,List.sum_nil,OrdinaryMatrixRing.entry_zero,ModeOneCurrent.signed_zero,
      MatrixSuperalgebra.sumZeros]
  | cons x ls ih => simp only [List.map_cons,List.sum_cons,tr_add,ih]

private theorem square_entry_sum {X : Type} (ls : List X) (f : X → S) (i j : I) :
    (ls.map f).sum.entry i j=(ls.map (fun x => (f x).entry i j)).sum := by
  induction ls with
  | nil => exact OrdinaryMatrixRing.entry_zero i j
  | cons x ls ih => simp only [List.map_cons,List.sum_cons,entry_add,ih]

private theorem scalar_comm_entry (x : R) (A : S) (i j : I) :
    (comm (scalar x) A).entry i j=comm x (A.entry i j) := by
  unfold comm QuantumDefect.bracket
  rw [entry_sub,scalar_left,scalar_right]

private theorem tr_scalar_comm (x : R) (A : S) : tr (comm (scalar x) A)=comm x (tr A) := by
  symm
  unfold tr
  rw [MatrixPowerCommutator.comm_trace]
  apply congrArg supertrace
  funext i j
  symm
  exact scalar_comm_entry x A i j

private theorem cell_is_diagonal (i : I) (x : R) : scalar x * diagonalUnit i =
    ⟨BerezinianReduction.diagonal fun j => if j=i then x else 0⟩ := by
  apply Square.ext
  intro j k
  rw [scalar_left]
  change x*MatrixSuperalgebra.matrixUnit i i j k=(if j=k then (if j=i then x else 0) else 0)
  by_cases h : j=i
  · subst j
    by_cases h' : k=i
    · subst k
      simp [MatrixSuperalgebra.matrixUnit,Semiring.mul_one]
    · simp [MatrixSuperalgebra.matrixUnit,Ne.symm h',Semiring.mul_zero]
  · simp [MatrixSuperalgebra.matrixUnit,h,Ne.symm h,Semiring.mul_zero]

private theorem tr_diagonalCell_comm (i : I) (x : R) (A : S) :
    tr (comm (scalar x * diagonalUnit i) A) = sg (p i) (comm x (A.entry i i)) := by
  rw [cell_is_diagonal]
  unfold tr supertrace comm QuantumDefect.bracket
  simp only [entry_sub,entry_mul, BerezinianReduction.diagonal_mul_entry,
    BerezinianReduction.mul_diagonal_entry]
  have t (j : I) : sg (p j) ((if j=i then x else 0)*A.entry j j - A.entry j j*(if j=i then x else 0)) =
      if j=i then sg (p i) (x*A.entry i i-A.entry i i*x) else 0 := by
    by_cases h : j=i
    · subst j
      simp
    · simp [h,Semiring.zero_mul,Semiring.mul_zero,AddCommGroup.sub_self,ModeOneCurrent.signed_zero]
  rw [List.map_congr_left (fun j _ => t j),
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)]

private theorem tr_weight_cell_comm (M : S) (i : I) (x : R)
    (h : comm (scalar x) M=1) (r : Nat) :
    tr (comm (scalar x * diagonalUnit i) (M^(r+1))) =
      ((List.finRange (r+1)).map (fun _ => sg (p i) ((M^r).entry i i))).sum := by
  rw [tr_diagonalCell_comm,← scalar_comm_entry,comm_pow_succ,h,square_entry_sum,← signed_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have degree : a.val+(r-a.val)=r := by have := a.isLt; omega
  rw [Semiring.mul_one,← Semiring.pow_add,degree]

/-- A Manin matrix with the traced Lax decomposition commutes with the
coefficient algebra's Hamiltonian. This keeps the correction term from
noncyclic supertrace explicit on both sides. -/
theorem trace_commutes_of_manin_lax (M B D : S) (i : I) (h L half : R) (r : Nat)
    (manin : ManinTwoCopies.Manin M) (half_doubles : half*(1+1)=1)
    (half_central : ∀ x : R, half*x=x*half)
    (lax : comm (scalar h) M = comm (B+D+scalar L*diagonalUnit i) M - diagonalUnit i)
    (weight : comm (scalar L) M=1)
    (diagonal : tr (comm D (M^(r+1)))=0)
    (offDiagonal : tr (comm B (M^(r+1))) =
      ((List.finRange (r+1)).map (fun a => sg (p i)
        (comm ((M^a.val).entry i i) (tr (M^(r-a.val)))))).sum) :
    comm h (tr (M^(r+1)))=0 := by
  let N := B+D+scalar L*diagonalUnit i
  have act : comm (N-scalar h) M=diagonalUnit i := by
    rw [comm_sub_left,lax]
    unfold N
    grind
  have sumEq := comm_pow_succ (N-scalar h) M r
  rw [act] at sumEq
  have traces := congrArg tr sumEq
  rw [comm_sub_left,tr_sub,tr_scalar_comm,tr_sum] at traces
  have insertion := diagonal_flip_sum M manin half half_doubles half_central r i
  have idTr (a : Fin (r+1)) : tr (M^a.val*diagonalUnit i*M^(r-a.val)) =
      diagonalInsertion i (M^a.val) (M^(r-a.val)) :=
    (diagonalInsertion_eq_supertrace i _ _).symm
  rw [List.map_congr_left (fun a _ => idTr a)] at traces
  have sumAlgebra : tr (comm N (M^(r+1))) = tr (comm B (M^(r+1)))+
      ((List.finRange (r+1)).map (fun _ => sg (p i) ((M^r).entry i i))).sum := by
    unfold N
    rw [comm_add_left,comm_add_left,tr_add,tr_add,diagonal,Semiring.add_zero,tr_weight_cell_comm _ _ _ weight]
  rw [sumAlgebra,offDiagonal] at traces
  simp only [AddCommGroup.sub_eq_add_neg,sumAdd,sumNeg] at insertion
  unfold tr comm at offDiagonal traces ⊢
  have insert' :
      ((List.finRange (r+1)).map (fun a => diagonalInsertion i (M^a.val) (M^(r-a.val)))).sum -
      ((List.finRange (r+1)).map (fun _ => sg (p i) ((M^r).entry i i))).sum =
      ((List.finRange (r+1)).map (fun a => sg (p i)
        (QuantumDefect.bracket ((M^a.val).entry i i) (supertrace (M^(r-a.val)).entry)))).sum := by
    simpa only [PBWSupercommutator.bracket,PBWSupercommutator.signed,Bool.and_false,
      Bool.false_eq_true,ite_false,QuantumDefect.bracket,AddCommGroup.sub_eq_add_neg] using insertion
  grind

end ManinLaxTrace

#print axioms ManinLaxTrace.comm_pow_succ
#print axioms ManinLaxTrace.trace_commutes_of_manin_lax
