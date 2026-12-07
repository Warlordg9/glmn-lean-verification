import ShiftedCovariance
import ModeOneCurrent

/-!
Supertrace contraction of the shifted covariance defect. The
commutator of the row-column part of the Lax matrix with a power
contracts to ordinary commutators with lower trace powers.
-/
namespace ShiftedTraceContraction

open Lean.Grind
open TensorPresentation (rootParity Root)
open PBWSupercommutator (bracket bracket_central_left bracket_neg_left)
open OrdinaryMatrixRing
open ShiftedCovariance (matrixUnit unit_left unit_right defect opposite_bracket_power)
open SugawaraZeroMode (supertrace signed_sum)
open MatrixSuperalgebra (sumAdd sumNeg sumZeros sumPoint leftSum rightSum)
open ModeOneCurrent (signed_add signed_sub signed_mul_left signed_mul_right signed_signed signed_zero)

attribute [local instance] Semiring.npow
variable {m n : Nat} {R : Type} [Ring R]
local notation "I" => Fin (m+n)
local notation "𝕄" => Square m n R
local notation "sg" => PBWSupercommutator.signed
private abbrev p (i : I) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev ep (a b : I) := rootParity ((a,b) : Root m n)

private abbrev tr (A : 𝕄) : R := supertrace A.entry
private def comm (A B : 𝕄) : 𝕄 := A*B-B*A

private theorem sum_sub {T : Type} (ls : List T) (f g : T → R) :
    (ls.map (fun x => f x-g x)).sum = (ls.map f).sum-(ls.map g).sum := by
  simp only [AddCommGroup.sub_eq_add_neg,sumAdd,sumNeg]

private theorem tr_zero : tr (0 : 𝕄) = 0 := by
  simp only [supertrace,entry_zero,signed_zero,sumZeros]

private theorem tr_add (A B : 𝕄) : tr (A+B) = tr A+tr B := by
  simp only [supertrace,entry_add,signed_add,sumAdd]

private theorem tr_sub (A B : 𝕄) : tr (A-B) = tr A-tr B := by
  simp only [supertrace,entry_sub,signed_sub,sum_sub]

private theorem comm_add (A B Y : 𝕄) : comm (A+B) Y = comm A Y+comm B Y := by
  unfold comm
  rw [Semiring.right_distrib,Semiring.left_distrib]
  grind

private theorem tr_left_unit (u v : I) (c : R) (Y : 𝕄) :
    tr (matrixUnit u v c*Y) = sg (p u) (c*Y.entry v u) := by
  unfold tr supertrace
  simp only [unit_left]
  have term (a : I) : sg (p a) (if a=u then c*Y.entry v a else 0) =
      if a=u then sg (p u) (c*Y.entry v u) else 0 := by
    by_cases h : a=u <;> simp [h,signed_zero]
  simp only [term]
  exact sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u)

private theorem tr_right_unit (u v : I) (c : R) (Y : 𝕄) :
    tr (Y*matrixUnit u v c) = sg (p v) (Y.entry v u*c) := by
  unfold tr supertrace
  simp only [unit_right]
  have term (a : I) : sg (p a) (if a=v then Y.entry a u*c else 0) =
      if a=v then sg (p v) (Y.entry v u*c) else 0 := by
    by_cases h : a=v <;> simp [h,signed_zero]
  simp only [term]
  exact sumPoint _ v _ (List.nodup_finRange _) (List.mem_finRange v)

private theorem tr_comm_unit (u v : I) (c : R) (Y : 𝕄) :
    tr (comm (matrixUnit u v c) Y) =
      sg (p u) (bracket (ep u v) (ep v u) c (Y.entry v u)) := by
  rw [comm,tr_sub,tr_left_unit,tr_right_unit,bracket,signed_sub,signed_signed]
  have flag : xor (p u) (ep u v && ep v u) = p v := by
    change xor (p u) (xor (p u) (p v) && xor (p v) (p u)) = p v
    cases p u <;> cases p v <;> rfl
  rw [flag]

private theorem tr_scaled_unit (u v : I) (x w : R) (Y : 𝕄) (central : ∀ a, w*a=a*w) :
    tr (comm (matrixUnit u v (w*sg (p v) x)) Y) =
      w*sg (ep u v) (bracket (ep u v) (ep v u) x (Y.entry v u)) := by
  rw [tr_comm_unit,bracket_central_left _ _ _ _ _ central,← signed_mul_right]
  have fold (a : Bool) (x y : R) :
      bracket (ep u v) (ep v u) (sg a x) y = sg a (bracket (ep u v) (ep v u) x y) := by
    cases a
    · rfl
    · exact bracket_neg_left _ _ _ _
  rw [fold,signed_signed]
  rfl

private def off (i : I) : List I := (List.finRange (m+n)).filter (fun j => decide (j≠i))

private def pair (i j : I) (w : R) (E : I → I → R) : 𝕄 :=
  matrixUnit i j (w*sg (p j) (E i j)) + matrixUnit j i (w*sg (p i) (E j i))

/-- The row and column used in the Lax commutator. -/
def rowColumn (i : I) (weights : I → R) (E : I → I → R) : 𝕄 :=
  ((off i).map (fun j => pair i j (weights j) E)).sum

private theorem tr_comm_sum (ls : List 𝕄) (Y : 𝕄) :
    tr (comm ls.sum Y) = (ls.map (fun A => tr (comm A Y))).sum := by
  induction ls with
  | nil => rw [List.sum_nil,comm,Semiring.zero_mul,Semiring.mul_zero,
      AddCommGroup.sub_self,tr_zero,List.map_nil,List.sum_nil]
  | cons A ls ih => simp only [List.sum_cons,comm_add,tr_add,ih,List.map_cons]

theorem rowColumn_trace (i : I) (weights : I → R) (E : I → I → R) (Y : 𝕄)
    (central : ∀ j a, weights j*a=a*weights j) :
    tr (comm (rowColumn i weights E) Y) =
      ((off i).map (fun j => weights j*sg (ep i j)
        (bracket (ep i j) (ep j i) (E i j) (Y.entry j i) +
         bracket (ep j i) (ep i j) (E j i) (Y.entry i j)))).sum := by
  unfold rowColumn
  rw [tr_comm_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_def,pair,comm_add,tr_add,tr_scaled_unit _ _ _ _ Y (central _)]
  rw [show ep j i = ep i j from Bool.xor_comm _ _]
  rw [signed_add,Semiring.left_distrib]

private def conv (M : 𝕄) (k : Nat) (i j : I) : R :=
  ((List.finRange k).map (fun l =>
    (M^l.val).entry i i*(M^(k-1-l.val)).entry j j)).sum

private theorem contraction_pair (i j : I) (mu : I → R) (E : I → I → R)
    (M : 𝕄) (k : Nat) (w : R) (inverse : w*(mu i-mu j)=1)
    (central : ∀ a b, mu a*b=b*mu a)
    (seed : ∀ u v, defect (E u v) u v M = matrixUnit v u (mu v-mu u)) :
    w*sg (ep i j) (bracket (ep i j) (ep j i) (E i j) ((M^k).entry j i) +
         bracket (ep j i) (ep i j) (E j i) ((M^k).entry i j)) =
      sg (ep i j) (conv M k i j-conv M k j i) := by
  have cent (u v : I) (a : R) : (mu v-mu u)*a=a*(mu v-mu u) := by
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Semiring.left_distrib,
      Ring.neg_mul,Ring.mul_neg,central]
  rw [opposite_bracket_power (E i j) i j M (mu j-mu i) (seed i j) (cent i j),
    opposite_bracket_power (E j i) j i M (mu i-mu j) (seed j i) (cent j i),
    signed_mul_right]
  apply congrArg
  change w*(((M^k).entry i i-(M^k).entry j j)+(mu j-mu i)*conv M k j i +
    (((M^k).entry j j-(M^k).entry i i)+(mu i-mu j)*conv M k i j)) =
    conv M k i j-conv M k j i
  have fuse (a b c d : R) : ((a-b)+c)+((b-a)+d)=c+d := by grind
  have negD : mu j-mu i=-(mu i-mu j) := by grind
  rw [fuse,negD,Semiring.left_distrib,Ring.neg_mul,Ring.mul_neg,← Semiring.mul_assoc,
    ← Semiring.mul_assoc,inverse,Semiring.one_mul,Semiring.one_mul,AddCommMonoid.add_comm,
    AddCommGroup.sub_eq_add_neg]

private theorem drop_zero {T : Type} (ls : List T) (f : T → R) (keep : T → Bool)
    (dropped : ∀ t, keep t=false → f t=0) :
    ((ls.filter keep).map f).sum = (ls.map f).sum := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    cases h : keep x
    · simp [h,ih,dropped x h,AddCommMonoid.zero_add]
    · simp [h,ih]

private theorem sum_entry (xs : List 𝕄) (a b : I) :
    xs.sum.entry a b = (xs.map (fun Y => Y.entry a b)).sum := by
  induction xs with
  | nil => exact entry_zero a b
  | cons Y xs ih => simp only [List.sum_cons,List.map_cons,entry_add,ih]

theorem rowColumn_entry (i : I) (weights : I → R) (E : I → I → R)
    (zero : weights i = 0) (a b : I) :
    (rowColumn i weights E).entry a b =
      (if a=i then weights b*sg (p b) (E a b) else 0) +
      (if b=i then weights a*sg (p b) (E a b) else 0) := by
  unfold rowColumn
  rw [sum_entry,List.map_map]
  unfold off
  rw [drop_zero _ _ _ (by
    intro j h
    have same : j=i := Classical.byContradiction (fun n => Bool.false_ne_true
      (h.symm.trans (decide_eq_true n)))
    subst j
    simp [pair,matrixUnit,zero,Semiring.zero_mul,AddCommMonoid.zero_add])]
  have point (j : I) : (pair i j (weights j) E).entry a b =
      (if a=i then if j=b then weights b*sg (p b) (E a b) else 0 else 0) +
      (if b=i then if j=a then weights a*sg (p b) (E a b) else 0 else 0) := by
    simp only [pair,matrixUnit,entry_add]
    congr 1
    · by_cases h : a=i
      · subst a
        by_cases q : j=b
        · subst j
          simp
        · simp [q,Ne.symm q]
      · simp [h]
    · by_cases h : b=i
      · subst b
        by_cases q : j=a
        · subst j
          simp
        · simp [q,Ne.symm q]
      · simp [h]
  simp only [Function.comp_def]
  rw [List.map_congr_left (fun j _ => point j),sumAdd,
    SugawaraZeroMode.sum_constIte,SugawaraZeroMode.sum_constIte,
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _),
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)]

private theorem sum_swap {T V : Type} (ls : List T) (rs : List V) (f : T → V → R) :
    (ls.map (fun u => (rs.map (f u)).sum)).sum =
      (rs.map (fun v => (ls.map (fun u => f u v)).sum)).sum := by
  induction ls with
  | nil => exact (sumZeros _).symm
  | cons u ls ih => simp only [List.map_cons,List.sum_cons,ih,sumAdd]

private theorem sum_append {T : Type} [Ring T] (ls rs : List T) :
    (ls++rs).sum = ls.sum+rs.sum := by
  induction ls with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a ls ih => simp only [List.cons_append,List.sum_cons,ih,AddCommMonoid.add_assoc]

private theorem sum_rev (ls : List R) : ls.reverse.sum = ls.sum := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    rw [List.reverse_cons,sum_append,ih,List.sum_cons,List.sum_cons,List.sum_nil,
      AddCommMonoid.add_zero,AddCommMonoid.add_comm]

/-- Reflection of the summation index swaps the two powers. -/
theorem convolution_flip (M : 𝕄) (k : Nat) (i j : I) :
    conv M k j i = ((List.finRange k).map (fun l =>
      (M^(k-1-l.val)).entry j j*(M^l.val).entry i i)).sum := by
  unfold conv
  let f := fun l : Fin k => (M^l.val).entry j j*(M^(k-1-l.val)).entry i i
  calc
    _ = ((List.finRange k).map f).reverse.sum := (sum_rev _).symm
    _ = ((List.finRange k).map (fun l => f l.rev)).sum := by
      rw [← List.map_reverse,List.finRange_reverse,List.map_map]
      rfl
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro l _
      have rev : l.rev.val=k-1-l.val := by rw [Fin.val_rev]; omega
      have twice : k-1-l.rev.val=l.val := by rw [rev]; have := l.isLt; omega
      dsimp only [f]
      rw [twice,rev]

private theorem trace_collect (M : 𝕄) (k : Nat) (i : I) :
    ((List.finRange (m+n)).map (fun j => sg (ep i j) (conv M k i j-conv M k j i))).sum =
      sg (p i) ((List.finRange k).map (fun l =>
        (M^l.val).entry i i*tr (M^(k-1-l.val)) -
          tr (M^(k-1-l.val))*(M^l.val).entry i i)).sum := by
  let ids := List.finRange (m+n)
  let powers := List.finRange k
  have step (j : I) : sg (ep i j) (conv M k i j-conv M k j i) =
      (powers.map (fun l => sg (ep i j)
        ((M^l.val).entry i i*(M^(k-1-l.val)).entry j j-
          (M^(k-1-l.val)).entry j j*(M^l.val).entry i i))).sum := by
    rw [convolution_flip M k i j]
    change sg (ep i j) ((powers.map _).sum-(powers.map _).sum) = _
    rw [← sum_sub, signed_sum]
  change (ids.map _).sum = sg (p i) (powers.map _).sum
  rw [List.map_congr_left (fun j _ => step j),sum_swap]
  rw [← signed_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  unfold tr supertrace
  rw [← leftSum,← rightSum,← sum_sub,← signed_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [signed_mul_right,signed_mul_left,← signed_sub,signed_signed]
  rfl

/-- The full supertrace contraction. The diagonal shifts and the
weights are central elements of the coefficient ring. -/
theorem rowColumn_trace_power (i : I) (weights mu : I → R) (E : I → I → R)
    (M : 𝕄) (k : Nat) (weight_central : ∀ j a, weights j*a=a*weights j)
    (mu_central : ∀ j a, mu j*a=a*mu j)
    (inverse : ∀ j, j≠i → weights j*(mu i-mu j)=1)
    (seed : ∀ u v, defect (E u v) u v M = matrixUnit v u (mu v-mu u)) :
    tr (comm (rowColumn i weights E) (M^k)) =
      sg (p i) ((List.finRange k).map (fun l =>
        (M^l.val).entry i i*tr (M^(k-1-l.val)) -
          tr (M^(k-1-l.val))*(M^l.val).entry i i)).sum := by
  rw [rowColumn_trace i weights E _ weight_central]
  have repl (j : I) (hj : j ∈ off i) :=
    contraction_pair i j mu E M k (weights j)
      (inverse j (of_decide_eq_true (List.mem_filter.1 hj).2)) mu_central seed
  rw [List.map_congr_left repl]
  unfold off
  rw [drop_zero (List.finRange (m+n)) _ _ (by
    intro j h
    have same : j=i := Classical.byContradiction (fun n => Bool.false_ne_true
      (h.symm.trans (decide_eq_true n)))
    subst j
    rw [AddCommGroup.sub_self,signed_zero])]
  exact trace_collect M k i

end ShiftedTraceContraction

#print axioms ShiftedTraceContraction.rowColumn_trace
#print axioms ShiftedTraceContraction.rowColumn_entry
#print axioms ShiftedTraceContraction.convolution_flip
#print axioms ShiftedTraceContraction.rowColumn_trace_power
