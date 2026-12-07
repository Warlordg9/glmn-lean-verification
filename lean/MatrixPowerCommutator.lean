import SugawaraZeroMode

/-! An ordinary commutator with a matrix power, with each insertion
indexed by the powers on its left and right. -/
namespace MatrixPowerCommutator

open Lean.Grind
open MatrixSuperalgebra (Matrix mMul mMul_assoc sumAdd sumNeg leftSum rightSum sumPoint)
open SugawaraLeadingSymbol (matrixPower)
open SugawaraZeroMode (supertrace)

variable {R : Type} [Ring R] {m n : Nat}
local notation "𝓛" => List.finRange (m+n)
abbrev I (m n : Nat) := Fin (m+n)
abbrev comm (x y : R) := QuantumDefect.bracket x y
private abbrev sg := @PBWSupercommutator.signed R _
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

def cuts : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => (0,k)::(cuts k).map (fun t => (t.1+1,t.2))

theorem cuts_degree (k : Nat) (t : Nat × Nat) (h : t ∈ cuts k) : t.1+t.2+1=k := by
  induction k generalizing t with
  | zero => simp [cuts] at h
  | succ k ih =>
    simp only [cuts,List.mem_cons] at h
    rcases h with eq | h
    · subst t
      simp
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      have := ih s hs
      omega

def entrywise (x : R) (A : Matrix m n R) : Matrix m n R := fun i j => comm x (A i j)

theorem left_identity (B A : Matrix m n R) : mMul (matrixPower B 0) A=A := by
  funext i j
  change ((𝓛).map (fun l => (if i=l then (1:R) else 0)*A l j)).sum=A i j
  have point (l : I m n) : (if i=l then (1:R) else 0)*A l j=if l=i then A i j else 0 := by
    by_cases h : l=i
    · subst l
      simp [Semiring.one_mul]
    · simp [h,Ne.symm h,Semiring.zero_mul]
  rw [List.map_congr_left (fun l _ => point l)]
  exact sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange i)

theorem right_identity (A B : Matrix m n R) : mMul A (matrixPower B 0) = A := by
  funext i j
  change ((𝓛).map (fun l => A i l*(if l=j then (1:R) else 0))).sum=A i j
  have point (l : I m n) : A i l*(if l=j then (1:R) else 0)=if l=j then A i j else 0 := by
    by_cases h : l=j
    · subst l
      simp [Semiring.mul_one]
    · simp [h,Semiring.mul_zero]
  rw [List.map_congr_left (fun l _ => point l)]
  exact sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange j)

theorem power_add (A : Matrix m n R) (a b : Nat) :
    mMul (matrixPower A a) (matrixPower A b)=matrixPower A (a+b) := by
  induction a with
  | zero => simpa only [Nat.zero_add] using left_identity A (matrixPower A b)
  | succ a ih =>
    change mMul (mMul A (matrixPower A a)) (matrixPower A b)=matrixPower A (a+1+b)
    rw [mMul_assoc,ih]
    simp only [show a+1+b=a+b+1 by omega,matrixPower]

theorem comm_add (x y z : R) : comm x (y+z)=comm x y+comm x z :=
  PBWSupercommutator.bracket_add_right false false _ _ _

theorem comm_mul (x y z : R) : comm x (y*z)=comm x y*z+y*comm x z := by
  unfold comm QuantumDefect.bracket
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind

theorem comm_sum {J : Type} (ls : List J) (f : J → R) (x : R) :
    comm x (ls.map f).sum=(ls.map (fun j => comm x (f j))).sum :=
  CriticalAffineVacuum.bracket_sum_right false false x ls f

theorem comm_matrix_mul (x : R) (A B : Matrix m n R) (i j : I m n) :
    comm x (mMul A B i j)=mMul (entrywise x A) B i j+mMul A (entrywise x B) i j := by
  unfold mMul entrywise
  rw [comm_sum,List.map_congr_left (fun k _ => comm_mul x (A i k) (B k j)),sumAdd]

theorem trace_entries_add (A B : Matrix m n R) :
    supertrace (fun i j => A i j+B i j)=supertrace A+supertrace B := by
  unfold supertrace
  have signAdd (b : Bool) (x y : R) : sg b (x+y)=sg b x+sg b y := by
    cases b <;> simp [PBWSupercommutator.signed] <;> grind
  simp only [signAdd,sumAdd]

theorem trace_entries_sub (A B : Matrix m n R) :
    supertrace (fun i j => A i j-B i j)=supertrace A-supertrace B := by
  unfold supertrace
  have signSub (b : Bool) (x y : R) : sg b (x-y)=sg b x-sg b y := by
    cases b <;> simp [PBWSupercommutator.signed] <;> grind
  simp only [signSub]
  simp only [AddCommGroup.sub_eq_add_neg,sumAdd,sumNeg]

theorem trace_entries_sum {J : Type} (ls : List J) (f : J → Matrix m n R) :
    supertrace (fun i j => (ls.map (fun v => f v i j)).sum) =
      (ls.map (fun v => supertrace (f v))).sum := by
  induction ls with
  | nil =>
    unfold supertrace
    simp only [List.map_nil,List.sum_nil]
    have z (b : Bool) : sg b (0:R)=0 := SuperTensorTrace.signed_zero b
    simp only [z,MatrixSuperalgebra.sumZeros]
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons,trace_entries_add,ih]

theorem comm_trace (x : R) (A : Matrix m n R) :
    comm x (supertrace A)=supertrace (entrywise x A) := by
  unfold supertrace entrywise
  rw [comm_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change comm x (sg (p i) (A i i))=sg (p i) (comm x (A i i))
  cases p i
  · rfl
  · exact PBWSupercommutator.bracket_neg_right false false _ _

private theorem finite_swap {J L : Type} (a : List J) (b : List L) (f : J → L → R) :
    (a.map (fun j => (b.map (f j)).sum)).sum =
      (b.map (fun l => (a.map (fun j => f j l)).sum)).sum := by
  induction a with
  | nil => simp only [List.map_nil,List.sum_nil,MatrixSuperalgebra.sumZeros]
  | cons j a ih =>
    simp only [List.map_cons,List.sum_cons,sumAdd,ih]

theorem comm_power_entries (x : R) (M : Matrix m n R) (k : Nat) (i j : I m n) :
    comm x (matrixPower M k i j)=
      ((cuts k).map (fun ab => mMul (matrixPower M ab.1)
        (mMul (entrywise x M) (matrixPower M ab.2)) i j)).sum := by
  induction k generalizing i j with
  | zero =>
    change comm x (if i=j then 1 else 0)=0
    by_cases h : i=j
    · simp only [h,ite_true]
      exact PBWSupercommutator.bracket_one_right false x
    · simp only [h,ite_false]
      exact PBWSupercommutator.bracket_zero_right false false x
  | succ k ih =>
    change comm x (mMul M (matrixPower M k) i j)=_
    rw [comm_matrix_mul]
    simp only [cuts,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,left_identity]
    congr 1
    unfold mMul at *
    change ((𝓛).map (fun l => M i l*comm x (matrixPower M k l j))).sum=_
    rw [List.map_congr_left (fun l _ => congrArg (M i l * ·) (ih l j))]
    simp only [← leftSum]
    rw [finite_swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ab _
    have e := congrArg (fun Q => Q i j) (mMul_assoc M (matrixPower M ab.1)
      (mMul (entrywise x M) (matrixPower M ab.2)))
    change mMul (matrixPower M (ab.1+1))
      (mMul (entrywise x M) (matrixPower M ab.2)) i j =
      mMul M (mMul (matrixPower M ab.1) (mMul (entrywise x M) (matrixPower M ab.2))) i j at e
    unfold mMul at e
    simp only [← leftSum] at e
    exact e.symm

theorem comm_power_trace (x : R) (M : Matrix m n R) (k : Nat) :
    comm x (supertrace (matrixPower M k))=
      ((cuts k).map (fun ab => supertrace (mMul (matrixPower M ab.1)
        (mMul (entrywise x M) (matrixPower M ab.2))))).sum := by
  rw [comm_trace]
  have entry : entrywise x (matrixPower M k) = fun i j =>
      ((cuts k).map (fun ab => mMul (matrixPower M ab.1)
        (mMul (entrywise x M) (matrixPower M ab.2)) i j)).sum :=
    funext fun i => funext fun j => comm_power_entries x M k i j
  rw [entry,trace_entries_sum]

section Energy

attribute [local instance] Semiring.natCast

private theorem comm_identity_matrix (x : R) (A : Matrix m n R) (i j : I m n) :
    comm x (matrixPower A 0 i j)=0 := by
  change comm x (if i=j then 1 else 0)=0
  by_cases h : i=j
  · simp only [h,ite_true]
    exact PBWSupercommutator.bracket_one_right false x
  · simp only [h,ite_false]
    exact PBWSupercommutator.bracket_zero_right false false x

private theorem right_nat_neg (A B : Matrix m n R) (k : Nat) (i j : I m n) :
    mMul A (fun s t => -(Nat.cast (R := R) k*B s t)) i j=
      -(Nat.cast (R := R) k*mMul A B i j) := by
  unfold mMul
  have move (t : I m n) :
      A i t* -(Nat.cast (R := R) k*B t j)= -(Nat.cast (R := R) k*(A i t*B t j)) := by
    rw [Ring.mul_neg,← Semiring.mul_assoc (A i t),← Semiring.natCast_mul_comm,Semiring.mul_assoc]
  rw [List.map_congr_left (fun t _ => move t),sumNeg,leftSum]

theorem comm_energy_power (x : R) (A : Matrix m n R)
    (action : ∀ i j, comm x (A i j)= -A i j) (k : Nat) (i j : I m n) :
    comm x (matrixPower A k i j)= -(Nat.cast (R := R) k*matrixPower A k i j) := by
  induction k generalizing i j with
  | zero =>
    rw [comm_identity_matrix,Semiring.natCast_zero,Semiring.zero_mul,AddCommGroup.neg_zero]
  | succ k ih =>
    change comm x (mMul A (matrixPower A k) i j)=
      -(Nat.cast (R := R) (k+1)*mMul A (matrixPower A k) i j)
    rw [comm_matrix_mul]
    have first : entrywise x A=fun i j => -A i j := funext fun i => funext (action i)
    have second : entrywise x (matrixPower A k)=fun i j => -(Nat.cast (R := R) k*matrixPower A k i j) :=
      funext fun i => funext (ih i)
    rw [first,second,right_nat_neg]
    unfold mMul
    simp only [Ring.neg_mul,sumNeg,Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul]
    grind

theorem scalar_diagonal_left (x : R) (B : Matrix m n R) (i j : I m n) :
    mMul (BerezinianReduction.diagonal fun _ => x) B i j=x*B i j := by
  unfold mMul BerezinianReduction.diagonal
  have move (s : I m n) : (if i=s then x else 0)*B s j=if s=i then x*B i j else 0 := by
    by_cases h : s=i
    · subst s
      simp
    · simp [h,Ne.symm h,Semiring.zero_mul]
  rw [List.map_congr_left (fun s _ => move s)]
  exact sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange i)

/-- The energy contribution at an insertion is its degree times the
combined trace, plus one explicit term with the energy on the far right. -/
theorem contracted_energy_trace (x : R) (M : Matrix m n R)
    (action : ∀ i j, comm x (M i j)= -M i j) (a b : Nat) :
    supertrace (mMul (matrixPower M a)
      (mMul (BerezinianReduction.diagonal fun _ => x) (matrixPower M b))) =
      -(Nat.cast (R := R) b*supertrace (matrixPower M (a+b)))+
        supertrace (matrixPower M (a+b))*x := by
  let A := matrixPower M a
  let B := matrixPower M b
  have middle (i j : I m n) : x*B i j= -(Nat.cast (R := R) b*B i j)+B i j*x := by
    have d := comm_energy_power x M action b i j
    change x*B i j-B i j*x=-(Nat.cast (R := R) b*B i j) at d
    grind
  have form : mMul A (mMul (BerezinianReduction.diagonal fun _ => x) B)=fun i j =>
      -(Nat.cast (R := R) b*mMul A B i j)+mMul A B i j*x := by
    funext i j
    unfold mMul
    change ((𝓛).map (fun t => A i t * mMul
        (BerezinianReduction.diagonal fun _ => x) B t j)).sum=_
    simp only [scalar_diagonal_left,middle,Semiring.left_distrib,sumAdd]
    congr 1
    · exact right_nat_neg A B b i j
    · simp only [← Semiring.mul_assoc,rightSum]
  change supertrace (mMul A (mMul (BerezinianReduction.diagonal fun _ => x) B))=_
  rw [form,trace_entries_add]
  have join : mMul A B=matrixPower M (a+b) := power_add M a b
  rw [join]
  congr 1
  · unfold supertrace
    have move (v : R) (q : Bool) : sg q (-(Nat.cast (R := R) b*v))=
        -(Nat.cast (R := R) b*sg q v) := by
      cases q <;> simp [PBWSupercommutator.signed,Ring.mul_neg,AddCommGroup.neg_neg]
    simp only [move,sumNeg,leftSum]
  · unfold supertrace
    have move (q : Bool) (v : R) : sg q (v*x)=sg q v*x := by
      cases q <;> simp [PBWSupercommutator.signed,Ring.neg_mul]
    simp only [move,rightSum]

end Energy

end MatrixPowerCommutator

#print axioms MatrixPowerCommutator.comm_power_trace

#print axioms MatrixPowerCommutator.contracted_energy_trace
