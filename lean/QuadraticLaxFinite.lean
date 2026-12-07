import QuadraticBraidRelations
import OrdinaryMatrixRing
import SugawaraZeroMode

/-! The finite adjoint action of an ordered quadratic matrix-unit pair
is an ordinary matrix Lax commutator with an explicit diagonal term. -/
namespace QuadraticLaxFinite

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open OrdinaryMatrixRing (Square entry_mul entry_add entry_sub)
open QuadraticBraidRelations (A I U)
open MatrixSuperalgebra (mMul Matrix sumAdd sumNeg leftSum rightSum sumPoint)
open BerezinianReduction (diagonal diagonal_mul_entry mul_diagonal_entry)

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒱" => U K m n
local notation "𝑀" => Square m n 𝒱
local notation "𝓛" => List.finRange (m+n)
private abbrev p (a : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) a
private abbrev d (a b : I m n) := rootParity ((a,b) : Root m n)
private abbrev E (a b : I m n) : 𝒱 := CanonicalTensor.envelopingUnits K a b
private abbrev c (v : K) : 𝒱 := coeff v
local notation "sg" => PBWSupercommutator.signed
private abbrev s (a : I m n) : K := sg (p a) 1
private abbrev comm {R : Type} [Ring R] (a b : R) := QuantumDefect.bracket a b
set_option linter.unusedSimpArgs false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations

def X : 𝑀 := ⟨fun a b => c (s b)*E a b⟩

private abbrev x (a b : I m n) : 𝒱 := (X (K := K)).entry a b

def pairMatrix (i k : I m n) : 𝑀 :=
  ⟨fun a b => (if a=i ∧ b=k then x i k else 0)+(if a=k ∧ b=i then x k i else 0)⟩

def correctionMatrix (i k : I m n) : 𝑀 :=
  ⟨diagonal fun a => if a=k then -c (s i) else 0⟩

private theorem d_symm (i k : I m n) : d i k=d k i := Bool.xor_comm _ _
private theorem d_self (i : I m n) : d i i=false := Bool.xor_self _
private theorem units (i j k l : I m n) :
    bracket (d i j) (d k l) (E (K := K) i j) (E k l) =
      (if j=k then E i l else 0)-sg (d i j && d k l) (if l=i then E k j else 0) :=
  CanonicalTensor.enveloping_matrix_unit_relations i j k l
private theorem sign_if (q : Bool) (C : Prop) [Decidable C] (z : 𝒱) :
    sg q (if C then z else 0)=if C then sg q z else 0 := by
  by_cases h : C <;> cases q <;> simp [h,PBWSupercommutator.signed,AddCommGroup.neg_zero]
private theorem sign_zero (q : Bool) : sg q (0 : 𝒱)=0 := by
  cases q <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_zero]
private theorem sign_sub (q : Bool) (a b : 𝒱) : sg q (a-b)=sg q a-sg q b := by
  cases q <;> simp [PBWSupercommutator.signed] <;> grind
private theorem sign_mul_left (q : Bool) (a b : 𝒱) : sg q a*b=sg q (a*b) := by
  cases q <;> simp [PBWSupercommutator.signed,Ring.neg_mul]
private theorem sign_mul_right (q : Bool) (a b : 𝒱) : a*sg q b=sg q (a*b) := by
  cases q <;> simp [PBWSupercommutator.signed,Ring.mul_neg]
private theorem sign_twice (a b : Bool) (z : 𝒱) : sg a (sg b z)=sg (xor a b) z :=
  SuperTensorTrace.sign_composition a b z
private theorem scale_sub (a : K) (z w : 𝒱) : c a*(z-w)=c a*z-c a*w := by
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]

private theorem raw_pair_action (i k a b : I m n) :
    bracket false (d a b) (E (K := K) i k*E k i) (E a b) =
      ((if a=i then E i k*E k b else 0)-(if b=i then E a k*E k i else 0)) +
      ((if a=k then sg (d i k && d a b) (E i b*E k i) else 0)-
       (if b=k then sg (d i k && d a b) (E i k*E a i) else 0)) := by
  have act := PBWSupercommutator.bracket_product_left (d i k) (d k i) (d a b)
    (E (K := K) i k) (E k i) (E a b)
  rw [d_symm k i] at act
  simp only [Bool.xor_self] at act
  rw [act]
  have u := units (K := K) k i a b
  rw [d_symm k i] at u
  rw [u,units]
  simp only [sign_sub,sign_if,sign_twice,Bool.xor_self,
    PBWSupercommutator.signed, Bool.false_eq_true, ite_false]
  split <;> split <;> split <;> split <;>
    simp_all [sign_if,AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
      Semiring.mul_zero,Semiring.zero_mul,Ring.neg_mul,Ring.mul_neg] <;> grind

private theorem sign_path₁ (i k b : I m n) :
    xor (d i k && d k b) (d i b && d k i)=d i k := by
  change xor (xor (p i) (p k) && xor (p k) (p b)) (xor (p i) (p b) && xor (p k) (p i))=
    xor (p i) (p k)
  cases p i <;> cases p k <;> cases p b <;> rfl
private theorem sign_path₂ (i k a : I m n) :
    xor (d i k && d a k) (d i k && d a i)=d i k := by
  change xor (xor (p i) (p k) && xor (p a) (p k)) (xor (p i) (p k) && xor (p a) (p i))=
    xor (p i) (p k)
  cases p i <;> cases p k <;> cases p a <;> rfl

private theorem reorder₁ (i k b : I m n) :
    sg (d i k && d k b) (E (K := K) i b*E k i)=
      sg (d i k) (E k i*E i b-E k b)+(if b=k then E i i else 0) := by
  have z := units (K := K) i b k i
  simp only [eq_self,ite_true,bracket] at z
  have e : E (K := K) i b*E k i=
      sg (d i b && d k i) (E k i*E i b-E k b)+(if b=k then E i i else 0) := by
    rw [sign_sub]
    grind
  rw [e]
  have signAdd (q : Bool) (a b : 𝒱) : sg q (a+b)=sg q a+sg q b := by
    cases q <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_add]
  rw [signAdd,sign_twice,sign_path₁,sign_if]
  by_cases h : b=k
  · subst b
    simp [d_self,PBWSupercommutator.signed]
  · simp [h]

private theorem reorder₂ (i k a : I m n) :
    sg (d i k && d a k) (E (K := K) i k*E a i)=
      sg (d i k) (E a i*E i k-E a k)+(if a=k then E i i else 0) := by
  have z := units (K := K) i k a i
  simp only [eq_self,ite_true,bracket] at z
  have e : E (K := K) i k*E a i=
      sg (d i k && d a i) (E a i*E i k-E a k)+(if a=k then E i i else 0) := by
    rw [sign_sub]
    by_cases h : a=k
    · subst a
      simp only [eq_self,ite_true] at z ⊢
      grind
    · simp [h,Ne.symm h] at z ⊢
      grind
  rw [e]
  have signAdd (q : Bool) (a b : 𝒱) : sg q (a+b)=sg q a+sg q b := by
    cases q <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_add]
  rw [signAdd,sign_twice,sign_path₂,sign_if]
  by_cases h : a=k
  · subst a
    simp [d_self,PBWSupercommutator.signed]
  · simp [h]

private theorem scaled_sign (i k : I m n) (y : 𝒱) :
    c (s k)*sg (d i k) y=c (s i)*y := by
  change c (s k)*sg (xor (p i) (p k)) y=c (s i)*y
  cases hi : p i <;> cases hk : p k <;>
    simp [hi,hk,PBWSupercommutator.signed,coeff_neg,coeff_one,Ring.neg_mul,Ring.mul_neg,
      AddCommGroup.neg_neg,Semiring.one_mul]


private theorem x_mul (a b k : I m n) :
    x (K := K) a k*x k b=c (s b)*(c (s k)*(E a k*E k b)) := by
  change (c (s k)*E a k)*(c (s b)*E k b)=_
  have h : (c (s k)*E (K := K) a k)*c (s b)=c (s b)*(c (s k)*E a k) :=
    (coeff_central _ _ _).symm
  rw [← Semiring.mul_assoc (c (s k)*E (K := K) a k),h]
  simp only [Semiring.mul_assoc]

private theorem matrix_scaled_action (i k a b : I m n) :
    comm (A (K := K) i k) (x a b)=
      c (s b)*(c (s k)*bracket false (d a b) (E i k*E k i) (E a b)) := by
  change bracket false (d a b) (c (s k)*(E i k*E k i)) (c (s b)*E a b)=_
  rw [PBWSupercommutator.bracket_central_right _ _ _ _ _ (coeff_central _ (s b)),
    PBWSupercommutator.bracket_central_left _ _ _ _ _ (coeff_central _ (s k))]

private theorem mul_if_left (v w : 𝒱) (C : Prop) [Decidable C] :
    v*(if C then w else 0) = if C then v*w else 0 := by
  by_cases h : C <;> simp [h,Semiring.mul_zero]
private theorem mul_if_right (v w : 𝒱) (C : Prop) [Decidable C] :
    (if C then v else 0)*w = if C then v*w else 0 := by
  by_cases h : C <;> simp [h,Semiring.zero_mul]

private theorem third_action (i k a b : I m n) :
    c (s b)*(c (s k)*(if a=k then sg (d i k && d a b) (E i b*E k i) else 0)) =
      (if a=k then x (K := K) k i*x i b-c (s i)*x k b else 0) +
      (if a=k ∧ b=k then c (s b)*(c (s k)*E i i) else 0) := by
  by_cases h : a=k
  · subst a
    rw [ite_eq_left rfl,ite_eq_left rfl,reorder₁,Semiring.left_distrib,Semiring.left_distrib,
      scaled_sign,scale_sub,scale_sub,← x_mul]
    have moved : c (s b)*(c (s i)*E (K := K) k b)=c (s i)*x k b := by
      change c (s b)*(c (s i)*E k b)=c (s i)*(c (s b)*E k b)
      rw [← Semiring.mul_assoc,coeff_central _ (s b),Semiring.mul_assoc]
    rw [moved,mul_if_left,mul_if_left]
    simp
  · simp [h,Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem fourth_action (i k a b : I m n) :
    c (s b)*(c (s k)*(if b=k then sg (d i k && d a b) (E i k*E a i) else 0)) =
      (if b=k then x (K := K) a i*x i k-c (s i)*x a k else 0) +
      (if a=k ∧ b=k then c (s b)*(c (s k)*E i i) else 0) := by
  by_cases h : b=k
  · subst b
    rw [ite_eq_left rfl,ite_eq_left rfl,reorder₂,Semiring.left_distrib,Semiring.left_distrib,
      scaled_sign,scale_sub,scale_sub,← x_mul]
    have moved : c (s k)*(c (s i)*E (K := K) a k)=c (s i)*x a k := by
      change c (s k)*(c (s i)*E a k)=c (s i)*(c (s k)*E a k)
      rw [← Semiring.mul_assoc,coeff_central _ (s k),Semiring.mul_assoc]
    rw [moved,mul_if_left,mul_if_left]
    simp
  · simp [h,Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem pair_action (i k a b : I m n) :
    comm (A (K := K) i k) (x a b)=
      ((if a=i then x i k*x k b else 0)-(if b=i then x a k*x k i else 0))+
      ((if a=k then x k i*x i b-c (s i)*x k b else 0)-
       (if b=k then x a i*x i k-c (s i)*x a k else 0)) := by
  rw [matrix_scaled_action,raw_pair_action]
  simp only [Semiring.left_distrib,scale_sub]
  rw [third_action,fourth_action]
  have first : c (s b)*(c (s k)*(if a=i then E (K := K) i k*E k b else 0))=
      if a=i then x i k*x k b else 0 := by rw [mul_if_left,mul_if_left,← x_mul]
  have fourth : c (s b)*(c (s k)*(if b=i then E (K := K) a k*E k i else 0))=
      if b=i then x a k*x k i else 0 := by
    by_cases h : b=i
    · subst b
      rw [ite_eq_left rfl,ite_eq_left rfl,← x_mul]
    · simp [h,Semiring.mul_zero]
  rw [first,fourth]
  grind

private def cell (i k : I m n) (z : 𝒱) : 𝑀 :=
  ⟨fun a b => if a=i ∧ b=k then z else 0⟩

private theorem cell_mul (i k a b : I m n) (z : 𝒱) (L : 𝑀) :
    (cell i k z*L).entry a b=if a=i then z*L.entry k b else 0 := by
  change ((𝓛).map (fun t => (if a=i ∧ t=k then z else 0)*L.entry t b)).sum=_
  by_cases h : a=i
  · subst a
    simp only [eq_self,true_and,ite_true,mul_if_right]
    have point (t : I m n) :
        (if t=k then z*L.entry t b else 0)=if t=k then z*L.entry k b else 0 := by
      by_cases h : t=k
      · subst t
        rfl
      · simp [h]
    rw [List.map_congr_left (fun t _ => point t)]
    exact sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)
  · simp only [h,false_and,ite_false,Semiring.zero_mul,MatrixSuperalgebra.sumZeros]

private theorem mul_cell (i k a b : I m n) (z : 𝒱) (L : 𝑀) :
    (L*cell i k z).entry a b=if b=k then L.entry a i*z else 0 := by
  change ((𝓛).map (fun t => L.entry a t*(if t=i ∧ b=k then z else 0))).sum=_
  by_cases h : b=k
  · subst b
    simp only [eq_self,and_true,ite_true,mul_if_left]
    have point (t : I m n) :
        (if t=i then L.entry a t*z else 0)=if t=i then L.entry a i*z else 0 := by
      by_cases h : t=i
      · subst t
        rfl
      · simp [h]
    rw [List.map_congr_left (fun t _ => point t)]
    exact sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)
  · simp only [h,and_false,ite_false,Semiring.mul_zero,MatrixSuperalgebra.sumZeros]

/-- Every unweighted pair contributes the exact Lax commutator with
its two supported entries and one diagonal correction. -/
theorem individual_lax (i k a b : I m n) :
    comm (A (K := K) i k) (x a b)=
      (comm (pairMatrix i k+correctionMatrix i k) X).entry a b := by
  rw [pair_action]
  have shape : pairMatrix i k=cell i k (x (K := K) i k)+cell k i (x k i) := rfl
  change _=((pairMatrix i k+correctionMatrix i k)*X-X*(pairMatrix i k+correctionMatrix i k)).entry a b
  rw [shape]
  simp only [Semiring.right_distrib,Semiring.left_distrib,entry_sub,entry_add,cell_mul,mul_cell]
  have ca : (correctionMatrix (K := K) i k*X).entry a b=(if a=k then -c (s i) else 0)*x a b :=
    diagonal_mul_entry (fun a => if a=k then -c (s i) else 0) X.entry a b
  have cb : (X*correctionMatrix (K := K) i k).entry a b=x a b*(if b=k then -c (s i) else 0) :=
    mul_diagonal_entry (fun a => if a=k then -c (s i) else 0) X.entry a b
  rw [ca,cb,mul_if_right,mul_if_left,Ring.neg_mul,Ring.mul_neg,← coeff_central _ (s i)]
  change _=((if a=i then x i k*x k b else 0)+(if a=k then x k i*x i b else 0)+
    (if a=k then -(c (s i)*x a b) else 0))-
    (((if b=k then x a i*x i k else 0)+(if b=i then x a k*x k i else 0))+
      (if b=k then -(c (s i)*x a b) else 0))
  have split (p : Prop) [Decidable p] (x y : 𝒱) :
      (if p then x-y else 0)=(if p then x else 0)-(if p then y else 0) := by
    by_cases h : p <;> simp [h,AddCommGroup.sub_self]
  have sign (p : Prop) [Decidable p] (x : 𝒱) :
      (if p then -x else 0)= -(if p then x else 0) := by
    by_cases h : p <;> simp [h,AddCommGroup.neg_zero]
  rw [split,split,sign,sign]
  have eq {R : Type} [Ring R] (a b c d e f : R) :
      (a-b)+(c-e-(d-f))=(a+c+ -e)-(d+b+ -f) := by grind
  have ca' : (if a=k then (c (s i) : 𝒱)*x k b else 0)=(if a=k then c (s i)*x a b else 0) := by
    by_cases h : a=k
    · subst a
      rfl
    · simp [h]
  have cb' : (if b=k then (c (s i) : 𝒱)*x a k else 0)=(if b=k then c (s i)*x a b else 0) := by
    by_cases h : b=k
    · subst b
      rfl
    · simp [h]
  rw [ca',cb']
  exact eq _ _ _ _ _ _

def weight (mu : I m n → K) (i j : I m n) : K := (mu i-mu j)⁻¹

def H (mu : I m n → K) (i : I m n) : 𝒱 :=
  ((𝓛).map (fun j => c (weight mu i j)*A i j)).sum

def B (mu : I m n → K) (i : I m n) : 𝑀 :=
  ((𝓛).map (fun j => OrdinaryMatrixRing.scalar (c (weight mu i j))*pairMatrix i j)).sum

def D (mu : I m n → K) (i : I m n) : 𝑀 :=
  ((𝓛).map (fun j => OrdinaryMatrixRing.scalar (c (weight mu i j))*correctionMatrix i j)).sum

private theorem comm_add_left {R : Type} [Ring R] (a b x : R) :
    comm (a+b) x=comm a x+comm b x :=
  PBWSupercommutator.bracket_add_left false false _ _ _
private theorem comm_zero_left {R : Type} [Ring R] (x : R) : comm 0 x=0 :=
  PBWSupercommutator.bracket_zero_left false false _
private theorem comm_sum_left {R J : Type} [Ring R] (xs : List J) (f : J → R) (x : R) :
    comm (xs.map f).sum x=(xs.map (fun j => comm (f j) x)).sum := by
  induction xs with
  | nil => exact comm_zero_left _
  | cons j xs ih => simp only [List.map_cons,List.sum_cons,comm_add_left,ih]
private theorem comm_scalar_left {R : Type} [Ring R] (c x y : R) (h : ∀ a, c*a=a*c) :
    comm (c*x) y=c*comm x y :=
  PBWSupercommutator.bracket_central_left false false _ _ _ h

private theorem matrix_map_sum {J : Type} (ls : List J) (f : J → 𝑀) (a b : I m n) :
    ((ls.map f).sum).entry a b=(ls.map (fun j => (f j).entry a b)).sum := by
  induction ls with
  | nil => exact OrdinaryMatrixRing.entry_zero _ _
  | cons j ls ih => simp only [List.map_cons,List.sum_cons,entry_add,ih]

/-- The normalized complete Hamiltonian satisfies the finite Lax
equation, with the correction kept as a diagonal matrix. -/
theorem finite_lax (mu : I m n → K) (i a b : I m n) :
    comm (H mu i) (x a b)=(comm (B mu i+D mu i) X).entry a b := by
  unfold H B D
  rw [comm_sum_left,comm_add_left,comm_sum_left,comm_sum_left,entry_add,
    matrix_map_sum,matrix_map_sum,← sumAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  let c₀ : 𝒱 := c (weight mu i j)
  let c₁ : 𝑀 := OrdinaryMatrixRing.scalar c₀
  have hc₀ (z : 𝒱) : c₀*z=z*c₀ := coeff_central _ _ _
  have hc₁ (z : 𝑀) : c₁*z=z*c₁ := OrdinaryMatrixRing.scalar_central _ hc₀ _
  change comm (c₀*A i j) (x a b)=
    (comm (c₁*pairMatrix i j) X).entry a b+(comm (c₁*correctionMatrix i j) X).entry a b
  rw [comm_scalar_left _ _ _ hc₀,comm_scalar_left _ _ _ hc₁,comm_scalar_left _ _ _ hc₁,
    individual_lax,comm_add_left,entry_add,OrdinaryMatrixRing.scalar_left,
    OrdinaryMatrixRing.scalar_left,Semiring.left_distrib]

theorem B_entry (mu : I m n → K) (i a b : I m n) :
    (B mu i).entry a b =
      (if a=i then c (weight mu i b)*x a b else 0)+
      (if b=i then c (weight mu i a)*x a b else 0) := by
  unfold B
  rw [matrix_map_sum]
  have point (j : I m n) :
      (OrdinaryMatrixRing.scalar (c (weight mu i j))*pairMatrix i j).entry a b =
        (if a=i then if j=b then c (weight mu i b)*x a b else 0 else 0)+
        (if b=i then if j=a then c (weight mu i a)*x a b else 0 else 0) := by
    rw [OrdinaryMatrixRing.scalar_left]
    change c (weight mu i j)*((if a=i ∧ b=j then x (K := K) i j else 0)+
      (if a=j ∧ b=i then x j i else 0))=_
    rw [Semiring.left_distrib,mul_if_left,mul_if_left]
    congr 1
    · by_cases h : a=i
      · subst a
        by_cases e : j=b
        · subst j
          simp
        · simp [e,Ne.symm e]
      · simp [h]
    · by_cases h : b=i
      · subst b
        by_cases e : j=a
        · subst j
          simp
        · simp [e,Ne.symm e]
      · simp [h]
  rw [List.map_congr_left (fun j _ => point j),sumAdd,
    SugawaraZeroMode.sum_constIte,SugawaraZeroMode.sum_constIte,
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _),
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)]

theorem D_entry (mu : I m n → K) (i a b : I m n) :
    (D mu i).entry a b=if a=b then c (weight mu i a)*(-c (s i)) else 0 := by
  unfold D
  rw [matrix_map_sum]
  have point (j : I m n) :
      (OrdinaryMatrixRing.scalar (c (weight mu i j))*correctionMatrix i j).entry a b =
        if a=b then if j=a then c (weight mu i a)*(-c (s i)) else 0 else 0 := by
    rw [OrdinaryMatrixRing.scalar_left]
    change c (weight mu i j)*(if a=b then if a=j then -c (s i) else 0 else 0)=_
    by_cases h : a=b
    · subst b
      by_cases hh : j=a
      · subst j
        simp
      · simp [hh,Ne.symm hh,Semiring.mul_zero]
    · simp [h,Semiring.mul_zero]
  rw [List.map_congr_left (fun j _ => point j),SugawaraZeroMode.sum_constIte,
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange _)]

theorem weight_self (mu : I m n → K) (i : I m n) : weight mu i i=0 := by
  unfold weight
  rw [AddCommGroup.sub_self,Field.inv_zero]

private theorem filter_sum_zero {J R : Type} [Ring R] (js : List J) (f : J → R) (p : J → Bool)
    (h : ∀ j ∈ js, p j=false → f j=0) :
    (js.map f).sum=((js.filter p).map f).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have e := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    cases hp : p j
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,hp,Bool.false_eq_true,ite_false]
      rw [h _ (by simp) hp,AddCommMonoid.zero_add,e]
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,hp,ite_true,e]

theorem T_eq (mu : I m n → K) (i : I m n) :
    QuadraticShiftSymbols.T mu i=c (s i)*H mu i := by
  unfold H
  rw [filter_sum_zero _ _ (fun j => decide (j≠i))]
  · rw [← leftSum]
    change SuperTensorTrace.summation (QuadraticShiftSymbols.offDiagonal i)
      (fun j => (c ((s i*s j)/(mu i-mu j)) : 𝒱)*
        (CanonicalTensor.envelopingUnits K i j*CanonicalTensor.envelopingUnits K j i))=_
    unfold SuperTensorTrace.summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    unfold weight A
    have hc (a b : K) : c (m := m) (n := n) (a*b)=c a*c b := coeff_mul _ _ _
    rw [Field.div_eq_mul_inv,hc,hc]
    simp only [Semiring.mul_assoc]
    have move : c (m := m) (n := n) (s j)*c ((mu i-mu j)⁻¹)=
        c ((mu i-mu j)⁻¹)*c (s j) := coeff_central _ _ _
    rw [← Semiring.mul_assoc (c (s j)),move]
    simp only [Semiring.mul_assoc]
  · intro j _ h
    have eq : j=i := by simpa using h
    subst j
    rw [weight_self]
    have z : c (m := m) (n := n) (0:K)=0 := rfl
    rw [z,Semiring.zero_mul]

end QuadraticLaxFinite

#print axioms QuadraticLaxFinite.individual_lax

#print axioms QuadraticLaxFinite.finite_lax
#print axioms QuadraticLaxFinite.T_eq
