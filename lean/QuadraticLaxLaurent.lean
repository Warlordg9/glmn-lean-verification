import LaurentCurrentOperators
import QuadraticLaxFinite
import OrdinaryMatrixRing

/-! The exact Lax identity for the one-point differential matrix.
The Laurent realization makes multiplication by the original spectral
variable an honest operator, without a boundary term. -/
namespace QuadraticLaxLaurent

open Lean.Grind TensorPresentation
open CurrentSeriesOperators (Operator constant)
open OrdinaryMatrixRing (Square scalar entry_add entry_mul entry_sub scalar_left scalar_right)
open QuadraticLaxFinite (H B D X weight)
open QuadraticBraidRelations (I U)
open MatrixSuperalgebra (mMul Matrix sumAdd)
open BerezinianReduction (diagonal diagonal_mul_entry mul_diagonal_entry)
open LaurentCurrentOperators (monomial translation)
open QuantumDefect (bracket)

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSimpArgs false

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒱" => U K m n
local notation "𝒫" => envelopingRelations (K := K) m n
local notation "𝒪" => Operator 𝒫
local notation "𝑀" => Square m n 𝒪
local notation "𝒩" => Square m n 𝒱
local notation "𝓛" => List.finRange (m+n)
private abbrev p (a : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) a
local notation "sg" => PBWSupercommutator.signed
private abbrev C (a : K) : 𝒪 := constant (coeff a)

def lift (A : 𝒩) : 𝑀 := ⟨fun i j => constant (A.entry i j)⟩

def W : 𝒪 := monomial 1 1
def Z : 𝒪 := monomial (-1) 1

def diagonalParameter (mu : I m n → K) : 𝑀 := ⟨diagonal fun i => C (mu i)⟩
def projector (i : I m n) : 𝑀 := ⟨MatrixSuperalgebra.matrixUnit i i⟩
def M (mu : I m n → K) : 𝑀 := ⟨LaurentCurrentOperators.operatorMatrix mu⟩

private theorem add_const (x y : 𝒱) : constant (x+y)=constant x+constant y :=
  CurrentSeriesOperators.monomial_add 0 x y
private theorem neg_const (x : 𝒱) : constant (-x)= -constant x :=
  CurrentSeriesOperators.monomial_neg 0 x
private theorem sub_const (x y : 𝒱) : constant (x-y)=constant x-constant y := by
  simp only [AddCommGroup.sub_eq_add_neg,add_const,neg_const]
private theorem mul_const (x y : 𝒱) : constant (x*y)=constant x*constant y :=
  (CurrentSeriesOperators.monomial_mul 0 0 x y).symm

private theorem constant_sum {J : Type} (ls : List J) (f : J → 𝒱) :
    constant (ls.map f).sum=(ls.map (fun j => constant (f j))).sum := by
  induction ls with
  | nil => exact CurrentSeriesOperators.monomial_zero 0
  | cons j ls ih => simp only [List.map_cons,List.sum_cons,add_const,ih]

theorem lift_mul (A B : 𝒩) : lift (A*B)=lift A*lift B := by
  apply Square.ext
  intro i j
  simp only [lift,entry_mul,mMul]
  change constant (_ : 𝒱)=_
  rw [constant_sum]
  simp only [mul_const]

theorem lift_add (A B : 𝒩) : lift (A+B)=lift A+lift B := by
  apply Square.ext
  intro i j
  exact add_const (A.entry i j) (B.entry i j)

theorem lift_sub (A B : 𝒩) : lift (A-B)=lift A-lift B := by
  apply Square.ext
  intro i j
  rw [entry_sub]
  change constant ((A-B).entry i j)=constant (A.entry i j)-constant (B.entry i j)
  rw [entry_sub,sub_const]

private theorem const_commutes_monomial (a : 𝒱) (r : Int) :
    constant a*monomial r 1=monomial r 1*constant a := by
  rw [← LaurentCurrentOperators.constant_eq,LaurentCurrentOperators.monomial_mul,
    LaurentCurrentOperators.monomial_mul]
  simp only [Int.zero_add,Int.add_zero,Semiring.one_mul,Semiring.mul_one]

private theorem const_commutes_translation (a : 𝒱) :
    constant a*translation=translation*constant a := by
  have h := LaurentCurrentOperators.translation_monomial (K := K) (P := 𝒫) 0 a
  rw [LaurentCurrentOperators.constant_eq,Ring.intCast_zero,coeff_zero,Semiring.zero_mul,
    LaurentCurrentOperators.monomial_zero] at h
  grind

private theorem lift_commutes_W (A : 𝒩) : lift A*scalar W=scalar W*lift A := by
  apply Square.ext
  intro i j
  rw [scalar_right,scalar_left]
  exact const_commutes_monomial (A.entry i j) 1

private theorem lift_commutes_Z (A : 𝒩) : lift A*scalar Z=scalar Z*lift A := by
  apply Square.ext
  intro i j
  rw [scalar_right,scalar_left]
  exact const_commutes_monomial (A.entry i j) (-1)

private theorem lift_commutes_tau (A : 𝒩) : lift A*scalar translation=scalar translation*lift A := by
  apply Square.ext
  intro i j
  rw [scalar_right,scalar_left]
  exact const_commutes_translation (A.entry i j)

private theorem wz : (W : 𝒪)*Z=1 := by
  rw [W,Z,LaurentCurrentOperators.monomial_mul,Semiring.one_mul]
  exact LaurentCurrentOperators.constant_eq 1
private theorem zw : (Z : 𝒪)*W=1 := by
  rw [Z,W,LaurentCurrentOperators.monomial_mul,Semiring.one_mul]
  exact LaurentCurrentOperators.constant_eq 1

private theorem z_tau : bracket (Z : 𝒪) translation=1 := by
  have h := LaurentCurrentOperators.translation_monomial (K := K) (P := 𝒫) (-1) 1
  rw [Ring.intCast_neg,Ring.intCast_one,coeff_neg,coeff_one,Semiring.mul_one,
    LaurentCurrentOperators.monomial_neg,show (-1:Int)+1=0 by decide,LaurentCurrentOperators.constant_eq] at h
  change translation*Z-Z*translation= -(1:𝒪) at h
  unfold bracket
  grind

private theorem co_sign (b : Bool) (x : 𝒱) :
    coeff (sg b (1:K))*x=sg b x := by
  cases b <;>
    simp [PBWSupercommutator.signed,coeff_one,coeff_neg,Semiring.one_mul,Ring.neg_mul]

theorem M_decomposition (mu : I m n → K) :
    M mu=diagonalParameter mu+scalar translation+scalar W*lift X := by
  apply Square.ext
  intro i j
  have h : (scalar (W : 𝒪)*lift X).entry i j=
      monomial 1 (sg (p j) (gen (i,j))) := by
    rw [scalar_left]
    change monomial 1 1*constant (coeff (sg (p j) (1:K))*gen (i,j))=_
    rw [co_sign,← LaurentCurrentOperators.constant_eq,LaurentCurrentOperators.monomial_mul,
      Int.add_zero,Semiring.one_mul]
  rw [entry_add,h,entry_add]
  unfold M LaurentCurrentOperators.operatorMatrix MatrixSuperalgebra.mAdd
  by_cases e : i=j <;> simp [e,diagonalParameter,diagonal,Semiring.add_zero]

theorem projector_diagonal (i : I m n) : projector (K := K) i=
    ⟨diagonal fun j => if j=i then 1 else 0⟩ := by
  apply Square.ext
  intro a b
  change (if i=a ∧ i=b then (1:𝒪) else 0)=if a=b then (if a=i then 1 else 0) else 0
  by_cases h : a=b
  · subst b
    simp [eq_comm (a := a) (b := i)]
  · have ne : ¬ (i=a ∧ i=b) := fun h' => h (h'.1.symm.trans h'.2)
    simp [h,ne]

private theorem diag_comm (a b : I m n → 𝒪) (h : ∀ i, a i*b i=b i*a i) :
    (⟨diagonal a⟩ : 𝑀)*⟨diagonal b⟩=⟨diagonal b⟩*⟨diagonal a⟩ := by
  apply Square.ext
  intro i j
  simp only [entry_mul,diagonal_mul_entry,diagonal]
  by_cases e : i=j <;> simp [e,h,Semiring.mul_zero]

private theorem projector_commutes (i : I m n) (a : I m n → 𝒪) :
    projector i*⟨diagonal a⟩=⟨diagonal a⟩*projector i := by
  rw [projector_diagonal]
  apply diag_comm
  intro j
  by_cases h : j=i <;> simp [h,Semiring.mul_zero,Semiring.zero_mul,Semiring.one_mul,Semiring.mul_one]

theorem diagonal_commutator_trace (A : 𝑀) (mu : I m n → K) (i : I m n) :
    SugawaraZeroMode.supertrace (bracket (lift (D mu i)) A).entry=0 := by
  have shape : lift (D mu i)=⟨diagonal fun j => constant
      (coeff (weight mu i j)*(-coeff (sg (p i) (1:K))))⟩ := by
    apply Square.ext
    intro a b
    change constant ((D mu i).entry a b)=_
    rw [QuadraticLaxFinite.D_entry]
    by_cases h : a=b
    · simp [h,diagonal]
    · rw [ite_eq_right h]
      change (0:𝒪)=_
      simp [h,diagonal]
  unfold SugawaraZeroMode.supertrace
  have term (a : I m n) : (bracket (lift (D mu i)) A).entry a a = 0 := by
    rw [shape]
    unfold bracket
    rw [entry_sub,entry_mul,entry_mul,diagonal_mul_entry,mul_diagonal_entry]
    have central : constant (coeff (weight mu i a)*(-coeff (sg (p i) (1:K))))*A.entry a a =
        A.entry a a*constant (coeff (weight mu i a)*(-coeff (sg (p i) (1:K)))) := by
      have c₀ : (coeff (S := 𝒫) (weight mu i a)*(-coeff (sg (p i) (1:K))))=
          coeff (weight mu i a*(-sg (p i) (1:K))) := by rw [coeff_mul,coeff_neg]
      rw [c₀,CurrentSeriesOperators.scalar_central]
    rw [central,AddCommGroup.sub_self]
  simp only [term]
  have z (b : Bool) : sg b (0:𝒪)=0 := SuperTensorTrace.signed_zero b
  simp only [z,MatrixSuperalgebra.sumZeros]

private theorem finite_lax_lift (mu : I m n → K) (i : I m n) :
    bracket (scalar (constant (H mu i))) (lift X)=bracket (lift (B mu i)+lift (D mu i)) (lift X) := by
  apply Square.ext
  intro a b
  unfold bracket
  rw [entry_sub,scalar_left,scalar_right]
  change constant (H mu i)*constant (X.entry a b)-constant (X.entry a b)*constant (H mu i)=_
  rw [← mul_const,← mul_const,← sub_const]
  have finite := QuadraticLaxFinite.finite_lax mu i a b
  change H mu i*X.entry a b-X.entry a b*H mu i=
    ((B mu i+D mu i)*X-X*(B mu i+D mu i)).entry a b at finite
  rw [finite]
  change (lift ((B mu i+D mu i)*X-X*(B mu i+D mu i))).entry a b=_
  rw [lift_sub,lift_mul,lift_mul,lift_add]


private theorem comm_add_right {R : Type} [Ring R] (a b c : R) :
    bracket a (b+c)=bracket a b+bracket a c := by
  unfold bracket
  simp only [Semiring.left_distrib,Semiring.right_distrib]
  grind
private theorem comm_add_left {R : Type} [Ring R] (a b c : R) :
    bracket (a+b) c=bracket a c+bracket b c := by
  unfold bracket
  simp only [Semiring.left_distrib,Semiring.right_distrib]
  grind
private theorem comm_mul_right {R : Type} [Ring R] (a b c : R) :
    bracket a (b*c)=bracket a b*c+b*bracket a c := by
  unfold bracket
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind
private theorem comm_mul_left {R : Type} [Ring R] (a b c : R) :
    bracket (a*b) c=a*bracket b c+bracket a c*b := by
  unfold bracket
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind
private theorem comm_zero_of_eq {R : Type} [Ring R] {a b : R} (h : a*b=b*a) :
    bracket a b=0 := by unfold bracket; rw [h,AddCommGroup.sub_self]
private theorem comm_neg_reverse {R : Type} [Ring R] (a b : R) :
    bracket a b= -(bracket b a) := by unfold bracket; grind

private theorem comm_scalars (a b : 𝒪) :
    bracket (scalar a : 𝑀) (scalar b)=scalar (bracket a b) := by
  unfold bracket
  rw [← OrdinaryMatrixRing.scalar_of_mul,← OrdinaryMatrixRing.scalar_of_mul]
  apply Square.ext
  intro i j
  simp only [entry_sub,OrdinaryMatrixRing.entry_scalar]
  by_cases h : i=j <;> simp [h,AddCommGroup.sub_self]

private theorem lift_commutator (A B : 𝒩) : lift (bracket A B)=bracket (lift A) (lift B) := by
  unfold bracket
  rw [lift_sub,lift_mul,lift_mul]

private def finiteParameter (mu : I m n → K) : 𝒩 := ⟨diagonal fun j => coeff (mu j)⟩
private def finiteProjector (i : I m n) : 𝒩 := ⟨MatrixSuperalgebra.matrixUnit i i⟩

private theorem lift_parameter (mu : I m n → K) : lift (finiteParameter mu)=diagonalParameter mu := by
  apply Square.ext
  intro i j
  change constant (if i=j then (coeff (mu i):𝒱) else 0)=if i=j then C (mu i) else 0
  by_cases h : i=j <;> simp only [h,ite_true,ite_false,CurrentSeriesOperators.monomial_zero]

private theorem lift_projector (i : I m n) : lift (finiteProjector (K := K) i)=projector i := by
  apply Square.ext
  intro a b
  change constant (if i=a ∧ i=b then (1:𝒱) else 0)=if i=a ∧ i=b then (1:𝒪) else 0
  by_cases h : i=a ∧ i=b
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    exact CurrentSeriesOperators.monomial_zero 0

private theorem finite_projector_diagonal (i : I m n) : finiteProjector (K := K) i=
    ⟨diagonal fun j => if j=i then 1 else 0⟩ := by
  apply Square.ext
  intro a b
  change (if i=a ∧ i=b then (1:𝒱) else 0)=if a=b then (if a=i then 1 else 0) else 0
  by_cases h : a=b
  · subst b
    simp [eq_comm (a := a) (b := i)]
  · have ne : ¬ (i=a ∧ i=b) := fun h' => h (h'.1.symm.trans h'.2)
    simp [h,ne]

private theorem weight_multiply_gap (mu : I m n → K) (simple : Function.Injective mu)
    (i j : I m n) (h : i≠j) : weight mu i j*(mu i-mu j)=1 := by
  unfold weight
  apply Field.inv_mul_cancel
  intro e
  apply h
  apply simple
  grind

private theorem b_parameter_finite (mu : I m n → K) (simple : Function.Injective mu) (i : I m n) :
    bracket (B mu i) (finiteParameter mu)= -(bracket (finiteProjector i) X) := by
  apply Square.ext
  intro a b
  rw [finite_projector_diagonal]
  unfold bracket
  rw [entry_sub,OrdinaryMatrixRing.entry_neg,entry_sub,entry_mul,entry_mul,entry_mul,entry_mul]
  change mMul (B mu i).entry (diagonal (fun j => (coeff (mu j):𝒱))) a b -
      mMul (diagonal (fun j => (coeff (mu j):𝒱))) (B mu i).entry a b =
    -(mMul (diagonal fun j => if j=i then 1 else 0) X.entry a b -
      mMul X.entry (diagonal fun j => if j=i then 1 else 0) a b)
  rw [mul_diagonal_entry,diagonal_mul_entry,diagonal_mul_entry,mul_diagonal_entry,
    QuadraticLaxFinite.B_entry]
  let L : 𝒱 := X.entry a b
  change ((if a=i then coeff (weight mu i b)*L else 0)+(if b=i then coeff (weight mu i a)*L else 0))*
      coeff (mu b) -
    coeff (mu a)*((if a=i then coeff (weight mu i b)*L else 0)+(if b=i then coeff (weight mu i a)*L else 0))=
    -((if a=i then 1 else 0)*L-L*(if b=i then 1 else 0))
  by_cases ha : a=i <;> by_cases hb : b=i
  · subst a
    subst b
    rw [QuadraticLaxFinite.weight_self]
    simp [coeff_zero,Semiring.zero_mul,Semiring.mul_zero,Semiring.one_mul,Semiring.mul_one,
      AddCommMonoid.zero_add,AddCommGroup.sub_self,AddCommGroup.neg_zero]
  · subst a
    simp only [eq_self,ite_true,hb,ite_false,Semiring.add_zero,Semiring.mul_zero,Semiring.one_mul]
    have wc := weight_multiply_gap mu simple i b (Ne.symm hb)
    have e : weight mu i b*mu b-mu i*weight mu i b= -1 := by
      simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg] at wc ⊢
      grind
    calc
      _ = (coeff (weight mu i b*mu b-mu i*weight mu i b):𝒱)*L := by
        simp only [AddCommGroup.sub_eq_add_neg,coeff_add,coeff_neg,coeff_mul,Semiring.right_distrib,
          Ring.neg_mul,Semiring.mul_assoc]
        have move : L*coeff (mu b)=coeff (mu b)*L := (coeff_central _ _ _).symm
        rw [move]
      _ = -(L-0) := by
        rw [e,coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul]
        grind
  · subst b
    simp only [eq_self,ite_true,ha,ite_false,AddCommMonoid.zero_add,Semiring.zero_mul,Semiring.mul_one]
    have wc := weight_multiply_gap mu simple i a (Ne.symm ha)
    have e : weight mu i a*mu i-mu a*weight mu i a=1 := by
      simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg] at wc ⊢
      grind
    calc
      _ = (coeff (weight mu i a*mu i-mu a*weight mu i a):𝒱)*L := by
        simp only [AddCommGroup.sub_eq_add_neg,coeff_add,coeff_neg,coeff_mul,Semiring.right_distrib,
          Ring.neg_mul,Semiring.mul_assoc]
        have move : L*coeff (mu i)=coeff (mu i)*L := (coeff_central _ _ _).symm
        rw [move]
      _ = -(0-L) := by rw [e,coeff_one,Semiring.one_mul]; grind
  · simp [ha,hb,AddCommMonoid.zero_add,AddCommGroup.sub_self,AddCommGroup.neg_zero,
      Semiring.zero_mul,Semiring.mul_zero]

private theorem d_parameter_finite (mu : I m n → K) (i : I m n) :
    bracket (D mu i) (finiteParameter mu)=0 := by
  apply Square.ext
  intro a b
  unfold bracket
  rw [entry_sub,entry_mul,entry_mul,OrdinaryMatrixRing.entry_zero]
  change mMul (D mu i).entry (diagonal (fun j => (coeff (mu j):𝒱))) a b -
      mMul (diagonal (fun j => (coeff (mu j):𝒱))) (D mu i).entry a b=0
  rw [mul_diagonal_entry,diagonal_mul_entry,QuadraticLaxFinite.D_entry]
  by_cases h : a=b
  · subst b
    rw [ite_eq_left rfl,← coeff_central,AddCommGroup.sub_self]
  · simp [h,Semiring.mul_zero,Semiring.zero_mul,AddCommGroup.sub_self]

private theorem parameter_bracket (mu : I m n → K) (simple : Function.Injective mu) (i : I m n) :
    bracket (lift (B mu i)+lift (D mu i)) (diagonalParameter mu)=
      -(bracket (projector i) (lift X)) := by
  rw [← lift_add,← lift_parameter,← lift_commutator,comm_add_left,
    b_parameter_finite mu simple,d_parameter_finite,Semiring.add_zero]
  have lift_neg (x : 𝒩) : lift (-x)= -lift x := by
    apply Square.ext
    intro a b
    exact neg_const (x.entry a b)
  rw [lift_neg,lift_commutator,lift_projector]

theorem spectral_bracket (mu : I m n → K) :
    bracket (scalar Z) (M mu)=1 := by
  rw [M_decomposition,comm_add_right,comm_add_right,comm_mul_right,comm_scalars,comm_scalars,z_tau]
  have hmu : bracket (scalar Z) (diagonalParameter mu)=0 := by
    apply comm_zero_of_eq
    apply diag_comm
    intro j
    exact (CurrentSeriesOperators.scalar_central (mu j) (Z:𝒪)).symm
  have hw : bracket (Z:𝒪) W=0 := by unfold bracket; rw [wz,zw,AddCommGroup.sub_self]
  have hx : bracket (scalar Z) (lift X)=0 := comm_zero_of_eq (lift_commutes_Z (X (K := K) (m := m) (n := n))).symm
  rw [hmu,hw,hx]
  have zz : (scalar (0:𝒪):𝑀)=0 := rfl
  rw [zz,Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero,
    Semiring.add_zero,AddCommMonoid.zero_add,OrdinaryMatrixRing.scalar_one]

private theorem h_lax (mu : I m n → K) (i : I m n) :
    bracket (scalar (constant (H mu i))) (M mu) =
      scalar W*bracket (lift (B mu i)+lift (D mu i)) (lift X) := by
  rw [M_decomposition,comm_add_right,comm_add_right,comm_mul_right,finite_lax_lift]
  have hmu : bracket (scalar (constant (H mu i))) (diagonalParameter mu)=0 := by
    apply comm_zero_of_eq
    apply diag_comm
    intro j
    exact (CurrentSeriesOperators.scalar_central (mu j) _).symm
  have htau : bracket (scalar (constant (H mu i)) : 𝑀) (scalar translation)=0 := by
    rw [comm_scalars,comm_zero_of_eq (const_commutes_translation _)]
    rfl
  have hw : bracket (scalar (constant (H mu i)) : 𝑀) (scalar W)=0 := by
    rw [comm_scalars]
    have e : bracket (constant (H mu i)) W=0 := comm_zero_of_eq (const_commutes_monomial (H mu i) 1)
    rw [e]
    rfl
  rw [hmu,htau,hw,Semiring.zero_mul,AddCommMonoid.zero_add,AddCommMonoid.zero_add,
    AddCommMonoid.zero_add]

private theorem bd_lax (mu : I m n → K) (simple : Function.Injective mu) (i : I m n) :
    bracket (lift (B mu i)+lift (D mu i)) (M mu)=
      -(bracket (projector i) (lift X)) +
        scalar W*bracket (lift (B mu i)+lift (D mu i)) (lift X) := by
  rw [M_decomposition,comm_add_right,comm_add_right,comm_mul_right,parameter_bracket mu simple]
  have htau : bracket (lift (B mu i)+lift (D mu i)) (scalar translation)=0 := by
    rw [← lift_add]
    exact comm_zero_of_eq (lift_commutes_tau _)
  have hw : bracket (lift (B mu i)+lift (D mu i)) (scalar W)=0 := by
    rw [← lift_add]
    exact comm_zero_of_eq (lift_commutes_W _)
  rw [htau,hw,Semiring.zero_mul,Semiring.add_zero,AddCommMonoid.zero_add]

private theorem projector_z_lax (mu : I m n → K) (i : I m n) :
    bracket (scalar Z*projector i) (M mu)=projector i+bracket (projector i) (lift X) := by
  rw [comm_mul_left,spectral_bracket,Semiring.one_mul,M_decomposition,comm_add_right,
    comm_add_right,comm_mul_right]
  have hmu : bracket (projector i) (diagonalParameter mu)=0 :=
    comm_zero_of_eq (projector_commutes _ _)
  have htau : bracket (projector i : 𝑀) (scalar translation)=0 :=
    comm_zero_of_eq (projector_commutes _ _)
  have hw : bracket (projector i : 𝑀) (scalar W)=0 :=
    comm_zero_of_eq (projector_commutes _ _)
  rw [hmu,htau,hw,Semiring.zero_mul,AddCommMonoid.zero_add,AddCommMonoid.zero_add,
    AddCommMonoid.zero_add,← Semiring.mul_assoc,← OrdinaryMatrixRing.scalar_of_mul,zw,
    OrdinaryMatrixRing.scalar_one,Semiring.one_mul,Semiring.add_comm]

/-- The diagonal residue is forced by the commutator of translation
with the inverse Laurent shift. -/
theorem lax (mu : I m n → K) (simple : Function.Injective mu) (i : I m n) :
    bracket (scalar (constant (H mu i))) (M mu)=
      bracket (lift (B mu i)+lift (D mu i)+scalar Z*projector i) (M mu)-projector i := by
  rw [h_lax,comm_add_left (lift (B mu i)+lift (D mu i)) (scalar Z*projector i),
    bd_lax mu simple,projector_z_lax]
  have eq {R : Type} [Ring R] (x y z : R) : z=(-x+z)+(y+x)-y := by grind
  exact eq _ _ _

end QuadraticLaxLaurent

#print axioms QuadraticLaxLaurent.lax
#print axioms QuadraticLaxLaurent.spectral_bracket
