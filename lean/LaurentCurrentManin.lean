import LaurentCurrentOperators
import LocalCurrentManin
import CanonicalTensor

/-! Right Manin symmetry and the central half on the concrete Laurent
coefficient model of the one-point differential operator. -/
namespace LaurentCurrentManin

open Lean.Grind TensorPresentation
open CurrentSeriesOperators (Operator constant scalar_central)
open LaurentCurrentOperators (monomial translation)
open AffineManinRelations (Index entryParity coordinateParity)
open OrdinaryMatrixRing (Square)
open LocalCurrentManin (currentSquare currentSquare_manin)
open ModeOneCurrent (signed_add signed_sub signed_if signed_signed signed_zero)
open PBWSupercommutator (bracket)
attribute [local instance] Ring.intCast

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Index m n
local notation "𝒰" => Enveloping K m n
local notation "𝒫" => envelopingRelations (K := K) m n
local notation "𝒪" => Operator 𝒫
local notation "π" => coordinateParity
local notation "ε" => entryParity
local notation "sg" => PBWSupercommutator.signed

private abbrev X (i j : I) : 𝒰 := gen (i,j)
private abbrev J0 (i j : I) : 𝒪 := monomial 1 (X i j)
private abbrev Z (i j : I) : 𝒪 := monomial 2 (X i j)
private def offset (mu : I → K) (i j : I) : 𝒪 :=
  if i=j then constant (coeff (sg (π i) (mu i))) else 0
private def J (mu : I → K) (i j : I) : 𝒪 := J0 i j+offset mu i j

private theorem comm_c_left (c : K) (q : Bool) (x : 𝒪) :
    bracket false q (constant (coeff c)) x=0 := by
  change constant (coeff c)*x-x*constant (coeff c)=0
  rw [scalar_central,AddCommGroup.sub_self]

private theorem comm_c_right (c : K) (q : Bool) (x : 𝒪) :
    bracket q false x (constant (coeff c))=0 := by
  unfold bracket
  rw [Bool.and_false]
  change x*constant (coeff c)-constant (coeff c)*x=0
  rw [scalar_central,AddCommGroup.sub_self]

private theorem comm_offset_left (mu : I → K) (i j : I) (q : Bool) (x : 𝒪) :
    bracket (ε i j) q (offset mu i j) x=0 := by
  unfold offset
  by_cases h : i=j
  · subst j
    simp only [eq_self,ite_true,show ε i i=false from Bool.xor_self _,comm_c_left]
  · simp only [h,ite_false,PBWSupercommutator.bracket_zero_left]

private theorem comm_offset_right (mu : I → K) (i j : I) (q : Bool) (x : 𝒪) :
    bracket q (ε i j) x (offset mu i j)=0 := by
  unfold offset
  by_cases h : i=j
  · subst j
    simp only [eq_self,ite_true,show ε i i=false from Bool.xor_self _,comm_c_right]
  · simp only [h,ite_false,PBWSupercommutator.bracket_zero_right]

private theorem tauJ (mu : I → K) (i j : I) :
    bracket false (ε i j) translation (J mu i j) = Z i j := by
  unfold J
  rw [PBWSupercommutator.bracket_add_right,comm_offset_right,Semiring.add_zero]
  change translation*monomial 1 (X i j)-monomial 1 (X i j)*translation=Z i j
  rw [LaurentCurrentOperators.translation_monomial,Ring.intCast_one,coeff_one,Semiring.one_mul]
  rfl

private theorem monomial_signed (k : Int) (q : Bool) (x : 𝒰) :
    sg q (monomial k x)=monomial k (sg q x) := by
  cases q
  · rfl
  · exact (LaurentCurrentOperators.monomial_neg _ _).symm

private theorem JJ (mu : I → K) (i j k l : I) :
    bracket (ε i j) (ε k l) (J mu i j) (J mu k l) =
      (if k=j then Z i l else 0)-sg (ε i j && ε k l) (if l=i then Z k j else 0) := by
  unfold J
  simp only [PBWSupercommutator.bracket_add_left,PBWSupercommutator.bracket_add_right,
    comm_offset_left,comm_offset_right,Semiring.add_zero]
  have unit := CanonicalTensor.enveloping_matrix_unit_relations (K := K) (m := m) (n := n) i j k l
  change bracket (ε i j) (ε k l) (X (K := K) i j) (X k l) =
    (if j=k then X i l else 0)-sg (ε i j && ε k l) (if l=i then X k j else 0) at unit
  have conv (a b : 𝒰) (q : Bool) :
      monomial (1+1) a-sg q (monomial (1+1) b)=monomial 2 (a-sg q b) := by
    rw [monomial_signed,AddCommGroup.sub_eq_add_neg,AddCommGroup.sub_eq_add_neg,
      ← LaurentCurrentOperators.monomial_neg,← LaurentCurrentOperators.monomial_add]
    rfl
  change monomial 1 (X i j)*monomial 1 (X k l)-
    sg (ε i j && ε k l) (monomial 1 (X k l)*monomial 1 (X i j)) = _
  rw [LaurentCurrentOperators.monomial_mul,LaurentCurrentOperators.monomial_mul,conv]
  change monomial 2 (bracket (ε i j) (ε k l) (X i j) (X k l)) = _
  rw [unit]
  by_cases h : k=j <;> by_cases h' : l=i <;>
    simp only [h,h',eq_comm (a := j) (b := k),ite_true,ite_false,AddCommGroup.sub_eq_add_neg,
      LaurentCurrentOperators.monomial_add,LaurentCurrentOperators.monomial_neg,
      LaurentCurrentOperators.monomial_zero,← monomial_signed,signed_zero] <;> rfl

private theorem signed_constant (q : Bool) (c : K) :
    sg q (constant (coeff (S := 𝒫) c)) = constant (coeff (sg q c)) := by
  cases q
  · rfl
  · change -(constant (coeff c : 𝒰))=constant (coeff (-c))
    rw [coeff_neg]
    exact (CurrentSeriesOperators.monomial_neg 0 (coeff (S := 𝒫) c)).symm

/-- The Laurent differential Lax matrix satisfies the evaluated Manin
relation over every ground field. -/
theorem matrix_manin (mu : I → K) : ManinTwoCopies.Manin
    (⟨LaurentCurrentOperators.operatorMatrix mu⟩ : Square m n 𝒪) := by
  have eq : currentSquare translation (J mu) =
      (⟨LaurentCurrentOperators.operatorMatrix mu⟩ : Square m n 𝒪) := by
    apply Square.ext
    intro i j
    unfold currentSquare LaurentCurrentOperators.operatorMatrix MatrixSuperalgebra.mAdd
      BerezinianReduction.diagonal J
    change (if i=j then translation else 0)+sg (π j) (J0 i j+offset mu i j) =
      (if i=j then constant (coeff (mu i))+translation else 0)+monomial 1 (sg (π j) (X i j))
    rw [signed_add,monomial_signed]
    unfold offset
    by_cases h : i=j
    · subst j
      simp only [eq_self,ite_true,signed_constant,signed_signed,Bool.xor_self]
      change translation+(monomial 1 (sg (π i) (X i i))+constant (coeff (mu i))) = _
      grind
    · simp [h,signed_zero,Semiring.add_zero]
  rw [← eq]
  exact currentSquare_manin _ _ _ (tauJ mu) (JJ mu)

/-- The central inverse of twice the identity operator. -/
def half : 𝒪 := constant (coeff (((1 : K)+1)⁻¹))

theorem half_central (Y : 𝒪) : half*Y=Y*half := scalar_central _ Y

variable [IsCharP K 0]

theorem half_doubles : half (K := K) (m := m) (n := n)*(1+1)=1 := by
  have nonzero : (1 : K)+1≠0 := by
    intro hz
    have e := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at e
    exact (by decide : ¬ (2 % 0 = 0)) (e.mp hz)
  change CurrentSeriesOperators.monomial 0 (coeff (S := 𝒫) (((1 : K)+1)⁻¹))*
    (CurrentSeriesOperators.monomial 0 (coeff (1 : K))+CurrentSeriesOperators.monomial 0 (coeff (1 : K)))=
      CurrentSeriesOperators.monomial 0 (coeff (1 : K))
  rw [← CurrentSeriesOperators.monomial_add,← coeff_add,CurrentSeriesOperators.monomial_mul,
    Nat.zero_add,← coeff_mul,CommSemiring.mul_comm,Field.mul_inv_cancel nonzero]

end LaurentCurrentManin

#print axioms LaurentCurrentManin.matrix_manin
#print axioms LaurentCurrentManin.half_doubles
#print axioms LaurentCurrentManin.half_central
