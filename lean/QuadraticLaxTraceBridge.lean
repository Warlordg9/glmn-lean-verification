import ShiftedTraceContraction
import QuadraticLaxLaurent

/-! The covariance-defect contraction for the actual Laurent
differential matrix and the finite row-column Lax operator. -/
namespace QuadraticLaxTraceBridge

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open QuadraticLaxLaurent (lift M W diagonalParameter)
open QuadraticLaxFinite (B X weight)
open CurrentSeriesOperators (Operator constant scalar_central)
open OrdinaryMatrixRing (Square scalar entry_add)
open SugawaraZeroMode (Covariant supertrace)
open LaurentCurrentOperators (monomial translation)
open ShiftedCovariance (matrixUnit defect shifted_matrix_defect covariant_column covariant_scaled)
open ShiftedTraceContraction (rowColumn rowColumn_entry rowColumn_trace_power)

attribute [local instance] Semiring.npow Semiring.natCast Ring.intCast

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "𝒱" => Enveloping K m n
local notation "𝒫" => envelopingRelations (K := K) m n
local notation "𝒪" => Operator 𝒫
local notation "𝕄" => Square m n 𝒪
local notation "sg" => PBWSupercommutator.signed
private abbrev p (a : I) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) a
private abbrev ep (a b : I) := rootParity ((a,b) : Root m n)
private abbrev E (a b : I) : 𝒱 := CanonicalTensor.envelopingUnits K a b
private abbrev coeffOperator (a : K) : 𝒪 := constant (coeff a)
private abbrev unitOperator (a b : I) : 𝒪 := constant (E a b)
local notation "C" => coeffOperator (K := K) (m := m) (n := n)
local notation "EU" => unitOperator (K := K) (m := m) (n := n)

private theorem add_const (x y : 𝒱) : constant (x+y)=constant x+constant y :=
  CurrentSeriesOperators.monomial_add 0 x y
private theorem neg_const (x : 𝒱) : constant (-x)= -constant x :=
  CurrentSeriesOperators.monomial_neg 0 x
private theorem zero_const : constant (0 : 𝒱)=0 := CurrentSeriesOperators.monomial_zero 0
private theorem sub_const (x y : 𝒱) : constant (x-y)=constant x-constant y := by
  simp only [AddCommGroup.sub_eq_add_neg,add_const,neg_const]
private theorem coeff_sub (x y : K) : (coeff (x-y) : 𝒱)=coeff x-coeff y := by
  simp only [AddCommGroup.sub_eq_add_neg,coeff_add,coeff_neg]
private theorem mul_const (x y : 𝒱) : constant (x*y)=constant x*constant y :=
  (CurrentSeriesOperators.monomial_mul 0 0 x y).symm
private theorem sg_const (bit : Bool) (x : 𝒱) : constant (sg bit x)=sg bit (constant x) := by
  cases bit
  · rfl
  · exact neg_const _
private theorem ite_const (P : Prop) [Decidable P] (x : 𝒱) :
    constant (if P then x else 0) = if P then constant x else 0 := by
  by_cases h : P <;> simp [h,zero_const]

private theorem sign_scale (b : Bool) (x : 𝒱) :
    (coeff (sg b (1 : K)) : 𝒱)*x = sg b x := by
  cases b <;> simp [PBWSupercommutator.signed,coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul]

private theorem X_lift_entry (a b : I) :
    (lift (X (K := K))).entry a b = sg (p b) (EU a b) := by
  change constant ((coeff (sg (p b) (1 : K)) : 𝒱)*E a b) = _
  rw [sign_scale,sg_const]

private theorem units_constant : CanonicalTensor.MatrixUnitRelations EU := by
  intro u v a b
  have eq := congrArg (fun z : 𝒱 => constant z)
    (CanonicalTensor.enveloping_matrix_unit_relations (K := K) (m := m) (n := n) u v a b)
  change constant (E u v*E a b - sg (ep u v && ep a b) (E a b*E u v)) =
    constant ((if v=a then E u b else 0) - sg (ep u v && ep a b) (if b=u then E a v else 0)) at eq
  simp only [sub_const,mul_const,sg_const,ite_const] at eq
  exact eq

private theorem const_commutes_W (a : 𝒱) : constant a*(W : 𝒪)=W*constant a := by
  rw [W,← LaurentCurrentOperators.constant_eq,LaurentCurrentOperators.monomial_mul,
    LaurentCurrentOperators.monomial_mul]
  simp only [Int.zero_add,Int.add_zero,Semiring.one_mul,Semiring.mul_one]

private theorem const_commutes_translation (a : 𝒱) : constant a*translation=translation*constant a := by
  have h := LaurentCurrentOperators.translation_monomial (K := K) (P := 𝒫) 0 a
  rw [LaurentCurrentOperators.constant_eq,Ring.intCast_zero,coeff_zero,Semiring.zero_mul,
    LaurentCurrentOperators.monomial_zero] at h
  exact (AddCommGroup.sub_eq_zero_iff.1 h).symm

theorem Laurent_defect_seed (mu : I → K) (u v : I) :
    defect (EU u v) u v (M mu) = matrixUnit v u (C (mu v)-C (mu u)) := by
  let A : 𝕄 := scalar translation+scalar W*lift X
  have eq : M mu = A + diagonalParameter mu := by
    rw [QuadraticLaxLaurent.M_decomposition]
    change diagonalParameter mu+scalar translation+scalar W*lift X =
      (scalar translation+scalar W*lift X)+diagonalParameter mu
    grind
  have covX : Covariant (EU u v) u v (lift (X (K := K) (m := m) (n := n))).entry := by
    rw [show (lift (X (K := K))).entry = (fun a b => sg (p b) (EU a b)) from
      funext (fun a => funext (X_lift_entry a))]
    exact covariant_column _ units_constant u v
  have covW : Covariant (EU u v) u v (scalar W*lift X).entry :=
    covariant_scaled _ _ u v _ (const_commutes_W _) covX
  have covTau : Covariant (EU u v) u v (scalar translation : 𝕄).entry := by
    apply SugawaraZeroMode.covariant_scalar_diagonal
    rw [bracket,Bool.and_false]
    change EU u v*translation-translation*EU u v=0
    rw [const_commutes_translation,AddCommGroup.sub_self]
  have cov : Covariant (EU u v) u v A.entry :=
    SugawaraZeroMode.covariant_add _ _ _ _ _ covTau covW
  rw [eq]
  exact shifted_matrix_defect (EU u v) u v A (fun j => C (mu j)) cov
    (fun j => (scalar_central (mu j) (EU u v)).symm)

theorem rowColumn_eq_lift_B (mu : I → K) (i : I) :
    rowColumn i (fun j => C (weight mu i j)) EU = lift (B mu i) := by
  apply Square.ext
  intro a b
  have zero : C (weight mu i i)=0 := by
    rw [QuadraticLaxFinite.weight_self]
    exact zero_const
  rw [rowColumn_entry i _ _ zero]
  change _ = constant ((B mu i).entry a b)
  rw [QuadraticLaxFinite.B_entry,add_const,ite_const,ite_const,mul_const,mul_const]
  change _ = (if a=i then C (weight mu i b)*(lift X).entry a b else 0) +
    (if b=i then C (weight mu i a)*(lift X).entry a b else 0)
  rw [X_lift_entry]

theorem B_trace_power (mu : I → K) (simple : Function.Injective mu) (i : I) (k : Nat) :
    supertrace ((lift (B mu i))*(M mu)^k-(M mu)^k*(lift (B mu i))).entry =
      sg (p i) ((List.finRange k).map (fun l =>
        ((M mu)^l.val).entry i i*supertrace (((M mu)^(k-1-l.val)).entry) -
          supertrace (((M mu)^(k-1-l.val)).entry)*((M mu)^l.val).entry i i)).sum := by
  have inverse (j : I) (ne : j≠i) : C (weight mu i j)*(C (mu i)-C (mu j))=1 := by
    have dnz : mu i-mu j≠0 := by
      intro h
      exact ne ((simple (AddCommGroup.sub_eq_zero_iff.1 h)).symm)
    change constant (coeff (weight mu i j))* (constant (coeff (mu i))-constant (coeff (mu j)))=1
    rw [← sub_const,← mul_const,← coeff_sub,← coeff_mul,QuadraticLaxFinite.weight,
      CommSemiring.mul_comm _ (mu i-mu j),Field.mul_inv_cancel dnz,coeff_one]
    rfl
  rw [← rowColumn_eq_lift_B mu i]
  exact rowColumn_trace_power i (fun j => C (weight mu i j)) (fun j => C (mu j)) EU
    (M mu) k (fun j => scalar_central (weight mu i j)) (fun j => scalar_central (mu j))
    inverse (Laurent_defect_seed mu)

end QuadraticLaxTraceBridge

#print axioms QuadraticLaxTraceBridge.Laurent_defect_seed
#print axioms QuadraticLaxTraceBridge.rowColumn_eq_lift_B
#print axioms QuadraticLaxTraceBridge.B_trace_power
