import ManinTwoCopies
import ModeOneCurrent

/-! Right Manin symmetry uses only the first two negative current modes
and their translation relation, so it transports to any evaluation. -/
namespace LocalCurrentManin

open Lean.Grind TensorPresentation
open AffineManinRelations (Index entryParity coordinateParity maninSign)
open ModeOneCurrent (signed_add signed_sub signed_if signed_signed signed_zero bracket_signed_right)
open PBWSupercommutator (bracket)
open OrdinaryMatrixRing (Square)

variable {m n : Nat} {R : Type} [Ring R]
local notation "p" => coordinateParity
local notation "ε" => entryParity
local notation "sg" => PBWSupercommutator.signed
local notation "I" => Index m n

private theorem bracket_signed_left (a b s : Bool) (x y : R) :
    bracket a b (sg s x) y = sg s (bracket a b x y) := by
  cases s
  · rfl
  · exact PBWSupercommutator.bracket_neg_left _ _ _ _

private def A (Z : I → I → R) (i j k l : I) : R := if i=j then sg (p l) (Z k l) else 0
private def B (Z : I → I → R) (i j k l : I) : R := if k=l then sg (p j) (Z i j) else 0
private def C (Z : I → I → R) (i j k l : I) : R := if k=j then sg (xor (p j) (p l)) (Z i l) else 0
private def D (Z : I → I → R) (i j k l : I) : R :=
  if l=i then sg (xor (xor (p j) (p l)) (ε i j && ε k l)) (Z k j) else 0

private theorem sign_A (Z : I → I → R) (i j k l : I) :
    sg (maninSign i j k) (C Z k j i l) = A Z i j k l := by
  unfold C A
  rw [signed_if]
  by_cases h : i=j
  · subst j
    simp only [ite_true, eq_self, signed_signed,maninSign]
    cases p i <;> cases p k <;> cases p l <;> rfl
  · simp [h]

private theorem sign_B (Z : I → I → R) (i j k l : I) :
    sg (maninSign i j k) (D Z k j i l) = B Z i j k l := by
  unfold D B
  rw [signed_if]
  by_cases h : k=l
  · subst l
    simp only [ite_true,eq_self,signed_signed,maninSign]
    change sg (xor (xor (p i && p j) (xor (p i && p k) (p j && p k)))
      (xor (xor (p j) (p k)) (xor (p k) (p j) && xor (p i) (p k)))) (Z i j) = _
    cases p i <;> cases p j <;> cases p k <;> rfl
  · simp [h, Ne.symm h]

private theorem sign_C (Z : I → I → R) (i j k l : I) :
    sg (maninSign i j k) (A Z k j i l) = C Z i j k l := by
  unfold A C
  rw [signed_if]
  by_cases h : k=j
  · subst j
    simp only [ite_true,eq_self,signed_signed,maninSign]
    cases p i <;> cases p k <;> cases p l <;> rfl
  · simp [h]

private theorem sign_D (Z : I → I → R) (i j k l : I) :
    sg (maninSign i j k) (B Z k j i l) = D Z i j k l := by
  unfold B D
  rw [signed_if]
  by_cases h : l=i
  · subst l
    simp only [ite_true,eq_self,signed_signed,maninSign]
    change _ = sg (xor (xor (p j) (p i)) (xor (p i) (p j) && xor (p k) (p i))) (Z k j)
    cases p i <;> cases p j <;> cases p k <;> rfl
  · simp [h, Ne.symm h]

def currentSquare (tau : R) (J : I → I → R) : Square m n R :=
  ⟨fun i j => (if i=j then tau else 0)+sg (p j) (J i j)⟩

/-- The order-two right Manin relation follows from the actual current
brackets in degrees -1 and -2. Scalar diagonal shifts may be included in `J`. -/
theorem currentSquare_manin (tau : R) (J Z : I → I → R)
    (tauJ : ∀ i j, bracket false (ε i j) tau (J i j) = Z i j)
    (JJ : ∀ i j k l, bracket (ε i j) (ε k l) (J i j) (J k l) =
      (if k=j then Z i l else 0)-sg (ε i j && ε k l) (if l=i then Z k j else 0)) :
    ManinTwoCopies.Manin (currentSquare tau J) := by
  have exp (i j k l : I) :
      bracket (ε i j) (ε k l) ((currentSquare tau J).entry i j) ((currentSquare tau J).entry k l) =
        A Z i j k l-B Z i j k l+(C Z i j k l-D Z i j k l) := by
    change bracket (ε i j) (ε k l) ((if i=j then tau else 0)+sg (p j) (J i j))
      ((if k=l then tau else 0)+sg (p l) (J k l)) = _
    simp only [PBWSupercommutator.bracket_add_left,PBWSupercommutator.bracket_add_right,
      bracket_signed_left,bracket_signed_right,signed_add]
    have DD : bracket (ε i j) (ε k l) (if i=j then tau else 0) (if k=l then tau else 0)=0 := by
      by_cases h : i=j <;> by_cases h' : k=l <;>
        simp only [h,h',ite_true,ite_false,PBWSupercommutator.bracket_zero_left,PBWSupercommutator.bracket_zero_right]
      subst j
      subst l
      change bracket (xor (p i) (p i)) (xor (p k) (p k)) tau tau=0
      simp [bracket,PBWSupercommutator.signed,AddCommGroup.sub_self]
    have DE : sg (p l) (bracket (ε i j) (ε k l) (if i=j then tau else 0) (J k l))=A Z i j k l := by
      unfold A
      by_cases h : i=j
      · subst j
        simp only [eq_self,ite_true,show ε i i=false from Bool.xor_self _,tauJ]
      · simp [h,PBWSupercommutator.bracket_zero_left,signed_zero]
    have ED : sg (p j) (bracket (ε i j) (ε k l) (J i j) (if k=l then tau else 0))=-B Z i j k l := by
      unfold B
      by_cases h : k=l
      · subst l
        simp only [eq_self,ite_true,show ε k k=false from Bool.xor_self _,
          PBWSupercommutator.bracket_superantisymm (ε i j) false, tauJ, Bool.and_false]
        cases p j <;> rfl
      · simp [h,PBWSupercommutator.bracket_zero_right,signed_zero,AddCommGroup.neg_zero]
    have EE : sg (p l) (sg (p j) (bracket (ε i j) (ε k l) (J i j) (J k l)))=
        C Z i j k l-D Z i j k l := by
      rw [JJ,signed_signed,signed_sub,signed_if,signed_signed,signed_if]
      rw [Bool.xor_comm (p l) (p j)]
      rfl
    rw [DD,DE,ED,EE,AddCommMonoid.zero_add]
    grind
  intro i j k l
  rw [exp,exp,signed_add,signed_sub,signed_sub,sign_A,sign_B,sign_C,sign_D,AddCommMonoid.add_comm]

/-- The entrywise image of a Manin matrix under a ring map is Manin. -/
theorem map_manin {S : Type} [Ring S] (M : Square m n R) (h : ManinTwoCopies.Manin M)
    (f : R → S) (fadd : ∀ x y, f (x+y)=f x+f y) (fneg : ∀ x, f (-x) = -f x)
    (fmul : ∀ x y, f (x*y)=f x*f y) :
    ManinTwoCopies.Manin (⟨fun i j => f (M.entry i j)⟩ : Square m n S) := by
  have sign (b : Bool) (x : R) : f (sg b x)=sg b (f x) := by
    cases b
    · rfl
    · exact fneg x
  have comm (a b : Bool) (x y : R) : f (bracket a b x y)=bracket a b (f x) (f y) := by
    simp only [bracket,AddCommGroup.sub_eq_add_neg,fadd,fneg,fmul,sign]
  intro i j k l
  exact by simpa only [comm,sign] using congrArg f (h i j k l)

section Source

open NegativeCurrentEvaluation (Source relations modeBracket)
variable {K : Type} [Field K]
local notation "𝒩" => Source K m n
local notation "𝒫" => relations K m n

private abbrev J (r : Nat) (i j : I) : 𝒩 := gen (some ((i,j),r))
private abbrev sourceTau : 𝒩 := gen none

private theorem relation_bracket (a b : NegativeCurrentEvaluation.Mode m n) :
    bracket (NegativeCurrentEvaluation.parity a) (NegativeCurrentEvaluation.parity b)
      (gen (S := 𝒫) a) (gen (S := 𝒫) b) = mk (S := 𝒫) (modeBracket a b) := by
  have e := defining_relation 𝒫 a b
  change _ = sg (NegativeCurrentEvaluation.parity a && NegativeCurrentEvaluation.parity b)
    (gen (S := 𝒫) b * gen (S := 𝒫) a)+mk (S := 𝒫) (modeBracket a b) at e
  unfold bracket
  rw [e,AddCommMonoid.add_comm,AddCommGroup.add_sub_cancel]

private theorem source_tau (i j : I) : bracket false (ε i j) (sourceTau : 𝒩) (J 0 i j) = J 1 i j := by
  have e := relation_bracket (K := K) (none) (some ((i,j),0))
  change bracket false (ε i j) (sourceTau : 𝒩) (J 0 i j) =
    mk (modeBracket none (some ((i,j),0))) at e
  rw [modeBracket,mk_mul,mk_scalar,Nat.zero_add,← Semiring.ofNat_eq_natCast (α := K) 1] at e
  change bracket false (ε i j) (sourceTau : 𝒩) (J 0 i j) = (coeff (1 : K):𝒩) * J 1 i j at e
  rw [coeff_one,Semiring.one_mul] at e
  exact e

private theorem source_pair (i j k l : I) :
    bracket (ε i j) (ε k l) (J (K := K) 0 i j) (J 0 k l) =
      (if k=j then J 1 i l else 0)-sg (ε i j && ε k l) (if l=i then J 1 k j else 0) := by
  have e := relation_bracket (K := K) (some ((i,j),0)) (some ((k,l),0))
  change bracket (ε i j) (ε k l) (J (K := K) 0 i j) (J 0 k l) =
    mk (modeBracket (some ((i,j),0)) (some ((k,l),0))) at e
  rw [e]
  change mk (S := 𝒫) (.add
    (if j=k then .generator (some ((i,l),1)) else .scalar 0)
    (TensorPresentation.signed (!(ε i j && ε k l))
      (if l=i then .generator (some ((k,j),1)) else .scalar 0))) = _
  rw [mk_add]
  have disjunction : (j=k)↔(k=j) := eq_comm
  by_cases h : k=j <;> by_cases h' : l=i <;> cases b : (ε i j && ε k l) <;>
    simp only [disjunction,h,h',ite_true,ite_false,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,TensorPresentation.signed,PBWSupercommutator.signed,mk_neg,
      AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_neg,mk_scalar,coeff_zero] <;> rfl

/-- The negative presentation itself satisfies the Manin relation,
without passing through the full affine enveloping algebra. -/
theorem negative_source_manin : ManinTwoCopies.Manin
    (⟨SugawaraLeadingSymbol.Source.currentMatrix (K := K)⟩ : Square m n 𝒩) := by
  change ManinTwoCopies.Manin (currentSquare (sourceTau : 𝒩) (J 0))
  exact currentSquare_manin _ _ _ source_tau source_pair

/-- The evaluated matrix `τ+μ+wX`, acting on power series, is Manin. -/
theorem evaluated_matrix_manin (mu : I → K) : ManinTwoCopies.Manin
    (⟨SugawaraLeadingSymbol.operatorMatrix mu CurrentSeriesOperators.translation⟩ :
      Square m n (NegativeCurrentEvaluation.Target K m n)) := by
  let M : Square m n 𝒩 := ⟨SugawaraLeadingSymbol.Source.currentMatrix⟩
  let f := NegativeCurrentEvaluation.evaluateCurrent mu
  have h := map_manin M negative_source_manin f
    (NegativeCurrentEvaluation.evaluateCurrent_add mu) (NegativeCurrentEvaluation.evaluateCurrent_neg mu)
    (NegativeCurrentEvaluation.evaluateCurrent_mul mu)
  have exactMatrix : (⟨fun i j => f (M.entry i j)⟩ :
      Square m n (NegativeCurrentEvaluation.Target K m n)) =
      ⟨SugawaraLeadingSymbol.operatorMatrix mu CurrentSeriesOperators.translation⟩ :=
    Square.ext (SugawaraLeadingSymbol.Source.evaluate_current_matrix mu)
  rwa [exactMatrix] at h

end Source

end LocalCurrentManin

#print axioms LocalCurrentManin.currentSquare_manin
#print axioms LocalCurrentManin.negative_source_manin

#print axioms LocalCurrentManin.evaluated_matrix_manin
