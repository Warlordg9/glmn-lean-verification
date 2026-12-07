import SugawaraTraceCommutation
import SugawaraAllModeSingularity
import SingularVacuumClosure

/-! Translation preserves the critical vacuum ideal and singularity of
the concrete negative-current Segal–Sugawara representatives. -/
namespace TranslatedSugawaraSingularity

open Lean.Grind TensorPresentation
open NegativeCurrentEvaluation (Source)
open AffineTranslation (Extended mode tau includeAffine includeAffine_mode includeAffine_zero
  includeAffine_add includeAffine_neg includeAffine_mul includeNegative includeNegative_tau
  includeNegative_add includeNegative_neg includeNegative_mul)
open SugawaraCoefficientEvaluation (negativeCoefficient negativeCoefficient_inclusion)
open SugawaraTraceCommutation (translated)

attribute [local instance] Ring.intCast
variable {K : Type} [Field K] {m n : Nat}
local notation "𝒩" => Source K m n
local notation "𝒱" => Extended K m n
local notation "I" => ExtendedAffineVacuum.VacuumIdeal

private theorem ideal_inclusion {x : CriticalAffineVacuum.Affine K m n}
    (hx : CriticalAffineVacuum.VacuumIdeal x) : I (includeAffine x) := by
  induction hx with
  | zero => exact .zero
  | generator a r hr => exact .generator a r hr
  | add _ _ ax ay =>
    rw [includeAffine_add]
    exact .add ax ay
  | neg _ ax =>
    rw [includeAffine_neg]
    exact .neg ax
  | leftMul c _ ax =>
    rw [includeAffine_mul]
    exact .leftMul (includeAffine c) ax

private theorem current_tau (a : Root m n) (r : Int) :
    mode (K := K) a r * tau =
      tau * mode a r - coeff (Int.cast (R := K) (-r)) * mode a (r-1) := by
  have eq := AffineTranslation.tau_commutator (K := K) a r
  grind

/-- The nonnegative-current ideal is stable under right multiplication by
translation because a positive mode drops by one and mode zero commutes. -/
theorem ideal_right_tau {x : 𝒱} (hx : I x) : I (x*tau) := by
  induction hx with
  | zero =>
    rw [Semiring.zero_mul]
    exact .zero
  | generator a r hr =>
    rw [current_tau]
    apply ExtendedAffineVacuum.VacuumIdeal.add (.leftMul _ (.generator _ _ hr))
    apply ExtendedAffineVacuum.VacuumIdeal.neg
    by_cases zero : r=0
    · rw [zero,Int.neg_zero,Ring.intCast_zero,coeff_zero,Semiring.zero_mul]
      exact .zero
    · exact .leftMul _ (.generator _ _ (by omega))
  | add _ _ ax ay =>
    rw [Semiring.right_distrib]
    exact .add ax ay
  | neg _ ax =>
    rw [Ring.neg_mul]
    exact .neg ax
  | leftMul c _ ax =>
    rw [Semiring.mul_assoc]
    exact .leftMul c ax

/-- In the extended critical vacuum, every nonnegative mode kills `x`. -/
def SingularRepresentative (x : 𝒱) : Prop :=
  ∀ (a : Root m n) (r : Int), 0≤r → I (mode a r*x)

theorem translated_singular {x : 𝒱} (hx : SingularRepresentative x) :
    SingularRepresentative (tau*x-x*tau) := by
  intro a r hr
  have eq : mode (K := K) a r * (tau*x-x*tau) =
      tau * (mode a r*x) - (coeff (Int.cast (R := K) (-r)) * mode a (r-1))*x - (mode a r*x)*tau := by
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,← Semiring.mul_assoc]
    rw [current_tau]
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
  rw [eq,AddCommGroup.sub_eq_add_neg,AddCommGroup.sub_eq_add_neg]
  apply ExtendedAffineVacuum.VacuumIdeal.add _ (.neg (ideal_right_tau (hx a r hr)))
  apply ExtendedAffineVacuum.VacuumIdeal.add (.leftMul tau (hx a r hr))
  apply ExtendedAffineVacuum.VacuumIdeal.neg
  by_cases zero : r=0
  · rw [zero,Int.neg_zero,Ring.intCast_zero,coeff_zero,Semiring.zero_mul,Semiring.zero_mul]
    exact .zero
  · rw [Semiring.mul_assoc]
    exact .leftMul _ (hx a (r-1) (by omega))

variable [IsCharP K 0]

/-- Every iterated translation of every affine normal coefficient is
singular in the extended critical vacuum. -/
theorem translated_coefficient_singular (k q t : Nat) (hq : q≤k) :
    SingularRepresentative (includeNegative (translated t (negativeCoefficient (K := K) (m := m) (n := n) k q))) := by
  induction t with
  | zero =>
    rw [translated,negativeCoefficient_inclusion]
    intro a r hr
    have h := (SingularVacuumClosure.singular_iff _).1
      (SugawaraAllModeSingularity.generalized_sugawara_singular (K := K) (m := m) (n := n) k q hq)
    have k := ideal_inclusion (h a r hr)
    rwa [includeAffine_mul,includeAffine_mode] at k
  | succ t ih =>
    rw [translated,AddCommGroup.sub_eq_add_neg,includeNegative_add,includeNegative_neg,
      includeNegative_mul,includeNegative_mul,includeNegative_tau]
    exact translated_singular ih

end TranslatedSugawaraSingularity

#print axioms TranslatedSugawaraSingularity.ideal_right_tau
#print axioms TranslatedSugawaraSingularity.translated_coefficient_singular
