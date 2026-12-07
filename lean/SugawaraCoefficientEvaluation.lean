import SugawaraNormalGrouping

/-! Right-normal coefficients are represented in the negative current
presentation before applying either the affine inclusion or evaluation. -/
namespace SugawaraCoefficientEvaluation

open Lean.Grind TensorPresentation CurrentSeriesOperators
open NegativeCurrentEvaluation (Index Source Target evaluateCurrent evaluateCurrent_add
  evaluateCurrent_zero evaluateCurrent_mul evaluateCurrent_tau)
open SugawaraNormalEnergy (NormalTerm termValue normalValue traceNormalForm traceNormalForm_value
  vacuumCoefficient)
open AffineTranslation (includeAffine includeNegative includeAffine_mul includeAffine_add includeAffine_coeff
  includeNegative_mul includeNegative_add includeNegative_zero includeAffine_mode includeNegative_mode)

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒩" => Source K m n
local notation "𝒫" => NegativeCurrentEvaluation.relations K m n
local notation "𝒯" => Target K m n
local notation "𝒜" => CriticalAffineVacuum.Affine K m n

private def word (xs : List (AffineNegativeEnergy.Letter m n)) : 𝒩 :=
  PBWSpanning.wordValue (fun x => gen (S := 𝒫) (some x)) xs

private def residue (t : NormalTerm K m n) : 𝒩 := coeff t.scalar * word t.letters

private def rightTau : 𝒩 := gen none

/-- The order-`q` normal coefficient written solely in negative modes. -/
def negativeCoefficient (k q : Nat) : 𝒩 :=
  (((traceNormalForm k).filter (fun t => decide (t.power=q))).map residue).sum

private theorem include_word (xs : List (AffineNegativeEnergy.Letter m n)) :
    includeNegative (word (K := K) xs) = includeAffine (AffineNegativeEnergy.word xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change includeNegative (gen (some a)*word xs) =
      includeAffine (AffineNegativeEnergy.letter a*AffineNegativeEnergy.word xs)
    rw [includeNegative_mul,includeAffine_mul,ih,AffineNegativeEnergy.letter,includeAffine_mode]
    rfl

private theorem include_residue (t : NormalTerm K m n) :
    includeNegative (residue t) = includeAffine (coeff t.scalar*AffineNegativeEnergy.word t.letters) := by
  unfold residue
  rw [includeNegative_mul,includeAffine_mul,include_word,includeAffine_coeff]
  rfl

theorem negativeCoefficient_inclusion (k q : Nat) :
    includeNegative (negativeCoefficient (K := K) (m := m) (n := n) k q) =
      includeAffine (vacuumCoefficient k q) := by
  unfold negativeCoefficient vacuumCoefficient
  generalize (traceNormalForm (K := K) (m := m) (n := n) k).filter
    (fun t => decide (t.power=q)) = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,includeNegative_add,includeAffine_add,include_residue,ih]

private theorem term_eq_residue (t : NormalTerm K m n) :
    termValue t = residue t * rightTau ^ t.power := (Semiring.mul_assoc _ _ _).symm

private theorem evaluation_term (mu : Index m n → K) (t : NormalTerm K m n) (d : Nat) :
    noDerivative (evaluateCurrent mu (termValue t)) d =
      if t.power=0 then noDerivative (evaluateCurrent mu (residue t)) d else 0 := by
  rw [term_eq_residue]
  cases power : t.power with
  | zero => rw [Semiring.pow_zero,Semiring.mul_one,ite_eq_left rfl]
  | succ q =>
    rw [Semiring.pow_succ,← Semiring.mul_assoc,evaluateCurrent_mul]
    change noDerivative (evaluateCurrent mu (residue t * rightTau ^ q) *
      evaluateCurrent mu (gen (S := 𝒫) none)) d = _
    rw [evaluateCurrent_tau,noDerivative_right_translation,ite_eq_right (Nat.succ_ne_zero q)]

private theorem evaluation_list (mu : Index m n → K) (ts : List (NormalTerm K m n)) (d : Nat) :
    noDerivative (evaluateCurrent mu (normalValue ts)) d =
      noDerivative (evaluateCurrent mu (((ts.filter (fun t => decide (t.power=0))).map residue).sum)) d := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [normalValue,List.map_cons,List.sum_cons,evaluateCurrent_add]
    change noDerivative (evaluateCurrent mu (termValue t)) d+
      noDerivative (evaluateCurrent mu (normalValue ts)) d=_
    rw [evaluation_term,ih]
    by_cases h : t.power=0
    · rw [ite_eq_left h]
      simp only [List.filter_cons,decide_eq_true h,ite_true,List.map_cons,List.sum_cons,evaluateCurrent_add]
      rfl
    · rw [ite_eq_right h,AddCommMonoid.zero_add]
      simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false]

/-- The evaluated supertrace coefficient is exactly evaluation of the
right-normal constant coefficient from the same affine trace. -/
theorem negativeCoefficient_evaluation (mu : Index m n → K) (k d : Nat) :
    noDerivative (evaluateCurrent mu (negativeCoefficient k 0)) d =
      SugawaraLeadingSymbol.quantumTraceCoefficient mu k d := by
  rw [← SugawaraLeadingSymbol.Source.quantumTraceCoefficient_evaluation,
    ← traceNormalForm_value]
  exact (evaluation_list mu (traceNormalForm k) d).symm

end SugawaraCoefficientEvaluation

#print axioms SugawaraCoefficientEvaluation.negativeCoefficient_inclusion
#print axioms SugawaraCoefficientEvaluation.negativeCoefficient_evaluation
