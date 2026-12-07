import SeriesCoefficientCommutation
import SugawaraCoefficientEvaluation

/-! The exact negative-current commutator identity sufficient for
commutation of all individual evaluated trace coefficients. -/
namespace SugawaraTraceCommutation

open Lean.Grind TensorPresentation CurrentSeriesOperators NegativeCurrentEvaluation
open SugawaraCoefficientEvaluation (negativeCoefficient negativeCoefficient_evaluation)
open SeriesCoefficientCommutation (polynomial polynomial_as_sum derivative)

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒩" => Source K m n
local notation "𝒰" => Enveloping K m n
local notation "𝒯" => Target K m n
local notation "ℒ" => List (Nat × 𝒰)

private theorem polynomial_append (xs ys : ℒ) :
    polynomial (xs++ys) = polynomial xs+polynomial ys := by
  simp only [polynomial_as_sum,List.map_append]
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih,AddCommMonoid.add_assoc]

private theorem polynomial_left_monomial (a : Nat × 𝒰) (xs : ℒ) :
    monomial a.1 a.2 * polynomial xs = polynomial (xs.map (fun x => (a.1+x.1,a.2*x.2))) := by
  simp only [polynomial_as_sum,List.map_map,Function.comp_def,← MatrixSuperalgebra.leftSum,monomial_mul]

private abbrev IsPoly (F : 𝒯) : Prop := ∃ xs : ℒ, polynomial xs=F

private theorem poly_monomial (j : Nat) (u : 𝒰) : IsPoly (monomial j u) :=
  ⟨[(j,u)], by simp only [polynomial_as_sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    AddCommMonoid.add_zero]⟩

private theorem poly_add {X Y : 𝒯} (x : IsPoly X) (y : IsPoly Y) : IsPoly (X+Y) := by
  obtain ⟨xs,rfl⟩ := x
  obtain ⟨ys,rfl⟩ := y
  exact ⟨xs++ys,polynomial_append xs ys⟩

private theorem poly_mul {X Y : 𝒯} (x : IsPoly X) (y : IsPoly Y) : IsPoly (X*Y) := by
  obtain ⟨xs,rfl⟩ := x
  obtain ⟨ys,rfl⟩ := y
  induction xs with
  | nil =>
    change IsPoly ((0 : 𝒯)*polynomial ys)
    rw [Semiring.zero_mul]
    exact ⟨[],rfl⟩
  | cons a xs ih =>
    have step : polynomial (a::xs) = monomial a.1 a.2+polynomial xs := by
      simp only [polynomial_as_sum,List.map_cons,List.sum_cons]
    rw [step,Semiring.right_distrib]
    exact poly_add ⟨_,(polynomial_left_monomial a ys).symm⟩ ih

private theorem poly_eval_word (mu : Index m n → K) (xs : List (AffineNegativeEnergy.Letter m n)) :
    IsPoly (evaluateCurrent mu (PBWSpanning.wordValue (fun x => gen (S := relations K m n) (some x)) xs)) := by
  induction xs with
  | nil => exact poly_monomial 0 1
  | cons a xs ih =>
    change IsPoly (evaluateCurrent mu (gen (some a)*PBWSpanning.wordValue (fun x => gen (some x)) xs))
    rw [evaluateCurrent_mul,evaluateCurrent_mode]
    exact poly_mul (poly_add (poly_monomial _ _) (poly_monomial _ _)) ih

private theorem poly_eval_coefficient (mu : Index m n → K) (k q : Nat) :
    IsPoly (evaluateCurrent mu (negativeCoefficient k q)) := by
  unfold negativeCoefficient
  generalize (SugawaraNormalEnergy.traceNormalForm (K := K) (m := m) (n := n) k).filter
    (fun t => decide (t.power=q)) = ts
  induction ts with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,evaluateCurrent_add]
    apply poly_add _ ih
    change IsPoly (evaluateCurrent mu (coeff a.scalar *
      PBWSpanning.wordValue (fun x => gen (S := relations K m n) (some x)) a.letters))
    rw [evaluateCurrent_mul]
    exact poly_mul (poly_monomial 0 (coeff a.scalar)) (poly_eval_word mu a.letters)

/-- The repeated adjoint action of the source translation. -/
def translated : Nat → 𝒩 → 𝒩
  | 0, C => C
  | r+1, C => gen none * translated r C - translated r C * gen none

private theorem evaluate_translated (mu : Index m n → K) (r : Nat) (C : 𝒩) :
    evaluateCurrent mu (translated r C) = derivative r (evaluateCurrent mu C) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [translated,AddCommGroup.sub_eq_add_neg,evaluateCurrent_add,evaluateCurrent_neg,
      evaluateCurrent_mul,evaluateCurrent_mul,evaluateCurrent_tau,ih]
    rfl

variable [IsCharP K 0]

/-- If the strictly negative normal elements commute with every translation
iterate of one another, then all scalar coefficients of their one-point
series commute individually. -/
theorem evaluated_trace_commutes_of_translated_negative
    (h : ∀ k l r, negativeCoefficient (K := K) (m := m) (n := n) k 0 * translated r (negativeCoefficient l 0) =
      translated r (negativeCoefficient l 0)*negativeCoefficient k 0)
    (mu : Index m n → K) (k d l e : Nat) :
    SugawaraLeadingSymbol.quantumTraceCoefficient mu k d * SugawaraLeadingSymbol.quantumTraceCoefficient mu l e =
      SugawaraLeadingSymbol.quantumTraceCoefficient mu l e * SugawaraLeadingSymbol.quantumTraceCoefficient mu k d := by
  obtain ⟨xs,hx⟩ := poly_eval_coefficient mu k 0
  obtain ⟨ys,hy⟩ := poly_eval_coefficient mu l 0
  have commute (r : Nat) : polynomial xs * derivative r (polynomial ys) =
      derivative r (polynomial ys)*polynomial xs := by
    have eq := congrArg (evaluateCurrent mu) (h k l r)
    simpa only [evaluateCurrent_mul,evaluate_translated,← hx,← hy] using eq
  simpa only [hx,hy,negativeCoefficient_evaluation] using
    SeriesCoefficientCommutation.coefficients_commute_of_derivatives xs ys commute d e

end SugawaraTraceCommutation

#print axioms SugawaraTraceCommutation.evaluated_trace_commutes_of_translated_negative
