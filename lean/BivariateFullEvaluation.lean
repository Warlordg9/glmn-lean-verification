import BivariateDehomogenization

/-! Evaluation of the literal bivariate coefficient ring at an
arbitrary point. Finite support makes evaluation independent of the
chosen list of terms, including lists with duplicate exponents. -/
namespace BivariateFullEvaluation
open Lean.Grind BivariateTotalDegree BivariateDehomogenization
open SuperMonomials (promote coefficient termCoefficient multiplyPolynomials addExponents
  scalarPolynomial zeroPowers)
open MatrixSuperalgebra (sumAdd sumPoint sumZeros rightSum leftSum)

variable {R : Type} [CommRing R]

private def unique {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | x :: xs => if x ∈ unique xs then unique xs else x :: unique xs

private theorem unique_mem {X : Type} [DecidableEq X] (xs : List X) (x : X) :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold unique
    split <;> simp_all only [List.mem_cons]
    rename_i h
    constructor
    · exact Or.inr
    · rintro (rfl | h')
      · exact ih.1 h
      · exact h'

private theorem unique_nodup {X : Type} [DecidableEq X] (xs : List X) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold unique
    split
    · exact ih
    · exact List.nodup_cons.2 ⟨by assumption,ih⟩

private def support (xs : Raw R) : List Powers := xs.filterMap (fun x => x.map (·.powers))

omit [CommRing R] in
private theorem power_mem_support (xs : Raw R) (u : Term R) (h : some u ∈ xs) :
    u.powers ∈ support xs :=
  List.mem_filterMap.2 ⟨some u,h,rfl⟩

private theorem sum_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → R) :
    (xs.map (fun i => (ys.map (f i)).sum)).sum =
      (ys.map (fun j => (xs.map (fun i => f i j)).sum)).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,sumZeros]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,sumAdd]

private def weightSum (w : Powers → R) (xs : Raw R) : R :=
  (xs.map (fun a => match a with | none => 0 | some u => u.coefficient*w u.powers)).sum

private theorem expansion [DecidableEq Powers] (w : Powers → R) (xs : Raw R)
    (idx : List Powers) (distinct : idx.Nodup) (complete : ∀ p ∈ support xs, p ∈ idx) :
    weightSum w xs = (idx.map (fun p => coefficient xs p*w p)).sum := by
  classical
  unfold weightSum coefficient
  simp only [← rightSum]
  rw [sum_swap idx xs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  cases a with
  | none => simp only [termCoefficient,Semiring.zero_mul,sumZeros]
  | some u =>
    have eq (p : Powers) : termCoefficient p (some u)*w p =
        if p = u.powers then u.coefficient*w u.powers else 0 := by
      by_cases h : p = u.powers
      · subst p
        simp [termCoefficient]
      · simp [termCoefficient,h,Ne.symm h,Semiring.zero_mul]
    simp only [eq]
    exact (sumPoint idx u.powers _ distinct (complete _ (power_mem_support xs u ha))).symm

private theorem weightSum_congr (w : Powers → R) (xs ys : Raw R)
    (h : ∀ p, coefficient xs p = coefficient ys p) : weightSum w xs = weightSum w ys := by
  classical
  let idx := unique (support xs ++ support ys)
  have distinct := unique_nodup (support xs ++ support ys)
  have hx : ∀ p ∈ support xs, p ∈ idx := fun p hp =>
    (unique_mem _ _).2 (List.mem_append.2 (Or.inl hp))
  have hy : ∀ p ∈ support ys, p ∈ idx := fun p hp =>
    (unique_mem _ _).2 (List.mem_append.2 (Or.inr hp))
  rw [expansion w xs idx distinct hx,expansion w ys idx distinct hy]
  simp only [h]

private def monomialValue (x t : R) (p : Powers) : R := x^(p 0) * t^(p 1)

noncomputable def evaluate (x t : R) (f : Polynomial R) : R :=
  Quotient.liftOn f (weightSum (monomialValue x t)) (fun a b h => weightSum_congr _ a b h)

private def termValue (x t : R) : Option (Term R) → R
  | none => 0
  | some u => u.coefficient * monomialValue x t u.powers

private theorem termValue_mul (x t : R) (a b : Option (Term R)) :
    termValue x t (SuperMonomials.mul a b) = termValue x t a * termValue x t b := by
  cases a <;> cases b <;> try simp only [SuperMonomials.mul,termValue,Semiring.zero_mul,Semiring.mul_zero]
  rename_i a b
  have prod := term_mul a b
  change SuperMonomials.mulTerm a b =
    some (makeTerm (a.coefficient*b.coefficient) (addExponents a.powers b.powers)) at prod
  rw [prod]
  simp only [monomialValue,makeTerm,addExponents,Semiring.pow_add]
  grind only

private theorem sum_append (a b : List R) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons z a ih => simp only [List.cons_append,List.sum_cons,ih,AddCommMonoid.add_assoc]

private theorem rawEval_mul (x t : R) (a b : Raw R) :
    weightSum (monomialValue x t) (multiplyPolynomials a b) =
      weightSum (monomialValue x t) a * weightSum (monomialValue x t) b := by
  induction a with
  | nil => simp [weightSum,multiplyPolynomials,Semiring.zero_mul]
  | cons z a ih =>
    have split : weightSum (monomialValue x t) (multiplyPolynomials (z::a) b) =
        weightSum (monomialValue x t) (b.map (SuperMonomials.mul z)) +
          weightSum (monomialValue x t) (multiplyPolynomials a b) := by
      simp only [weightSum,multiplyPolynomials,List.flatMap_cons,List.map_append,sum_append]
    rw [split,ih]
    change ((b.map (SuperMonomials.mul z)).map (termValue x t)).sum + _ =
      (termValue x t z+weightSum (monomialValue x t) a)*weightSum (monomialValue x t) b
    rw [List.map_map,Semiring.right_distrib]
    simp only [Function.comp_def,termValue_mul,leftSum]
    rfl

theorem evaluate_mul (x t : R) (a b : Polynomial R) :
    evaluate x t (a*b) = evaluate x t a*evaluate x t b := by
  refine Quotient.inductionOn₂ a b ?_
  intro xs ys
  exact rawEval_mul x t xs ys


theorem evaluate_add (x t : R) (a b : Polynomial R) :
    evaluate x t (a+b) = evaluate x t a+evaluate x t b := by
  refine Quotient.inductionOn₂ a b ?_
  intro xs ys
  change ((xs++ys).map (termValue x t)).sum = _
  rw [List.map_append,sum_append]
  rfl

theorem evaluate_zero (x t : R) : evaluate x t 0 = 0 := by
  have h := evaluate_add x t 0 0
  rw [AddCommMonoid.zero_add] at h
  grind only

theorem evaluate_neg (x t : R) (a : Polynomial R) : evaluate x t (-a) = -evaluate x t a := by
  have h := evaluate_add x t (-a) a
  rw [Ring.neg_add_cancel,evaluate_zero] at h
  grind only

theorem evaluate_sub (x t : R) (a b : Polynomial R) :
    evaluate x t (a-b) = evaluate x t a-evaluate x t b := by
  simp only [Ring.sub_eq_add_neg,evaluate_add,evaluate_neg]

theorem evaluate_scalar (x t a : R) : evaluate x t (scalarPolynomial a) = a := by
  change a * (x^(zeroPowers 2 0) * t^(zeroPowers 2 1)) + 0 = a
  simp [zeroPowers,Semiring.pow_zero,Semiring.mul_one,Semiring.add_zero]

theorem evaluate_one (x t : R) : evaluate x t 1 = 1 := evaluate_scalar x t 1

theorem evaluate_sum {I : Type} (x t : R) (ls : List I) (f : I → Polynomial R) :
    evaluate x t (ls.map f).sum = (ls.map (fun i => evaluate x t (f i))).sum := by
  induction ls with
  | nil => exact evaluate_zero _ _
  | cons a ls ih => simp only [List.map_cons,List.sum_cons,evaluate_add,ih]

theorem evaluate_product {I : Type} (x t : R) (ls : List I) (f : I → Polynomial R) :
    evaluate x t (ls.map f).prod = (ls.map (fun i => evaluate x t (f i))).prod := by
  induction ls with
  | nil => exact evaluate_one _ _
  | cons a ls ih => simp only [List.map_cons,List.prod_cons,evaluate_mul,ih]

/-- The homogeneous factor X−st in the literal polynomial ring. -/
theorem evaluate_homogeneous_line (x t s : R) :
    evaluate x t (homogenize 1 [-s,1]) = x-s*t := by
  change (-s) * (x^0*t^1) + (1 * (x^1*t^0) + 0) = _
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one,
    Semiring.add_zero]
  grind only

end BivariateFullEvaluation

#print axioms BivariateFullEvaluation.evaluate_mul
#print axioms BivariateFullEvaluation.evaluate_homogeneous_line
