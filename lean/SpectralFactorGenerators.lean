import SpectralAlgebraIdeal
import SpectralOddMultiplication

/-! The two coordinate classes generate the concrete spectral quotient.
Consequently balance of a frozen pairing can be checked on the two
literal spectral variables. -/
namespace SpectralFactorGenerators

open Lean.Grind
open BivariateTotalDegree
open BivariateDehomogenization (powers powers_eta)
open SpectralAlgebraIdeal
open SpectralOddMultiplication (Generated)
open RectangleCoordinateAlgebra (CoefficientMap)
open SuperMonomials (promote addExponents scalarTerm scalarPolynomial)

variable {R : Type} [CommRing R]

noncomputable def monomial (c : R) (a b : Nat) : Poly R :=
  promote [some (makeTerm c (powers a b))]

private theorem powers_add (a b c d : Nat) :
    addExponents (powers a b) (powers c d) = powers (a+c) (b+d) := by
  funext i
  simp only [addExponents,powers]
  by_cases zi : i=0 <;> simp only [zi,ite_true,ite_false]

theorem monomial_mul (a b c d : Nat) (r s : R) :
    monomial r a b*monomial s c d = monomial (r*s) (a+c) (b+d) := by
  change promote [SuperMonomials.mul (some (makeTerm r (powers a b)))
    (some (makeTerm s (powers c d)))] = _
  rw [term_mul]
  change promote [some (makeTerm (r*s) (addExponents (powers a b) (powers c d)))] = _
  rw [powers_add]
  rfl

theorem scalar_monomial (r : R) : scalar r = monomial r 0 0 := by
  unfold scalar scalarPolynomial monomial
  congr 3
  refine SuperMonomials.Term.eq_of_components ?_ ?_
  · rfl
  · funext i
    change (0 : Nat)=powers 0 0 i
    simp [powers]

noncomputable def lambdaPolynomial : Poly R := monomial 1 1 0
noncomputable def timePolynomial : Poly R := monomial 1 0 1

private theorem lambda_power (a : Nat) :
    (lambdaPolynomial : Poly R)^a = monomial 1 a 0 := by
  induction a with
  | zero =>
    change scalar (1:R) = _
    exact scalar_monomial _
  | succ a ih =>
    rw [Semiring.pow_succ,ih,lambdaPolynomial,monomial_mul,Semiring.one_mul]

private theorem time_power (b : Nat) :
    (timePolynomial : Poly R)^b = monomial 1 0 b := by
  induction b with
  | zero =>
    change scalar (1:R) = _
    exact scalar_monomial _
  | succ b ih =>
    rw [Semiring.pow_succ,ih,timePolynomial,monomial_mul,Semiring.one_mul]

theorem monomial_as_powers (r : R) (a b : Nat) :
    monomial r a b = scalar r*lambdaPolynomial^a*timePolynomial^b := by
  rw [lambda_power,time_power,scalar_monomial,monomial_mul,monomial_mul,
    Semiring.mul_one,Semiring.mul_one,Nat.zero_add,Nat.add_zero,Nat.zero_add]

variable {K : Type} [Field K] [IsCharP K 0] (D : Data K R)

noncomputable def coefficientMap : CoefficientMap R D.SpectralFactor where
  run a := D.equations.project (scalar a)
  zero := rfl
  one := rfl
  add a b := congrArg D.equations.project (SuperMonomials.scalar_poly_add a b).symm
  mul a b := congrArg D.equations.project (SuperMonomials.scalar_poly_mul a b).symm

noncomputable def lambdaClass : D.SpectralFactor := D.equations.project lambdaPolynomial
noncomputable def timeClass : D.SpectralFactor := D.equations.project timePolynomial

private theorem projected_power (a : Poly R) (k : Nat) :
    D.equations.project (a^k) = (D.equations.project a)^k := by
  induction k with
  | zero => simp only [Semiring.pow_zero]; rfl
  | succ k ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact congrArg (·*D.equations.project a) ih

private theorem generated_power {a : D.SpectralFactor}
    (h : Generated (ρ := coefficientMap D) (lambdaClass D) (timeClass D) a)
    (k : Nat) :
    Generated (ρ := coefficientMap D) (lambdaClass D) (timeClass D) (a^k) := by
  induction k with
  | zero =>
    rw [Semiring.pow_zero]
    exact Generated.scalar 1
  | succ k ih =>
    rw [Semiring.pow_succ]
    exact Generated.mul ih h

private theorem generated_monomial (a : R) (i j : Nat) :
    Generated (ρ := coefficientMap D) (lambdaClass D) (timeClass D)
      (D.equations.project (monomial a i j)) := by
  rw [monomial_as_powers]
  change Generated (ρ := coefficientMap D) (lambdaClass D) (timeClass D)
    ((coefficientMap D).run a*D.equations.project (lambdaPolynomial^i)*
      D.equations.project (timePolynomial^j))
  rw [projected_power D,projected_power D]
  exact Generated.mul (Generated.mul (.scalar a) (generated_power D .first i))
    (generated_power D .second j)

private theorem generated_raw (xs : Raw R) :
    Generated (ρ := coefficientMap D) (lambdaClass D) (timeClass D)
      (D.equations.project (promote xs)) := by
  induction xs with
  | nil =>
    rw [← SuperMonomials.scalar_zero]
    exact Generated.scalar 0
  | cons raw xs ih =>
    have split : (promote (raw::xs) : Poly R) = promote [raw]+promote xs := rfl
    rw [split]
    change Generated (ρ := coefficientMap D) (lambdaClass D) (timeClass D)
      (D.equations.project (promote [raw])+D.equations.project (promote xs))
    apply Generated.add _ ih
    cases raw with
    | none =>
      have zero : (promote [none] : Poly R)=0 := by
        apply SuperMonomials.superPolynomial_ext
        intro p
        rw [zero_coefficient]
        change (0 : R)+0=0
        exact AddCommMonoid.zero_add _
      rw [zero]
      exact Generated.scalar 0
    | some t =>
      have eq : makeTerm t.coefficient (powers (t.powers 0) (t.powers 1))=t :=
        SuperMonomials.Term.eq_of_components rfl (powers_eta t.powers)
      have val : (promote [some t] : Poly R)=monomial t.coefficient (t.powers 0) (t.powers 1) := by
        unfold monomial
        rw [eq]
      rw [val]
      exact generated_monomial D _ _ _

theorem spectral_factor_generated (a : D.SpectralFactor) :
    Generated (ρ := coefficientMap D) (lambdaClass D) (timeClass D) a := by
  obtain ⟨p,rfl⟩ := TwoSidedIdealQuotient.mk_surjective D.equations.equationsIdeal a
  refine Quotient.inductionOn p ?_
  intro xs
  exact generated_raw D xs

end SpectralFactorGenerators

#print axioms SpectralFactorGenerators.spectral_factor_generated
