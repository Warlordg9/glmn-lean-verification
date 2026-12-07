import FilteredFreeness

/-!
Explicit polynomial and module expressions in PBW lifts. Monomials
are indexed by exponent functions on a finite list of generator labels.
When the quantum generator lifts commute, convolution of polynomial
coefficients agrees with multiplication in the actual enveloping algebra.
-/
namespace QuantumPolynomialLift

open Lean.Grind TensorPresentation MatrixPBWSpanning FilteredFreeness
attribute [local instance] Semiring.npow

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
variable {I B : Type}

abbrev Exponents (I : Type) := I → Nat

def addExponents (a b : Exponents I) : Exponents I := fun i => a i + b i

def product {R : Type} [Ring R] (values : I → R) (a : Exponents I) : List I → R
  | [] => 1
  | i :: tail => values i ^ a i * product values a tail

def monomial (generators : I → Lift K m n) (a : Exponents I) :
    List I → Lift K m n
  | [] => Lift.one
  | i :: tail => ((generators i).pow (a i)).mul (monomial generators a tail)

theorem quantum_pow (x : Lift K m n) (e : Nat) :
    (x.pow e).quantum = x.quantum ^ e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change (x.pow e).quantum * x.quantum = x.quantum ^ (e+1)
    rw [ih, Semiring.pow_succ]

theorem classical_pow (x : Lift K m n) (e : Nat) :
    (x.pow e).classical = x.classical ^ e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change (x.pow e).classical * x.classical = x.classical ^ (e+1)
    rw [ih, Semiring.pow_succ]

theorem monomial_quantum (generators : I → Lift K m n) (a : Exponents I) (labels : List I) :
    (monomial generators a labels).quantum = product (quantumValues generators) a labels := by
  induction labels with
  | nil => rfl
  | cons i tail ih =>
    change ((generators i).pow (a i)).quantum * (monomial generators a tail).quantum = _
    rw [quantum_pow, ih]
    rfl

theorem monomial_classical (generators : I → Lift K m n) (a : Exponents I) (labels : List I) :
    (monomial generators a labels).classical =
      product (classicalValues generators) a labels := by
  induction labels with
  | nil => rfl
  | cons i tail ih =>
    change ((generators i).pow (a i)).classical * (monomial generators a tail).classical = _
    rw [classical_pow, ih]
    rfl

theorem monomial_degree (generators : I → Lift K m n) (a : Exponents I) (labels : List I) :
    (monomial generators a labels).degree =
      (labels.map (fun i => a i * (generators i).degree)).sum := by
  induction labels with
  | nil => rfl
  | cons i tail ih =>
    change ((generators i).pow (a i)).degree + (monomial generators a tail).degree = _
    rw [Lift.pow_degree, ih]
    rfl

private theorem commutes_pow_right {R : Type} [Ring R] (a b : R) (h : a*b = b*a) (e : Nat) :
    a*b^e = b^e*a := by
  induction e with
  | zero => simp [Semiring.pow_zero, Semiring.one_mul, Semiring.mul_one]
  | succ e ih =>
    calc
      a*b^(e+1) = (a*b^e)*b := by simp only [Semiring.pow_succ, Semiring.mul_assoc]
      _ = b^e*(a*b) := by rw [ih, Semiring.mul_assoc]
      _ = b^(e+1)*a := by rw [h, Semiring.pow_succ, Semiring.mul_assoc]

private theorem commutes_pow_pow {R : Type} [Ring R] (a b : R)
    (h : a*b = b*a) (e f : Nat) : a^e*b^f = b^f*a^e :=
  (commutes_pow_right (b^f) a (commutes_pow_right a b h f).symm e).symm

private theorem monomial_product_commutes_power {R : Type} [Ring R] (values : I → R)
    (commute : ∀ i j, values i * values j = values j * values i)
    (a : Exponents I) (i : I) (e : Nat) (labels : List I) :
    product values a labels * values i^e = values i^e * product values a labels := by
  induction labels with
  | nil => simp [product, Semiring.one_mul, Semiring.mul_one]
  | cons j tail ih =>
    change (values j^a j * product values a tail) * values i^e =
      values i^e * (values j^a j * product values a tail)
    rw [Semiring.mul_assoc, ih, ← Semiring.mul_assoc,
      commutes_pow_pow (values j) (values i) (commute j i) (a j) e, Semiring.mul_assoc]

theorem product_mul {R : Type} [Ring R] (values : I → R)
    (commute : ∀ i j, values i * values j = values j * values i)
    (a b : Exponents I) (labels : List I) :
    product values a labels * product values b labels =
      product values (addExponents a b) labels := by
  induction labels with
  | nil => exact Semiring.mul_one _
  | cons i tail ih =>
    change (values i^a i * product values a tail) * (values i^b i * product values b tail) =
      values i^(a i+b i) * product values (addExponents a b) tail
    rw [Semiring.pow_add, ← ih]
    simp only [Semiring.mul_assoc]
    rw [← Semiring.mul_assoc (product values a tail) (values i^b i),
      monomial_product_commutes_power values commute a i (b i) tail,
      Semiring.mul_assoc (values i^b i)]

def multiply (xs ys : List (K × Exponents I)) : List (K × Exponents I) :=
  xs.flatMap fun x => ys.map fun y => (x.1*y.1, addExponents x.2 y.2)

private theorem multiply_term_value (generators : I → Lift K m n)
    (commute : ∀ i j, (generators i).quantum * (generators j).quantum =
      (generators j).quantum * (generators i).quantum)
    (labels : List I) (x y : K × Exponents I) :
    (coeff x.1 * product (quantumValues generators) x.2 labels) *
        (coeff y.1 * product (quantumValues generators) y.2 labels) =
      coeff (x.1*y.1) * product (quantumValues generators) (addExponents x.2 y.2) labels := by
  rw [← Semiring.mul_assoc (coeff x.1 * _) (coeff y.1),
    Semiring.mul_assoc (coeff x.1) _ (coeff y.1),
    ← coeff_central _ y.1, ← Semiring.mul_assoc (coeff x.1) (coeff y.1),
    Semiring.mul_assoc (coeff x.1 * coeff y.1) _ _, product_mul _ commute, coeff_mul]

theorem evaluation_mul (generators : I → Lift K m n) (labels : List I)
    (commute : ∀ i j, (generators i).quantum * (generators j).quantum =
      (generators j).quantum * (generators i).quantum)
    (xs ys : List (K × Exponents I)) :
    evaluate true (fun a => product (quantumValues generators) a labels) (multiply xs ys) =
      evaluate true (fun a => product (quantumValues generators) a labels) xs *
        evaluate true (fun a => product (quantumValues generators) a labels) ys := by
  let value := fun a => product (quantumValues generators) a labels
  have pair (x : K × Exponents I) (zs : List (K × Exponents I)) :
      evaluate true value (zs.map fun y => (x.1*y.1, addExponents x.2 y.2)) =
        (coeff x.1 * value x.2) * evaluate true value zs := by
    induction zs with
    | nil => exact (Semiring.mul_zero _).symm
    | cons y zs ih =>
      change coeff (x.1*y.1) * value (addExponents x.2 y.2) +
        evaluate true value (zs.map fun y => (x.1*y.1, addExponents x.2 y.2)) =
        (coeff x.1 * value x.2) * (coeff y.1 * value y.2 + evaluate true value zs)
      rw [ih, Semiring.left_distrib, multiply_term_value generators commute labels x y]
  induction xs with
  | nil => exact (Semiring.zero_mul _).symm
  | cons x xs ih =>
    change evaluate true value ((ys.map fun y => (x.1*y.1, addExponents x.2 y.2)) ++ multiply xs ys) =
      (coeff x.1 * value x.2 + evaluate true value xs) * evaluate true value ys
    rw [evaluate_append, pair, ih, Semiring.right_distrib]

theorem quantum_monomials_independent (generators : I → Lift K m n) (labels : List I)
    (independent : Independent false (fun a => product (classicalValues generators) a labels)) :
    Independent true (fun a => product (quantumValues generators) a labels) := by
  let L := fun a => monomial generators a labels
  have qc : quantumValues L = (fun a => product (quantumValues generators) a labels) :=
    funext fun a => monomial_quantum generators a labels
  have cl : classicalValues L = (fun a => product (classicalValues generators) a labels) :=
    funext fun a => monomial_classical generators a labels
  rw [← qc]
  exact lifts_independent L (cl.symm ▸ independent)

/-- A polynomial monomial followed by a chosen module basis vector. -/
def moduleMonomial (generators : I → Lift K m n) (labels : List I)
    (basis : B → Lift K m n) (term : Exponents I × B) : Lift K m n :=
  (monomial generators term.1 labels).mul (basis term.2)

theorem module_monomial_degree (generators : I → Lift K m n) (labels : List I)
    (basis : B → Lift K m n) (term : Exponents I × B) :
    (moduleMonomial generators labels basis term).degree =
      (labels.map (fun i => term.1 i * (generators i).degree)).sum + (basis term.2).degree := by
  change (monomial generators term.1 labels).degree + (basis term.2).degree = _
  rw [monomial_degree]

theorem module_lifts_independent (generators : I → Lift K m n) (labels : List I)
    (basis : B → Lift K m n)
    (independent : Independent false (classicalValues (moduleMonomial generators labels basis))) :
    Independent true (quantumValues (moduleMonomial generators labels basis)) :=
  lifts_independent _ independent

end QuantumPolynomialLift

#print axioms QuantumPolynomialLift.monomial_degree
#print axioms QuantumPolynomialLift.product_mul
#print axioms QuantumPolynomialLift.evaluation_mul
#print axioms QuantumPolynomialLift.quantum_monomials_independent
#print axioms QuantumPolynomialLift.module_lifts_independent
