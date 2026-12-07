import Lean

/-!
Koszul multiplication of ordered supermonomials. Exponents are arbitrary
on even generators and are zero or one on odd generators. The order is
the natural order of `Fin r`. A product with a repeated odd letter is zero.
-/
namespace SuperMonomials

open Lean.Grind

abbrev Exponents (r : Nat) := Fin r → Nat

def addExponents {r : Nat} (a b : Exponents r) : Exponents r :=
  fun i => a i + b i

private theorem addExponents_assoc {r : Nat} (a b c : Exponents r) :
    addExponents (addExponents a b) c = addExponents a (addExponents b c) := by
  funext i
  exact Nat.add_assoc _ _ _

private theorem addExponents_comm {r : Nat} (a b : Exponents r) :
    addExponents a b = addExponents b a := by
  funext i
  exact Nat.add_comm _ _

def admissible {r : Nat} (odd : Fin r → Bool) (a : Exponents r) : Prop :=
  ∀ i, odd i = true → a i ≤ 1

instance {r : Nat} (odd : Fin r → Bool) (a : Exponents r) :
    Decidable (admissible odd a) := by
  unfold admissible
  infer_instance

private theorem admissible_add_left {r : Nat} (odd : Fin r → Bool)
    {a b : Exponents r} (h : admissible odd (addExponents a b)) : admissible odd a := by
  intro i hi
  have bound := h i hi
  simp only [addExponents] at bound
  omega

private theorem admissible_add_right {r : Nat} (odd : Fin r → Bool)
    {a b : Exponents r} (h : admissible odd (addExponents a b)) : admissible odd b := by
  rw [addExponents_comm] at h
  exact admissible_add_left odd h

def crossingTerm {r : Nat} (odd : Fin r → Bool) (a b : Exponents r) (i j : Fin r) : Nat :=
  if odd i = true ∧ odd j = true ∧ j.val < i.val then a i * b j else 0

/-- Count inversions of odd letters introduced when the two monomials
are concatenated and then sorted. -/
def crossings {r : Nat} (odd : Fin r → Bool) (a b : Exponents r) : Nat :=
  ((List.finRange r).map (fun i =>
    ((List.finRange r).map fun j => crossingTerm odd a b i j).sum)).sum

private theorem sumAdd {I : Type} (xs : List I) (f g : I → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sumZero {I : Type} (xs : List I) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sumSwap {I J : Type} (xs : List I) (ys : List J) (f : I → J → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp [sumZero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sumAdd]

private theorem crossingTerm_add_left {r : Nat} (odd : Fin r → Bool)
    (a b c : Exponents r) (i j : Fin r) :
    crossingTerm odd (addExponents a b) c i j =
      crossingTerm odd a c i j + crossingTerm odd b c i j := by
  unfold crossingTerm
  split <;> simp [addExponents, Nat.add_mul]

private theorem crossingTerm_add_right {r : Nat} (odd : Fin r → Bool)
    (a b c : Exponents r) (i j : Fin r) :
    crossingTerm odd a (addExponents b c) i j =
      crossingTerm odd a b i j + crossingTerm odd a c i j := by
  unfold crossingTerm
  split <;> simp [addExponents, Nat.mul_add]

theorem crossings_add_left {r : Nat} (odd : Fin r → Bool) (a b c : Exponents r) :
    crossings odd (addExponents a b) c = crossings odd a c + crossings odd b c := by
  simp only [crossings, crossingTerm_add_left, sumAdd]

theorem crossings_add_right {r : Nat} (odd : Fin r → Bool) (a b c : Exponents r) :
    crossings odd a (addExponents b c) = crossings odd a b + crossings odd a c := by
  simp only [crossings, crossingTerm_add_right, sumAdd]

/-- Equality of the total Koszul exponents for the two bracketings. -/
theorem crossing_cocycle {r : Nat} (odd : Fin r → Bool) (a b c : Exponents r) :
    crossings odd a b + crossings odd (addExponents a b) c =
      crossings odd b c + crossings odd a (addExponents b c) := by
  rw [crossings_add_left, crossings_add_right]
  omega

def oddMultiplicity {r : Nat} (odd : Fin r → Bool) (a : Exponents r) (i : Fin r) : Nat :=
  if odd i = true then a i else 0

def oddLength {r : Nat} (odd : Fin r → Bool) (a : Exponents r) : Nat :=
  ((List.finRange r).map (oddMultiplicity odd a)).sum

private theorem crossings_pair_complement {r : Nat} (odd : Fin r → Bool)
    (a b : Exponents r) (valid : admissible odd (addExponents a b)) (i j : Fin r) :
    crossingTerm odd a b i j + crossingTerm odd b a j i =
      oddMultiplicity odd a i * oddMultiplicity odd b j := by
  by_cases hi : odd i = true
  · by_cases hj : odd j = true
    · rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · have opp : ¬ j.val < i.val := by omega
        simp [crossingTerm, oddMultiplicity, hi, hj, h, opp, Nat.mul_comm]
      · have eq : i = j := Fin.ext h
        subst j
        have bound := valid i hi
        change a i + b i ≤ 1 at bound
        have prod : a i * b i = 0 := by
          by_cases h : a i = 0
          · simp [h]
          · have h' : b i = 0 := by omega
            simp [h']
        simp [crossingTerm, oddMultiplicity, hi, prod]
      · have opp : ¬ i.val < j.val := by omega
        simp [crossingTerm, oddMultiplicity, hi, hj, h, opp]
    · simp [crossingTerm, oddMultiplicity, hi, hj]
  · simp [crossingTerm, oddMultiplicity, hi]

private theorem leftNatSum {I : Type} (xs : List I) (f : I → Nat) (a : Nat) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem rightNatSum {I : Type} (xs : List I) (f : I → Nat) (a : Nat) :
    (xs.map (fun x => f x * a)).sum = (xs.map f).sum * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

/-- With no repeated odd factor, the two complementary sets of odd
crossings partition all pairs of odd factors. -/
theorem crossings_sum_of_admissible {r : Nat} (odd : Fin r → Bool)
    (a b : Exponents r) (valid : admissible odd (addExponents a b)) :
    crossings odd a b + crossings odd b a = oddLength odd a * oddLength odd b := by
  have swap : crossings odd b a =
      ((List.finRange r).map (fun i =>
        ((List.finRange r).map fun j => crossingTerm odd b a j i).sum)).sum :=
    sumSwap _ _ (crossingTerm odd b a)
  rw [swap]
  unfold crossings oddLength
  simp only [← sumAdd]
  have complement := crossings_pair_complement odd a b valid
  simp only [complement, leftNatSum, rightNatSum]


structure Term (r : Nat) (odd : Fin r → Bool) (K : Type) where
  coefficient : K
  powers : Exponents r
  valid : admissible odd powers

theorem Term.eq_of_components {r : Nat} {odd : Fin r → Bool} {K : Type}
    {a b : Term r odd K} (coeff : a.coefficient = b.coefficient) (powers : a.powers = b.powers) :
    a = b := by
  cases a
  cases b
  simp_all

section Product

variable {r : Nat} {odd : Fin r → Bool} {K : Type} [CommRing K]

def koszulSign (K : Type) [Ring K] (count : Nat) : K := (-1 : K)^count

/-- Product of two terms. `none` denotes a product killed by an odd square. -/
def mulTerm (a b : Term r odd K) : Option (Term r odd K) :=
  if valid : admissible odd (addExponents a.powers b.powers) then
    some ⟨a.coefficient * b.coefficient * koszulSign K (crossings odd a.powers b.powers),
      addExponents a.powers b.powers, valid⟩
  else none

def mul (a b : Option (Term r odd K)) : Option (Term r odd K) :=
  match a, b with
  | some x, some y => mulTerm x y
  | _, _ => none

theorem mul_assoc (a b c : Option (Term r odd K)) :
    mul (mul a b) c = mul a (mul b c) := by
  cases a with
  | none => cases b <;> cases c <;> rfl
  | some a =>
    cases b with
    | none => cases c <;> rfl
    | some b =>
      cases c with
      | none =>
        change mul (mulTerm a b) none = none
        cases mulTerm a b <;> rfl
      | some c =>
        simp only [mul]
        by_cases valid : admissible odd
            (addExponents (addExponents a.powers b.powers) c.powers)
        · have validAB := admissible_add_left odd valid
          have valid' : admissible odd
              (addExponents a.powers (addExponents b.powers c.powers)) := by
            rwa [← addExponents_assoc]
          have validBC := admissible_add_right odd valid'
          simp only [mulTerm, dite_eq_left validAB, dite_eq_left validBC, dite_eq_left valid, dite_eq_left valid']
          apply congrArg some
          apply Term.eq_of_components
          · simp only [koszulSign]
            have cocycle := congrArg (fun n => ((-1 : K)^n))
              (crossing_cocycle odd a.powers b.powers c.powers)
            simp only [Semiring.pow_add] at cocycle
            grind
          · exact addExponents_assoc _ _ _
        · have valid' : ¬ admissible odd
              (addExponents a.powers (addExponents b.powers c.powers)) := by
            rwa [← addExponents_assoc]
          by_cases validAB : admissible odd (addExponents a.powers b.powers) <;>
            by_cases validBC : admissible odd (addExponents b.powers c.powers) <;>
            simp [mulTerm, validAB, validBC, valid, valid']

/-- If an odd generator occurs in both terms, the product vanishes. -/
theorem product_zero_of_common_odd (a b : Term r odd K) (i : Fin r) (hodd : odd i = true)
    (ha : 0 < a.powers i) (hb : 0 < b.powers i) : mulTerm a b = none := by
  have inadmissible : ¬ admissible odd (addExponents a.powers b.powers) := by
    intro bound
    have := bound i hodd
    simp only [addExponents] at this
    omega
  simp [mulTerm, inadmissible]

def scale (c : K) (term : Option (Term r odd K)) : Option (Term r odd K) :=
  term.map fun t => ⟨c * t.coefficient, t.powers, t.valid⟩

private theorem koszulSign_add (a b : Nat) :
    koszulSign K (a+b) = koszulSign K a * koszulSign K b :=
  Semiring.pow_add _ _ _

private theorem koszulSign_sq (n : Nat) : koszulSign K n * koszulSign K n = 1 := by
  induction n with
  | zero => simp [koszulSign, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    simp only [koszulSign, Semiring.pow_succ] at ih ⊢
    grind

/-- Graded commutativity on terms, with parity given by the total number
of odd letters modulo two. The formula also holds when both products
are killed by an odd square. -/
theorem mulTerm_supercomm (a b : Term r odd K) :
    mulTerm a b =
      scale (koszulSign K (oddLength odd a.powers * oddLength odd b.powers)) (mulTerm b a) := by
  by_cases h : admissible odd (addExponents a.powers b.powers)
  · have h' : admissible odd (addExponents b.powers a.powers) := by
      rwa [addExponents_comm]
    simp only [mulTerm, dite_eq_left h, dite_eq_left h', scale, Option.map_some]
    apply congrArg some
    apply Term.eq_of_components
    · rw [← crossings_sum_of_admissible odd a.powers b.powers h, koszulSign_add]
      have hsq := koszulSign_sq (K := K) (crossings odd b.powers a.powers)
      grind
    · exact addExponents_comm _ _
  · have h' : ¬ admissible odd (addExponents b.powers a.powers) := by
      rwa [addExponents_comm]
    simp [mulTerm, h, h', scale]

def zeroPowers (r : Nat) : Exponents r := fun _ => 0

def oneTerm (r : Nat) (odd : Fin r → Bool) (K : Type) [CommRing K] : Term r odd K :=
  ⟨1, zeroPowers r, fun _ _ => by simp [zeroPowers]⟩

private theorem crossings_zero_left (b : Exponents r) :
    crossings odd (zeroPowers r) b = 0 := by
  unfold crossings
  have every : ∀ i j, crossingTerm odd (zeroPowers r) b i j = 0 := by
    intro i j
    simp [crossingTerm, zeroPowers]
  simp [every, sumZero]

private theorem crossings_zero_right (a : Exponents r) :
    crossings odd a (zeroPowers r) = 0 := by
  unfold crossings
  have every : ∀ i j, crossingTerm odd a (zeroPowers r) i j = 0 := by
    intro i j
    simp [crossingTerm, zeroPowers]
  simp [every, sumZero]

theorem mul_one (a : Option (Term r odd K)) : mul a (some (oneTerm r odd K)) = a := by
  cases a with
  | none => rfl
  | some a =>
    have trivial : addExponents a.powers (oneTerm r odd K).powers = a.powers := by
      funext i
      simp [addExponents, zeroPowers, oneTerm]
    have valid : admissible odd (addExponents a.powers (oneTerm r odd K).powers) := by
      simpa only [trivial] using a.valid
    change mulTerm a (oneTerm r odd K) = some a
    unfold mulTerm
    rw [dite_eq_left valid]
    apply congrArg some
    apply Term.eq_of_components
    · simp [oneTerm, crossings_zero_right, koszulSign, Semiring.pow_zero, Semiring.mul_one]
    · exact trivial

theorem one_mul (a : Option (Term r odd K)) : mul (some (oneTerm r odd K)) a = a := by
  cases a with
  | none => rfl
  | some a =>
    have trivial : addExponents (oneTerm r odd K).powers a.powers = a.powers := by
      funext i
      simp [addExponents, zeroPowers, oneTerm]
    have valid : admissible odd (addExponents (oneTerm r odd K).powers a.powers) := by
      simpa only [trivial] using a.valid
    change mulTerm (oneTerm r odd K) a = some a
    unfold mulTerm
    rw [dite_eq_left valid]
    apply congrArg some
    apply Term.eq_of_components
    · simp [oneTerm, crossings_zero_left, koszulSign, Semiring.pow_zero, Semiring.mul_one,
        Semiring.one_mul]
    · exact trivial


def generator (i : Fin r) : Term r odd K :=
  ⟨1, fun j => if i = j then 1 else 0, by
    intro j _
    change (if i = j then 1 else 0) ≤ 1
    split <;> omega⟩

theorem generator_odd_square_zero (i : Fin r) (hodd : odd i = true) :
    mulTerm (generator (odd := odd) (K := K) i) (generator (odd := odd) (K := K) i) = none := by
  apply product_zero_of_common_odd _ _ i hodd <;> simp [generator]


noncomputable section Coefficients

attribute [local instance] Classical.propDecidable

abbrev Polynomial := List (Option (Term r odd K))

/-- The coefficient of one ordered supermonomial in a term. -/
noncomputable def termCoefficient (atPowers : Exponents r) :
    Option (Term r odd K) → K
  | none => 0
  | some t => if t.powers = atPowers then t.coefficient else 0

noncomputable def coefficient (p : Polynomial (r := r) (odd := odd) (K := K))
    (atPowers : Exponents r) : K :=
  (p.map (termCoefficient atPowers)).sum

def multiplyPolynomials (a b : Polynomial (r := r) (odd := odd) (K := K)) :
    Polynomial (r := r) (odd := odd) (K := K) :=
  a.flatMap fun x => b.map (mul x)

theorem polynomial_product_assoc (a b c : Polynomial (r := r) (odd := odd) (K := K)) :
    multiplyPolynomials (multiplyPolynomials a b) c =
      multiplyPolynomials a (multiplyPolynomials b c) := by
  simp only [multiplyPolynomials, List.flatMap_assoc, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def]
  apply congrArg (fun f => a.flatMap f)
  funext x
  apply congrArg (fun f => b.flatMap f)
  funext y
  apply congrArg (fun f => c.map f)
  funext z
  exact mul_assoc x y z

theorem coefficient_append (a b : Polynomial (r := r) (odd := odd) (K := K))
    (atPowers : Exponents r) :
    coefficient (a ++ b) atPowers = coefficient a atPowers + coefficient b atPowers := by
  induction a with
  | nil => simp [coefficient, AddCommMonoid.zero_add]
  | cons x xs ih =>
    simp only [coefficient, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, AddCommMonoid.add_assoc]

private theorem sumAddRing {I : Type} (xs : List I) (f g : I → K) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [AddCommMonoid.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem sumZeroRing {I : Type} (xs : List I) :
    (xs.map (fun _ => (0 : K))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, AddCommMonoid.add_zero]

private theorem sumSwapRing {I J : Type} (xs : List I) (ys : List J) (f : I → J → K) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, sumZeroRing]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sumAddRing]

private theorem leftSumRing {I : Type} (xs : List I) (a : K) (f : I → K) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => exact (Semiring.mul_zero a).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Semiring.left_distrib]

private theorem coefficient_product_rows
    (a b : Polynomial (r := r) (odd := odd) (K := K)) (atPowers : Exponents r) :
    coefficient (multiplyPolynomials a b) atPowers =
      (a.map (fun x => (b.map (fun y => termCoefficient atPowers (mul x y))).sum)).sum := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [multiplyPolynomials, List.flatMap_cons, coefficient_append] at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [coefficient, List.map_map, Function.comp_def]

def subtractExponents (a b : Exponents r) : Exponents r := fun i => a i - b i

private theorem add_eq_iff_complement (a b goal : Exponents r) :
    addExponents a b = goal ↔
      addExponents a (subtractExponents goal a) = goal ∧ b = subtractExponents goal a := by
  constructor
  · intro h
    have remain : b = subtractExponents goal a := by
      funext i
      rw [← h]
      exact (Nat.add_sub_cancel_left _ _).symm
    exact ⟨remain ▸ h, remain⟩
  · rintro ⟨h, rfl⟩
    exact h

private theorem termCoefficient_mulTerm (goal : Exponents r) (a b : Term r odd K) :
    termCoefficient goal (mulTerm a b)
      = if (admissible odd goal ∧ addExponents a.powers b.powers = goal) then
          a.coefficient * b.coefficient * koszulSign K (crossings odd a.powers b.powers)
        else 0 := by
  classical
  by_cases h : addExponents a.powers b.powers = goal
  · by_cases hp : admissible odd goal
    · have h' : admissible odd (addExponents a.powers b.powers) := h ▸ hp
      rw [mulTerm, dite_eq_left h']
      simp [termCoefficient, h, hp]
    · have h' : ¬ admissible odd (addExponents a.powers b.powers) := h ▸ hp
      simp [mulTerm, h', termCoefficient, hp]
  · by_cases h' : admissible odd (addExponents a.powers b.powers)
    · rw [mulTerm, dite_eq_left h']
      simp [termCoefficient, h]
    · simp [mulTerm, h', termCoefficient, h]

def fixedSide (left : Bool) (x y : Option (Term r odd K)) : Option (Term r odd K) :=
  if left then mul x y else mul y x

def rowCrossings (left : Bool) (a b : Exponents r) : Nat :=
  if left then crossings odd a b else crossings odd b a

private theorem termCoefficient_fixed_row
    (left : Bool) (goal : Exponents r) (a : Term r odd K) (y : Option (Term r odd K)) :
    termCoefficient goal (fixedSide left (some a) y) =
      let complement := subtractExponents goal a.powers
      if (admissible odd goal ∧ addExponents a.powers complement = goal) then
        a.coefficient * koszulSign K (rowCrossings (odd := odd) left a.powers complement) *
          termCoefficient complement y
      else 0 := by
  classical
  cases y with
  | none =>
    cases left <;> simp [fixedSide, mul, termCoefficient, Semiring.mul_zero]
  | some b =>
    have swapped : addExponents b.powers a.powers = addExponents a.powers b.powers :=
      addExponents_comm _ _
    cases left <;>
      simp only [fixedSide, mul, rowCrossings, Bool.false_eq_true, ite_false, ite_true,
        termCoefficient_mulTerm, swapped, add_eq_iff_complement a.powers b.powers goal]
    all_goals
      by_cases good : admissible odd goal ∧
          addExponents a.powers (subtractExponents goal a.powers) = goal
      · by_cases unique : b.powers = subtractExponents goal a.powers
        · simp [termCoefficient, good.1, good.2, unique]
          grind
        · simp [termCoefficient, good.1, good.2, unique, Semiring.mul_zero]
      · have bad : ¬ (admissible odd goal ∧
            addExponents a.powers (subtractExponents goal a.powers) = goal ∧
              b.powers = subtractExponents goal a.powers) := fun h => good ⟨h.1, h.2.1⟩
        simp [good, bad]

def SameCoefficients (a b : Polynomial (r := r) (odd := odd) (K := K)) : Prop :=
  ∀ powers, coefficient a powers = coefficient b powers

private theorem fixed_row_respects_coefficients
    (left : Bool) (a : Option (Term r odd K))
    {b b' : Polynomial (r := r) (odd := odd) (K := K)}
    (same : SameCoefficients b b') (powers : Exponents r) :
    (b.map (fun y => termCoefficient powers (fixedSide left a y))).sum =
      (b'.map (fun y => termCoefficient powers (fixedSide left a y))).sum := by
  classical
  cases a with
  | none =>
    have zero : ∀ y : Option (Term r odd K),
        termCoefficient powers (fixedSide left none y) = 0 := by
      intro y
      cases y <;> cases left <;> rfl
    simp [zero, sumZeroRing]
  | some a =>
    simp only [termCoefficient_fixed_row]
    by_cases good : admissible odd powers ∧
        addExponents a.powers (subtractExponents powers a.powers) = powers
    · simp only [ite_eq_left good, leftSumRing]
      rw [show (b.map (termCoefficient (subtractExponents powers a.powers))).sum =
        (b'.map (termCoefficient (subtractExponents powers a.powers))).sum from same _]
    · simp [good, sumZeroRing]

/-- Equality of coefficient functions is a congruence for the actual
finite-list Koszul product. -/
theorem polynomial_product_respects_coefficients
    {a a' b b' : Polynomial (r := r) (odd := odd) (K := K)}
    (ha : SameCoefficients a a') (hb : SameCoefficients b b') :
    SameCoefficients (multiplyPolynomials a b) (multiplyPolynomials a' b') := by
  intro powers
  repeat rw [coefficient_product_rows]
  calc
    _ = (a.map (fun x => (b'.map (fun y => termCoefficient powers (mul x y))).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      exact fixed_row_respects_coefficients true x hb powers
    _ = (a'.map (fun x => (b'.map (fun y => termCoefficient powers (mul x y))).sum)).sum := by
      rw [sumSwapRing a b', sumSwapRing a' b']
      apply congrArg List.sum
      apply List.map_congr_left
      intro y _
      exact fixed_row_respects_coefficients false y ha powers


def coefficientSetoid : Setoid (Polynomial (r := r) (odd := odd) (K := K)) where
  r := SameCoefficients
  iseqv := ⟨fun _ _ => rfl, fun h powers => (h powers).symm,
    fun h j powers => (h powers).trans (j powers)⟩

/-- Finite superpolynomials identified by their coefficient functions. -/
abbrev SuperPolynomial := Quotient (coefficientSetoid (r := r) (odd := odd) (K := K))

def promote (a : Polynomial (r := r) (odd := odd) (K := K)) :
    SuperPolynomial (r := r) (odd := odd) (K := K) :=
  Quotient.mk coefficientSetoid a

def readCoefficient (a : SuperPolynomial (r := r) (odd := odd) (K := K))
    (powers : Exponents r) : K :=
  Quotient.liftOn a (fun xs => coefficient xs powers) (fun _ _ h => h powers)

theorem superPolynomial_ext {a b : SuperPolynomial (r := r) (odd := odd) (K := K)}
    (same : ∀ powers, readCoefficient a powers = readCoefficient b powers) :
    a = b := by
  revert same
  refine Quotient.inductionOn₂ a b ?_
  intro xs ys h
  exact Quotient.sound h

def addPolynomial (a b : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    SuperPolynomial (r := r) (odd := odd) (K := K) :=
  Quotient.liftOn₂ a b (fun xs ys => promote (xs ++ ys)) (by
    intro xs ys xs' ys' h j
    apply Quotient.sound
    intro powers
    rw [coefficient_append, coefficient_append, h powers, j powers])

def mulPolynomial (a b : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    SuperPolynomial (r := r) (odd := odd) (K := K) :=
  Quotient.liftOn₂ a b (fun xs ys => promote (multiplyPolynomials xs ys))
    (fun _ _ _ _ h j => Quotient.sound (polynomial_product_respects_coefficients h j))

theorem polynomial_mul_assoc (a b c : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    mulPolynomial (mulPolynomial a b) c = mulPolynomial a (mulPolynomial b c) := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  refine Quotient.inductionOn c ?_
  intro zs
  exact congrArg promote (polynomial_product_assoc xs ys zs)

theorem polynomial_add_comm (a b : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    addPolynomial a b = addPolynomial b a := by
  refine Quotient.inductionOn₂ a b ?_
  intro xs ys
  apply Quotient.sound
  intro powers
  rw [coefficient_append, coefficient_append, AddCommMonoid.add_comm]

theorem polynomial_add_assoc (a b c : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    addPolynomial (addPolynomial a b) c = addPolynomial a (addPolynomial b c) := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  refine Quotient.inductionOn c ?_
  intro zs
  exact congrArg promote (List.append_assoc xs ys zs)

theorem polynomial_add_mul (a b c : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    mulPolynomial (addPolynomial a b) c =
      addPolynomial (mulPolynomial a c) (mulPolynomial b c) := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  refine Quotient.inductionOn c ?_
  intro zs
  have listEq : multiplyPolynomials (xs ++ ys) zs =
      multiplyPolynomials xs zs ++ multiplyPolynomials ys zs := by
    simp [multiplyPolynomials, List.flatMap_append]
  exact congrArg promote listEq

theorem polynomial_mul_add (a b c : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    mulPolynomial a (addPolynomial b c) =
      addPolynomial (mulPolynomial a b) (mulPolynomial a c) := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine Quotient.inductionOn b ?_
  intro ys
  refine Quotient.inductionOn c ?_
  intro zs
  apply Quotient.sound
  intro powers
  rw [coefficient_append, coefficient_product_rows, coefficient_product_rows, coefficient_product_rows]
  have addRows : ∀ x : Option (Term r odd K),
      ((ys ++ zs).map (fun y => termCoefficient powers (mul x y))).sum =
        (ys.map (fun y => termCoefficient powers (mul x y))).sum +
          (zs.map (fun y => termCoefficient powers (mul x y))).sum := by
    intro x
    induction ys with
    | nil => simp [AddCommMonoid.zero_add]
    | cons y ys ih =>
      simp only [List.cons_append, List.map_cons, List.sum_cons, ih]
      rw [AddCommMonoid.add_assoc]
  simp only [addRows, sumAddRing]

private theorem coefficient_absent (powers : Exponents r) (xs : List (Term r odd K))
    (absent : powers ∉ xs.map Term.powers) : coefficient (xs.map some) powers = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head : x.powers ≠ powers := by
      intro hx
      exact absent (by simp [hx])
    have tail : powers ∉ xs.map Term.powers :=
      fun h => absent (by simp [h])
    simp only [coefficient, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih tail]
    simp [termCoefficient, head, AddCommMonoid.add_zero]

theorem coefficient_at_distinct_term (xs : List (Term r odd K))
    (distinct : (xs.map Term.powers).Nodup) (x : Term r odd K) (mem : x ∈ xs) :
    coefficient (xs.map some) x.powers = x.coefficient := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.1 mem with rfl | tail
    · have htail := coefficient_absent x.powers ys distinct.1
      simp only [coefficient, List.map_cons, List.sum_cons] at htail ⊢
      rw [htail]
      simp [termCoefficient, AddCommMonoid.add_zero]
    · have head : y.powers ≠ x.powers := by
        intro Eq
        exact distinct.1 (Eq ▸ (List.mem_map.2 ⟨x, tail, rfl⟩))
      have htail := ih distinct.2 tail
      simp only [coefficient, List.map_cons, List.sum_cons] at htail ⊢
      rw [htail]
      simp [termCoefficient, head, AddCommMonoid.zero_add]

/-- Linear independence of distinct canonical powers in the explicit
coefficient model. Every coefficient in a zero linear combination is zero. -/
theorem canonical_monomials_independent (xs : List (Term r odd K))
    (distinct : (xs.map Term.powers).Nodup)
    (zero : promote (xs.map some) = promote ([] : Polynomial (r := r) (odd := odd) (K := K))) :
    ∀ x ∈ xs, x.coefficient = 0 := by
  intro x mem
  have coeff_eq : SameCoefficients (xs.map some) [] := Quotient.exact zero
  calc
    x.coefficient = coefficient (xs.map some) x.powers :=
      (coefficient_at_distinct_term xs distinct x mem).symm
    _ = 0 := coeff_eq x.powers


def scalarTerm (c : K) : Term r odd K :=
  ⟨c, zeroPowers r, fun _ _ => by simp [zeroPowers]⟩

def scalarPolynomial (c : K) : SuperPolynomial (r := r) (odd := odd) (K := K) :=
  promote [some (scalarTerm c)]

theorem scalar_term_mul_left (c : K) (t : Option (Term r odd K)) :
    mul (some (scalarTerm c)) t = scale c t := by
  cases t with
  | none => rfl
  | some t =>
    have trivial : addExponents (scalarTerm (odd := odd) c).powers t.powers = t.powers := by
      funext i
      simp [addExponents, zeroPowers, scalarTerm]
    have valid : admissible odd (addExponents (scalarTerm (odd := odd) c).powers t.powers) := by
      simpa only [trivial] using t.valid
    change mulTerm (scalarTerm c) t = scale c (some t)
    unfold mulTerm
    rw [dite_eq_left valid]
    apply congrArg some
    apply Term.eq_of_components
    · simp [scalarTerm, crossings_zero_left, koszulSign, Semiring.pow_zero, Semiring.mul_one]
    · exact trivial

theorem scalar_term_mul_right (c : K) (t : Option (Term r odd K)) :
    mul t (some (scalarTerm c)) = scale c t := by
  cases t with
  | none => rfl
  | some t =>
    have trivial : addExponents t.powers (scalarTerm (odd := odd) c).powers = t.powers := by
      funext i
      simp [addExponents, zeroPowers, scalarTerm]
    have valid : admissible odd (addExponents t.powers (scalarTerm (odd := odd) c).powers) := by
      simpa only [trivial] using t.valid
    change mulTerm t (scalarTerm c) = scale c (some t)
    unfold mulTerm
    rw [dite_eq_left valid]
    apply congrArg some
    apply Term.eq_of_components
    · simp [scalarTerm, crossings_zero_right, koszulSign, Semiring.pow_zero, Semiring.mul_one,
        CommSemiring.mul_comm]
    · exact trivial

private theorem scale_term_coefficient (c : K) (t : Option (Term r odd K)) (powers : Exponents r) :
    termCoefficient powers (scale c t) = c * termCoefficient powers t := by
  cases t with
  | none => exact (Semiring.mul_zero c).symm
  | some t =>
    by_cases h : t.powers = powers
    · simp [termCoefficient, scale, h]
    · simp [termCoefficient, scale, h, Semiring.mul_zero]

private theorem scale_coefficient (c : K) (xs : Polynomial (r := r) (odd := odd) (K := K))
    (powers : Exponents r) :
    coefficient (xs.map (scale c)) powers = c * coefficient xs powers := by
  simp only [coefficient, List.map_map, Function.comp_def, scale_term_coefficient, leftSumRing]

def scalePolynomial (c : K) (q : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    SuperPolynomial (r := r) (odd := odd) (K := K) :=
  Quotient.liftOn q (fun xs => promote (xs.map (scale c))) (by
    intro xs ys h
    apply Quotient.sound
    intro powers
    rw [scale_coefficient, scale_coefficient, h powers])

theorem scale_polynomial_coefficient (c : K)
    (q : SuperPolynomial (r := r) (odd := odd) (K := K)) (powers : Exponents r) :
    readCoefficient (scalePolynomial c q) powers = c * readCoefficient q powers := by
  refine Quotient.inductionOn q ?_
  intro xs
  exact scale_coefficient _ _ _

theorem add_polynomial_coefficient (a b : SuperPolynomial (r := r) (odd := odd) (K := K))
    (powers : Exponents r) :
    readCoefficient (addPolynomial a b) powers = readCoefficient a powers + readCoefficient b powers := by
  refine Quotient.inductionOn₂ a b ?_
  intro xs ys
  exact coefficient_append _ _ _

theorem scalar_polynomial_coefficient (c : K) (powers : Exponents r) :
    readCoefficient (scalarPolynomial (odd := odd) c) powers =
      if zeroPowers r = powers then c else 0 := by
  show coefficient [some (scalarTerm c)] powers = _
  simp [coefficient, termCoefficient, scalarTerm, AddCommMonoid.add_zero]

theorem scalar_mul_polynomial (c : K) (q : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    mulPolynomial (scalarPolynomial c) q = scalePolynomial c q := by
  refine Quotient.inductionOn q ?_
  intro xs
  apply congrArg promote
  show multiplyPolynomials [some (scalarTerm c)] xs = xs.map (scale c)
  simp only [multiplyPolynomials, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply List.map_congr_left
  intro t _
  exact scalar_term_mul_left c t

theorem polynomial_mul_scalar (c : K) (q : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    mulPolynomial q (scalarPolynomial c) = scalePolynomial c q := by
  refine Quotient.inductionOn q ?_
  intro xs
  apply congrArg promote
  show multiplyPolynomials xs [some (scalarTerm c)] = xs.map (scale c)
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    simp [multiplyPolynomials, scalar_term_mul_right] at ih ⊢
    rw [ih]

theorem scalar_poly_mul (c d : K) :
    mulPolynomial (scalarPolynomial (odd := odd) c) (scalarPolynomial d) = scalarPolynomial (c*d) := by
  rw [scalar_mul_polynomial]
  rfl

theorem scalar_poly_add (c d : K) :
    addPolynomial (scalarPolynomial (odd := odd) c) (scalarPolynomial d) = scalarPolynomial (c+d) := by
  apply superPolynomial_ext
  intro powers
  rw [add_polynomial_coefficient, scalar_polynomial_coefficient, scalar_polynomial_coefficient,
    scalar_polynomial_coefficient]
  by_cases h : zeroPowers r = powers <;> simp [h, AddCommMonoid.add_zero]

def negPolynomial (a : SuperPolynomial (r := r) (odd := odd) (K := K)) :=
  scalePolynomial (-1) a

theorem scalar_poly_neg (c : K) :
    negPolynomial (scalarPolynomial (odd := odd) c) = scalarPolynomial (-c) := by
  apply superPolynomial_ext
  intro powers
  rw [negPolynomial, scale_polynomial_coefficient, scalar_polynomial_coefficient, scalar_polynomial_coefficient]
  by_cases h : zeroPowers r = powers <;>
    simp [h, Ring.neg_mul, Semiring.one_mul, Semiring.mul_zero]

theorem scale_one (a : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    scalePolynomial 1 a = a := by
  apply superPolynomial_ext
  intro powers
  rw [scale_polynomial_coefficient, Semiring.one_mul]

theorem scalar_zero :
    scalarPolynomial (odd := odd) (0 : K) = promote ([] : Polynomial (r := r) (odd := odd) (K := K)) := by
  apply superPolynomial_ext
  intro powers
  rw [scalar_polynomial_coefficient]
  change (if zeroPowers r = powers then 0 else 0) = 0
  split <;> rfl

private theorem polynomial_add_zero (a : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    addPolynomial a (scalarPolynomial 0) = a := by
  rw [scalar_zero]
  refine Quotient.inductionOn a ?_
  intro xs
  exact congrArg promote (List.append_nil _)

private theorem polynomial_neg_add (a : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    addPolynomial (negPolynomial a) a = scalarPolynomial 0 := by
  apply superPolynomial_ext
  intro powers
  rw [add_polynomial_coefficient, negPolynomial, scale_polynomial_coefficient, scalar_polynomial_coefficient]
  by_cases h : zeroPowers r = powers <;>
    simp [h, Ring.neg_mul, Semiring.one_mul, Ring.neg_add_cancel]

private theorem polynomial_scalar_scale_assoc (c d : K)
    (a : SuperPolynomial (r := r) (odd := odd) (K := K)) :
    scalePolynomial c (scalePolynomial d a) = scalePolynomial (c*d) a := by
  apply superPolynomial_ext
  intro powers
  simp [scale_polynomial_coefficient, Semiring.mul_assoc]

def polynomialPowers (a : SuperPolynomial (r := r) (odd := odd) (K := K)) : Nat →
    SuperPolynomial (r := r) (odd := odd) (K := K)
  | 0 => scalarPolynomial 1
  | n+1 => mulPolynomial (polynomialPowers a n) a

attribute [local instance] Semiring.natCast Ring.intCast

noncomputable instance : Ring (SuperPolynomial (r := r) (odd := odd) (K := K)) where
  add := addPolynomial
  mul := mulPolynomial
  neg := negPolynomial
  sub a b := addPolynomial a (negPolynomial b)
  natCast := ⟨fun n => scalarPolynomial (Nat.cast n)⟩
  ofNat n := ⟨scalarPolynomial (OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => scalePolynomial (Nat.cast n) a⟩
  npow := ⟨polynomialPowers⟩
  intCast := ⟨fun i => scalarPolynomial (Int.cast i)⟩
  zsmul := ⟨fun i a => scalePolynomial (Int.cast i) a⟩
  add_zero := polynomial_add_zero
  add_comm := polynomial_add_comm
  add_assoc := polynomial_add_assoc
  mul_assoc := polynomial_mul_assoc
  mul_one a := (polynomial_mul_scalar 1 a).trans (scale_one a)
  one_mul a := (scalar_mul_polynomial 1 a).trans (scale_one a)
  zero_mul a := by
    change mulPolynomial (scalarPolynomial 0) a = scalarPolynomial 0
    rw [scalar_mul_polynomial]
    apply superPolynomial_ext
    intro powers
    rw [scale_polynomial_coefficient, Semiring.zero_mul, scalar_polynomial_coefficient]
    split <;> rfl
  mul_zero a := by
    change mulPolynomial a (scalarPolynomial 0) = scalarPolynomial 0
    rw [polynomial_mul_scalar]
    apply superPolynomial_ext
    intro powers
    rw [scale_polynomial_coefficient, Semiring.zero_mul, scalar_polynomial_coefficient]
    split <;> rfl
  left_distrib := polynomial_mul_add
  right_distrib := polynomial_add_mul
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := by
    intro n
    change scalarPolynomial (OfNat.ofNat (α := K) (n+1)) =
      addPolynomial (scalarPolynomial (OfNat.ofNat (α := K) n)) (scalarPolynomial 1)
    exact (congrArg scalarPolynomial (Semiring.ofNat_succ (α := K) n)).trans
      (scalar_poly_add _ _).symm
  ofNat_eq_natCast n := congrArg scalarPolynomial (Semiring.ofNat_eq_natCast (α := K) n)
  nsmul_eq_natCast_mul n a := (scalar_mul_polynomial (Nat.cast n) a).symm
  neg_add_cancel := polynomial_neg_add
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := by
    intro i a
    change scalePolynomial (Int.cast (R := K) (-i)) a = negPolynomial (scalePolynomial (Int.cast i) a)
    rw [Ring.intCast_neg, negPolynomial, polynomial_scalar_scale_assoc, Ring.neg_mul, Semiring.one_mul]
  zsmul_natCast_eq_nsmul := by
    intro n a
    change scalePolynomial (Int.cast (R := K) (n : Int)) a = scalePolynomial (Nat.cast n) a
    exact congrArg (fun c : K => scalePolynomial c a)
      ((Ring.intCast_ofNat (α := K) n).trans (Semiring.ofNat_eq_natCast (α := K) n))
  intCast_ofNat := by
    intro n
    change scalarPolynomial (odd := odd) (Int.cast (R := K) (Int.ofNat n)) =
      scalarPolynomial (OfNat.ofNat n)
    exact congrArg scalarPolynomial (Ring.intCast_ofNat (α := K) n)
  intCast_neg := by
    intro i
    change scalarPolynomial (odd := odd) (Int.cast (R := K) (-i)) =
      negPolynomial (scalarPolynomial (Int.cast i))
    rw [Ring.intCast_neg, scalar_poly_neg]


private theorem sumIndicator (xs : List (Fin r)) (i : Fin r)
    (value : Nat) (nodup : xs.Nodup) (mem : i ∈ xs) :
    (xs.map (fun j => if j = i then value else 0)).sum = value := by
  induction xs with
  | nil => simp at mem
  | cons j ys ih =>
    rw [List.nodup_cons] at nodup
    by_cases h : j = i
    · subst j
      have zero : (ys.map (fun j => if j = i then value else 0)).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => (0 : Nat))]
        · exact sumZero _
        · intro j hj
          refine ite_eq_right ?_
          intro eq
          subst j
          exact nodup.1 hj
      simp [zero]
    · have htail : i ∈ ys := by simpa [List.mem_cons, Ne.symm h] using mem
      simp [h, ih nodup.2 htail]

theorem odd_length_generator (i : Fin r) :
    oddLength odd (generator (odd := odd) (K := K) i).powers =
      (if odd i then 1 else 0) := by
  unfold oddLength
  rw [List.map_congr_left (g := fun j => if j = i then (if odd i then 1 else 0) else 0)]
  · exact sumIndicator _ _ _ (List.nodup_finRange _) (List.mem_finRange i)
  · intro j _
    by_cases h : j = i
    · subst j
      simp [oddMultiplicity, generator]
    · simp [oddMultiplicity, generator, h, Ne.symm h]

def generatorPolynomial (i : Fin r) : SuperPolynomial (r := r) (odd := odd) (K := K) :=
  promote [some (generator i)]

theorem generator_polynomial_relation (i j : Fin r) :
    generatorPolynomial (odd := odd) i * generatorPolynomial (K := K) j =
      if odd i && odd j then -(generatorPolynomial j * generatorPolynomial i)
      else generatorPolynomial j * generatorPolynomial i := by
  let a := generator (odd := odd) (K := K) i
  let b := generator (odd := odd) (K := K) j
  change promote [mulTerm a b] =
    if odd i && odd j then scalePolynomial (-1) (promote [mulTerm b a]) else promote [mulTerm b a]
  rw [mulTerm_supercomm]
  change scalePolynomial (koszulSign K (oddLength odd a.powers * oddLength odd b.powers))
      (promote [mulTerm b a]) = _
  dsimp only [a, b]
  rw [odd_length_generator, odd_length_generator]
  cases odd i <;> cases odd j <;>
    simp [koszulSign, Semiring.pow_zero, Semiring.pow_succ, Semiring.one_mul, scale_one]


def orderedWord (odd : Fin r → Bool) (w : List (Fin r)) : Prop :=
  w.Pairwise fun i j => i.val < j.val ∨ i = j ∧ odd i = false

def wordPowers (w : List (Fin r)) : Exponents r := fun j => w.count j

theorem ordered_word_powers_admissible (w : List (Fin r)) (h : orderedWord odd w) :
    admissible odd (wordPowers w) := by
  induction w with
  | nil => intro i _; simp [wordPowers]
  | cons j ys ih =>
    have h' := List.pairwise_cons.1 h
    intro i hi
    have tail := ih h'.2 i hi
    change (j :: ys).count i ≤ 1
    rw [List.count_cons]
    by_cases same : j = i
    · subst j
      have absent : i ∉ ys := by
        intro hp
        rcases h'.1 i hp with lt | ⟨_, even⟩
        · exact Nat.lt_irrefl _ lt
        · simp [hi] at even
      simp [List.count_eq_zero.2 absent]
    · simpa [same, wordPowers] using tail

private theorem crossings_generator_zero (i : Fin r) (w : List (Fin r))
    (ordered : orderedWord odd (i :: w)) :
    crossings odd (generator (odd := odd) (K := K) i).powers (wordPowers w) = 0 := by
  have every : ∀ a b, crossingTerm odd (generator (odd := odd) (K := K) i).powers
      (wordPowers w) a b = 0 := by
    intro a b
    by_cases hai : i = a
    · subst a
      by_cases mem : b ∈ w
      · have noLower : ¬ b.val < i.val := by
          intro lower
          rcases (List.pairwise_cons.1 ordered).1 b mem with upper | ⟨rfl, _⟩
          · omega
          · omega
        simp [crossingTerm, noLower]
      · simp [crossingTerm, wordPowers, List.count_eq_zero.2 mem]
    · simp [crossingTerm, generator, hai]
  simp [crossings, every, sumZero]

def wordPolynomial (w : List (Fin r)) : SuperPolynomial (r := r) (odd := odd) (K := K) :=
  w.foldr (fun i a => generatorPolynomial i * a) 1

/-- An ordered word evaluates to its coefficient-one monomial.
There are no odd overlaps or sign corrections in such a word. -/
theorem ordered_word_polynomial (w : List (Fin r)) (h : orderedWord odd w) :
    wordPolynomial (odd := odd) (K := K) w =
      promote [some ⟨1, wordPowers w, ordered_word_powers_admissible w h⟩] := by
  induction w with
  | nil =>
    apply congrArg promote
    congr 2
  | cons i ys ih =>
    change generatorPolynomial (K := K) (odd := odd) i *
      wordPolynomial (K := K) (odd := odd) ys = _
    have tail := (List.pairwise_cons.1 h).2
    rw [ih tail]
    let t : Term r odd K := ⟨1, wordPowers ys, ordered_word_powers_admissible ys tail⟩
    let a := generator (odd := odd) (K := K) i
    change promote [mulTerm a t] = _
    have powers :
        addExponents a.powers t.powers = wordPowers (i :: ys) := by
      funext j
      simp only [addExponents, a, t, generator, wordPowers, List.count_cons]
      by_cases same : i = j <;> simp [same, Nat.add_comm]
    have valid : admissible odd (addExponents a.powers t.powers) := by
      rw [powers]
      exact ordered_word_powers_admissible _ h
    rw [mulTerm, dite_eq_left valid]
    apply congrArg promote
    apply congrArg (fun q => [some q])
    apply Term.eq_of_components
    · have cross : crossings odd a.powers t.powers = 0 := crossings_generator_zero i ys h
      rw [cross]
      simp [a, t, generator, koszulSign, Semiring.pow_zero, Semiring.one_mul]
    · exact powers

theorem ordered_words_eq_of_powers {u v : List (Fin r)}
    (hu : orderedWord odd u) (hv : orderedWord odd v) (same : wordPowers u = wordPowers v) :
    u = v := by
  have p : u.Perm v := List.perm_iff_count.2 (fun i => congrFun same i)
  apply p.eq_of_pairwise _ hu hv
  intro i j _ _ h₁ h₂
  rcases h₁ with lt₁ | eq₁
  · rcases h₂ with lt₂ | eq₂
    · omega
    · exact eq₂.1.symm
  · exact eq₁.1


end Coefficients
end Product
end SuperMonomials

#print axioms SuperMonomials.crossing_cocycle
#print axioms SuperMonomials.mul_assoc
#print axioms SuperMonomials.product_zero_of_common_odd

#print axioms SuperMonomials.crossings_sum_of_admissible
#print axioms SuperMonomials.mulTerm_supercomm
#print axioms SuperMonomials.mul_one
#print axioms SuperMonomials.one_mul
#print axioms SuperMonomials.generator_odd_square_zero

#print axioms SuperMonomials.polynomial_product_assoc
#print axioms SuperMonomials.polynomial_product_respects_coefficients

#print axioms SuperMonomials.polynomial_mul_assoc
#print axioms SuperMonomials.polynomial_add_mul
#print axioms SuperMonomials.polynomial_mul_add
#print axioms SuperMonomials.canonical_monomials_independent

#print axioms SuperMonomials.scalar_poly_mul
#print axioms SuperMonomials.scalar_poly_add
#print axioms SuperMonomials.scalar_poly_neg

#print axioms SuperMonomials.generator_polynomial_relation

#print axioms SuperMonomials.ordered_word_polynomial
#print axioms SuperMonomials.ordered_words_eq_of_powers
