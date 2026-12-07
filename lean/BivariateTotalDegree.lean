import SpectralFilteredLifting
import SuperMonomials

/-!
# The total-degree filtration of the bivariate polynomial ring

The ring uses the existing finite coefficient-polynomial construction,
with two even indeterminates. Selecting terms of one total degree
descends to coefficients, and multiplication of leading homogeneous
parts is verified using the literal monomial multiplication.
-/
namespace BivariateTotalDegree

open Lean.Grind
open SpectralFilteredLifting (DegreeFiltration)
open MatrixSuperalgebra (sumZeros)

def even (_ : Fin 2) : Bool := false

variable {R : Type} [CommRing R]

abbrev Powers := SuperMonomials.Exponents 2
abbrev Term (R : Type) := SuperMonomials.Term 2 even R
abbrev Raw (R : Type) := List (Option (Term R))
abbrev Polynomial (R : Type) [CommRing R] :=
  SuperMonomials.SuperPolynomial (r := 2) (odd := even) (K := R)

open SuperMonomials (addExponents admissible readCoefficient coefficient termCoefficient
  promote multiplyPolynomials mulPolynomial add_polynomial_coefficient
  scale_polynomial_coefficient scalar_polynomial_coefficient
  superPolynomial_ext scalarPolynomial zeroPowers)

def degree (p : Powers) : Int := (p 0 : Int)+(p 1 : Int)

theorem degree_add (p q : Powers) : degree (addExponents p q) = degree p+degree q := by
  simp only [degree, addExponents, Int.natCast_add]
  omega

theorem degree_nonnegative (p : Powers) : 0 ≤ degree p := by
  unfold degree
  omega

private theorem all_admissible (p : Powers) : admissible even p := by
  intro i h
  contradiction

def makeTerm (c : R) (p : Powers) : Term R := ⟨c,p,all_admissible p⟩

private theorem crossings_zero (p q : Powers) : SuperMonomials.crossings even p q = 0 := by
  have length2 : List.finRange 2 = [0,1] := by decide
  simp [SuperMonomials.crossings, SuperMonomials.crossingTerm, even, length2]

theorem term_mul (a b : Term R) :
    SuperMonomials.mul (some a) (some b) =
      some (makeTerm (a.coefficient*b.coefficient) (addExponents a.powers b.powers)) := by
  simp only [SuperMonomials.mul, SuperMonomials.mulTerm, all_admissible,
    dite_true, crossings_zero, SuperMonomials.koszulSign, Semiring.pow_zero,
    Semiring.mul_one, makeTerm]

private theorem raw_term_mul_comm (a b : Option (Term R)) :
    SuperMonomials.mul a b = SuperMonomials.mul b a := by
  cases a <;> cases b <;> try rfl
  rename_i a b
  rw [term_mul, term_mul, CommSemiring.mul_comm a.coefficient b.coefficient]
  congr 2
  funext i
  exact Nat.add_comm _ _

private theorem raw_product_coefficient (a b : Raw R) (p : Powers) :
    coefficient (multiplyPolynomials a b) p =
      (a.map fun x => (b.map (fun y => termCoefficient p (SuperMonomials.mul x y))).sum).sum := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [multiplyPolynomials, List.flatMap_cons, SuperMonomials.coefficient_append] at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [coefficient, List.map_map, Function.comp_def]

private theorem sum_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → R) :
    (xs.map (fun i => (ys.map (f i)).sum)).sum =
      (ys.map (fun j => (xs.map (fun i => f i j)).sum)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, sumZeros]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, MatrixSuperalgebra.sumAdd]

theorem polynomial_comm (a b : Polynomial R) : a*b = b*a := by
  refine Quotient.inductionOn₂ a b ?_
  intro xs ys
  apply superPolynomial_ext
  intro p
  change coefficient (multiplyPolynomials xs ys) p =
    coefficient (multiplyPolynomials ys xs) p
  rw [raw_product_coefficient, raw_product_coefficient, sum_swap xs ys]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [raw_term_mul_comm]

noncomputable instance : CommRing (Polynomial R) where
  mul_comm := polynomial_comm

def termTest (accept : Powers → Bool) : Option (Term R) → Bool
  | none => false
  | some a => accept a.powers

def select (accept : Powers → Bool) (a : Raw R) : Raw R := a.filter (termTest accept)

private theorem selected_coefficient (accept : Powers → Bool) (a : Raw R) (p : Powers) :
    coefficient (select accept a) p = if accept p then coefficient a p else 0 := by
  classical
  induction a with
  | nil => simp [select, coefficient]
  | cons t a ih =>
    cases t with
    | none =>
      simpa only [select, termTest, List.filter_cons, Bool.false_eq_true, ite_false,
        coefficient, List.map_cons, List.sum_cons, termCoefficient,
        AddCommMonoid.zero_add] using ih
    | some t =>
      by_cases same : t.powers = p
      · simp only [select, termTest, List.filter_cons, same]
        cases h : accept p
        · simpa only [select, h, Bool.false_eq_true, ite_false] using ih
        · simp only [ite_true, coefficient, List.map_cons, List.sum_cons,
            termCoefficient, same]
          simp only [select, h, ite_true, coefficient] at ih
          rw [ih]
      · cases h : accept t.powers <;>
          simp only [select, List.filter_cons, termTest, h, Bool.false_eq_true, ite_false,
            ite_true, coefficient, List.map_cons, List.sum_cons, termCoefficient,
            same, AddCommMonoid.zero_add] at ih ⊢ <;> exact ih

def layerTest (d : Int) (p : Powers) : Bool := decide (degree p = d)

def boundTest (d : Int) (p : Powers) : Bool := decide (degree p ≤ d)

noncomputable def layer (d : Int) (a : Polynomial R) : Polynomial R :=
  Quotient.liftOn a (fun xs => promote (select (layerTest d) xs)) (by
    intro xs ys coeff
    apply Quotient.sound
    intro p
    rw [selected_coefficient, selected_coefficient, coeff p])

theorem layer_coefficient (d : Int) (a : Polynomial R) (p : Powers) :
    readCoefficient (layer d a) p = if degree p = d then readCoefficient a p else 0 := by
  refine Quotient.inductionOn a ?_
  intro xs
  change coefficient (select (layerTest d) xs) p = if degree p = d then coefficient xs p else 0
  rw [selected_coefficient]
  by_cases h : degree p = d <;> simp [layerTest, h]

def Low (d : Int) (a : Polynomial R) : Prop :=
  ∀ p : Powers, d < degree p → readCoefficient a p = 0

def RawLow (d : Int) (xs : Raw R) : Prop :=
  ∀ t : Term R, some t ∈ xs → degree t.powers ≤ d

theorem zero_coefficient (p : Powers) : readCoefficient (0 : Polynomial R) p = 0 := by
  change readCoefficient (scalarPolynomial (odd := even) (0 : R)) p = 0
  rw [scalar_polynomial_coefficient]
  split <;> rfl

theorem low_of_raw (d : Int) (xs : Raw R) (h : RawLow d xs) :
    Low d (promote xs) := by
  classical
  intro p hp
  change (xs.map (termCoefficient p)).sum = 0
  have empty : ∀ t ∈ xs, termCoefficient p t = 0 := by
    intro t ht
    cases t with
    | none => rfl
    | some t =>
      have bound := h t ht
      have ne : t.powers ≠ p := by
        intro eq
        rw [eq] at bound
        omega
      simp only [termCoefficient, ne, ite_false]
  rw [List.map_congr_left (g := fun _ => 0) empty, sumZeros]

theorem bounded_representative (d : Int) (a : Polynomial R) (h : Low d a) :
    ∃ xs : Raw R, RawLow d xs ∧ promote xs = a := by
  revert h
  refine Quotient.inductionOn a ?_
  intro xs h
  refine ⟨select (boundTest d) xs, ?_, ?_⟩
  · intro t ht
    have entry := (List.mem_filter.mp ht).2
    simpa [termTest, boundTest] using entry
  · apply superPolynomial_ext
    intro p
    change coefficient (select (boundTest d) xs) p = coefficient xs p
    rw [selected_coefficient]
    by_cases keep : degree p ≤ d
    · simp [boundTest, keep]
    · have value : coefficient xs p = 0 := h p (by omega)
      simp [boundTest, keep, value]

private theorem raw_product_low (d e : Int) (xs ys : Raw R)
    (hx : RawLow d xs) (hy : RawLow e ys) :
    RawLow (d+e) (multiplyPolynomials xs ys) := by
  intro t ht
  change some t ∈ xs.flatMap (fun x => ys.map (SuperMonomials.mul x)) at ht
  obtain ⟨x,hxIn,xr⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hyIn,eq⟩ := List.mem_map.mp xr
  cases x <;> cases y <;> try contradiction
  rename_i x y
  rw [term_mul, Option.some.injEq] at eq
  subst t
  change degree (addExponents x.powers y.powers) ≤ d+e
  rw [degree_add]
  exact Int.add_le_add (hx x hxIn) (hy y hyIn)

theorem low_mul {d e : Int} {a b : Polynomial R} (ha : Low d a) (hb : Low e b) :
    Low (d+e) (a*b) := by
  obtain ⟨xs,hx,rfl⟩ := bounded_representative d a ha
  obtain ⟨ys,hy,rfl⟩ := bounded_representative e b hb
  exact low_of_raw _ _ (raw_product_low d e xs ys hx hy)

private theorem product_layer_test {d e : Int} {x y : Option (Term R)}
    (hx : ∀ t, x = some t → degree t.powers ≤ d)
    (hy : ∀ t, y = some t → degree t.powers ≤ e) :
    termTest (layerTest (d+e)) (SuperMonomials.mul x y) =
      (termTest (layerTest d) x && termTest (layerTest e) y) := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => simp [SuperMonomials.mul, termTest]
    | some b =>
      have da := hx a rfl
      have db := hy b rfl
      rw [term_mul]
      change decide (degree (addExponents a.powers b.powers) = d+e) =
        (decide (degree a.powers = d) && decide (degree b.powers = e))
      rw [degree_add]
      have iff : degree a.powers + degree b.powers = d+e ↔
          degree a.powers = d ∧ degree b.powers = e := by omega
      by_cases h : degree a.powers = d <;> by_cases i : degree b.powers = e <;>
        simp [iff, h, i]

private theorem raw_layer_product (d e : Int) (xs ys : Raw R)
    (hx : RawLow d xs) (hy : RawLow e ys) :
    select (layerTest (d+e)) (multiplyPolynomials xs ys) =
      multiplyPolynomials (select (layerTest d) xs) (select (layerTest e) ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    have row : select (layerTest (d+e)) (ys.map (SuperMonomials.mul x)) =
        if termTest (layerTest d) x then (select (layerTest e) ys).map (SuperMonomials.mul x)
        else [] := by
      unfold select
      rw [List.filter_map]
      have tests (y : Option (Term R)) (hyIn : y ∈ ys) :
          termTest (layerTest (d+e)) (SuperMonomials.mul x y) =
            (termTest (layerTest d) x && termTest (layerTest e) y) :=
        product_layer_test (fun t eq => hx t (eq ▸ List.mem_cons_self))
          (fun t eq => hy t (eq ▸ hyIn))
      by_cases h : termTest (layerTest d) x
      · simp only [h, ite_true]
        congr 1
        apply List.filter_congr
        intro y hyIn
        simp only [Function.comp_def, tests y hyIn, h, Bool.true_and]
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ite_false]
        have empty : ys.filter (termTest (layerTest (d+e)) ∘ SuperMonomials.mul x) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hyIn inFilter
          simp only [Function.comp_def, tests y hyIn, Bool.eq_false_iff.mpr h,
            Bool.false_and, Bool.false_eq_true] at inFilter
        rw [empty, List.map_nil]
    have left :
        select (layerTest (d+e)) (multiplyPolynomials (x::xs) ys) =
          select (layerTest (d+e)) (ys.map (SuperMonomials.mul x)) ++
            select (layerTest (d+e)) (multiplyPolynomials xs ys) := by
      simp only [select, multiplyPolynomials, List.flatMap_cons, List.filter_append]
    rw [left, row, tail]
    by_cases h : termTest (layerTest d) x
    · simp only [h, ite_true]
      have selected : select (layerTest d) (x::xs) = x :: select (layerTest d) xs := by
        simp [select, h]
      rw [selected]
      rfl
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ite_false, List.nil_append]
      have selected : select (layerTest d) (x::xs) = select (layerTest d) xs := by
        simp [select, h]
      rw [selected]

theorem layer_mul {d e : Int} {a b : Polynomial R} (ha : Low d a) (hb : Low e b) :
    layer (d+e) (a*b) = layer d a * layer e b := by
  obtain ⟨xs,hx,rfl⟩ := bounded_representative d a ha
  obtain ⟨ys,hy,rfl⟩ := bounded_representative e b hb
  change promote (select (layerTest (d+e)) (multiplyPolynomials xs ys)) =
    promote (multiplyPolynomials (select (layerTest d) xs) (select (layerTest e) ys))
  rw [raw_layer_product d e xs ys hx hy]

theorem layer_add (d : Int) (a b : Polynomial R) :
    layer d (a+b) = layer d a + layer d b := by
  apply superPolynomial_ext
  intro p
  simp only [layer_coefficient, show ∀ a b : Polynomial R,
    readCoefficient (a+b) p = readCoefficient a p+readCoefficient b p from
      fun a b => add_polynomial_coefficient a b p]
  split <;> simp [AddCommMonoid.zero_add]

theorem layer_neg (d : Int) (a : Polynomial R) : layer d (-a) = -layer d a := by
  apply superPolynomial_ext
  intro p
  have negCoeffs (u : Polynomial R) : readCoefficient (-u) p = -readCoefficient u p := by
    change readCoefficient (SuperMonomials.scalePolynomial (-1) u) p = _
    rw [scale_polynomial_coefficient, Ring.neg_mul, Semiring.one_mul]
  simp only [layer_coefficient, negCoeffs]
  split <;> simp [AddCommGroup.neg_zero]

theorem layer_sub (d : Int) (a b : Polynomial R) :
    layer d (a-b) = layer d a-layer d b := by
  simp only [Ring.sub_eq_add_neg, layer_add, layer_neg]

theorem low_add {d : Int} {a b : Polynomial R} (ha : Low d a) (hb : Low d b) :
    Low d (a+b) := by
  intro p hp
  change readCoefficient (SuperMonomials.addPolynomial a b) p = 0
  rw [add_polynomial_coefficient, ha p hp, hb p hp, AddCommMonoid.zero_add]

theorem low_neg {d : Int} {a : Polynomial R} (ha : Low d a) : Low d (-a) := by
  intro p hp
  change readCoefficient (SuperMonomials.scalePolynomial (-1) a) p = 0
  rw [scale_polynomial_coefficient, ha p hp, Semiring.mul_zero]

theorem low_sub {d : Int} {a b : Polynomial R} (ha : Low d a) (hb : Low d b) :
    Low d (a-b) := by
  rw [Ring.sub_eq_add_neg]
  exact low_add ha (low_neg hb)

theorem lower_iff {d : Int} {a : Polynomial R} (h : Low d a) :
    layer d a = 0 ↔ Low (d-1) a := by
  constructor
  · intro vanish p hp
    by_cases hi : d < degree p
    · exact h p hi
    · have eq : degree p = d := by omega
      have coeff := congrArg (fun u => readCoefficient u p) vanish
      simpa only [layer_coefficient, eq, ite_true, zero_coefficient] using coeff
  · intro lower
    apply superPolynomial_ext
    intro p
    rw [layer_coefficient, zero_coefficient]
    by_cases h : degree p = d
    · simp only [h, ite_true]
      exact lower p (by omega)
    · simp only [h, ite_false]

theorem layer_bound (d : Int) (a : Polynomial R) : Low d (layer d a) := by
  intro p hp
  rw [layer_coefficient, ite_eq_right (by omega)]

theorem layer_idempotent (d : Int) (a : Polynomial R) : layer d (layer d a) = layer d a := by
  apply superPolynomial_ext
  intro p
  rw [layer_coefficient, layer_coefficient]
  split <;> rfl

private def rawMaxDegree : Raw R → Nat
  | [] => 0
  | none :: xs => rawMaxDegree xs
  | some t :: xs => max (t.powers 0+t.powers 1) (rawMaxDegree xs)

omit [CommRing R] in
private theorem rawMaxDegree_bound (xs : Raw R) : RawLow (rawMaxDegree xs : Int) xs := by
  induction xs with
  | nil =>
    intro t h
    simp at h
  | cons x xs ih =>
    intro t h
    rcases List.mem_cons.mp h with eq | ht
    · subst x
      have bound := Nat.le_max_left (t.powers 0+t.powers 1) (rawMaxDegree xs)
      simp only [degree, rawMaxDegree]
      omega
    · have less := ih t ht
      cases x with
      | none => exact less
      | some x =>
        have bound := Nat.le_max_right (x.powers 0+x.powers 1) (rawMaxDegree xs)
        unfold rawMaxDegree
        omega

noncomputable def filtration : DegreeFiltration (Polynomial R) where
  bound := Low
  top := layer
  exhaustive a := by
    refine Quotient.inductionOn a ?_
    intro xs
    exact ⟨rawMaxDegree xs, low_of_raw _ _ (rawMaxDegree_bound xs)⟩
  zero _ _ _ := zero_coefficient _
  mono h a p hp := a p (by omega)
  negative h a := by
    apply superPolynomial_ext
    intro p
    rw [zero_coefficient]
    have n := degree_nonnegative p
    exact a p (by omega)
  add := low_add
  sub := low_sub
  mul := low_mul
  top_add := fun _ _ => layer_add _ _ _
  top_sub := fun _ _ => layer_sub _ _ _
  top_mul := layer_mul
  drop := lower_iff

end BivariateTotalDegree

#print axioms BivariateTotalDegree.layer_mul
#print axioms BivariateTotalDegree.filtration
