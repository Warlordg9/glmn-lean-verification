import BivariateTotalDegree
import SpectralCoefficients

/-!
# Concrete homogeneous layers at `t = 1`

The homogeneous layer of degree `d` is read as a polynomial of degree
at most `d` in the first variable. The identification respects product
across degrees and has the explicit inverse given by homogenization.
-/
namespace BivariateDehomogenization

open Lean.Grind
open BivariateTotalDegree
open SuperMonomials (addExponents readCoefficient coefficient termCoefficient
  promote multiplyPolynomials superPolynomial_ext)
open MatrixSuperalgebra (sumAdd sumZeros leftSum rightSum sumPoint)

variable {R : Type} [CommRing R]

def powers (a b : Nat) : Powers := fun i => if i = 0 then a else b

@[simp] theorem powers_zero (a b : Nat) : powers a b 0 = a := rfl
@[simp] theorem powers_one (a b : Nat) : powers a b 1 = b := rfl

theorem powers_eta (p : Powers) : powers (p 0) (p 1) = p := by
  funext i
  have two : i = 0 ∨ i = 1 := by
    have := i.isLt
    have h : i.val = 0 ∨ i.val = 1 := by omega
    exact h.imp Fin.ext Fin.ext
  rcases two with rfl | rfl <;> rfl

theorem powers_degree (p : Powers) (d : Nat) (h : degree p = d) :
    p 0 ≤ d ∧ powers (p 0) (d-p 0) = p := by
  have total : p 0 + p 1 = d := by
    unfold degree at h
    omega
  have remain : d-p 0 = p 1 := by omega
  exact ⟨by omega, by rw [remain, powers_eta]⟩

theorem exponent_degree (k d : Nat) (h : k ≤ d) :
    degree (powers k (d-k)) = d := by
  simp only [degree, powers_zero, powers_one]
  omega

def evaluate (x : R) : List R → R
  | [] => 0
  | c :: f => c+x*evaluate x f

theorem evaluate_eq_previous {K : Type} [Field K] (x : K) (f : List K) :
    evaluate x f = SpectralCoefficients.evaluate x f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [evaluate, SpectralCoefficients.evaluate, ih]

theorem evaluate_range (x : R) (n : Nat) (c : Nat → R) :
    evaluate x ((List.range n).map c) =
      ((List.range n).map (fun i => c i * x^i)).sum := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, List.sum_cons, evaluate, ih, Semiring.pow_zero, Semiring.mul_one]
    rw [← leftSum]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Semiring.pow_succ]
    grind only

noncomputable def coefficientList (d : Nat) (a : Polynomial R) : List R :=
  (List.range (d+1)).map fun i => readCoefficient a (powers i (d-i))

theorem coefficientList_length (d : Nat) (a : Polynomial R) :
    (coefficientList d a).length = d+1 := by simp [coefficientList]

noncomputable def dehom (d : Nat) (a : Polynomial R) (x : R) : R :=
  evaluate x (coefficientList d a)

theorem dehom_layer (d : Nat) (a : Polynomial R) (x : R) :
    dehom d (layer d a) x = dehom d a x := by
  unfold dehom coefficientList
  apply congrArg (evaluate x)
  apply List.map_congr_left
  intro i hi
  simp only [layer_coefficient,
    exponent_degree i d (by have := List.mem_range.mp hi; omega), ite_true]

theorem dehom_zero (d : Nat) (x : R) : dehom d (0 : Polynomial R) x = 0 := by
  simp only [dehom, coefficientList, evaluate_range, zero_coefficient, Semiring.zero_mul, sumZeros]

theorem dehom_add (d : Nat) (a b : Polynomial R) (x : R) :
    dehom d (a+b) x = dehom d a x + dehom d b x := by
  simp only [dehom, coefficientList, evaluate_range]
  have add (p : Powers) :
      readCoefficient (a+b) p = readCoefficient a p+readCoefficient b p :=
    SuperMonomials.add_polynomial_coefficient a b p
  simp only [add, Semiring.right_distrib, sumAdd]

theorem dehom_neg (d : Nat) (a : Polynomial R) (x : R) :
    dehom d (-a) x = -dehom d a x := by
  have eq := dehom_add d (-a) a x
  rw [Ring.neg_add_cancel, dehom_zero] at eq
  grind only

theorem dehom_sub (d : Nat) (a b : Polynomial R) (x : R) :
    dehom d (a-b) x = dehom d a x - dehom d b x := by
  simp only [Ring.sub_eq_add_neg, dehom_add, dehom_neg]

def rawEval (x : R) (xs : Raw R) : R :=
  (xs.map (fun t => match t with | none => 0 | some u => u.coefficient*x^(u.powers 0))).sum

def RawHomogeneous (d : Nat) (xs : Raw R) : Prop :=
  ∀ t : Term R, some t ∈ xs → degree t.powers = d

private theorem sum_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → R) :
    (xs.map (fun i => (ys.map (f i)).sum)).sum =
      (ys.map (fun j => (xs.map (fun i => f i j)).sum)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, sumZeros]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sumAdd]

theorem promote_raw_homogeneous (d : Nat) (xs : Raw R) (h : RawHomogeneous d xs) :
    layer d (promote xs) = promote xs := by
  apply superPolynomial_ext
  intro p
  rw [layer_coefficient]
  by_cases degreeEq : degree p = d
  · rw [ite_eq_left degreeEq]
  · rw [ite_eq_right degreeEq]
    change 0 = (xs.map (termCoefficient p)).sum
    have zeros : ∀ t ∈ xs, termCoefficient p t = 0 := by
      intro t ht
      cases t with
      | none => rfl
      | some t =>
        have ne : t.powers ≠ p := fun eq => degreeEq (eq ▸ h t ht)
        simp only [termCoefficient, ne, ite_false]
    rw [List.map_congr_left (g := fun _ => 0) zeros, sumZeros]

theorem layer_representative (d : Nat) (a : Polynomial R) :
    ∃ xs : Raw R, RawHomogeneous d xs ∧ promote xs = layer d a := by
  refine Quotient.inductionOn a ?_
  intro xs
  refine ⟨select (layerTest d) xs, ?_, rfl⟩
  intro t ht
  have test := (List.mem_filter.mp ht).2
  simpa [termTest, layerTest] using test

theorem dehom_promote (d : Nat) (xs : Raw R) (h : RawHomogeneous d xs) (x : R) :
    dehom d (promote xs) x = rawEval x xs := by
  classical
  unfold dehom coefficientList rawEval
  rw [evaluate_range]
  change ((List.range (d+1)).map (fun i => coefficient xs (powers i (d-i))*x^i)).sum = _
  unfold coefficient
  simp only [← rightSum]
  rw [sum_swap (List.range (d+1)) xs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  cases t with
  | none => simp only [termCoefficient, Semiring.zero_mul, sumZeros]
  | some t =>
    have ⟨bounds, eq⟩ := powers_degree t.powers d (h t ht)
    have term (i : Nat) :
        termCoefficient (powers i (d-i)) (some t)*x^i =
          if i = t.powers 0 then t.coefficient*x^(t.powers 0) else 0 := by
      by_cases index : i = t.powers 0
      · subst i
        simp only [eq, termCoefficient, ite_true]
      · have diff : t.powers ≠ powers i (d-i) := by
          intro h
          have same := congrFun h (0 : Fin 2)
          exact index same.symm
        simp only [termCoefficient, diff, ite_false, Semiring.zero_mul, index]
    rw [List.map_congr_left
      (g := fun i => if i = t.powers 0 then t.coefficient*x^(t.powers 0) else 0)
      (fun i _ => term i)]
    exact sumPoint _ _ _ List.nodup_range (List.mem_range.mpr (by omega))

theorem rawHomogeneous_mul {d e : Nat} {xs ys : Raw R}
    (hx : RawHomogeneous d xs) (hy : RawHomogeneous e ys) :
    RawHomogeneous (d+e) (multiplyPolynomials xs ys) := by
  intro t ht
  change some t ∈ xs.flatMap (fun x => ys.map (SuperMonomials.mul x)) at ht
  obtain ⟨x,hxIn,xr⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hyIn,eq⟩ := List.mem_map.mp xr
  cases x <;> cases y <;> try contradiction
  rename_i x y
  rw [term_mul, Option.some.injEq] at eq
  subst t
  change degree (addExponents x.powers y.powers) = (d : Int)+e
  rw [degree_add, hx x hxIn, hy y hyIn]

private def rawTermEval (x : R) : Option (Term R) → R
  | none => 0
  | some t => t.coefficient*x^(t.powers 0)

private theorem raw_term_eval_mul (x : R) (a b : Option (Term R)) :
    rawTermEval x (SuperMonomials.mul a b) = rawTermEval x a * rawTermEval x b := by
  cases a <;> cases b <;>
    simp [SuperMonomials.mul, rawTermEval, Semiring.zero_mul, Semiring.mul_zero]
  rename_i a b
  have mult := term_mul a b
  change SuperMonomials.mulTerm a b =
    some (makeTerm (a.coefficient*b.coefficient) (addExponents a.powers b.powers)) at mult
  rw [mult]
  change (a.coefficient*b.coefficient)*x^(a.powers 0+b.powers 0) = _
  rw [Semiring.pow_add]
  grind only

private theorem sum_append (a b : List R) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons c a ih =>
    simp only [List.cons_append, List.sum_cons, ih, AddCommMonoid.add_assoc]

theorem rawEval_mul (x : R) (xs ys : Raw R) :
    rawEval x (multiplyPolynomials xs ys) = rawEval x xs*rawEval x ys := by
  induction xs with
  | nil => simp [rawEval, multiplyPolynomials, Semiring.zero_mul]
  | cons a xs ih =>
    have split :
        rawEval x (multiplyPolynomials (a::xs) ys) =
          rawEval x (ys.map (SuperMonomials.mul a)) +
            rawEval x (multiplyPolynomials xs ys) := by
      simp only [rawEval, multiplyPolynomials, List.flatMap_cons, List.map_append,
        sum_append]
    rw [split, ih]
    change ((ys.map (SuperMonomials.mul a)).map (rawTermEval x)).sum +
      rawEval x xs*rawEval x ys = (rawTermEval x a+rawEval x xs)*rawEval x ys
    rw [List.map_map, Semiring.right_distrib]
    simp only [Function.comp_def, raw_term_eval_mul, leftSum]
    rfl

theorem dehom_homogeneous_mul (d e : Nat) (a b : Polynomial R)
    (ha : layer d a = a) (hb : layer e b = b) (x : R) :
    dehom (d+e) (a*b) x = dehom d a x * dehom e b x := by
  obtain ⟨xs,hx,eqx⟩ := layer_representative d a
  obtain ⟨ys,hy,eqy⟩ := layer_representative e b
  rw [ha] at eqx
  rw [hb] at eqy
  rw [← eqx, ← eqy, dehom_promote d xs hx, dehom_promote e ys hy]
  change dehom (d+e) (promote (multiplyPolynomials xs ys)) x = _
  rw [dehom_promote _ _ (rawHomogeneous_mul hx hy), rawEval_mul]

def homogenizeRaw (d : Nat) (f : List R) : Raw R :=
  (List.range (d+1)).map fun i => some (makeTerm (f.getD i 0) (powers i (d-i)))

noncomputable def homogenize (d : Nat) (f : List R) : Polynomial R :=
  promote (homogenizeRaw d f)

theorem homogenize_raw_homogeneous (d : Nat) (f : List R) :
    RawHomogeneous d (homogenizeRaw d f) := by
  intro t ht
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp ht
  rw [Option.some.injEq] at eq
  subst t
  exact exponent_degree _ _ (by have := List.mem_range.mp hi; omega)

theorem homogenize_pure (d : Nat) (f : List R) :
    layer d (homogenize d f) = homogenize d f :=
  promote_raw_homogeneous _ _ (homogenize_raw_homogeneous d f)

theorem homogenize_bound (d : Nat) (f : List R) : Low d (homogenize d f) := by
  rw [← homogenize_pure d f]
  exact layer_bound _ _

private theorem evaluate_padded (x : R) (f : List R) (n : Nat) (bound : f.length ≤ n) :
    evaluate x ((List.range n).map fun i => f.getD i 0) = evaluate x f := by
  induction n generalizing f with
  | zero =>
    have eq : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [eq]
    rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    cases f with
    | nil =>
      simp only [Function.comp_def, List.getD_nil, evaluate, AddCommMonoid.zero_add]
      exact congrArg (fun z => x*z) (ih [] (Nat.zero_le _)) |>.trans (Semiring.mul_zero x)
    | cons c f =>
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, evaluate]
      rw [ih _ (by simp only [List.length_cons] at bound; omega)]

theorem dehom_homogenize (d : Nat) (f : List R) (bound : f.length ≤ d+1) (x : R) :
    dehom d (homogenize d f) x = evaluate x f := by
  rw [homogenize, dehom_promote d _ (homogenize_raw_homogeneous d f), ← evaluate_padded x f _ bound,
    evaluate_range]
  simp only [rawEval, homogenizeRaw, List.map_map, Function.comp_def, makeTerm, powers_zero]

section Field

variable {K : Type} [Field K] [IsCharP K 0]
attribute [local instance] Semiring.natCast

private theorem nat_cast_inj : Function.Injective (Nat.cast : Nat → K) := by
  intro a b eq
  simpa only [Nat.mod_zero] using (IsCharP.natCast_ext_iff (α := K) 0).mp eq

theorem homogeneous_zero_of_dehom (d : Nat) (a : Polynomial K) (pure : layer d a = a)
    (zero : ∀ x, dehom d a x = 0) : a = 0 := by
  let nodes := (List.range (d+1)).map (Nat.cast : Nat → K)
  have distinct : nodes.Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun ne eq => ne (nat_cast_inj eq))
  have bound : (coefficientList d a).length ≤ nodes.length := by
    simp [nodes, coefficientList]
  have coefficients := SpectralCoefficients.coefficients_vanish_of_distinct_roots
    nodes (coefficientList d a) distinct bound (fun x _ => by
      rw [← evaluate_eq_previous]
      exact zero x)
  apply superPolynomial_ext
  intro p
  rw [zero_coefficient, ← pure, layer_coefficient]
  by_cases eq : degree p = d
  · rw [ite_eq_left eq]
    obtain ⟨hl, shape⟩ := powers_degree p d eq
    apply coefficients
    unfold coefficientList
    exact List.mem_map.mpr ⟨p 0,List.mem_range.mpr (by omega),congrArg (readCoefficient a) shape⟩
  · rw [ite_eq_right eq]

theorem homogeneous_eq_of_dehom (d : Nat) (a b : Polynomial K)
    (pureA : layer d a = a) (pureB : layer d b = b)
    (same : ∀ x, dehom d a x = dehom d b x) : a = b := by
  have pure : layer d (a-b) = a-b := by rw [layer_sub, pureA, pureB]
  have zero : ∀ x, dehom d (a-b) x = 0 := by
    intro x
    rw [dehom_sub, same x, AddCommGroup.sub_self]
  have eq := homogeneous_zero_of_dehom d (a-b) pure zero
  grind only

end Field
end BivariateDehomogenization

#print axioms BivariateDehomogenization.dehom_homogeneous_mul
#print axioms BivariateDehomogenization.dehom_homogenize
#print axioms BivariateDehomogenization.homogeneous_eq_of_dehom
