import QuadraticMomentSpan

/-! Pairing the transposed roots in quadratic moments. This gives
the divided-difference weight that is compared to the quadratic term
of a shifted supertrace. -/
namespace QuadraticMomentPairing

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open QuadraticMomentSpan
open SuperTensorTrace (summation)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

private abbrev parity (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev sign (i : Index m n) := usigned (parity i) (1 : K)

def pair (mu : Index m n → K) (i j : Index m n) : S K m n :=
  (coeff ((sign j : K)/(mu i-mu j)) : S K m n) * (sGen (i,j)*sGen (j,i))

omit [IsCharP K 0] in
theorem pair_diagonal (mu : Index m n → K) (i : Index m n) : pair mu i i = 0 := by
  simp only [pair, AddCommGroup.sub_self, Field.div_eq_mul_inv, Field.inv_zero,
    Semiring.mul_zero, coeff_zero, Semiring.zero_mul]

omit [IsCharP K 0] in
theorem pair_reverse (mu : Index m n → K) (i j : Index m n) :
    pair mu j i = -pair mu i j := by
  have inv : (mu j-mu i)⁻¹ = -(mu i-mu j)⁻¹ := by
    have e : mu j-mu i = -(mu i-mu j) := by grind
    rw [e, Field.inv_neg]
  let X : S K m n := sGen (i,j)
  let Y : S K m n := sGen (j,i)
  have ys : Y*X = usigned (xor (parity i) (parity j)) (X*Y) := by
    have rel := defining_relation (symmetricRelations (K := K) m n) (j,i) (i,j)
    change Y*X = usigned (xor (parity j) (parity i) && xor (parity i) (parity j)) (X*Y) + 0 at rel
    rw [Bool.xor_comm (parity j) (parity i), Bool.and_self, AddCommMonoid.add_zero] at rel
    exact rel
  change (coeff ((sign i : K)/(mu j-mu i)) : S K m n)*(Y*X) =
    -((coeff ((sign j : K)/(mu i-mu j)) : S K m n)*(X*Y))
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, inv, ys]
  cases a : parity i <;> cases b : parity j <;>
    simp [a, b, PBWSupercommutator.signed, Semiring.one_mul, Ring.mul_neg, Ring.neg_mul,
      AddCommGroup.neg_neg, coeff_neg]

omit [IsCharP K 0] in
private theorem sum_congr (xs : List (Index m n)) (f g : Index m n → S K m n)
    (h : ∀ i ∈ xs, f i = g i) : summation xs f = summation xs g :=
  congrArg List.sum (List.map_congr_left h)

omit [IsCharP K 0] in
private theorem sum_zero (xs : List (Index m n)) : summation xs (fun _ => (0 : S K m n)) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 0 + summation xs (fun _ => (0 : S K m n)) = 0
    rw [AddCommMonoid.zero_add, ih]

omit [IsCharP K 0] in
private theorem sum_add (xs : List (Index m n)) (f g : Index m n → S K m n) :
    summation xs (fun i => f i+g i) = summation xs f + summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i xs ih =>
    change (f i+g i)+summation xs (fun j => f j+g j) =
      (f i+summation xs f)+(g i+summation xs g)
    rw [ih]
    grind

omit [IsCharP K 0] in
private theorem sum_neg (xs : List (Index m n)) (f : Index m n → S K m n) :
    summation xs (fun i => -f i) = -summation xs f := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons i xs ih =>
    change -f i+summation xs (fun j => -f j) = -(f i+summation xs f)
    rw [ih, AddCommGroup.neg_add]

omit [IsCharP K 0] in
private theorem sum_sub (xs : List (Index m n)) (f g : Index m n → S K m n) :
    summation xs (fun i => f i-g i) = summation xs f - summation xs g := by
  simp only [AddCommGroup.sub_eq_add_neg, sum_add, sum_neg]

omit [IsCharP K 0] in
private theorem sum_mul (a : S K m n) (xs : List (Index m n)) (f : Index m n → S K m n) :
    a * summation xs f = summation xs (fun i => a*f i) := by
  induction xs with
  | nil => exact Semiring.mul_zero _
  | cons i xs ih =>
    change a*(f i+summation xs f) = a*f i + summation xs (fun j => a*f j)
    rw [Semiring.left_distrib, ih]

omit [IsCharP K 0] in
private theorem sum_swap (xs ys : List (Index m n)) (f : Index m n → Index m n → S K m n) :
    summation xs (fun i => summation ys (f i)) =
      summation ys (fun j => summation xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons i xs ih =>
    change summation ys (f i)+summation xs (fun k => summation ys (f k)) =
      summation ys (fun j => f i j+summation xs (fun k => f k j))
    rw [ih, sum_add]

omit [IsCharP K 0] in
private theorem sum_filter (mu : Index m n → K) (i : Index m n) (xs : List (Index m n)) :
    summation (xs.filter fun j => decide (j ≠ i)) (pair mu i) = summation xs (pair mu i) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : j=i
    · subst j
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      change _ = pair mu i i + summation xs (pair mu i)
      rw [ih, pair_diagonal, AddCommMonoid.zero_add]
    · simp only [List.filter_cons, decide_eq_true h, ite_true]
      change pair mu i j + summation (xs.filter _) (pair mu i) = pair mu i j + summation xs (pair mu i)
      rw [ih]

omit [IsCharP K 0] in
theorem G_sum (mu : Index m n → K) (i : Index m n) :
    QuadraticShiftSymbols.G mu i = summation (List.finRange (m+n)) (pair mu i) :=
  sum_filter mu i _

omit [IsCharP K 0] in
/-- After pairing the two root orders, the weight of an (i,j) term
is the difference of the two assigned diagonal weights. -/
theorem doubled_weighted_G (mu w : Index m n → K) :
    let G := weighted (QuadraticShiftSymbols.G mu) w
    G+G =
      summation (List.finRange (m+n)) (fun i =>
        summation (List.finRange (m+n)) (fun j => (coeff (w i-w j) : S K m n)*pair mu i j)) := by
  let nodes := List.finRange (m+n)
  let A : S K m n := summation nodes (fun i => summation nodes
    (fun j => (coeff (w i) : S K m n)*pair mu i j))
  let B : S K m n := summation nodes (fun i => summation nodes
    (fun j => (coeff (w j) : S K m n)*pair mu i j))
  have a : weighted (QuadraticShiftSymbols.G mu) w = A := by
    apply sum_congr
    intro i _
    rw [G_sum, sum_mul]
  have b : B = -A := by
    unfold B A
    rw [sum_swap nodes nodes (fun i j => (coeff (w j) : S K m n)*pair mu i j)]
    rw [← sum_neg]
    apply sum_congr
    intro j _
    rw [← sum_neg]
    apply sum_congr
    intro i _
    rw [pair_reverse mu j i, Ring.mul_neg]
  have diff : summation nodes (fun i => summation nodes
      (fun j => (coeff (w i-w j) : S K m n)*pair mu i j)) = A-B := by
    unfold A B
    rw [← sum_sub]
    apply sum_congr
    intro i _
    rw [← sum_sub]
    apply sum_congr
    intro j _
    rw [AddCommGroup.sub_eq_add_neg, coeff_add, coeff_neg, Semiring.right_distrib, Ring.neg_mul]
    rfl
  change weighted (QuadraticShiftSymbols.G mu) w + weighted (QuadraticShiftSymbols.G mu) w = _
  rw [a, diff, b, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_neg]

/-- The order-zero quadratic moment vanishes identically; no
regularity of the shift is needed. -/
theorem zeroth_moment_zero (mu : Index m n → K) :
    moment mu (QuadraticShiftSymbols.G mu) 0 = 0 := by
  let Q : S K m n := weighted (QuadraticShiftSymbols.G mu) (fun _ => (1 : K))
  have zero : Q+Q=0 := by
    have h := doubled_weighted_G mu (fun _ => (1 : K))
    change Q+Q = _ at h
    simpa only [AddCommGroup.sub_self, coeff_zero, Semiring.zero_mul, sum_zero] using h
  let t : K := (1 : K)+1
  have nt : t ≠ 0 := by
    have ns := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at ns
    intro hz
    exact (by decide : ¬ (2 % 0 = 0)) (ns.1 hz)
  have eq : (coeff t : S K m n)*Q = 0 := by
    change (coeff ((1 : K)+1) : S K m n)*Q = 0
    rw [coeff_add, coeff_one, Semiring.right_distrib, Semiring.one_mul, zero]
  have e := congrArg (fun z : S K m n => (coeff t⁻¹ : S K m n)*z) eq
  change (coeff t⁻¹ : S K m n)*((coeff t : S K m n)*Q) = (coeff t⁻¹ : S K m n)*0 at e
  rw [← Semiring.mul_assoc, ← coeff_mul, Field.inv_mul_cancel nt, coeff_one,
    Semiring.one_mul, Semiring.mul_zero] at e
  simpa only [moment, Semiring.pow_zero] using e

end QuadraticMomentPairing

#print axioms QuadraticMomentPairing.doubled_weighted_G
#print axioms QuadraticMomentPairing.zeroth_moment_zero
