import BerezinianReduction

/-!
# Inverses and conjugacy of formal matrix series

Finite convolution of matrix coefficients is associative. A series with
identity constant coefficient has an inverse given by degree recursion.
-/
namespace FormalMatrixInverse

open Lean.Grind
open MatrixSuperalgebra (Matrix mAdd mNeg mMul zeroMatrix mMul_assoc)
open BerezinianReduction (Series identity seriesProduct innerProduct
  diagonal_mul_entry mul_diagonal_entry formal_block_reduction)

variable {m n : Nat} {R : Type} [Ring R]

private def sumPrefix (f : Nat → R) : Nat → R
  | 0 => 0
  | d + 1 => sumPrefix f d + f d

private theorem sum_congr {f g : Nat → R} {d : Nat}
    (same : ∀ i, i < d → f i = g i) : sumPrefix f d = sumPrefix g d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumPrefix, ih (fun i hi => same i (by omega)), same d (by omega)]

private theorem sum_add (f g : Nat → R) (d : Nat) :
    sumPrefix (fun i => f i + g i) d = sumPrefix f d + sumPrefix g d := by
  induction d with
  | zero => simp [sumPrefix, AddCommMonoid.add_zero]
  | succ d ih =>
    simp only [sumPrefix, ih]
    grind only

private theorem sum_first (f : Nat → R) (d : Nat) :
    sumPrefix f (d + 1) = f 0 + sumPrefix (fun i => f (i + 1)) d := by
  induction d with
  | zero => simp [sumPrefix, AddCommMonoid.zero_add, AddCommMonoid.add_zero]
  | succ d ih =>
    change sumPrefix f (d + 1) + f (d + 1) =
      f 0 + (sumPrefix (fun i => f (i + 1)) d + f (d + 1))
    rw [ih, AddCommMonoid.add_assoc]

private theorem sum_finRange (f : Nat → R) (d : Nat) :
    ((List.finRange d).map fun i => f i.val).sum = sumPrefix f d := by
  induction d generalizing f with
  | zero => simp [sumPrefix]
  | succ d ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, sum_first]
    congr 1
    exact ih (fun i => f (i + 1))

/-- Sum a triangular array by diagonals or by rows. -/
private theorem diagonal_sum (f : Nat → Nat → R) (d : Nat) :
    sumPrefix (fun k => sumPrefix (fun i => f i (k - i)) (k + 1)) (d + 1) =
      sumPrefix (fun i => sumPrefix (f i) (d - i + 1)) (d + 1) := by
  induction d with
  | zero => simp [sumPrefix, AddCommMonoid.zero_add]
  | succ d ih =>
    let rows := fun i => sumPrefix (f i) (d - i + 1)
    let boundary := fun i => f i (d + 1 - i)
    let nextRows := fun i => sumPrefix (f i) (d + 1 - i + 1)
    have last : nextRows (d + 1) = boundary (d + 1) := by
      simp [nextRows, boundary, sumPrefix, Nat.sub_self, AddCommMonoid.zero_add]
    have bottom : sumPrefix nextRows (d + 1) = sumPrefix rows (d + 1) +
        sumPrefix boundary (d + 1) := by
      rw [← sum_add]
      apply sum_congr
      intro i hi
      have hindex : d + 1 - i = d - i + 1 := by omega
      simp only [nextRows, rows, boundary, hindex, sumPrefix]
    change _ = sumPrefix nextRows (d + 1 + 1)
    calc
      _ = sumPrefix rows (d + 1) + sumPrefix boundary (d + 1 + 1) := by
        change
          sumPrefix (fun k => sumPrefix (fun i => f i (k - i)) (k + 1)) (d + 1) +
              sumPrefix boundary (d + 1 + 1) = _
        rw [ih]
      _ = sumPrefix nextRows (d + 1 + 1) := by
        change sumPrefix rows (d + 1) +
          (sumPrefix boundary (d + 1) + boundary (d + 1)) =
            sumPrefix nextRows (d + 1) + nextRows (d + 1)
        rw [bottom, last, AddCommMonoid.add_assoc]

private def matrixSum (f : Nat → Matrix m n R) (d : Nat) : Matrix m n R :=
  fun i j => sumPrefix (fun k => f k i j) d

private theorem matrix_sum_succ (f : Nat → Matrix m n R) (d : Nat) :
    matrixSum f (d + 1) = mAdd (matrixSum f d) (f d) := rfl

private theorem matrix_sum_congr {f g : Nat → Matrix m n R} {d : Nat}
    (same : ∀ i, i < d → f i = g i) : matrixSum f d = matrixSum g d := by
  funext i j
  apply sum_congr
  intro k hk
  rw [same k hk]

private theorem list_sum_add {I : Type} (l : List I) (f g : I → R) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [AddCommMonoid.add_zero]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind only

private theorem list_sum_zero {I : Type} (l : List I) :
    (l.map (fun _ => (0 : R))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, AddCommMonoid.add_zero]

private theorem zero_mul (a : Matrix m n R) : mMul zeroMatrix a = zeroMatrix := by
  funext i j
  simp [mMul, zeroMatrix, Semiring.zero_mul, list_sum_zero]

private theorem mul_zero (a : Matrix m n R) : mMul a zeroMatrix = zeroMatrix := by
  funext i j
  simp [mMul, zeroMatrix, Semiring.mul_zero, list_sum_zero]

private theorem add_mul (a b c : Matrix m n R) :
    mMul (mAdd a b) c = mAdd (mMul a c) (mMul b c) := by
  funext i j
  simp only [mMul, mAdd, Semiring.right_distrib, list_sum_add]

private theorem mul_add (a b c : Matrix m n R) :
    mMul a (mAdd b c) = mAdd (mMul a b) (mMul a c) := by
  funext i j
  simp only [mMul, mAdd, Semiring.left_distrib, list_sum_add]

private theorem left_sum_mul (a : Nat → Matrix m n R) (b : Matrix m n R) (d : Nat) :
    mMul (matrixSum a d) b = matrixSum (fun i => mMul (a i) b) d := by
  induction d with
  | zero => exact zero_mul b
  | succ d ih => rw [matrix_sum_succ, matrix_sum_succ, add_mul, ih]

private theorem right_sum_mul (a : Matrix m n R) (b : Nat → Matrix m n R) (d : Nat) :
    mMul a (matrixSum b d) = matrixSum (fun i => mMul a (b i)) d := by
  induction d with
  | zero => exact mul_zero a
  | succ d ih => rw [matrix_sum_succ, matrix_sum_succ, mul_add, ih]

private theorem product_as_matrix_sum (a b : Series m n R) (d : Nat) :
    seriesProduct a b d = matrixSum (fun i => mMul (a i) (b (d - i))) (d + 1) := by
  funext i j
  cases d with
  | zero =>
    simp [seriesProduct, matrixSum, sumPrefix, AddCommMonoid.zero_add]
  | succ d =>
    simp only [seriesProduct, mAdd, matrixSum]
    rw [sum_first, Nat.sub_zero]
    change
      mMul (a 0) (b (d + 1)) i j +
        (innerProduct a b d i j + mMul (a (d + 1)) (b 0) i j) =
      mMul (a 0) (b (d + 1)) i j +
        (sumPrefix (fun h => mMul (a (h + 1)) (b (d + 1 - (h + 1))) i j) d +
           mMul (a (d + 1)) (b (d + 1 - (d + 1))) i j)
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self]
    unfold innerProduct
    rw [sum_finRange (fun h => mMul (a (h + 1)) (b (d - h)) i j) d]

/-- Associativity of the formal matrix Cauchy product over an associative ring. -/
theorem series_product_assoc (a b c : Series m n R) :
    seriesProduct (seriesProduct a b) c = seriesProduct a (seriesProduct b c) := by
  funext d
  rw [product_as_matrix_sum, product_as_matrix_sum]
  let term := fun s t => mMul (a s) (mMul (b t) (c (d - s - t)))
  have left : matrixSum (fun k => mMul (seriesProduct a b k) (c (d - k))) (d + 1) =
      matrixSum (fun k => matrixSum (fun s => term s (k - s)) (k + 1)) (d + 1) := by
    apply matrix_sum_congr
    intro k hk
    rw [product_as_matrix_sum, left_sum_mul]
    apply matrix_sum_congr
    intro s hs
    have index : d - k = d - s - (k - s) := by omega
    simp only [term, mMul_assoc, index]
  have right : matrixSum (fun s => mMul (a s) (seriesProduct b c (d - s))) (d + 1) =
      matrixSum (fun s => matrixSum (term s) (d - s + 1)) (d + 1) := by
    apply matrix_sum_congr
    intro s hs
    rw [product_as_matrix_sum, right_sum_mul]
  rw [left, right]
  funext i j
  exact diagonal_sum (fun s t => term s t i j) d

/-- The unit series, concentrated in formal degree zero. -/
def unitSeries : Series m n R :=
  fun k => if k = 0 then identity else zeroMatrix

private theorem identity_mul (a : Matrix m n R) : mMul identity a = a := by
  funext i j
  simp [BerezinianReduction.identity, diagonal_mul_entry, Semiring.one_mul]

private theorem mul_identity (a : Matrix m n R) : mMul a identity = a := by
  funext i j
  simp [BerezinianReduction.identity, mul_diagonal_entry, Semiring.mul_one]

private theorem add_zero_matrix (a : Matrix m n R) : mAdd a zeroMatrix = a := by
  funext i j
  simp [mAdd, zeroMatrix, AddCommMonoid.add_zero]

private theorem zero_add_matrix (a : Matrix m n R) : mAdd zeroMatrix a = a := by
  funext i j
  simp [mAdd, zeroMatrix, AddCommMonoid.zero_add]

private theorem inner_term_zero (a b : Series m n R) (k : Nat)
    (zero : ∀ j : Fin k, mMul (a (j.val + 1)) (b (k - j.val)) = zeroMatrix) :
    innerProduct a b k = zeroMatrix := by
  funext i j
  unfold innerProduct
  rw [List.map_congr_left (g := fun _ => (0 : R))]
  · exact list_sum_zero _
  · intro l _
    rw [zero l]
    rfl

theorem unit_series_mul (a : Series m n R) :
    seriesProduct unitSeries a = a := by
  have zero : ∀ k, innerProduct unitSeries a k = zeroMatrix := by
    intro k
    apply inner_term_zero
    intro j
    simp [unitSeries, zero_mul]
  funext k
  cases k with
  | zero => simp [seriesProduct, unitSeries, identity_mul]
  | succ k =>
    simp [seriesProduct, zero, unitSeries, identity_mul, zero_mul, add_zero_matrix]

theorem mul_unit_series (a : Series m n R) :
    seriesProduct a unitSeries = a := by
  have zero : ∀ k, innerProduct a unitSeries k = zeroMatrix := by
    intro k
    apply inner_term_zero
    intro j
    have nonzero : k - j.val ≠ 0 := by
      have h := j.isLt
      omega
    simp [unitSeries, nonzero, mul_zero]
  funext k
  cases k with
  | zero => simp [seriesProduct, unitSeries, mul_identity]
  | succ k => simp [seriesProduct, zero, unitSeries, mul_identity, mul_zero, zero_add_matrix]

private theorem inner_congr_bound (k : Nat) {a a' b b' : Series m n R}
    (h₁ : ∀ j, j ≤ k → a j = a' j) (h₂ : ∀ j, j ≤ k → b j = b' j) :
    innerProduct a b k = innerProduct a' b' k := by
  funext i j
  unfold innerProduct
  rw [List.map_congr_left]
  intro t _
  rw [h₁ (t.val + 1) t.isLt, h₂ (k - t.val) (by omega)]

private def positiveTerms (right : Bool) (a inv : Series m n R) (k : Nat) :
    Matrix m n R :=
  if right then innerProduct a inv k else innerProduct inv a k

private def inversePrefix (right : Bool) (a : Series m n R) : Nat → Series m n R
  | 0 => unitSeries
  | k + 1 =>
    let prev := inversePrefix right a k
    fun t => if t = k + 1 then
      mNeg (mAdd (a (k + 1)) (positiveTerms right a prev k))
    else prev t

private def inverseOnSide (right : Bool) (a : Series m n R) : Series m n R :=
  fun k => inversePrefix right a k k

private theorem inverse_prefix_agrees (right : Bool) (a : Series m n R)
    {k t : Nat} (bound : t ≤ k) :
    inversePrefix right a k t = inverseOnSide right a t := by
  induction k with
  | zero =>
    have same : t = 0 := by omega
    subst t
    rfl
  | succ k ih =>
    by_cases same : t = k + 1
    · subst t
      rfl
    · simp only [inversePrefix, ite_eq_right same]
      exact ih (by omega)

private theorem inverse_step (right : Bool) (a : Series m n R) (k : Nat) :
    inverseOnSide right a (k + 1) =
      mNeg (mAdd (a (k + 1)) (positiveTerms right a (inverseOnSide right a) k)) := by
  change inversePrefix right a (k + 1) (k + 1) = _
  simp only [inversePrefix, ite_true]
  have left := inner_congr_bound k (a := inversePrefix right a k)
    (a' := inverseOnSide right a) (b := a) (b' := a)
    (fun _ hj => inverse_prefix_agrees right a hj) (fun _ _ => rfl)
  have rightEq := inner_congr_bound k (a := a) (a' := a) (b := inversePrefix right a k)
    (b' := inverseOnSide right a)
    (fun _ _ => rfl) (fun _ hj => inverse_prefix_agrees right a hj)
  cases right <;> simp [positiveTerms, left, rightEq]

private theorem right_inverse (a : Series m n R) (aZero : a 0 = identity) :
    seriesProduct a (inverseOnSide true a) = unitSeries := by
  funext k
  cases k with
  | zero =>
    have const : inverseOnSide true a 0 = identity := rfl
    simp [seriesProduct, const, aZero, unitSeries, identity_mul]
  | succ k =>
    funext i j
    have const : inverseOnSide true a 0 = identity := rfl
    simp only [seriesProduct, const, aZero, identity_mul, mul_identity, unitSeries,
      Nat.succ_ne_zero, mAdd]
    change _ = (0 : R)
    have recurrence := congrFun (congrFun (inverse_step true a k) i) j
    simp only [positiveTerms, ite_true, mNeg, mAdd] at recurrence
    grind only

private theorem left_inverse (a : Series m n R) (aZero : a 0 = identity) :
    seriesProduct (inverseOnSide false a) a = unitSeries := by
  funext k
  cases k with
  | zero =>
    have const : inverseOnSide false a 0 = identity := rfl
    simp [seriesProduct, const, aZero, unitSeries, identity_mul]
  | succ k =>
    funext i j
    have const : inverseOnSide false a 0 = identity := rfl
    simp only [seriesProduct, const, aZero, identity_mul, mul_identity, unitSeries,
      Nat.succ_ne_zero, mAdd]
    change _ = (0 : R)
    have recurrence := congrFun (congrFun (inverse_step false a k) i) j
    simp only [positiveTerms, Bool.false_eq_true, ite_false, mNeg, mAdd] at recurrence
    grind only

/-- Invert a normalized formal matrix series on both sides. -/
theorem normalized_series_inverse (a : Series m n R) (aZero : a 0 = identity) :
    ∃ b : Series m n R,
      b 0 = identity ∧ seriesProduct a b = unitSeries ∧ seriesProduct b a = unitSeries := by
  let r := inverseOnSide true a
  let l := inverseOnSide false a
  have rightEquation : seriesProduct a r = unitSeries := right_inverse a aZero
  have leftEquation : seriesProduct l a = unitSeries := left_inverse a aZero
  have same : r = l := by
    calc
      r = seriesProduct unitSeries r := (unit_series_mul r).symm
      _ = seriesProduct (seriesProduct l a) r := by rw [leftEquation]
      _ = seriesProduct l (seriesProduct a r) := series_product_assoc l a r
      _ = seriesProduct l unitSeries := by rw [rightEquation]
      _ = l := mul_unit_series l
  exact ⟨r, rfl, rightEquation, same.symm ▸ leftEquation⟩

/-- Conjugate the input series to block-diagonal form using the constructed
two-sided inverse of the intertwiner. -/
theorem formal_block_conjugacy
    (a : Series m n R) (parity : Fin (m + n) → Bool) (ν : Fin (m + n) → R)
    (aZero : a 0 = BerezinianReduction.diagonal ν) (inv : Matrix m n R)
    (central : ∀ i c, ν i * c = c * ν i)
    (inverse : ∀ i j, parity i ≠ parity j → (ν i - ν j) * inv i j = 1) :
    ∃ s t d : Series m n R,
      s 0 = identity ∧ d 0 = BerezinianReduction.diagonal ν ∧
      (∀ k i j, parity i ≠ parity j → d k i j = 0) ∧
      seriesProduct s t = unitSeries ∧ seriesProduct t s = unitSeries ∧
      a = seriesProduct (seriesProduct s d) t := by
  obtain ⟨s, d, sZero, dZero, blocks, relation⟩ :=
    formal_block_reduction a parity ν aZero inv central inverse
  obtain ⟨t, _, right, left⟩ := normalized_series_inverse s sZero
  refine ⟨s, t, d, sZero, dZero, blocks, right, left, ?_⟩
  calc
    a = seriesProduct a unitSeries := (mul_unit_series a).symm
    _ = seriesProduct a (seriesProduct s t) := by rw [right]
    _ = seriesProduct (seriesProduct a s) t := (series_product_assoc a s t).symm
    _ = seriesProduct (seriesProduct s d) t := by rw [relation]

end FormalMatrixInverse

#print axioms FormalMatrixInverse.series_product_assoc
#print axioms FormalMatrixInverse.normalized_series_inverse
#print axioms FormalMatrixInverse.formal_block_conjugacy
