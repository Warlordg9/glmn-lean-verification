import MatrixSuperalgebra

/-!
# Formal block reduction of a shifted matrix

The constant term is a diagonal matrix with central entries. Differences
across the two blocks have multiplicative inverses. The construction solves
the coefficient equations for a normalized matrix intertwiner and a block
diagonal target, one formal degree at a time.
-/
namespace BerezinianReduction

open Lean.Grind
open MatrixSuperalgebra (Matrix mAdd mNeg mMul zeroMatrix)

variable {m n : Nat} {R : Type} [Ring R]

abbrev Index (m n : Nat) := Fin (m + n)
abbrev Series (m n : Nat) (R : Type) := Nat → Matrix m n R

def diagonal (a : Index m n → R) : Matrix m n R :=
  fun i j => if i = j then a i else 0

def identity : Matrix m n R := diagonal fun _ => 1

private theorem sumZero {I : Type} (list : List I) :
    (list.map fun _ => (0 : R)).sum = 0 := by
  induction list with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, AddCommMonoid.add_zero]

private theorem finiteSumSingle {I : Type} [DecidableEq I] (list : List I)
    (nodup : list.Nodup) {i : I} (mem : i ∈ list) (c : R) :
    (list.map fun j => if j = i then c else 0).sum = c := by
  induction list with
  | nil => simp at mem
  | cons j list ih =>
    by_cases same : j = i
    · subst j
      have tail : (list.map fun j => if j = i then c else 0).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => (0 : R))]
        · exact sumZero list
        · intro j hj
          apply ite_eq_right
          intro same
          subst j
          exact (List.nodup_cons.1 nodup).1 hj
      simp [tail, AddCommMonoid.add_zero]
    · have htail : i ∈ list := by simpa [List.mem_cons, Ne.symm same] using mem
      simp [same, ih (List.nodup_cons.1 nodup).2 htail, AddCommMonoid.zero_add]

theorem diagonal_mul_entry (a : Index m n → R) (x : Matrix m n R) (i j : Index m n) :
    mMul (diagonal a) x i j = a i * x i j := by
  unfold mMul
  rw [List.map_congr_left (g := fun k => if k = i then a i * x i j else 0)]
  · exact finiteSumSingle _ (List.nodup_finRange _) (List.mem_finRange i) _
  · intro k _
    by_cases same : k = i
    · subst k
      simp [diagonal]
    · simp [diagonal, same, Ne.symm same, Semiring.zero_mul]

theorem mul_diagonal_entry (a : Index m n → R) (x : Matrix m n R) (i j : Index m n) :
    mMul x (diagonal a) i j = x i j * a j := by
  unfold mMul
  rw [List.map_congr_left (g := fun k => if k = j then x i j * a j else 0)]
  · exact finiteSumSingle _ (List.nodup_finRange _) (List.mem_finRange j) _
  · intro k _
    by_cases same : k = j
    · subst k
      simp [diagonal]
    · simp [diagonal, same, Semiring.mul_zero]

private theorem identity_mul (x : Matrix m n R) : mMul identity x = x := by
  funext i j
  simp [identity, diagonal_mul_entry, Semiring.one_mul]

private theorem mul_identity (x : Matrix m n R) : mMul x identity = x := by
  funext i j
  simp [identity, mul_diagonal_entry, Semiring.mul_one]

/-- Sum of terms in which both factors have positive degree. The
coefficient of total degree `k+1` uses degrees `1,…,k`. -/
def innerProduct (a b : Series m n R) (k : Nat) : Matrix m n R :=
  fun i j => ((List.finRange k).map fun h =>
    mMul (a (h.val + 1)) (b (k - h.val)) i j).sum

private theorem innerProduct_congr {a a' b b' : Series m n R} (k : Nat)
    (ha : ∀ l, l ≤ k → a l = a' l) (hb : ∀ l, l ≤ k → b l = b' l) :
    innerProduct a b k = innerProduct a' b' k := by
  funext i j
  unfold innerProduct
  rw [List.map_congr_left]
  intro h _
  rw [ha (h.val + 1) h.isLt, hb (k - h.val) (by omega)]

/-- Coefficients of the formal Cauchy product of two matrix series. -/
def seriesProduct (a b : Series m n R) : Series m n R
  | 0 => mMul (a 0) (b 0)
  | k + 1 => mAdd (mMul (a 0) (b (k + 1)))
      (mAdd (innerProduct a b k) (mMul (a (k + 1)) (b 0)))

def blockPart (parity : Index m n → Bool) (x : Matrix m n R) : Matrix m n R :=
  fun i j => if parity i = parity j then x i j else 0

def mixedCorrection (parity : Index m n → Bool) (inv : Matrix m n R)
    (defect : Matrix m n R) : Matrix m n R :=
  fun i j => if parity i = parity j then 0 else inv i j * (-defect i j)

/-- Entry equation for the inverse of the mixed diagonal Sylvester map.
The differences across the blocks are inverted on the right. -/
theorem correct_sylvester_entries
    (parity : Index m n → Bool) (ν : Index m n → R) (inv : Matrix m n R)
    (central : ∀ i c, ν i * c = c * ν i)
    (inverse : ∀ i j, parity i ≠ parity j → (ν i - ν j) * inv i j = 1)
    (defect : Matrix m n R) (i j : Index m n) :
    ν i * mixedCorrection parity inv defect i j + defect i j =
      mixedCorrection parity inv defect i j * ν j + blockPart parity defect i j := by
  by_cases same : parity i = parity j
  · simp [mixedCorrection, blockPart, same, Semiring.zero_mul,
      Semiring.mul_zero, AddCommMonoid.zero_add]
  have invIdentity := inverse i j same
  let c := inv i j * (-defect i j)
  have action : (ν i - ν j) * c = -defect i j := by
    dsimp [c]
    rw [← Semiring.mul_assoc, invIdentity, Semiring.one_mul]
  simp only [mixedCorrection, blockPart, ite_eq_right same, AddCommMonoid.add_zero]
  change ν i * c + defect i j = c * ν j
  rw [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul, central j c] at action
  grind only

private def correctionData (a s d : Series m n R) (k : Nat) : Matrix m n R :=
  mAdd (a (k + 1)) (mAdd (innerProduct a s k) (mNeg (innerProduct s d k)))

private def solvePrefix (a : Series m n R) (parity : Index m n → Bool)
    (inv : Matrix m n R) : Nat → Series m n R × Series m n R
  | 0 => (fun k => if k = 0 then identity else zeroMatrix,
      fun k => if k = 0 then a 0 else zeroMatrix)
  | k + 1 =>
    let prev := solvePrefix a parity inv k
    let defect := correctionData a prev.1 prev.2 k
    (fun t => if t = k + 1 then mixedCorrection parity inv defect else prev.1 t,
      fun t => if t = k + 1 then blockPart parity defect else prev.2 t)

def conjugatingSeries (a : Series m n R) (parity : Index m n → Bool)
    (inv : Matrix m n R) : Series m n R :=
  fun k => (solvePrefix a parity inv k).1 k

def targetSeries (a : Series m n R) (parity : Index m n → Bool)
    (inv : Matrix m n R) : Series m n R :=
  fun k => (solvePrefix a parity inv k).2 k

private theorem prefix_stable (a : Series m n R) (parity : Index m n → Bool)
    (inv : Matrix m n R) {k t : Nat} (bound : t ≤ k) :
    (solvePrefix a parity inv k).1 t = conjugatingSeries a parity inv t ∧
      (solvePrefix a parity inv k).2 t = targetSeries a parity inv t := by
  induction k with
  | zero =>
    have same : t = 0 := by omega
    subst t
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    by_cases same : t = k + 1
    · subst t
      exact ⟨rfl, rfl⟩
    · simp only [solvePrefix, ite_eq_right same]
      exact ih (by omega)

private theorem correction_stable (a : Series m n R) (parity : Index m n → Bool)
    (inv : Matrix m n R) (k : Nat) :
    correctionData a (solvePrefix a parity inv k).1 (solvePrefix a parity inv k).2 k =
      correctionData a (conjugatingSeries a parity inv) (targetSeries a parity inv) k := by
  have left := innerProduct_congr k (a := a) (a' := a) (fun _ _ => rfl)
    (fun _ h => (prefix_stable a parity inv h).1)
  have right := innerProduct_congr k (a := (solvePrefix a parity inv k).1)
    (a' := conjugatingSeries a parity inv) (fun _ h => (prefix_stable a parity inv h).1)
    (fun _ h => (prefix_stable a parity inv h).2)
  unfold correctionData
  rw [left, right]

/-- Intertwining power series with identity constant term, and a target
which is block diagonal. This uses actual finite matrix products in every
coefficient and works for any pair of block sizes. -/
theorem formal_block_reduction
    (a : Series m n R) (parity : Index m n → Bool) (ν : Index m n → R)
    (aZero : a 0 = diagonal ν) (inv : Matrix m n R)
    (central : ∀ i c, ν i * c = c * ν i)
    (inverse : ∀ i j, parity i ≠ parity j → (ν i - ν j) * inv i j = 1) :
    ∃ s d : Series m n R,
      s 0 = identity ∧ d 0 = diagonal ν ∧
      (∀ k i j, parity i ≠ parity j → d k i j = 0) ∧
      seriesProduct a s = seriesProduct s d := by
  let s := conjugatingSeries a parity inv
  let d := targetSeries a parity inv
  have sZero : s 0 = identity := rfl
  have dZero : d 0 = diagonal ν := aZero
  have sStep (k : Nat) :
      s (k + 1) = mixedCorrection parity inv (correctionData a s d k) := by
    change (solvePrefix a parity inv (k + 1)).1 (k + 1) = _
    simp only [solvePrefix, ite_true]
    rw [correction_stable]
  have dStep (k : Nat) : d (k + 1) = blockPart parity (correctionData a s d k) := by
    change (solvePrefix a parity inv (k + 1)).2 (k + 1) = _
    simp only [solvePrefix, ite_true]
    rw [correction_stable]
  refine ⟨s, d, sZero, dZero, ?_, ?_⟩
  · intro k i j mixed
    cases k with
    | zero =>
      have ne : i ≠ j := fun same => mixed (congrArg parity same)
      simp [dZero, diagonal, ne]
    | succ k =>
      simp [dStep k, blockPart, mixed]
  · funext k
    cases k with
    | zero => simp [seriesProduct, aZero, sZero, dZero, mul_identity, identity_mul]
    | succ k =>
      funext i j
      unfold seriesProduct
      simp only [sZero, dZero, aZero, mul_identity, identity_mul,
        mAdd, mul_diagonal_entry, diagonal_mul_entry]
      have equation := correct_sylvester_entries parity ν inv central inverse (correctionData a s d k) i j
      rw [← sStep k, ← dStep k] at equation
      simp only [correctionData, mAdd, mNeg] at equation
      grind only

section CrossProduct
variable {K : Type} [CommRing K]

/-- Clear the denominators in the second odd degree of the Berezinian.
The determinant expansion supplies `berezinian`, and the adjugate
normalization supplies `traceNumerator`. The higher-order product of
the numerator and the denominator correction vanishes in the quotient. -/
theorem berezinian_cross_product
    (p q pLift qLift iq iqLift tr numerator : K)
    (qUnit : q * iq = 1) (qLiftUnit : qLift * iqLift = 1)
    (traceNumerator : p * q * tr = numerator)
    (berezinian : pLift * iqLift = p * iq * (1 - tr))
    (squareZeroCorrection : numerator * (qLift - q) = 0) :
    pLift * q - p * qLift = -numerator := by
  have cleared : pLift * q = p * qLift * (1 - tr) := by
    calc
      pLift * q = (pLift * iqLift) * (q * qLift) := by grind only
      _ = (p * iq * (1 - tr)) * (q * qLift) :=
        congrArg (· * (q * qLift)) berezinian
      _ = p * qLift * (1 - tr) := by grind only
  have sameNum : numerator * qLift = numerator * q := by grind only
  have correct : p * qLift * tr = numerator := by
    calc
      p * qLift * tr = (p * q * tr) * (qLift * iq) := by grind only
      _ = (numerator * qLift) * iq := by rw [traceNumerator]; grind only
      _ = (numerator * q) * iq := by rw [sameNum]
      _ = numerator := by grind only
  rw [cleared]
  grind only

end CrossProduct

namespace Tail

/-- Polynomial coefficients viewed inside a Laurent series. -/
def asSeries (polynomial : Nat → R) (degree : Int) : R :=
  if degree < 0 then 0 else polynomial degree.toNat

/-- Cauchy multiplication by a polynomial supported at powers below
`length`, evaluated at an integer degree. -/
def productCoefficient (length : Nat) (polynomial : Nat → R) (series : Int → R)
    (degree : Int) : R :=
  ((List.finRange length).map fun j => polynomial j.val * series (degree - j.val)).sum

private theorem sumAdd {I : Type} (l : List I) (f g : I → R) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [AddCommMonoid.add_zero]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind only

private theorem product_add_series (length : Nat) (p : Nat → R) (x y : Int → R) (e : Int) :
    productCoefficient length p (fun k => x k + y k) e =
      productCoefficient length p x e + productCoefficient length p y e := by
  simp only [productCoefficient, Semiring.left_distrib, sumAdd]

private theorem product_polynomial_agrees (length : Nat) (p q : Nat → R) (s : Int → R)
    (degree : Int) (kill : ∀ i e, i < length → (p i - q i) * s e = 0) :
    productCoefficient length p s degree = productCoefficient length q s degree := by
  unfold productCoefficient
  rw [List.map_congr_left]
  intro j _
  have h := kill j.val (degree - j.val) j.isLt
  rw [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul] at h
  grind only

private theorem product_of_negative_tail (length : Nat) (p : Nat → R) (s : Int → R)
    (negative : ∀ i, 0 ≤ i → s i = 0) {e : Nat} (large : length ≤ e) :
    productCoefficient length p s e = 0 := by
  unfold productCoefficient
  rw [List.map_congr_left (g := fun _ => (0 : R))]
  · exact sumZero _
  · intro j _
    have nonnegative : (0 : Int) ≤ (e : Int) - (j.val : Int) := by
      have h := j.isLt
      omega
    rw [negative _ nonnegative, Semiring.mul_zero]

/-- The coefficients of the computed nonnegative Laurent tail. -/
def liftCoefficient (length : Nat) (pPlus qPlus : Nat → R) (pTail qTail : Int → R)
    (e : Nat) : R :=
  -(productCoefficient length qPlus pTail e - productCoefficient length pPlus qTail e)

/-- Coefficientwise tail identity in the quotient by fourth odd degree.
Here `squareZero` models the product of two elements of the image of
the second odd filtration step. The difference between the computed lift
and `numerator` is an explicit combination of the two polynomial
spectral factors. The nonnegative part has bounded support. -/
theorem truncated_ber_tail
    (length : Nat) (p q pPlus qPlus : Nat → R) (pTail qTail numerator : Int → R)
    (squareZero : R → Prop) (zeroProduct : ∀ a b, squareZero a → squareZero b → a * b = 0)
    (pDiff : ∀ j, j < length → squareZero (pPlus j - p j))
    (qDiff : ∀ j, j < length → squareZero (qPlus j - q j))
    (pIn : ∀ i, squareZero (pTail i)) (qIn : ∀ i, squareZero (qTail i))
    (pNegative : ∀ i, 0 ≤ i → pTail i = 0)
    (qNegative : ∀ i, 0 ≤ i → qTail i = 0)
    (cross : ∀ i,
      productCoefficient length q (fun k => asSeries pPlus k + pTail k) i -
        productCoefficient length p (fun k => asSeries qPlus k + qTail k) i =
          -numerator i) :
    (∀ e : Nat, liftCoefficient length pPlus qPlus pTail qTail e =
      numerator e + (productCoefficient length q (asSeries pPlus) e -
        productCoefficient length p (asSeries qPlus) e)) ∧
      (∀ e : Nat, length ≤ e → liftCoefficient length pPlus qPlus pTail qTail e = 0) := by
  constructor
  · intro e
    have pTimesTail := product_polynomial_agrees length pPlus p qTail e
      (fun i j hi => zeroProduct _ _ (pDiff i hi) (qIn j))
    have qTimesTail := product_polynomial_agrees length qPlus q pTail e
      (fun i j hi => zeroProduct _ _ (qDiff i hi) (pIn j))
    rw [liftCoefficient, pTimesTail, qTimesTail]
    have eq := cross e
    rw [product_add_series, product_add_series] at eq
    grind only
  · intro e large
    rw [liftCoefficient, product_of_negative_tail length qPlus pTail pNegative large,
      product_of_negative_tail length pPlus qTail qNegative large]
    grind only

end Tail
end BerezinianReduction

#print axioms BerezinianReduction.correct_sylvester_entries
#print axioms BerezinianReduction.formal_block_reduction
#print axioms BerezinianReduction.berezinian_cross_product
#print axioms BerezinianReduction.Tail.truncated_ber_tail
