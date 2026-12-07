import SpectralCoefficients

/-!
# Formal power series reconstruction in the Padé step

The coefficients are indexed by their powers of the formal variables.
Every coefficient in a Cauchy product is a finite sum. A given inverse
of the constant matrix determines the denominator successively in the
series parameter, and the numerator is then computed by multiplication.
-/
namespace SpectralLifting

open Lean.Grind

section SeriesSystem
variable {R : Type} [Ring R]

abbrev Coefficients (R : Type) (n : Nat) := Fin n → R
abbrev Matrix (R : Type) (n : Nat) := Fin n → Fin n → R

private def sumPrefix (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumPrefix f n + f n

private theorem sumPrefix_congr {f g : Nat → R} {n : Nat}
    (same : ∀ i, i < n → f i = g i) : sumPrefix f n = sumPrefix g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumPrefix, ih (fun i hi => same i (by omega)), same n (by omega)]

/-- Action of a finite matrix on a coefficient vector. -/
def matrixVector {n : Nat} (a : Matrix R n) (x : Coefficients R n) :
    Coefficients R n :=
  fun i => ((List.finRange n).map fun j => a i j * x j).sum

/-- The positive-order part of the coefficient at order `k` in the
product `a(u)x(u)`. It depends only on the earlier coefficients of `x`. -/
def higherProduct {n : Nat} (a : Nat → Matrix R n) (x : Nat → Coefficients R n)
    (k : Nat) (i : Fin n) : R :=
  sumPrefix (fun j => matrixVector (a (k - j)) (x j) i) k

private theorem higherProduct_congr {n : Nat} {a : Nat → Matrix R n}
    {x y : Nat → Coefficients R n} {k : Nat} (same : ∀ j, j < k → x j = y j)
    (i : Fin n) : higherProduct a x k i = higherProduct a y k i := by
  unfold higherProduct
  apply sumPrefix_congr
  intro j hj
  rw [same j hj]

private def solvePrefix {n : Nat} (a : Nat → Matrix R n)
    (inverse : Coefficients R n → Coefficients R n) (b : Nat → Coefficients R n) :
    Nat → Nat → Coefficients R n
  | 0, _ => fun _ => 0
  | k + 1, j => if j = k then
      inverse (fun i => b k i - higherProduct a (solvePrefix a inverse b k) k i)
    else solvePrefix a inverse b k j

/-- Successively solve the formal system `a(u)x(u)=b(u)`. -/
def solveSeries {n : Nat} (a : Nat → Matrix R n)
    (inverse : Coefficients R n → Coefficients R n) (b : Nat → Coefficients R n) :
    Nat → Coefficients R n :=
  fun k => solvePrefix a inverse b (k + 1) k

private theorem solvePrefix_stable {n : Nat} (a : Nat → Matrix R n)
    (inverse : Coefficients R n → Coefficients R n) (b : Nat → Coefficients R n)
    (length j : Nat) (hj : j < length) :
    solvePrefix a inverse b length j = solveSeries a inverse b j := by
  induction length with
  | zero => omega
  | succ length ih =>
    by_cases same : j = length
    · subst j
      rfl
    · rw [solvePrefix, ite_eq_right same]
      exact ih (by omega)

/-- Coefficientwise recurrence for the formal solution. -/
theorem solveSeries_step {n : Nat} (a : Nat → Matrix R n)
    (inverse : Coefficients R n → Coefficients R n) (b : Nat → Coefficients R n)
    (k : Nat) :
    solveSeries a inverse b k =
      inverse (fun i => b k i - higherProduct a (solveSeries a inverse b) k i) := by
  change solvePrefix a inverse b (k + 1) k = _
  rw [solvePrefix, ite_eq_left rfl]
  congr 1
  funext i
  rw [higherProduct_congr (fun j hj => solvePrefix_stable a inverse b k j hj)]

/-- An inverse at the constant coefficient gives existence and uniqueness
in all orders. Both inverse equations are explicit hypotheses. -/
theorem series_system_has_unique_solution {n : Nat} (a : Nat → Matrix R n)
    (inverse : Coefficients R n → Coefficients R n)
    (left : ∀ v, inverse (matrixVector (a 0) v) = v)
    (right : ∀ v, matrixVector (a 0) (inverse v) = v)
    (b : Nat → Coefficients R n) :
    ∃ x : Nat → Coefficients R n,
      (∀ k i, matrixVector (a 0) (x k) i + higherProduct a x k i = b k i) ∧
      (∀ y : Nat → Coefficients R n,
        (∀ k i, matrixVector (a 0) (y k) i + higherProduct a y k i = b k i) → y = x) := by
  let x := solveSeries a inverse b
  refine ⟨x, ?_, ?_⟩
  · intro k i
    have eq := congrFun (right (fun i => b k i - higherProduct a x k i)) i
    rw [← solveSeries_step a inverse b k] at eq
    change matrixVector (a 0) (x k) i = b k i - higherProduct a x k i at eq
    rw [eq]
    grind
  · intro y hy
    funext k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have equation : matrixVector (a 0) (y k) =
          fun i => b k i - higherProduct a x k i := by
        funext i
        have same := higherProduct_congr ih i (a := a)
        have eq := hy k i
        rw [same] at eq
        grind
      calc
        y k = inverse (matrixVector (a 0) (y k)) := (left _).symm
        _ = inverse (fun i => b k i - higherProduct a x k i) := congrArg inverse equation
        _ = x k := (solveSeries_step a inverse b k).symm

end SeriesSystem

section Pade
variable {R : Type} [Ring R]

/-- Row for the power `z^z` in the product with the nonconstant
part of the denominator. The column index `j` is the power `j+1`. -/
def denominatorRow {n : Nat} (input : Nat → Nat → R) (z u : Nat) (j : Fin n) : R :=
  if j.val + 1 ≤ z then input (z - (j.val + 1)) u else 0

/-- The matrix of conditions at powers `m+1,…,m+n` of `z`. -/
def padeMatrix {n : Nat} (input : Nat → Nat → R) (m u : Nat) : Matrix R n :=
  fun i => denominatorRow input (m + 1 + i.val) u

/-- The coefficient of `z^z u^u` in the product of `input` with
the normalized denominator `1 + ∑ q_j(u) z^(j+1)`. -/
def productCoefficient {n : Nat} (input : Nat → Nat → R)
    (q : Nat → Coefficients R n) (z u : Nat) : R :=
  input z u + sumPrefix (fun k =>
    ((List.finRange n).map fun j => denominatorRow input z (u - k) j * q k j).sum) (u + 1)

private theorem productCoefficient_row {n : Nat} (input : Nat → Nat → R)
    (q : Nat → Coefficients R n) (m u : Nat) (i : Fin n) :
    productCoefficient input q (m + 1 + i.val) u =
      input (m + 1 + i.val) u +
        (higherProduct (padeMatrix input m) q u i + matrixVector (padeMatrix input m 0) (q u) i) := by
  simp only [productCoefficient, sumPrefix, Nat.sub_self, higherProduct, matrixVector, padeMatrix]

/-- A solution of the Padé system is a numerator and normalized denominator
agreeing with `input` through degree `m+n` in `z`, in every order of `u`.
The inverse is only needed at `u=0`. -/
theorem normalized_pade_lift {n : Nat} (input : Nat → Nat → R) (m : Nat)
    (inverse : Coefficients R n → Coefficients R n)
    (left : ∀ v, inverse (matrixVector (padeMatrix input m 0) v) = v)
    (right : ∀ v, matrixVector (padeMatrix input m 0) (inverse v) = v) :
    ∃ q : Nat → Coefficients R n, ∃ p : Nat → Nat → R,
      (∀ z u, m < z → p z u = 0) ∧
      (∀ z u, z ≤ m + n → productCoefficient input q z u = p z u) ∧
      (∀ q' p', (∀ z u, m < z → p' z u = 0) →
        (∀ z u, z ≤ m + n → productCoefficient input q' z u = p' z u) →
        q' = q ∧ p' = p) := by
  let a : Nat → Matrix R n := padeMatrix input m
  let b : Nat → Coefficients R n := fun u i => -input (m + 1 + i.val) u
  obtain ⟨q, solve, unique⟩ := series_system_has_unique_solution a inverse left right b
  let p : Nat → Nat → R := fun z u => if z ≤ m then productCoefficient input q z u else 0
  have limit : ∀ z u, m < z → p z u = 0 := by
    intro z u hz
    exact ite_eq_right (by omega)
  have matchInput : ∀ z u, z ≤ m + n → productCoefficient input q z u = p z u := by
    intro z u hz
    by_cases low : z ≤ m
    · exact (ite_eq_left low).symm
    rw [limit z u (by omega)]
    let i : Fin n := ⟨z - (m + 1), by omega⟩
    have same : z = m + 1 + i.val := by dsimp [i]; omega
    rw [same, productCoefficient_row]
    have eq := solve u i
    change matrixVector (padeMatrix input m 0) (q u) i +
        higherProduct (padeMatrix input m) q u i = -input (m + 1 + i.val) u at eq
    grind
  refine ⟨q, p, limit, matchInput, ?_⟩
  intro q' p' limit' matchInput'
  have equalQ : q' = q := by
    apply unique
    intro u i
    let z := m + 1 + i.val
    have indexBound := i.isLt
    have h := matchInput' z u (by dsimp [z]; omega)
    rw [limit' z u (by dsimp [z]; omega)] at h
    dsimp only [z] at h
    rw [productCoefficient_row] at h
    change matrixVector (padeMatrix input m 0) (q' u) i +
        higherProduct (padeMatrix input m) q' u i = -input (m + 1 + i.val) u
    grind
  refine ⟨equalQ, ?_⟩
  funext z u
  by_cases high : m < z
  · rw [limit' z u high, limit z u high]
  · have bound : z ≤ m + n := by omega
    rw [← matchInput' z u bound, ← matchInput z u bound, equalQ]

end Pade

section PolynomialInterpolation
variable {K : Type} [Field K]
open SpectralCoefficients (evaluate characteristic)

private def addCoefficients : List K → List K → List K
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addCoefficients xs ys

private theorem evaluate_addCoefficients (xs ys : List K) (z : K) :
    evaluate z (addCoefficients xs ys) = evaluate z xs + evaluate z ys := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients, evaluate, AddCommMonoid.zero_add]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoefficients, evaluate, AddCommMonoid.add_zero]
    | cons y ys =>
      simp only [addCoefficients, evaluate, ih]
      grind

private theorem length_addCoefficients (xs ys : List K) :
    (addCoefficients xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoefficients]
    | cons y ys =>
      simp only [addCoefficients, List.length_cons]
      have h := ih ys
      omega

private theorem evaluate_scale (c z : K) (xs : List K) :
    evaluate z (xs.map (c * ·)) = c * evaluate z xs := by
  induction xs with
  | nil => simp [evaluate, Semiring.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, evaluate, ih]
    grind

/-- Polynomial coefficients of `c + (X - root)q(X)`. -/
private def extendAtNode (root c : K) (q : List K) : List K :=
  addCoefficients (c :: q) (q.map (-root * ·))

private theorem evaluate_extendAtNode (root c z : K) (q : List K) :
    evaluate z (extendAtNode root c q) = c + (z - root) * evaluate z q := by
  rw [extendAtNode, evaluate_addCoefficients, evaluate_scale, evaluate]
  grind

private theorem length_extendAtNode (root c : K) (q : List K) :
    (extendAtNode root c q).length ≤ q.length + 1 := by
  have h := length_addCoefficients (c :: q) (q.map (-root * ·))
  simp only [extendAtNode, List.length_cons, List.length_map] at h ⊢
  omega

/-- Interpolate prescribed values at distinct nodes, recursively multiplying
by their successive linear factors. -/
def interpolate (nodes : List K) (values : K → K) : List K :=
  match nodes with
  | [] => []
  | root :: nodes =>
    extendAtNode root (values root)
      (interpolate nodes (fun z => (values z - values root) / (z - root)))

theorem interpolate_length (nodes : List K) (values : K → K) :
    (interpolate nodes values).length ≤ nodes.length := by
  induction nodes generalizing values with
  | nil => exact Nat.le_refl _
  | cons root nodes ih =>
    rw [interpolate]
    have h := length_extendAtNode root (values root)
      (interpolate nodes (fun z => (values z - values root) / (z - root)))
    have bound := ih (fun z => (values z - values root) / (z - root))
    simp only [List.length_cons]
    omega

theorem interpolate_agrees (nodes : List K) (values : K → K) (distinct : nodes.Nodup) :
    ∀ z ∈ nodes, evaluate z (interpolate nodes values) = values z := by
  induction nodes generalizing values with
  | nil => simp
  | cons root nodes ih =>
    intro z hz
    rw [interpolate, evaluate_extendAtNode]
    obtain rfl | tail := List.mem_cons.1 hz
    · grind
    · have hnot := (List.nodup_cons.1 distinct).1
      have nonzero : z - root ≠ 0 := by
        intro hz
        have same : z = root := by grind
        exact hnot (same ▸ tail)
      rw [ih _ (List.nodup_cons.1 distinct).2 z tail]
      have eq := Field.div_mul_cancel (x := values z - values root) nonzero
      grind

private def multiplyCharacteristic (nodes : List K) (xs : List K) : List K :=
  nodes.foldr (fun root q => extendAtNode root 0 q) xs

private theorem evaluate_multiplyCharacteristic (nodes xs : List K) (z : K) :
    evaluate z (multiplyCharacteristic nodes xs) = characteristic nodes z * evaluate z xs := by
  induction nodes with
  | nil => simp [multiplyCharacteristic, characteristic, Semiring.one_mul]
  | cons root nodes ih =>
    change evaluate z (extendAtNode root 0 (multiplyCharacteristic nodes xs)) =
      ((z - root) * characteristic nodes z) * evaluate z xs
    rw [evaluate_extendAtNode, ih]
    grind

private theorem multiplyCharacteristic_length (nodes xs : List K) :
    (multiplyCharacteristic nodes xs).length ≤ nodes.length + xs.length := by
  induction nodes with
  | nil => simp [multiplyCharacteristic]
  | cons root nodes ih =>
    change (extendAtNode root 0 (multiplyCharacteristic nodes xs)).length ≤ _
    have h := length_extendAtNode root 0 (multiplyCharacteristic nodes xs)
    simp only [List.length_cons]
    omega

private theorem characteristic_zero_iff (nodes : List K) (z : K) :
    characteristic nodes z = 0 ↔ z ∈ nodes := by
  induction nodes with
  | nil => simp [characteristic, Ne.symm (Field.zero_ne_one (α := K))]
  | cons root nodes ih =>
    change (z - root) * characteristic nodes z = 0 ↔ z ∈ root :: nodes
    rw [List.mem_cons, ← ih]
    constructor
    · intro h
      obtain hz | hp := Field.of_mul_eq_zero h
      · exact Or.inl (by grind)
      · exact Or.inr hp
    · intro h
      obtain hz | hp := h
      · subst z
        grind
      · rw [hp, Semiring.mul_zero]

private theorem evaluate_zero_coefficients (xs : List K) (z : K)
    (zeros : ∀ c ∈ xs, c = 0) : evaluate z xs = 0 := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [evaluate, zeros c (by simp), ih (fun c h => zeros c (by simp [h]))]
    grind

/-- The Sylvester equation after reversing the Padé polynomials is
surjective in the degree bounds. This construction needs only pointwise
inverses at disjoint eigenvalues. -/
theorem pade_cross_equation_solvable
    (rootsP rootsQ forcing : List K)
    (distinctP : rootsP.Nodup) (distinctQ : rootsQ.Nodup)
    (disjoint : ∀ x ∈ rootsP, x ∉ rootsQ)
    (bound : forcing.length ≤ rootsP.length + rootsQ.length) :
    ∃ numerator denominator : List K,
      numerator.length ≤ rootsP.length ∧ denominator.length ≤ rootsQ.length ∧
      ∀ z, characteristic rootsQ z * evaluate z numerator -
        characteristic rootsP z * evaluate z denominator = evaluate z forcing := by
  let numValues := fun z => evaluate z forcing / characteristic rootsQ z
  let denValues := fun z => -evaluate z forcing / characteristic rootsP z
  let num := interpolate rootsP numValues
  let den := interpolate rootsQ denValues
  have nLen := interpolate_length rootsP numValues
  have dLen := interpolate_length rootsQ denValues
  have numAt := interpolate_agrees rootsP numValues distinctP
  have denAt := interpolate_agrees rootsQ denValues distinctQ
  let left := multiplyCharacteristic rootsQ num
  let right := multiplyCharacteristic rootsP den
  let difference := addCoefficients (addCoefficients left (right.map (-1 * ·)))
    (forcing.map (-1 * ·))
  have diffAt (z : K) : evaluate z difference =
      characteristic rootsQ z * evaluate z num -
      characteristic rootsP z * evaluate z den - evaluate z forcing := by
    dsimp only [difference, left, right]
    rw [evaluate_addCoefficients, evaluate_addCoefficients, evaluate_scale, evaluate_scale,
      evaluate_multiplyCharacteristic, evaluate_multiplyCharacteristic]
    simp only [Ring.neg_mul, Semiring.one_mul, Ring.sub_eq_add_neg]
  have diffLen : difference.length ≤ (rootsP ++ rootsQ).length := by
    have l := multiplyCharacteristic_length rootsQ num
    have r := multiplyCharacteristic_length rootsP den
    have a := length_addCoefficients left (right.map (-1 * ·))
    have d := length_addCoefficients (addCoefficients left (right.map (-1 * ·)))
      (forcing.map (-1 * ·))
    simp only [List.length_append, difference]
    simp only [List.length_map] at a d
    change left.length ≤ _ at l
    change right.length ≤ _ at r
    change num.length ≤ _ at nLen
    change den.length ≤ _ at dLen
    omega
  have zeros : ∀ z ∈ rootsP ++ rootsQ, evaluate z difference = 0 := by
    intro z hz
    rw [diffAt]
    obtain hp | hq := List.mem_append.1 hz
    · have nz : characteristic rootsQ z ≠ 0 :=
        fun h => disjoint z hp ((characteristic_zero_iff rootsQ z).1 h)
      have eq := Field.div_mul_cancel (x := evaluate z forcing) nz
      have a := numAt z hp
      change evaluate z num = evaluate z forcing / characteristic rootsQ z at a
      rw [(characteristic_zero_iff rootsP z).2 hp, a, Semiring.zero_mul,
        CommSemiring.mul_comm (characteristic rootsQ z), eq]
      grind only
    · have nz : characteristic rootsP z ≠ 0 :=
        fun h => disjoint z ((characteristic_zero_iff rootsP z).1 h) hq
      have eq := Field.div_mul_cancel (x := -evaluate z forcing) nz
      have a := denAt z hq
      change evaluate z den = -evaluate z forcing / characteristic rootsP z at a
      rw [(characteristic_zero_iff rootsQ z).2 hq, a, Semiring.zero_mul,
        CommSemiring.mul_comm (characteristic rootsP z), eq]
      grind only
  have distinct : (rootsP ++ rootsQ).Nodup := by
    refine List.nodup_append.2 ⟨distinctP, distinctQ, ?_⟩
    intro p hp q hq same
    subst q
    exact disjoint p hp hq
  have coeffZeros := SpectralCoefficients.coefficients_vanish_of_distinct_roots _ _
    distinct diffLen zeros
  refine ⟨num, den, nLen, dLen, ?_⟩
  intro z
  have h := evaluate_zero_coefficients difference z coeffZeros
  rw [diffAt] at h
  grind only

end PolynomialInterpolation
end SpectralLifting

#print axioms SpectralLifting.series_system_has_unique_solution
#print axioms SpectralLifting.normalized_pade_lift
#print axioms SpectralLifting.pade_cross_equation_solvable
