import Lean

/-!
# Interpolation on the Hessenberg slice

The spectral coefficient of the entry in row `i + width - 1`, column `i`,
has a factor for every index outside the interval starting at `i` of
length `width`. Evaluating these coefficient polynomials at the first
`size + 1 - width` eigenvalues yields a triangular system. This file
proves its invertibility with a recursive reconstruction over any field.
-/
namespace SpectralCoefficients

open Lean.Grind

/-- In a Hessenberg determinant, any path from a column index to the
row index of a lower entry takes at least their difference in steps.
In the equality case every step must follow the superdiagonal. -/
theorem minimal_hessenberg_path (v : Nat → Nat) (steps : Nat)
    (forward : ∀ j, j < steps → v (j + 1) ≤ v j + 1) :
    v steps ≤ v 0 + steps ∧
      (v steps = v 0 + steps → ∀ j, j ≤ steps → v j = v 0 + j) := by
  have reach : ∀ i j, i + j ≤ steps → v (i + j) ≤ v i + j := by
    intro i j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have lower := ih (by omega)
      have step := forward (i + j) (by omega)
      simp only [← Nat.add_assoc]
      omega
  have limit := reach 0 steps (by omega)
  refine ⟨by simpa using limit, ?_⟩
  intro full j hj
  have start := reach 0 j (by omega)
  simp only [Nat.zero_add] at start
  have finish := reach j (steps - j) (by omega)
  have same : j + (steps - j) = steps := by omega
  rw [same] at finish
  omega

section Interpolation
variable {K : Type} [Field K]

private theorem product_eq_zero_iff (xs : List K) :
    xs.prod = 0 ↔ (0 : K) ∈ xs := by
  induction xs with
  | nil =>
    simp [Ne.symm (Field.zero_ne_one (α := K))]
  | cons x xs ih =>
    simp only [List.prod_cons, List.mem_cons, ← ih]
    constructor
    · intro h
      obtain hz | hz := Field.of_mul_eq_zero h
      · exact Or.inl hz.symm
      · exact Or.inr hz
    · intro h
      obtain hz | hz := h
      · rw [← hz, Semiring.zero_mul]
      · rw [hz, Semiring.mul_zero]

/-- The coefficient of the interval entry, at `t = 1`, evaluated at `x`. -/
def intervalCoefficient (size width : Nat) (ν : Nat → K) (col : Nat) (x : K) : K :=
  -(((List.range size).filter fun j =>
      decide (j < col ∨ col + width ≤ j)).map (fun j => x - ν j)).prod

theorem intervalCoefficient_above_diagonal
    (size width : Nat) (ν : Nat → K) {row col : Nat}
    (hrow : row < size) (hcol : row < col) :
    intervalCoefficient size width ν col (ν row) = 0 := by
  unfold intervalCoefficient
  have mem : row ∈ (List.range size).filter
      (fun j => decide (j < col ∨ col + width ≤ j)) := by
    simp [hrow, hcol]
  have hzero : ν row - ν row = 0 := by grind
  have inProduct := List.mem_map_of_mem (f := fun j => ν row - ν j) mem
  rw [hzero] at inProduct
  rw [(product_eq_zero_iff _).2 inProduct, AddCommGroup.neg_zero]

theorem intervalCoefficient_diagonal_ne_zero
    (size width : Nat) (ν : Nat → K)
    (simple : ∀ i j, i < size → j < size → ν i = ν j → i = j)
    {row : Nat} (hrow : row < size) (hwidth : 0 < width) :
    intervalCoefficient size width ν row (ν row) ≠ 0 := by
  unfold intervalCoefficient
  intro hneg
  have hprod :
      (((List.range size).filter fun j =>
        decide (j < row ∨ row + width ≤ j)).map (fun j => ν row - ν j)).prod = 0 := by
    grind
  obtain ⟨j, hj, hz⟩ := List.mem_map.1 ((product_eq_zero_iff _).1 hprod)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have same : row = j := simple row j hrow hj.1 (by grind)
  omega

/-- Sum of terms indexed by `0,…,n-1`. -/
def prefixSum (f : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => prefixSum f n + f n

private theorem prefixSum_congr {f g : Nat → K} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : prefixSum f n = prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem prefixSum_stabilizes (f : Nat → K) {a b : Nat}
    (le : a ≤ b) (h : ∀ j, a ≤ j → j < b → f j = 0) :
    prefixSum f b = prefixSum f a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    by_cases hab : a = b + 1
    · rw [hab]
    · have hle : a ≤ b := by omega
      simp only [prefixSum, h b hle (by omega), AddCommMonoid.add_zero]
      exact ih hle (fun j haj hjb => h j haj (by omega))

/-- Reconstruct the coefficients in increasing order from the previously
reconstructed coefficients. Entries outside that prefix are zero. -/
def solveTriangular (a : Nat → Nat → K) (rhs : Nat → K) : Nat → Nat → K
  | 0, _ => 0
  | n + 1, i =>
    if i = n then
      (rhs n - prefixSum (fun j => a n j * solveTriangular a rhs n j) n) / a n n
    else solveTriangular a rhs n i

private theorem solveTriangular_satisfies (a : Nat → Nat → K) (rhs : Nat → K)
    (n : Nat) (triangular : ∀ i j, i < j → j < n → a i j = 0)
    (nonzero : ∀ j, j < n → a j j ≠ 0) :
    ∀ i, i < n → prefixSum (fun j => a i j * solveTriangular a rhs n j) n = rhs i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [prefixSum]
    have same : prefixSum (fun j => a i j * solveTriangular a rhs (n + 1) j) n =
        prefixSum (fun j => a i j * solveTriangular a rhs n j) n := by
      apply prefixSum_congr
      intro j hj
      have jne : j ≠ n := by omega
      simp only [solveTriangular, ite_eq_right jne]
    rw [same]
    by_cases hin : i = n
    · subst i
      simp only [solveTriangular]
      have inv := Field.mul_inv_cancel (nonzero n (by omega))
      rw [Field.div_eq_mul_inv]
      grind
    · have hlt : i < n := by omega
      rw [triangular i n hlt (by omega), Semiring.zero_mul, AddCommMonoid.add_zero]
      exact ih (fun i j hij hj => triangular i j hij (by omega))
        (fun j hj => nonzero j (by omega)) i hlt

private theorem solutions_agree (a : Nat → Nat → K) (rhs : Nat → K)
    (n : Nat) (triangular : ∀ i j, i < j → j < n → a i j = 0)
    (nonzero : ∀ j, j < n → a j j ≠ 0) (x y : Nat → K)
    (hx : ∀ i, i < n → prefixSum (fun j => a i j * x j) n = rhs i)
    (hy : ∀ i, i < n → prefixSum (fun j => a i j * y j) n = rhs i) :
    ∀ i, i < n → x i = y i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have truncX := prefixSum_stabilizes
      (fun j => a i j * x j) (a := i + 1) (b := n) (by omega) (by
        intro j hij hj
        rw [triangular i j (by omega) hj, Semiring.zero_mul])
    have truncY := prefixSum_stabilizes
      (fun j => a i j * y j) (a := i + 1) (b := n) (by omega) (by
        intro j hij hj
        rw [triangular i j (by omega) hj, Semiring.zero_mul])
    have same := (hx i hi).trans (hy i hi).symm
    rw [truncX, truncY, prefixSum, prefixSum] at same
    have first : prefixSum (fun j => a i j * x j) i = prefixSum (fun j => a i j * y j) i := by
      apply prefixSum_congr
      intro j hj
      rw [ih j hj (by omega)]
    rw [first] at same
    have inv := Field.mul_inv_cancel (nonzero i hi)
    grind

/-- The interpolation used by the subdiagonal step of the Hessenberg slice.
For every list of evaluations there exist unique coefficients on the finite
index range. The theorem does not postulate invertibility of any matrix. -/
theorem interval_evaluations_unique_solution
    (size width : Nat) (ν rhs : Nat → K)
    (hwidth : 0 < width) (hwsize : width ≤ size)
    (simple : ∀ i j, i < size → j < size → ν i = ν j → i = j) :
    let n := size + 1 - width
    let a := fun i j => intervalCoefficient size width ν j (ν i)
    ∃ coefficients : Nat → K,
      (∀ i, i < n → prefixSum (fun j => a i j * coefficients j) n = rhs i) ∧
      (∀ y : Nat → K,
        (∀ i, i < n → prefixSum (fun j => a i j * y j) n = rhs i) →
        ∀ i, i < n → y i = coefficients i) := by
  dsimp only
  let a := fun i j => intervalCoefficient size width ν j (ν i)
  let n := size + 1 - width
  have triangular : ∀ i j, i < j → j < n → a i j = 0 := by
    intro i j hij hj
    dsimp [n] at hj
    exact intervalCoefficient_above_diagonal size width ν (by omega) hij
  have nonzero : ∀ i, i < n → a i i ≠ 0 := by
    intro i hi
    dsimp [n] at hi
    exact intervalCoefficient_diagonal_ne_zero size width ν simple (by omega) hwidth
  let x := solveTriangular a rhs n
  have solves := solveTriangular_satisfies a rhs n triangular nonzero
  exact ⟨x, solves, fun y hy => solutions_agree a rhs n triangular nonzero y x hy solves⟩

end Interpolation

section Pade
variable {K : Type} [Field K]

/-- Evaluate a polynomial stored by increasing power, including any
trailing zero coefficients. -/
def evaluate (x : K) : List K → K
  | [] => 0
  | c :: cs => c + x * evaluate x cs

/-- Synthetic division by `X - root`. The singleton case has zero
quotient and preserves its sole coefficient as remainder. -/
def divideLinear (root : K) : List K → List K
  | [] => []
  | [_] => []
  | _ :: b :: cs => evaluate root (b :: cs) :: divideLinear root (b :: cs)

theorem evaluate_divideLinear (xs : List K) (x root : K) :
    evaluate x xs = evaluate root xs + (x - root) * evaluate x (divideLinear root xs) := by
  induction xs with
  | nil => simp [evaluate, divideLinear, Semiring.mul_zero, AddCommMonoid.zero_add]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp [evaluate, divideLinear, Semiring.mul_zero, AddCommMonoid.add_zero]
    | cons b cs =>
      change c + x * evaluate x (b :: cs) =
        c + root * evaluate root (b :: cs) +
          (x - root) * (evaluate root (b :: cs) + x * evaluate x (divideLinear root (b :: cs)))
      rw [ih]
      grind

private theorem divideLinear_length (root : K) (xs : List K) :
    (divideLinear root xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons b cs =>
      simp only [divideLinear, List.length_cons] at ih ⊢
      omega

private theorem coefficients_vanish_of_quotient (root : K) (xs : List K)
    (remainder : evaluate root xs = 0) (quotient : ∀ c ∈ divideLinear root xs, c = 0) :
    ∀ c ∈ xs, c = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil =>
      have ha : a = 0 := by
        simpa [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero] using remainder
      simp [ha]
    | cons b xs =>
      have tailRemainder : evaluate root (b :: xs) = 0 :=
        quotient _ (by simp [divideLinear])
      have tailQuotient : ∀ c ∈ divideLinear root (b :: xs), c = 0 := by
        intro c hc
        exact quotient c (by simp [divideLinear, hc])
      have ha : a = 0 := by
        change a + root * evaluate root (b :: xs) = 0 at remainder
        simpa [tailRemainder, Semiring.mul_zero, AddCommMonoid.add_zero] using remainder
      intro c hc
      obtain rfl | hc := List.mem_cons.1 hc
      · exact ha
      · exact ih tailRemainder tailQuotient c hc

/-- The usual root bound, with a bound on the number of stored coefficients. -/
theorem coefficients_vanish_of_distinct_roots (roots : List K) (xs : List K)
    (distinct : roots.Nodup) (bound : xs.length ≤ roots.length)
    (vanishes : ∀ root ∈ roots, evaluate root xs = 0) :
    ∀ c ∈ xs, c = 0 := by
  induction roots generalizing xs with
  | nil =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using bound)
    simp [empty]
  | cons root roots ih =>
    have distinctTail := (List.nodup_cons.1 distinct).2
    have outside := (List.nodup_cons.1 distinct).1
    have remainder := vanishes root (by simp)
    have quotientBound : (divideLinear root xs).length ≤ roots.length := by
      rw [divideLinear_length]
      simp only [List.length_cons] at bound
      omega
    have quotientVanishes : ∀ x ∈ roots, evaluate x (divideLinear root xs) = 0 := by
      intro x hx
      have different : x - root ≠ 0 := by
        intro h
        have same : x = root := by grind
        exact outside (same ▸ hx)
      have equal := evaluate_divideLinear xs x root
      have evalAtRoot := vanishes x (by simp [hx])
      rw [remainder, evalAtRoot, AddCommMonoid.zero_add] at equal
      exact (Field.of_mul_eq_zero equal.symm).resolve_left different
    exact coefficients_vanish_of_quotient root xs remainder
      (ih (divideLinear root xs) distinctTail quotientBound quotientVanishes)

/-- The monic characteristic polynomial, evaluated at `x`, given its
list of eigenvalues. -/
def characteristic (roots : List K) (x : K) : K :=
  (roots.map fun root => x - root).prod

private theorem characteristic_eq_zero (roots : List K) (x : K) :
    characteristic roots x = 0 ↔ x ∈ roots := by
  unfold characteristic
  rw [product_eq_zero_iff, List.mem_map]
  constructor
  · intro ⟨root, hr, hz⟩
    have same : x = root := by grind
    exact same.symm ▸ hr
  · intro hx
    exact ⟨x, hx, by grind⟩

/-- Injectivity of the homogeneous Padé system at the diagonal parameter.
The degrees of the reversed numerator and denominator corrections are
strictly below the lengths of the two eigenvalue lists. A cross-product
identity implies all of their coefficients vanish. -/
theorem pade_homogeneous_injective
    (rootsP rootsQ numerator denominator : List K)
    (distinctP : rootsP.Nodup) (distinctQ : rootsQ.Nodup)
    (disjoint : ∀ x ∈ rootsP, x ∉ rootsQ)
    (boundP : numerator.length ≤ rootsP.length) (boundQ : denominator.length ≤ rootsQ.length)
    (cross : ∀ x,
      characteristic rootsQ x * evaluate x numerator =
        characteristic rootsP x * evaluate x denominator) :
    (∀ c ∈ numerator, c = 0) ∧ (∀ c ∈ denominator, c = 0) := by
  constructor
  · apply coefficients_vanish_of_distinct_roots rootsP numerator distinctP boundP
    intro x hx
    have nonzero : characteristic rootsQ x ≠ 0 :=
      fun z => disjoint x hx ((characteristic_eq_zero rootsQ x).1 z)
    have h := cross x
    rw [(characteristic_eq_zero rootsP x).2 hx, Semiring.zero_mul] at h
    exact (Field.of_mul_eq_zero h).resolve_left nonzero
  · apply coefficients_vanish_of_distinct_roots rootsQ denominator distinctQ boundQ
    intro x hx
    have nonzero : characteristic rootsP x ≠ 0 :=
      fun z => disjoint x ((characteristic_eq_zero rootsP x).1 z) hx
    have h := (cross x).symm
    rw [(characteristic_eq_zero rootsQ x).2 hx, Semiring.zero_mul] at h
    exact (Field.of_mul_eq_zero h).resolve_left nonzero

end Pade

section Restriction
variable {K : Type} [Field K] [IsCharP K 0]
attribute [local instance] Semiring.natCast

/-- Sum of the exponents on the first `n` coordinates. -/
def totalDegree (e : Nat → Nat) (n : Nat) : Nat :=
  ((List.range n).map e).sum

/-- Increase the exponent of the `j`th coordinate by one. -/
def raiseExponent (e : Nat → Nat) (j : Nat) : Nat → Nat :=
  fun i => if i = j then e i + 1 else e i

private theorem totalDegree_raise (e : Nat → Nat) {j n : Nat} (hj : j < n) :
    totalDegree (raiseExponent e j) n = totalDegree e n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [totalDegree, List.range_succ, List.map_append, List.sum_append_nat,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases same : n = j
    · subst j
      have tail :
          (List.map (raiseExponent e n) (List.range n)) = List.map e (List.range n) := by
        apply List.map_congr_left
        intro i hi
        have hlt : i < n := List.mem_range.1 hi
        simp only [raiseExponent, ite_eq_right (by omega : i ≠ n)]
      rw [tail]
      simp [raiseExponent]
      omega
    · have hlt : j < n := by omega
      have inc := ih hlt
      unfold totalDegree at inc
      rw [inc]
      simp [raiseExponent, same]
      omega

private theorem lowerExponent_spec (e : Nat → Nat) (j : Nat) (positive : e j ≠ 0) :
    let b := fun i => if i = j then e i - 1 else e i
    raiseExponent b j = e := by
  dsimp only
  funext i
  by_cases same : i = j
  · subst i
    simp [raiseExponent, Nat.sub_add_cancel (by omega : 1 ≤ e j)]
  · simp only [raiseExponent, ite_eq_right same]

/-- Algebraic uniqueness for a section satisfying first-order horizontal
equations in coordinates where their constant directions are transverse
coordinate vectors. A Taylor coefficient of the horizontal equation at
exponent `e` is the transverse derivative coefficient plus terms involving
coefficients of degree at most `totalDegree e n`. The hypothesis `transport`
states the consequence of that equation when those latter terms vanish.
`slice` expresses vanishing at all exponents along the slice. -/
theorem coefficients_vanish_from_transverse_equations (n : Nat)
    (transverse : Nat → Prop) (coefficient : (Nat → Nat) → K)
    (slice : ∀ e, (∀ j, j < n → transverse j → e j = 0) → coefficient e = 0)
    (transport : ∀ j, j < n → transverse j → ∀ e,
      (∀ a, totalDegree a n ≤ totalDegree e n → coefficient a = 0) →
      ((e j + 1 : Nat) : K) * coefficient (raiseExponent e j) = 0) :
    ∀ e, coefficient e = 0 := by
  have byDegree : ∀ d e, totalDegree e n = d → coefficient e = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro e he
      by_cases inside : ∀ j, j < n → transverse j → e j = 0
      · exact slice e inside
      have outside : ∃ j, j < n ∧ transverse j ∧ e j ≠ 0 := by
        apply Classical.byContradiction
        intro none
        apply inside
        intro j hj ht
        apply Classical.byContradiction
        intro positive
        exact none ⟨j, hj, ht, positive⟩
      obtain ⟨j, hj, ht, positive⟩ := outside
      let lower := fun i => if i = j then e i - 1 else e i
      have rises : raiseExponent lower j = e := lowerExponent_spec e j positive
      have degree := totalDegree_raise lower hj
      rw [rises, he] at degree
      have vanish := transport j hj ht lower (by
        intro a ha
        exact ih (totalDegree a n) (by omega) a rfl)
      rw [rises] at vanish
      exact (Field.of_mul_eq_zero vanish).resolve_left (Field.natCast_ne_zero (by omega))
  intro e
  exact byDegree (totalDegree e n) e rfl

end Restriction
end SpectralCoefficients

#print axioms SpectralCoefficients.minimal_hessenberg_path
#print axioms SpectralCoefficients.interval_evaluations_unique_solution
#print axioms SpectralCoefficients.pade_homogeneous_injective
#print axioms SpectralCoefficients.coefficients_vanish_from_transverse_equations
