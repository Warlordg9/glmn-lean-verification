import SpectralCoefficients
import SpectralBezoutian

/-!
# Coefficients and triangular coordinates of the Hessenberg continuant

The auxiliary variable records the drop in homogeneous degree. An entry
of width `i+1-j` uses that many powers of the auxiliary variable.
In each grade the first new subdiagonal enters linearly.
-/
namespace HessenbergSlice

open Lean.Grind
open SpectralCoefficients (prefixSum intervalCoefficient)

variable {K : Type} [Field K]

theorem sum_congr {f g : Nat → K} {r : Nat}
    (same : ∀ i, i < r → f i = g i) : prefixSum f r = prefixSum g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [prefixSum, ih (fun i hi => same i (by omega)), same r (by omega)]

theorem sum_zero (f : Nat → K) {r : Nat} (zeros : ∀ i, i < r → f i = 0) :
    prefixSum f r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [prefixSum, ih (fun i hi => zeros i (by omega)), zeros r (by omega),
      AddCommMonoid.add_zero]

theorem sum_sub (f g : Nat → K) (r : Nat) :
    prefixSum f r - prefixSum g r = prefixSum (fun j => f j - g j) r := by
  induction r with
  | zero =>
    simp only [prefixSum]
    grind only
  | succ r ih =>
    simp only [prefixSum, ← ih]
    grind only

theorem sum_scale (a : K) (f : Nat → K) (r : Nat) :
    a * prefixSum f r = prefixSum (fun j => a * f j) r := by
  induction r with
  | zero => exact Semiring.mul_zero a
  | succ r ih => simp only [prefixSum, Semiring.left_distrib, ih]

theorem sum_point (f : Nat → K) (c : Nat) {r : Nat}
    (present : c < r) (zeros : ∀ i, i < r → i ≠ c → f i = 0) :
    prefixSum f r = f c := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases same : r = c
    · subst r
      have lower : prefixSum f c = 0 := sum_zero f (r := c)
        (fun i hi => zeros i (by omega) (by omega))
      simp only [prefixSum, lower, AddCommMonoid.zero_add]
    · simp only [prefixSum, ih (by omega) (fun i hi ne => zeros i (by omega) ne),
        zeros r (by omega) same, AddCommMonoid.add_zero]

/-- The coefficient of the auxiliary variable in the concrete recursive
Hessenberg spectral pencil. The variable scales the whole constant
matrix, including the prescribed superdiagonal. -/
def coefficient (ν : Nat → K) (entries : Nat → Nat → K) (x : K) :
    (rank : Nat) → Nat → K
  | 0, degree => if degree = 0 then 1 else 0
  | row + 1, degree =>
    (x - ν row) * coefficient ν entries x row degree -
      prefixSum (fun j =>
        if _bound : j < row + 1 then
          if row + 1 - j ≤ degree then
            entries row j * coefficient ν entries x j (degree - (row + 1 - j))
          else 0
        else 0) (row + 1)
termination_by rank => rank

def lowerTerm (ν : Nat → K) (entries : Nat → Nat → K) (x : K)
    (row degree j : Nat) : K :=
  if row + 1 - j ≤ degree then
    entries row j * coefficient ν entries x j (degree - (row + 1 - j))
  else 0

theorem coefficient_succ (ν : Nat → K) (entries : Nat → Nat → K) (x : K)
    (row degree : Nat) :
    coefficient ν entries x (row + 1) degree =
      (x - ν row) * coefficient ν entries x row degree -
        prefixSum (lowerTerm ν entries x row degree) (row + 1) := by
  rw [coefficient]
  congr 1
  apply sum_congr
  intro j hj
  simp [hj, lowerTerm]

private theorem prod_cons_append (values : List K) (a : K) :
    (values ++ [a]).prod = values.prod * a := by
  induction values with
  | nil => simp [Semiring.one_mul, Semiring.mul_one]
  | cons h t ih =>
    simp only [List.cons_append, List.prod_cons, ih, Semiring.mul_assoc]

/-- The leading homogeneous term is the product of the shifted diagonal. -/
theorem coefficient_zero (ν : Nat → K) (entries : Nat → Nat → K) (x : K) (r : Nat) :
    coefficient ν entries x r 0 = ((List.range r).map (fun i => x - ν i)).prod := by
  induction r with
  | zero => simp [coefficient]
  | succ r ih =>
    rw [coefficient_succ, ih, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, prod_cons_append]
    have zeros : prefixSum (lowerTerm ν entries x r 0) (r + 1) = 0 := by
      apply sum_zero
      intro j hj
      have no : ¬ r + 1 - j ≤ 0 := by omega
      simp [lowerTerm, no]
    rw [zeros]
    grind only

theorem coefficient_above_rank_zero (ν : Nat → K) (entries : Nat → Nat → K) (x : K)
    (r degree : Nat) (above : r < degree) : coefficient ν entries x r degree = 0 := by
  induction r using Nat.strongRecOn generalizing degree with
  | ind r ih =>
    cases r with
    | zero => simp [coefficient, show degree ≠ 0 by omega]
    | succ r =>
      rw [coefficient_succ, ih r (by omega) degree (by omega), Semiring.mul_zero]
      have terms : prefixSum (lowerTerm ν entries x r degree) (r + 1) = 0 := by
        apply sum_zero
        intro j hj
        have fits : r + 1 - j ≤ degree := by omega
        have tooLarge : j < degree - (r + 1 - j) := by omega
        simp only [lowerTerm, fits, ite_true, ih j hj _ tooLarge, Semiring.mul_zero]
      rw [terms]
      grind only

/-- Each layer depends only on subdiagonals whose width is at most that
layer's degree. -/
theorem coefficient_eq_of_width_agreement (ν : Nat → K) (x : K)
    (a b : Nat → Nat → K) (r degree : Nat)
    (same : ∀ i j, i < r → j ≤ i → i + 1 - j ≤ degree → a i j = b i j) :
    coefficient ν a x r degree = coefficient ν b x r degree := by
  induction r using Nat.strongRecOn generalizing degree with
  | ind r ih =>
    cases r with
    | zero => simp [coefficient]
    | succ r =>
      rw [coefficient_succ, coefficient_succ]
      rw [ih r (by omega) degree (fun i j hi hj d => same i j (by omega) hj d)]
      congr 1
      apply sum_congr
      intro j hj
      by_cases fits : r + 1 - j ≤ degree
      · simp only [lowerTerm, fits, ite_true]
        rw [same r j (by omega) (by omega) fits]
        congr 1
        exact ih j hj _ (fun i l hi hl d => same i l (by omega) hl (by omega))
      · simp [lowerTerm, fits]

private theorem intervalCoefficient_extend (r k col : Nat) (ν : Nat → K) (x : K)
    (ends : col + k ≤ r) :
    intervalCoefficient (r + 1) k ν col x =
      (x - ν r) * intervalCoefficient r k ν col x := by
  unfold intervalCoefficient
  rw [List.range_succ, List.filter_append, List.map_append]
  have hit : decide (r < col ∨ col + k ≤ r) = true := decide_eq_true (Or.inr ends)
  simp only [List.filter_cons, hit, ite_true, List.filter_nil, List.map_cons, List.map_nil,
    prod_cons_append]
  grind only

private theorem filter_range_lt {r c : Nat} (le : c ≤ r) :
    ((List.range r).filter (fun j => decide (j < c))) = List.range c := by
  induction r with
  | zero =>
    have same : c = 0 := by omega
    subst c
    rfl
  | succ r ih =>
    by_cases same : c = r + 1
    · subst c
      exact List.filter_eq_self.2 (fun j hj => decide_eq_true (List.mem_range.1 hj))
    · have hcr : c ≤ r := by omega
      rw [List.range_succ, List.filter_append, ih hcr]
      have no : decide (r < c) = false := decide_eq_false (by omega)
      simp [no]

private theorem intervalCoefficient_final (r k col : Nat) (ν : Nat → K) (x : K)
    (ends : col + k = r) :
    intervalCoefficient r k ν col x = -((List.range col).map (fun i => x - ν i)).prod := by
  unfold intervalCoefficient
  have filtered : ((List.range r).filter (fun j => decide (j < col ∨ col + k ≤ j))) =
      (List.range r).filter (fun j => decide (j < col)) := by
    apply List.filter_congr
    intro j hj
    have bound := List.mem_range.1 hj
    have no : ¬col + k ≤ j := by omega
    simp [no]
  rw [filtered, filter_range_lt (by omega : col ≤ r)]

def newWidthDifference (a b : Nat → Nat → K) (k col : Nat) : K :=
  a (col + k - 1) col - b (col + k - 1) col

/-- In the first degree where a subdiagonal enters, its contribution is
the sum of each entry times the product of shifted diagonal factors
outside its interval. The lower-width entries may have arbitrary values. -/
theorem first_new_subdiagonal
    (ν : Nat → K) (x : K) (a b : Nat → Nat → K) (rank degree : Nat) (positive : 0 < degree)
    (same : ∀ i j, i < rank → j ≤ i → i + 1 - j < degree → a i j = b i j) :
    coefficient ν a x rank degree - coefficient ν b x rank degree =
      prefixSum (fun c => newWidthDifference a b degree c *
        intervalCoefficient rank degree ν c x) (rank + 1 - degree) := by
  induction rank with
  | zero =>
    have eq : 0 + 1 - degree = 0 := by omega
    simp [coefficient, show degree ≠ 0 by omega, eq, prefixSum, AddCommGroup.sub_self]
  | succ r ih =>
    by_cases above : r + 1 < degree
    · have eq : r + 1 + 1 - degree = 0 := by omega
      rw [coefficient_above_rank_zero ν a x _ _ above,
        coefficient_above_rank_zero ν b x _ _ above, eq]
      exact AddCommGroup.sub_self _
    let c := r + 1 - degree
    have size : c + degree = r + 1 := by dsimp [c]; omega
    have inside : c < r + 1 := by dsimp [c]; omega
    have width : r + 1 - c = degree := by omega
    have previous := ih (fun i j hi hj d => same i j (by omega) hj d)
    rw [coefficient_succ, coefficient_succ]
    have group (u v p q τ : K) :
        (τ * u - p) - (τ * v - q) = τ * (u - v) - (p - q) := by grind only
    rw [group, previous, sum_scale, sum_sub]
    have termAt :
        lowerTerm ν a x r degree c - lowerTerm ν b x r degree c =
          newWidthDifference a b degree c * ((List.range c).map (fun i => x - ν i)).prod := by
      have row : c + degree - 1 = r := by omega
      simp only [lowerTerm, width, Nat.le_refl, ite_true, Nat.sub_self,
        coefficient_zero, newWidthDifference, row]
      grind only
    have terms :
        prefixSum (fun j => lowerTerm ν a x r degree j - lowerTerm ν b x r degree j)
          (r + 1) =
          newWidthDifference a b degree c * ((List.range c).map (fun i => x - ν i)).prod := by
      rw [← termAt]
      apply sum_point _ c inside
      intro j hj neq
      by_cases fits : r + 1 - j ≤ degree
      · have strict : r + 1 - j < degree := by dsimp [c] at neq; omega
        have sameEntry := same r j (by omega) (by omega) strict
        have coefficients : coefficient ν a x j (degree - (r + 1 - j)) =
            coefficient ν b x j (degree - (r + 1 - j)) := by
          apply coefficient_eq_of_width_agreement
          intro i l hi hl bound
          apply same i l (by omega) hl
          omega
        simp only [lowerTerm, fits, ite_true, sameEntry, coefficients, AddCommGroup.sub_self]
      · simp [lowerTerm, fits, AddCommGroup.sub_self]
    rw [terms]
    have leadingPrefix :
        prefixSum (fun i => (x - ν r) *
          (newWidthDifference a b degree i * intervalCoefficient r degree ν i x)) c =
        prefixSum (fun i => newWidthDifference a b degree i *
          intervalCoefficient (r + 1) degree ν i x) c := by
      apply sum_congr
      intro i hi
      have ends : i + degree ≤ r := by omega
      rw [intervalCoefficient_extend r degree i ν x ends]
      grind only
    change (prefixSum (fun i => (x - ν r) *
        (newWidthDifference a b degree i * intervalCoefficient r degree ν i x)) c) -
        newWidthDifference a b degree c * ((List.range c).map (fun i => x - ν i)).prod = _
    rw [leadingPrefix]
    have newSize : r + 1 + 1 - degree = c + 1 := by omega
    rw [newSize, prefixSum, intervalCoefficient_final (r + 1) degree c ν x size]
    grind only

/-- Eigenspectral evaluations recover every lower triangular entry.
The evaluation count at width `k` is exactly `rank + 1 - k`. -/
theorem spectral_coordinates_injective
    (rank : Nat) (ν : Nat → K) (a b : Nat → Nat → K)
    (simple : ∀ i j, i < rank → j < rank → ν i = ν j → i = j)
    (agree : ∀ k, 0 < k → k ≤ rank → ∀ i, i < rank + 1 - k →
      coefficient ν a (ν i) rank k = coefficient ν b (ν i) rank k) :
    ∀ row col, row < rank → col ≤ row → a row col = b row col := by
  have recover : ∀ k row col, row < rank → col ≤ row → row + 1 - col = k →
      a row col = b row col := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro row col inRange lower width
      have positive : 0 < k := by omega
      have bounded : k ≤ rank := by omega
      have lowerAgree (i j : Nat) (hi : i < rank) (hj : j ≤ i) (hwidth : i + 1 - j < k) :
          a i j = b i j := ih (i + 1 - j) hwidth i j hi hj rfl
      let diff := newWidthDifference a b k
      obtain ⟨sol, _, unique⟩ :=
        SpectralCoefficients.interval_evaluations_unique_solution rank k ν
          (fun _ => (0 : K)) positive bounded simple
      have diffMatches (i : Nat) (hi : i < rank + 1 - k) :
          prefixSum (fun j => intervalCoefficient rank k ν j (ν i) * diff j)
            (rank + 1 - k) = 0 := by
        have eq := first_new_subdiagonal ν (ν i) a b rank k positive lowerAgree
        rw [agree k positive bounded i hi, AddCommGroup.sub_self] at eq
        rw [eq]
        apply sum_congr
        intro j hj
        exact CommSemiring.mul_comm _ _
      have zeroMatches (i : Nat) (_ : i < rank + 1 - k) :
          prefixSum (fun j => intervalCoefficient rank k ν j (ν i) * (fun _ => (0 : K)) j)
            (rank + 1 - k) = 0 := by
        apply sum_zero
        intro j hj
        exact Semiring.mul_zero _
      have colRange : col < rank + 1 - k := by omega
      have co := (unique diff diffMatches col colRange).trans
        (unique (fun _ => 0) zeroMatches col colRange).symm
      have rowEq : col + k - 1 = row := by omega
      change a (col + k - 1) col - b (col + k - 1) col = 0 at co
      rw [rowEq] at co
      grind only
  intro row col rowBound lower
  exact recover (row + 1 - col) row col rowBound lower rfl

/-- The spectral coordinate map is onto in the evaluation coordinates.
All lower triangular matrix entries are constructed one width at a time. -/
theorem spectral_coordinates_surjective
    (rank : Nat) (ν : Nat → K) (data : Nat → Nat → K)
    (simple : ∀ i j, i < rank → j < rank → ν i = ν j → i = j) :
    ∃ a : Nat → Nat → K, ∀ k, 0 < k → k ≤ rank → ∀ i, i < rank + 1 - k →
      coefficient ν a (ν i) rank k = data k i := by
  have upto : ∀ w, w ≤ rank →
      ∃ a : Nat → Nat → K, ∀ k, 0 < k → k ≤ w → ∀ i, i < rank + 1 - k →
        coefficient ν a (ν i) rank k = data k i := by
    intro w
    induction w with
    | zero =>
      intro _
      exact ⟨fun _ _ => 0, fun k positive bounded => (by omega : False).elim⟩
    | succ w ih =>
      intro wBound
      obtain ⟨a, lowerMatch⟩ := ih (by omega)
      let rhs := fun i => data (w + 1) i - coefficient ν a (ν i) rank (w + 1)
      obtain ⟨delta, deltaMatch, _⟩ :=
        SpectralCoefficients.interval_evaluations_unique_solution rank (w + 1) ν rhs
          (by omega) wBound simple
      let b := fun i j => if i + 1 - j = w + 1 then a i j + delta j else a i j
      refine ⟨b, ?_⟩
      intro k positive bounded i iBound
      by_cases last : k = w + 1
      · subst k
        have lowerAgree (r c : Nat) (_ : r < rank) (_ : c ≤ r) (lt : r + 1 - c < w + 1) :
            b r c = a r c := by
          simp only [b, ite_eq_right (by omega : r + 1 - c ≠ w + 1)]
        have difference := first_new_subdiagonal ν (ν i) b a rank (w + 1) positive lowerAgree
        have changed :
            prefixSum (fun c => newWidthDifference b a (w + 1) c *
              intervalCoefficient rank (w + 1) ν c (ν i)) (rank + 1 - (w + 1)) =
              prefixSum (fun c => intervalCoefficient rank (w + 1) ν c (ν i) * delta c)
                (rank + 1 - (w + 1)) := by
          apply sum_congr
          intro c hc
          have width : (c + (w + 1) - 1) + 1 - c = w + 1 := by omega
          simp only [newWidthDifference, b, width, ite_true]
          grind only
        rw [changed, deltaMatch i iBound] at difference
        change coefficient ν b (ν i) rank (w + 1) - coefficient ν a (ν i) rank (w + 1) =
          data (w + 1) i - coefficient ν a (ν i) rank (w + 1) at difference
        grind only
      · have lower : k ≤ w := by omega
        have equal : coefficient ν b (ν i) rank k = coefficient ν a (ν i) rank k := by
          apply coefficient_eq_of_width_agreement
          intro r c hr hc small
          simp only [b, ite_eq_right (by omega : r + 1 - c ≠ w + 1)]
        exact equal.trans (lowerMatch k positive lower i iBound)
  exact upto rank (Nat.le_refl _)

private theorem sum_add (f g : Nat → K) (r : Nat) :
    prefixSum (fun j => f j + g j) r = prefixSum f r + prefixSum g r := by
  induction r with
  | zero => simp [prefixSum, AddCommMonoid.add_zero]
  | succ r ih => simp only [prefixSum, ih]; grind only

private theorem sum_mul (f : Nat → K) (r : Nat) (a : K) :
    prefixSum f r * a = prefixSum (fun j => f j * a) r := by
  induction r with
  | zero => exact Semiring.zero_mul a
  | succ r ih => simp only [prefixSum, Semiring.right_distrib, ih]

private theorem sum_swap (f : Nat → Nat → K) (r s : Nat) :
    prefixSum (fun i => prefixSum (f i) s) r =
      prefixSum (fun j => prefixSum (fun i => f i j) r) s := by
  induction r with
  | zero =>
    symm
    exact sum_zero _ (fun j _ => rfl)
  | succ r ih =>
    change prefixSum (fun i => prefixSum (f i) s) r + prefixSum (f r) s =
      prefixSum (fun j => prefixSum (fun i => f i j) r + f r j) s
    rw [ih, sum_add]

private theorem sum_shift (f : Nat → K) (w r : Nat) :
    prefixSum (fun d => if w ≤ d then f (d - w) else 0) (w + r) = prefixSum f r := by
  induction r with
  | zero =>
    change prefixSum _ w = 0
    apply sum_zero
    intro d dh
    simp [show ¬w ≤ d by omega]
  | succ r ih =>
    change prefixSum (fun d => if w ≤ d then f (d - w) else 0) (w + r) +
      (if w ≤ w + r then f ((w + r) - w) else 0) =
      prefixSum f r + f r
    rw [ih]
    have eq : w + r - w = r := by omega
    simp [show w ≤ w + r by omega, eq]

theorem sum_range (f : Nat → K) (r : Nat) :
    ((List.range r).map f).sum = prefixSum f r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.map_append]
    change ((List.range r).map f ++ [f r]).sum = _
    have aux (xs : List K) : (xs ++ [f r]).sum = xs.sum + f r := by
      induction xs with
      | nil => simp [AddCommMonoid.add_zero, AddCommMonoid.zero_add]
      | cons x xs ihxs =>
        simp only [List.cons_append, List.sum_cons, ihxs, AddCommMonoid.add_assoc]
    rw [aux, ih]
    rfl

/-- Evaluate the reconstructed auxiliary-variable coefficients. -/
def evaluated (ν : Nat → K) (entries : Nat → Nat → K) (x u : K) (rank : Nat) : K :=
  prefixSum (fun d => coefficient ν entries x rank d * u^d) (rank + 1)

/-- The spectral pencil in continuant form, with a rank-dependent power
of the auxiliary variable for each downward jump. -/
def weightedEntry (ν : Nat → K) (entries : Nat → Nat → K) (x u : K) (row col : Nat) : K :=
  (if row = col then x - ν row else 0) - entries row col * u^(row + 1 - col)

private theorem term_evaluated (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    (row col : Nat) (inRow : col < row + 1) :
    prefixSum (fun d => lowerTerm ν entries x row d col * u^d) (row + 2) =
      (entries row col * u^(row + 1 - col)) * evaluated ν entries x u col := by
  let w := row + 1 - col
  let f := fun d => (entries row col * u^w) * (coefficient ν entries x col d * u^d)
  have compare :
      prefixSum (fun d => lowerTerm ν entries x row d col * u^d) (row + 2) =
        prefixSum (fun d => if w ≤ d then f (d-w) else 0) (row + 2) := by
    apply sum_congr
    intro d hd
    by_cases fits : w ≤ d
    · have power : u^d = u^w * u^(d-w) := by
        have index : d = w + (d-w) := by omega
        conv => lhs; rw [index, Semiring.pow_add]
      change (if w ≤ d then entries row col * coefficient ν entries x col (d-w) else 0) * u^d = _
      simp only [fits, ite_true]
      rw [power]
      dsimp only [f]
      grind only
    · change (if w ≤ d then entries row col * coefficient ν entries x col (d-w) else 0) * u^d = _
      simp [fits, Semiring.zero_mul]
  rw [compare]
  have size : row + 2 = w + (col + 1) := by dsimp [w]; omega
  rw [size, sum_shift]
  exact (sum_scale _ _ _).symm

private theorem evaluated_succ (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    (row : Nat) :
    evaluated ν entries x u (row+1) = (x - ν row) * evaluated ν entries x u row -
      prefixSum (fun j => (entries row j * u^(row + 1 - j)) * evaluated ν entries x u j)
        (row+1) := by
  let f := fun d => (x - ν row) * (coefficient ν entries x row d * u^d)
  let g := fun d => prefixSum (fun j => lowerTerm ν entries x row d j * u^d) (row+1)
  have split : evaluated ν entries x u (row+1) =
      prefixSum (fun d => f d - g d) (row+2) := by
    unfold evaluated
    apply sum_congr
    intro d _
    rw [coefficient_succ]
    simp only [f, g, Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul,
      Semiring.mul_assoc, sum_mul]
  rw [split, ←sum_sub]
  have part : prefixSum f (row+2) = (x-ν row) * evaluated ν entries x u row := by
    rw [show prefixSum f (row+2) = prefixSum f (row+1) + f (row+1) by rfl]
    have trailing : f (row+1) = 0 := by
      simp [f, coefficient_above_rank_zero ν entries x row (row+1) (by omega),
        Semiring.zero_mul, Semiring.mul_zero]
    rw [trailing, AddCommMonoid.add_zero]
    exact (sum_scale (x - ν row) _ _).symm
  rw [part]
  unfold g
  rw [sum_swap]
  congr 1
  apply sum_congr
  intro j hj
  exact term_evaluated ν entries x u row j hj

/-- All the auxiliary-variable coefficients evaluate to the Hessenberg
continuant of the weighted lower entries. At `u=1` these are the
unweighted entries of `x I - ν - X`. -/
theorem evaluated_eq_continuant (ν : Nat → K) (entries : Nat → Nat → K) (x u : K)
    (rank : Nat) :
    evaluated ν entries x u rank =
      SpectralBezoutian.continuant (weightedEntry ν entries x u) rank := by
  induction rank using Nat.strongRecOn with
  | ind rank ih =>
    cases rank with
    | zero =>
      simp [evaluated, prefixSum, coefficient, Semiring.pow_zero,
        Semiring.mul_one, AddCommMonoid.zero_add]
    | succ row =>
      rw [evaluated_succ, SpectralBezoutian.continuant_succ]
      change _ = ((List.range (row+1)).map fun j =>
        weightedEntry ν entries x u row j *
          SpectralBezoutian.continuant (weightedEntry ν entries x u) j).sum
      rw [sum_range]
      have changeFactors :
          prefixSum (fun j => weightedEntry ν entries x u row j *
            SpectralBezoutian.continuant (weightedEntry ν entries x u) j) (row+1) =
          prefixSum (fun j => weightedEntry ν entries x u row j *
            evaluated ν entries x u j) (row+1) := by
        apply sum_congr
        intro j hj
        rw [ih j hj]
      rw [changeFactors]
      have split :
          prefixSum (fun j => weightedEntry ν entries x u row j *
            evaluated ν entries x u j) (row+1) =
          prefixSum (fun j => (if row = j then x - ν row else 0) *
            evaluated ν entries x u j) (row+1) -
          prefixSum (fun j => (entries row j * u^(row+1-j)) *
            evaluated ν entries x u j) (row+1) := by
        rw [sum_sub]
        apply sum_congr
        intro j hj
        simp only [weightedEntry, Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
      rw [split]
      have point :
          prefixSum (fun j => (if row = j then x - ν row else 0) *
            evaluated ν entries x u j) (row+1) =
          (x - ν row) * evaluated ν entries x u row := by
        rw [sum_point _ row (by omega) (by
          intro j hj ne
          simp only [ite_eq_right (Ne.symm ne), Semiring.zero_mul])]
        simp
      rw [point]

end HessenbergSlice

#print axioms HessenbergSlice.coefficient_succ
#print axioms HessenbergSlice.coefficient_zero
#print axioms HessenbergSlice.coefficient_above_rank_zero
#print axioms HessenbergSlice.coefficient_eq_of_width_agreement
#print axioms HessenbergSlice.first_new_subdiagonal
#print axioms HessenbergSlice.spectral_coordinates_injective
#print axioms HessenbergSlice.spectral_coordinates_surjective
#print axioms HessenbergSlice.evaluated_eq_continuant
