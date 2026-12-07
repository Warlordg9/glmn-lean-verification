import Lean

/-! An arbitrary-rank calculation of the balanced form on the two odd
coordinate modules. Both copies of the spectral parameters take values
in the same commutative ring, which can be a tensor product of two
quotient algebras. The argument uses the null-vector equations in that
ring and therefore also applies at a nonreduced intersection. -/

namespace SpectralBezoutian
open Lean.Grind

variable {R : Type} [CommRing R]

private def sumOn {I : Type} (indices : List I) (f : I → R) : R :=
  (indices.map f).sum

@[simp] private theorem sumNil {I : Type} (f : I → R) : sumOn [] f = 0 := rfl

@[simp] private theorem sumCons {I : Type} (i : I) (is : List I) (f : I → R) :
    sumOn (i :: is) f = f i + sumOn is f := rfl

private theorem sumAdd {I : Type} (is : List I) (f g : I → R) :
    sumOn is (fun i => f i + g i) = sumOn is f + sumOn is g := by
  induction is with
  | nil => simp [AddCommMonoid.add_zero]
  | cons i is ih =>
    simp only [sumCons, ih]
    grind

private theorem sumSub {I : Type} (is : List I) (f g : I → R) :
    sumOn is (fun i => f i - g i) = sumOn is f - sumOn is g := by
  induction is with
  | nil =>
    simp only [sumNil]
    grind
  | cons i is ih =>
    simp only [sumCons, ih]
    grind

private theorem sumZero {I : Type} (is : List I) :
    sumOn is (fun _ => (0 : R)) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sumCons, ih, AddCommMonoid.zero_add]

private theorem mulSum {I : Type} (a : R) (is : List I) (f : I → R) :
    a * sumOn is f = sumOn is (fun i => a * f i) := by
  induction is with
  | nil => simp only [sumNil, Semiring.mul_zero]
  | cons i is ih => simp only [sumCons, Semiring.left_distrib, ih]

private theorem sumMul {I : Type} (a : R) (is : List I) (f : I → R) :
    sumOn is f * a = sumOn is (fun i => f i * a) := by
  rw [CommSemiring.mul_comm, mulSum]
  simp only [CommSemiring.mul_comm a]

private theorem sumSwap {I J : Type} (is : List I) (js : List J) (f : I → J → R) :
    sumOn is (fun i => sumOn js (f i)) = sumOn js (fun j => sumOn is (fun i => f i j)) := by
  induction is with
  | nil => simp only [sumNil, sumZero]
  | cons i is ih => simp only [sumCons, sumAdd, ih]

/-- Ordinary and weighted contractions of a left and a right null vector. -/
def contraction {I : Type} (is : List I) (u v : I → R) : R :=
  sumOn is (fun i => u i * v i)

def weightedContraction {I : Type} (is : List I) (μ u v : I → R) : R :=
  sumOn is (fun i => μ i * (u i * v i))

/-- Subtract the left and right equations of the same matrix pencil,
without inverting either difference of spectral coordinates. -/
theorem null_vectors_secant {I : Type} (is : List I) (X : I → I → R)
    (μ u v : I → R) (l t l' t' : R)
    (left : ∀ j, sumOn is (fun i => u i * X i j) = (l - t * μ j) * u j)
    (right : ∀ i, sumOn is (fun j => X i j * v j) = (l' - t' * μ i) * v i) :
    (l - l') * contraction is u v = (t - t') * weightedContraction is μ u v := by
  have fst : sumOn is (fun j => sumOn is (fun i => u i * X i j) * v j) =
      l * contraction is u v - t * weightedContraction is μ u v := by
    unfold contraction weightedContraction
    simp only [left, mulSum, ← sumSub]
    congr 1
    funext j
    grind
  have snd : sumOn is (fun i => u i * sumOn is (fun j => X i j * v j)) =
      l' * contraction is u v - t' * weightedContraction is μ u v := by
    unfold contraction weightedContraction
    simp only [right, mulSum, ← sumSub]
    congr 1
    funext i
    grind
  have swap : sumOn is (fun j => sumOn is (fun i => u i * X i j) * v j) =
      sumOn is (fun i => u i * sumOn is (fun j => X i j * v j)) := by
    simp only [sumMul, mulSum, Semiring.mul_assoc]
    exact sumSwap is is (fun j i => u i * (X i j * v j))
  grind

/-- This tensor has the frozen Poisson bracket coefficients of the
opposite odd coordinates in the two Hessenberg bases. -/
def frozenKernel {I J : Type} (is : List I) (js : List J)
    (μ0 u0 v0 : I → R) (μ1 u1 v1 : J → R) : R :=
  sumOn is (fun i =>
    sumOn js (fun j => (μ1 j - μ0 i) * (u0 i * v0 i) * (u1 j * v1 j)))

theorem frozen_kernel_determinant {I J : Type} (is : List I) (js : List J)
    (μ0 u0 v0 : I → R) (μ1 u1 v1 : J → R) :
    frozenKernel is js μ0 u0 v0 μ1 u1 v1 =
      contraction is u0 v0 * weightedContraction js μ1 u1 v1 -
        weightedContraction is μ0 u0 v0 * contraction js u1 v1 := by
  unfold frozenKernel contraction weightedContraction
  rw [sumMul, sumMul, ← sumSub]
  congr 1
  funext i
  simp only [mulSum, ← sumSub]
  congr 1
  funext j
  grind

theorem frozen_kernel_balanced {I J : Type} (is : List I) (js : List J)
    (X0 : I → I → R) (X1 : J → J → R)
    (μ0 u0 v0 : I → R) (μ1 u1 v1 : J → R) (l t l' t' : R)
    (left0 : ∀ j, sumOn is (fun i => u0 i * X0 i j) = (l - t * μ0 j) * u0 j)
    (right0 : ∀ i, sumOn is (fun j => X0 i j * v0 j) = (l' - t' * μ0 i) * v0 i)
    (left1 : ∀ j, sumOn js (fun i => u1 i * X1 i j) = (l' - t' * μ1 j) * u1 j)
    (right1 : ∀ i, sumOn js (fun j => X1 i j * v1 j) = (l - t * μ1 i) * v1 i) :
    (l - l') * frozenKernel is js μ0 u0 v0 μ1 u1 v1 = 0 ∧
      (t - t') * frozenKernel is js μ0 u0 v0 μ1 u1 v1 = 0 := by
  have h0 := null_vectors_secant is X0 μ0 u0 v0 l t l' t' left0 right0
  have h1 := null_vectors_secant js X1 μ1 u1 v1 l' t' l t left1 right1
  rw [frozen_kernel_determinant]
  constructor <;> grind

/-- Balance for polynomials follows from balance for the two coordinates
and for the coefficients common to both copies. -/
inductive Bivariate (R : Type) where
  | constant : R → Bivariate R
  | first
  | second
  | add : Bivariate R → Bivariate R → Bivariate R
  | mul : Bivariate R → Bivariate R → Bivariate R

def Bivariate.eval (l t : R) : Bivariate R → R
  | .constant c => c
  | .first => l
  | .second => t
  | .add f g => f.eval l t + g.eval l t
  | .mul f g => f.eval l t * g.eval l t

theorem Bivariate.balance (l t l' t' ω : R)
    (hL : (l - l') * ω = 0) (hT : (t - t') * ω = 0) (p : Bivariate R) :
    (p.eval l t - p.eval l' t') * ω = 0 := by
  induction p with
  | constant _ => simp only [Bivariate.eval]; grind
  | first => exact hL
  | second => exact hT
  | add _ _ h1 h2 => simp only [Bivariate.eval]; grind
  | mul f g h1 h2 =>
    simp only [Bivariate.eval]
    calc
      (f.eval l t * g.eval l t - f.eval l' t' * g.eval l' t') * ω =
          f.eval l t * ((g.eval l t - g.eval l' t') * ω) +
            g.eval l' t' * ((f.eval l t - f.eval l' t') * ω) := by grind
      _ = 0 := by rw [h1, h2]; grind

section HessenbergVectors

private theorem sumOn_congr {I : Type} (is : List I) {f g : I → R}
    (h : ∀ i ∈ is, f i = g i) : sumOn is f = sumOn is g := by
  unfold sumOn
  rw [List.map_congr_left h]

private theorem sumAppend {I : Type} (as bs : List I) (f : I → R) :
    sumOn (as ++ bs) f = sumOn as f + sumOn bs f := by
  induction as with
  | nil => simp [AddCommMonoid.zero_add]
  | cons a rest ih =>
    simp only [List.cons_append, sumCons, ih]
    grind

private theorem prefixSucc (f : Nat → R) (n : Nat) :
    sumOn (List.range (n+1)) f = sumOn (List.range n) f + f n := by
  rw [List.range_succ, sumAppend]
  simp [AddCommMonoid.add_zero]

private theorem prefixNoTail (f : Nat → R) (n k : Nat) (hkn : k ≤ n)
    (tail : ∀ j, k ≤ j → f j = 0) :
    sumOn (List.range n) f = sumOn (List.range k) f := by
  induction n with
  | zero =>
    have h : k = 0 := by omega
    rw [h]
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [prefixSucc, ih h, tail n h, AddCommMonoid.add_zero]
    · have h' : k = n+1 := by omega
      rw [h']

/-- Upper Hessenberg matrix with superdiagonal `-1` and prescribed
entries on and below the diagonal. -/
def hessenberg (lower : Nat → Nat → R) (i j : Nat) : R :=
  if j ≤ i then lower i j else if j = i+1 then -1 else 0

/-- The Hessenberg continuant. Its last value is the determinant in
the manuscript, as follows there by the consecutive-interval cycles
in the permutation expansion. -/
def continuant (lower : Nat → Nat → R) (n : Nat) : R :=
  match n with
  | 0 => 1
  | i+1 => sumOn (List.range (i+1)) (fun j =>
      if _h : j < i+1 then lower i j * continuant lower j else 0)
termination_by n

@[simp] theorem continuant_zero (lower : Nat → Nat → R) : continuant lower 0 = 1 := by
  rw [continuant]

theorem continuant_succ (lower : Nat → Nat → R) (i : Nat) :
    continuant lower (i+1) =
      sumOn (List.range (i+1)) (fun j => lower i j * continuant lower j) := by
  rw [continuant]
  apply sumOn_congr
  intro j hj
  exact dite_eq_left (List.mem_range.mp hj)

theorem hessenberg_interior_row (lower : Nat → Nat → R) (v : Nat → R) (n i : Nat)
    (interior : i+1 < n) :
    sumOn (List.range n) (fun j => hessenberg lower i j * v j) =
      sumOn (List.range (i+1)) (fun j => lower i j * v j) - v (i+1) := by
  rw [prefixNoTail (k := i+2) _ n (by omega) ?_, prefixSucc]
  · have ini : sumOn (List.range (i+1)) (fun j => hessenberg lower i j * v j) =
        sumOn (List.range (i+1)) (fun j => lower i j * v j) := by
      apply sumOn_congr
      intro j hj
      have h := List.mem_range.mp hj
      simp [hessenberg, show j ≤ i by omega]
    rw [ini]
    simp only [hessenberg, show ¬ (i+1 ≤ i) by omega, ite_false, ite_true]
    grind
  · intro j hj
    simp [hessenberg, show ¬ j ≤ i by omega, show j ≠ i+1 by omega, Semiring.zero_mul]

theorem hessenberg_last_row (lower : Nat → Nat → R) (v : Nat → R) (i : Nat) :
    sumOn (List.range (i+1)) (fun j => hessenberg lower i j * v j) =
      sumOn (List.range (i+1)) (fun j => lower i j * v j) := by
  apply sumOn_congr
  intro j hj
  have h := List.mem_range.mp hj
  simp [hessenberg, show j ≤ i by omega]

/-- The normalized vector from the continuant recurrence satisfies
every row at a zero of that continuant. This construction does not use
field division. -/
theorem continuant_null_vector (lower : Nat → Nat → R) (n : Nat)
    (root : continuant lower n = 0) :
    continuant lower 0 = 1 ∧ ∀ i, i < n →
      sumOn (List.range n) (fun j => hessenberg lower i j * continuant lower j) = 0 := by
  refine ⟨continuant_zero lower, ?_⟩
  intro i hi
  by_cases h : i+1 < n
  · rw [hessenberg_interior_row lower _ _ _ h, ← continuant_succ lower i]
    grind
  · have h' : n = i+1 := by omega
    subst n
    rw [hessenberg_last_row, ← continuant_succ lower i, root]

/-- The first rows determine every component of a normalized vector.
The determinant condition is needed for the final equation only. -/
theorem continuant_normalized_unique (lower : Nat → Nat → R) (v : Nat → R) (n : Nat)
    (normalized : v 0 = 1)
    (rows : ∀ i, i+1 < n → sumOn (List.range n) (fun j => hessenberg lower i j * v j) = 0) :
    ∀ j, j < n → v j = continuant lower j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    cases j with
    | zero => rw [normalized, continuant_zero]
    | succ i =>
      have eq := rows i hj
      rw [hessenberg_interior_row lower v n i hj] at eq
      rw [continuant_succ]
      have same : sumOn (List.range (i+1)) (fun j => lower i j * v j) =
          sumOn (List.range (i+1)) (fun j => lower i j * continuant lower j) := by
        apply sumOn_congr
        intro j hj'
        have h := List.mem_range.mp hj'
        rw [ih j h (by omega)]
      grind

end HessenbergVectors

end SpectralBezoutian

#print axioms SpectralBezoutian.null_vectors_secant
#print axioms SpectralBezoutian.frozen_kernel_determinant
#print axioms SpectralBezoutian.frozen_kernel_balanced
#print axioms SpectralBezoutian.Bivariate.balance
#print axioms SpectralBezoutian.continuant_null_vector
#print axioms SpectralBezoutian.continuant_normalized_unique
