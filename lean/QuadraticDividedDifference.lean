import QuadraticMomentPairing

/-! The explicit geometric polynomial in the next-to-leading
quadratic moments of the argument-shift algebra. -/
namespace QuadraticDividedDifference

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open QuadraticMomentSpan
open SuperTensorTrace (summation)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}

/-- The sum of (x^{r-1-a}y^a) for (0 leq a < r), without using division. -/
def geometric (x y : K) : Nat → K
  | 0 => 0
  | r+1 => x^r + y*geometric x y r

theorem geometric_mul_difference (x y : K) (r : Nat) :
    (x-y)*geometric x y r = x^r-y^r := by
  induction r with
  | zero =>
    simp only [geometric, Semiring.pow_zero, Semiring.mul_zero, AddCommGroup.sub_self]
  | succ r ih =>
    rw [geometric, Semiring.left_distrib, ← Semiring.mul_assoc (x-y),
      CommSemiring.mul_comm (x-y) y, Semiring.mul_assoc y, ih,
      Semiring.pow_succ, Semiring.pow_succ]
    grind

theorem geometric_eq_divided (x y : K) (r : Nat) (ne : x ≠ y) :
    geometric x y r = (x^r-y^r)/(x-y) := by
  have nz : x-y ≠ 0 := fun h => ne (AddCommGroup.sub_eq_zero_iff.mp h)
  rw [Field.div_eq_mul_inv, ← geometric_mul_difference, CommSemiring.mul_comm (x-y),
    Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one]

theorem geometric_diagonal_succ (x : K) (r : Nat) :
    geometric x x (r+1) = ((r+1 : Nat) : K)*x^r := by
  induction r with
  | zero =>
    simp [geometric, Semiring.pow_zero, Semiring.mul_zero, AddCommMonoid.add_zero,
      Semiring.natCast_one, Semiring.one_mul]
  | succ r ih =>
    rw [geometric, ih, ← Semiring.mul_assoc, CommSemiring.mul_comm x,
      Semiring.mul_assoc, CommSemiring.mul_comm x, ← Semiring.pow_succ,
      Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul,
      AddCommMonoid.add_comm]
    simp only [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul]

private abbrev sign (i : Index m n) :=
  usigned (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (1 : K)

theorem doubled_moment_geometric (mu : Index m n → K) (simple : Function.Injective mu) (r : Nat) :
    let M := moment mu (QuadraticShiftSymbols.G mu) r
    M+M = summation (List.finRange (m+n)) (fun i =>
      summation (List.finRange (m+n)) (fun j => if i=j then 0 else
        (coeff (sign j * geometric (mu i) (mu j) r) : S K m n)*(sGen (i,j)*sGen (j,i)))) := by
  let W := weighted (QuadraticShiftSymbols.G mu) (fun i => mu i ^ r)
  change W+W = _
  have pairing := QuadraticMomentPairing.doubled_weighted_G mu (fun i => mu i ^ r)
  change W+W = _ at pairing
  rw [pairing]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl, AddCommGroup.sub_self, coeff_zero, Semiring.zero_mul]
  · have ne : mu i ≠ mu j := fun e => h (simple e)
    simp only [h, ite_false, QuadraticMomentPairing.pair, ← Semiring.mul_assoc, ← coeff_mul]
    rw [geometric_eq_divided _ _ _ ne]
    simp only [Field.div_eq_mul_inv]
    grind

end QuadraticDividedDifference

#print axioms QuadraticDividedDifference.geometric_mul_difference
#print axioms QuadraticDividedDifference.doubled_moment_geometric
