import MatrixPBWSpanning

/-! The two products in the gl(1|1) example of the manuscript. -/
namespace GlOneOne

open Lean.Grind TensorPresentation MatrixPBWSpanning

variable {K : Type} [Field K]

abbrev a (q : Bool) : MatAlgebra K 1 1 q := unit q (0,0)
abbrev b (q : Bool) : MatAlgebra K 1 1 q := unit q (1,1)
abbrev xi (q : Bool) : MatAlgebra K 1 1 q := unit q (0,1)
abbrev eta (q : Bool) : MatAlgebra K 1 1 q := unit q (1,0)

def h (q : Bool) : MatAlgebra K 1 1 q := a q + b q

def pair (q : Bool) : MatAlgebra K 1 1 q := xi q * eta q

private theorem reverse_pair :
    eta (K := K) true * xi true = -(xi true * eta true) + h true := by
  have rel := defining_relation (envelopingRelations (K := K) 1 1) (1,0) (0,1)
  change eta true * xi true = -(xi true * eta true) + (b true + a true) at rel
  simpa only [h, AddCommMonoid.add_comm (b true) (a true)] using rel

private theorem reverse_pair_classical :
    eta (K := K) false * xi false = -(xi false * eta false) := by
  have rel := defining_relation (symmetricRelations (K := K) 1 1) (1,0) (0,1)
  exact rel.trans (AddCommMonoid.add_zero _)

private theorem xi_moves_h :
    xi (K := K) true * h true = h true * xi true := by
  have relA : xi (K := K) true * a true = a true * xi true + -xi true := by
    have rel := defining_relation (envelopingRelations (K := K) 1 1) (0,1) (0,0)
    change xi true * a true = a true * xi true + (0 + -xi true) at rel
    simpa only [AddCommMonoid.zero_add] using rel
  have relB : xi (K := K) true * b true = b true * xi true + xi true := by
    have rel := defining_relation (envelopingRelations (K := K) 1 1) (0,1) (1,1)
    change xi true * b true = b true * xi true + (xi true + -0) at rel
    simpa only [AddCommGroup.neg_zero, AddCommMonoid.add_zero] using rel
  unfold h
  rw [Semiring.left_distrib, Semiring.right_distrib, relA, relB]
  rw [AddCommMonoid.add_assoc, ← AddCommMonoid.add_assoc (-xi true),
    AddCommMonoid.add_comm (-xi true) (b true * xi true), AddCommMonoid.add_assoc (b true * xi true),
    AddCommGroup.neg_add_cancel, AddCommMonoid.add_zero]

variable [IsCharP K 0]

theorem classical_pair_square : pair (K := K) false * pair false = 0 := by
  have hx : xi (K := K) false * xi false = 0 :=
    odd_square_zero false (0,1) (by decide)
  unfold pair
  calc
    xi false * eta false * (xi false * eta false) =
        xi false * (eta false * xi false) * eta false := by simp only [Semiring.mul_assoc]
    _ = 0 := by
      rw [reverse_pair_classical, Ring.mul_neg, ← Semiring.mul_assoc (xi false) (xi false), hx,
        Semiring.zero_mul, AddCommGroup.neg_zero, Semiring.zero_mul]

theorem quantum_pair_square : pair (K := K) true * pair true = h true * pair true := by
  have hx : xi (K := K) true * xi true = 0 := odd_square_zero true (0,1) (by decide)
  unfold pair
  calc
    xi true * eta true * (xi true * eta true) =
        xi true * (eta true * xi true) * eta true := by simp only [Semiring.mul_assoc]
    _ = h true * (xi true * eta true) := by
      rw [reverse_pair, Semiring.left_distrib, Ring.mul_neg,
        ← Semiring.mul_assoc (xi true) (xi true), hx, Semiring.zero_mul,
        AddCommGroup.neg_zero, AddCommMonoid.zero_add, xi_moves_h]
      simp only [Semiring.mul_assoc]

theorem quantum_pair_xi :
    pair (K := K) true * xi true - xi true * pair true = h true * xi true := by
  have hx : xi (K := K) true * xi true = 0 := odd_square_zero true (0,1) (by decide)
  unfold pair
  rw [← Semiring.mul_assoc (xi true) (xi true), hx, Semiring.zero_mul,
    AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero, Semiring.mul_assoc, reverse_pair, Semiring.left_distrib, Ring.mul_neg,
    ← Semiring.mul_assoc (xi true) (xi true), hx, Semiring.zero_mul, AddCommGroup.neg_zero,
    AddCommMonoid.zero_add, xi_moves_h]

theorem quantum_pair_eta :
    pair (K := K) true * eta true - eta true * pair true = -(h true * eta true) := by
  have hy : eta (K := K) true * eta true = 0 := odd_square_zero true (1,0) (by decide)
  unfold pair
  rw [Semiring.mul_assoc (xi true), hy, Semiring.mul_zero,
    ← Semiring.mul_assoc (eta true) (xi true), reverse_pair, Semiring.right_distrib, Ring.neg_mul,
    Semiring.mul_assoc (xi true), hy, Semiring.mul_zero, AddCommGroup.neg_zero, AddCommMonoid.zero_add,
    AddCommGroup.sub_eq_add_neg, AddCommMonoid.zero_add]

end GlOneOne

#print axioms GlOneOne.classical_pair_square
#print axioms GlOneOne.quantum_pair_square
#print axioms GlOneOne.quantum_pair_xi
#print axioms GlOneOne.quantum_pair_eta
