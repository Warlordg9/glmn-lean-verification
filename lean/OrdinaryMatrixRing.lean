import BerezinianReduction

/-! The ordinary matrix algebra over an associative coefficient ring.
The two-copy graded matrix calculations use this ring twice, after
inserting the coefficient signs in the two embeddings. -/
namespace OrdinaryMatrixRing

open Lean.Grind
open MatrixSuperalgebra (Matrix mAdd mNeg mMul mMul_assoc add_mMul leftSum rightSum sumAdd sumNeg sumZeros)
open BerezinianReduction (diagonal diagonal_mul_entry mul_diagonal_entry)
attribute [local instance] Semiring.natCast Ring.intCast

variable {m n : Nat} {R : Type} [Ring R]

structure Square (m n : Nat) (R : Type) where
  entry : Matrix m n R

omit [Ring R] in
@[ext] theorem Square.ext {A B : Square m n R} (h : ∀ i j, A.entry i j = B.entry i j) : A = B := by
  cases A
  cases B
  exact congrArg Square.mk (funext fun i => funext (h i))

def scalar (c : R) : Square m n R := ⟨diagonal fun _ => c⟩

private def sum (A B : Square m n R) : Square m n R := ⟨mAdd A.entry B.entry⟩
private def neg (A : Square m n R) : Square m n R := ⟨mNeg A.entry⟩
private def prod (A B : Square m n R) : Square m n R := ⟨mMul A.entry B.entry⟩

private def pow (A : Square m n R) : Nat → Square m n R
  | 0 => scalar 1
  | r+1 => prod (pow A r) A

private theorem scalar_add (a b : R) :
    scalar (m := m) (n := n) (a+b) = sum (scalar a) (scalar b) := by
  ext i j
  by_cases h : i=j <;> simp [scalar, diagonal, sum, mAdd, h, Semiring.add_zero]

private theorem scalar_neg (a : R) :
    scalar (m := m) (n := n) (-a) = neg (scalar a) := by
  ext i j
  by_cases h : i=j <;> simp [scalar, diagonal, neg, mNeg, h, AddCommGroup.neg_zero]

private theorem scalar_prod (a b : R) :
    scalar (m := m) (n := n) (a*b) = prod (scalar a) (scalar b) := by
  ext i j
  simp only [scalar, prod, diagonal_mul_entry]
  by_cases h : i=j <;> simp [diagonal, h, Semiring.mul_zero]

instance : Ring (Square m n R) where
  add := sum
  mul := prod
  neg := neg
  sub A B := sum A (neg B)
  natCast := ⟨fun z => scalar (Nat.cast z)⟩
  ofNat z := ⟨scalar (OfNat.ofNat z)⟩
  nsmul := ⟨fun z A => prod (scalar (Nat.cast z)) A⟩
  npow := ⟨pow⟩
  intCast := ⟨fun z => scalar (Int.cast z)⟩
  zsmul := ⟨fun z A => prod (scalar (Int.cast z)) A⟩
  add_zero A := by
    ext i j
    change A.entry i j + (if i=j then 0 else 0) = A.entry i j
    rw [ite_self, Semiring.add_zero]
  add_comm A B := Square.ext fun i j => AddCommMonoid.add_comm _ _
  add_assoc A B C := Square.ext fun i j => AddCommMonoid.add_assoc _ _ _
  mul_assoc A B C := congrArg Square.mk (mMul_assoc A.entry B.entry C.entry)
  mul_one A := by
    ext i j
    exact (mul_diagonal_entry (fun _ => 1) A.entry i j).trans (Semiring.mul_one _)
  one_mul A := by
    ext i j
    exact (diagonal_mul_entry (fun _ => 1) A.entry i j).trans (Semiring.one_mul _)
  left_distrib A B C := by
    ext i j
    change (mMul A.entry (mAdd B.entry C.entry)) i j =
      mMul A.entry B.entry i j + mMul A.entry C.entry i j
    simp only [mMul, mAdd, Semiring.left_distrib, sumAdd]
  right_distrib A B C := congrArg Square.mk (add_mMul A.entry B.entry C.entry)
  mul_zero A := by
    ext i j
    change mMul A.entry (diagonal fun _ => (0 : R)) i j = if i=j then 0 else 0
    rw [mul_diagonal_entry, Semiring.mul_zero, ite_self]
  zero_mul A := by
    ext i j
    change mMul (diagonal fun _ => (0 : R)) A.entry i j = if i=j then 0 else 0
    rw [diagonal_mul_entry, Semiring.zero_mul, ite_self]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ z := by
    change scalar (OfNat.ofNat (α := R) (z+1)) = sum (scalar (OfNat.ofNat z)) (scalar 1)
    rw [Semiring.ofNat_succ, scalar_add]
  ofNat_eq_natCast z := congrArg scalar (Semiring.ofNat_eq_natCast (α := R) z)
  neg_add_cancel A := by
    ext i j
    change -A.entry i j+A.entry i j = if i=j then 0 else 0
    rw [Ring.neg_add_cancel, ite_self]
  sub_eq_add_neg _ _ := rfl
  neg_zsmul z A := by
    ext i j
    change mMul (diagonal fun _ => Int.cast (R := R) (-z)) A.entry i j =
      -(mMul (diagonal fun _ => Int.cast (R := R) z) A.entry i j)
    rw [diagonal_mul_entry, diagonal_mul_entry, Ring.intCast_neg, Ring.neg_mul]
  zsmul_natCast_eq_nsmul z A := by
    change prod (scalar (Int.cast (R := R) (z : Int))) A = prod (scalar (Nat.cast z)) A
    rw [Ring.intCast_natCast]
  intCast_ofNat z := congrArg scalar (Ring.intCast_ofNat (α := R) z)
  intCast_neg z := by
    change scalar (Int.cast (R := R) (-z)) = neg (scalar (Int.cast z))
    rw [Ring.intCast_neg, scalar_neg]

@[simp] theorem entry_add (A B : Square m n R) (i j : Fin (m+n)) :
    (A+B).entry i j = A.entry i j+B.entry i j := rfl

@[simp] theorem entry_neg (A : Square m n R) (i j : Fin (m+n)) :
    (-A).entry i j = -A.entry i j := rfl

@[simp] theorem entry_sub (A B : Square m n R) (i j : Fin (m+n)) :
    (A-B).entry i j = A.entry i j-B.entry i j := by
  change A.entry i j+ -B.entry i j = _
  rw [AddCommGroup.sub_eq_add_neg]

@[simp] theorem entry_mul (A B : Square m n R) (i j : Fin (m+n)) :
    (A*B).entry i j = mMul A.entry B.entry i j := rfl

@[simp] theorem entry_scalar (c : R) (i j : Fin (m+n)) :
    (scalar c).entry i j = if i=j then c else 0 := rfl

@[simp] theorem entry_one (i j : Fin (m+n)) :
    (1 : Square m n R).entry i j = if i=j then 1 else 0 := rfl

@[simp] theorem entry_zero (i j : Fin (m+n)) :
    (0 : Square m n R).entry i j = 0 := by
  change (if i=j then (0 : R) else 0) = 0
  rw [ite_self]

theorem scalar_left (c : R) (A : Square m n R) (i j : Fin (m+n)) :
    (scalar c * A).entry i j = c*A.entry i j :=
  diagonal_mul_entry (fun _ => c) A.entry i j

theorem scalar_right (c : R) (A : Square m n R) (i j : Fin (m+n)) :
    (A*scalar c).entry i j = A.entry i j*c :=
  mul_diagonal_entry (fun _ => c) A.entry i j

theorem scalar_central (c : R) (h : ∀ x : R, c*x=x*c) (A : Square m n R) :
    scalar c*A = A*scalar c := by
  ext i j
  rw [scalar_left, scalar_right, h]

theorem scalar_of_mul (a b : R) :
    scalar (m := m) (n := n) (a*b) = scalar a*scalar b := scalar_prod a b

theorem scalar_of_add (a b : R) :
    scalar (m := m) (n := n) (a+b) = scalar a+scalar b := scalar_add a b

theorem scalar_one : scalar (m := m) (n := n) (1 : R) = 1 := rfl

end OrdinaryMatrixRing

#print axioms OrdinaryMatrixRing.instRingSquare
#print axioms OrdinaryMatrixRing.scalar_central
