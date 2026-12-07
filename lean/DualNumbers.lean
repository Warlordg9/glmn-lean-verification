import Lean

/-! The two-term algebra used for formal first derivatives. -/
namespace DualNumbers
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

structure Dual (R : Type) where
  value : R
  tangent : R

variable {R : Type} [CommRing R]

def constant (x : R) : Dual R := ⟨x, 0⟩
def infinitesimal (x : R) : Dual R := ⟨0, x⟩

private def plus (x y : Dual R) : Dual R :=
  ⟨x.value + y.value, x.tangent + y.tangent⟩

private def times (x y : Dual R) : Dual R :=
  ⟨x.value * y.value, x.value * y.tangent + x.tangent * y.value⟩

private def negative (x : Dual R) : Dual R := ⟨-x.value, -x.tangent⟩

private def power (x : Dual R) : Nat → Dual R
  | 0 => constant 1
  | n+1 => times (power x n) x

omit [CommRing R] in
theorem extensional {a b : Dual R}
    (value : a.value = b.value) (tangent : a.tangent = b.tangent) : a = b := by
  cases a
  cases b
  cases value
  cases tangent
  rfl

instance : CommRing (Dual R) where
  add := plus
  mul := times
  neg := negative
  sub x y := plus x (negative y)
  natCast := ⟨fun n => constant (Nat.cast n)⟩
  ofNat n := ⟨constant (OfNat.ofNat n)⟩
  intCast := ⟨fun i => constant (Int.cast i)⟩
  nsmul := ⟨fun n x => times (constant (Nat.cast n)) x⟩
  zsmul := ⟨fun i x => times (constant (Int.cast i)) x⟩
  npow := ⟨power⟩
  add_zero := by
    intro x
    change plus x (constant 0) = x
    apply extensional <;> simp [plus, constant, AddCommMonoid.add_zero]
  add_comm := by
    intro x y
    change plus x y = plus y x
    apply extensional <;> simp [plus, AddCommMonoid.add_comm]
  add_assoc := by
    intro x y z
    change plus (plus x y) z = plus x (plus y z)
    apply extensional <;> simp [plus, AddCommMonoid.add_assoc]
  mul_assoc := by
    intro x y z
    change times (times x y) z = times x (times y z)
    apply extensional <;> simp only [times] <;> grind only
  mul_comm := by
    intro x y
    change times x y = times y x
    apply extensional <;> simp only [times] <;> grind only
  mul_one := by
    intro x
    change times x (constant 1) = x
    apply extensional <;> simp [times, constant, Semiring.mul_zero,
      Semiring.mul_one, AddCommMonoid.zero_add]
  one_mul := by
    intro x
    change times (constant 1) x = x
    apply extensional <;> simp [times, constant, Semiring.zero_mul,
      Semiring.one_mul, AddCommMonoid.add_zero]
  zero_mul := by
    intro x
    change times (constant 0) x = constant 0
    apply extensional <;> simp [times, constant, Semiring.zero_mul,
      AddCommMonoid.zero_add]
  mul_zero := by
    intro x
    change times x (constant 0) = constant 0
    apply extensional <;> simp [times, constant, Semiring.mul_zero,
      AddCommMonoid.zero_add]
  left_distrib := by
    intro x y z
    change times x (plus y z) = plus (times x y) (times x z)
    apply extensional <;> simp only [plus, times] <;> grind only
  right_distrib := by
    intro x y z
    change times (plus x y) z = plus (times x z) (times y z)
    apply extensional <;> simp only [plus, times] <;> grind only
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := by
    intro n; apply extensional
    · exact Semiring.ofNat_succ n
    · exact (AddCommMonoid.add_zero (0 : R)).symm
  ofNat_eq_natCast := fun n => congrArg constant (Semiring.ofNat_eq_natCast n)
  neg_add_cancel := by
    intro x
    change plus (negative x) x = constant 0
    apply extensional <;> simp [negative, plus, constant, Ring.neg_add_cancel]
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := by
    intro i x
    change times (constant (Int.cast (-i))) x = negative (times (constant (Int.cast i)) x)
    apply extensional <;>
      simp [times, constant, negative, Ring.intCast_neg, Ring.neg_mul, Semiring.zero_mul,
        AddCommMonoid.add_zero]
  zsmul_natCast_eq_nsmul := by
    intro n x
    change times (constant (Int.cast (R := R) (Int.ofNat n))) x = times (constant (Nat.cast n)) x
    exact congrArg (fun c : R => times (constant c) x)
      ((Ring.intCast_ofNat (α := R) n).trans (Semiring.ofNat_eq_natCast n))
  intCast_ofNat := fun n => congrArg constant (Ring.intCast_ofNat n)
  intCast_neg := by
    intro i; apply extensional
    · exact Ring.intCast_neg i
    · exact AddCommGroup.neg_zero.symm

@[simp] theorem value_zero : (0 : Dual R).value = 0 := rfl
@[simp] theorem tangent_zero : (0 : Dual R).tangent = 0 := rfl
@[simp] theorem value_one : (1 : Dual R).value = 1 := rfl
@[simp] theorem tangent_one : (1 : Dual R).tangent = 0 := rfl
@[simp] theorem value_add (a b : Dual R) : (a+b).value = a.value+b.value := rfl
@[simp] theorem tangent_add (a b : Dual R) : (a+b).tangent = a.tangent+b.tangent := rfl
@[simp] theorem value_mul (a b : Dual R) : (a*b).value = a.value*b.value := rfl
@[simp] theorem tangent_mul (a b : Dual R) :
    (a*b).tangent = a.value*b.tangent+a.tangent*b.value := rfl
@[simp] theorem value_sub (a b : Dual R) : (a-b).value = a.value-b.value :=
  (Ring.sub_eq_add_neg _ _).symm
@[simp] theorem tangent_sub (a b : Dual R) : (a-b).tangent = a.tangent-b.tangent :=
  (Ring.sub_eq_add_neg _ _).symm
@[simp] theorem value_neg (a : Dual R) : (-a).value = -a.value := rfl
@[simp] theorem tangent_neg (a : Dual R) : (-a).tangent = -a.tangent := rfl

theorem constant_pow (x : R) (n : Nat) : (constant x)^n = constant (x^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | succ n ih =>
    rw [Semiring.pow_succ, ih, Semiring.pow_succ]
    apply extensional
    · rfl
    · change x^n * 0 + 0*x = 0
      simp [Semiring.mul_zero, Semiring.zero_mul, AddCommMonoid.zero_add]

theorem infinitesimal_square_zero (a b : R) : infinitesimal a * infinitesimal b = 0 := by
  change times (infinitesimal a) (infinitesimal b) = constant 0
  apply extensional <;>
    simp [times, constant, infinitesimal, Semiring.zero_mul, Semiring.mul_zero, AddCommMonoid.zero_add]

theorem value_list_sum (l : List (Dual R)) : l.sum.value = (l.map Dual.value).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.sum_cons, value_add, ih, List.map_cons]

theorem tangent_list_sum (l : List (Dual R)) : l.sum.tangent = (l.map Dual.tangent).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.sum_cons, tangent_add, ih, List.map_cons]

end DualNumbers

#print axioms DualNumbers.infinitesimal_square_zero
