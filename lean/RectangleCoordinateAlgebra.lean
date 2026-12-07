import DualNumbers

/-! Coordinate algebra R[X,Y]/(X²,Y²) as iterated dual numbers.
The four named monomials form a literal coordinate basis. The
evaluation theorem gives the universal property over commutative
test rings with two square-zero elements. -/

namespace RectangleCoordinateAlgebra
open Lean.Grind
open DualNumbers

abbrev Rectangle (R : Type) := Dual (Dual R)

variable {R : Type} [CommRing R]

def scalar (a : R) : Rectangle R := constant (constant a)
def x : Rectangle R := constant (infinitesimal 1)
def y : Rectangle R := infinitesimal (constant 1)

theorem scalar_zero : scalar (0 : R) = 0 := rfl
theorem scalar_one : scalar (1 : R) = 1 := rfl

theorem scalar_add (a b : R) : scalar (a + b) = scalar a + scalar b := by
  apply DualNumbers.extensional <;> apply DualNumbers.extensional <;>
    simp [scalar, constant, Semiring.add_zero]

theorem scalar_mul (a b : R) : scalar (a * b) = scalar a * scalar b := by
  apply DualNumbers.extensional <;> apply DualNumbers.extensional <;>
    simp [scalar, constant, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero]

theorem scalar_neg (a : R) : scalar (-a) = -scalar a := by
  apply DualNumbers.extensional <;> apply DualNumbers.extensional <;>
    simp [scalar, constant, AddCommGroup.neg_zero]

theorem scalar_sub (a b : R) : scalar (a - b) = scalar a - scalar b := by
  rw [Ring.sub_eq_add_neg, scalar_add, scalar_neg, ← Ring.sub_eq_add_neg]

theorem x_square_zero : x (R := R) * x = 0 := by
  apply DualNumbers.extensional <;> apply DualNumbers.extensional <;>
    simp [x, constant, infinitesimal, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero]

theorem y_square_zero : y (R := R) * y = 0 := DualNumbers.infinitesimal_square_zero _ _

abbrev Coordinates (R : Type) := R × R × R × R

def coordinates (z : Rectangle R) : Coordinates R :=
  (z.value.value, z.tangent.value, z.value.tangent, z.tangent.tangent)

def ofCoordinates (a : Coordinates R) : Rectangle R :=
  ⟨⟨a.1, a.2.2.1⟩, ⟨a.2.1, a.2.2.2⟩⟩

omit [CommRing R] in
theorem coordinates_roundtrip (a : Coordinates R) : coordinates (ofCoordinates a) = a := rfl

omit [CommRing R] in
theorem rectangle_roundtrip (z : Rectangle R) : ofCoordinates (coordinates z) = z := rfl

/-- Labels 0,1,2,3 stand for 1,Y,X,XY. -/
def basis (label : Nat) : Rectangle R :=
  match label with
  | 0 => 1
  | 1 => y
  | 2 => x
  | 3 => x * y
  | _ => 0

theorem coordinate_expansion (z : Rectangle R) :
    z = scalar z.value.value + scalar z.tangent.value * y +
      scalar z.value.tangent * x + scalar z.tangent.tangent * (x * y) := by
  apply DualNumbers.extensional <;> apply DualNumbers.extensional <;>
    simp [scalar, x, y, constant, infinitesimal, Semiring.mul_zero, Semiring.zero_mul,
      Semiring.add_zero, AddCommMonoid.zero_add, Semiring.mul_one]

/-- Product of two labels; overlap in either exponent kills the
monomial. When there is no overlap the two-bit addition is exact. -/
def multiplyLabels (a b : Nat) : Option Nat :=
  if a &&& b == 0 then some (a + b) else none

def interpretLabel : Option Nat → Rectangle R
  | none => 0
  | some i => basis i

theorem basis_product (a b : Nat) (ha : a < 4) (hb : b < 4) :
    basis (R := R) a * basis b = interpretLabel (multiplyLabels a b) := by
  have ca : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have cb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ca with rfl | rfl | rfl | rfl <;>
    rcases cb with rfl | rfl | rfl | rfl <;>
    (apply DualNumbers.extensional <;> apply DualNumbers.extensional <;>
      simp [basis, interpretLabel, multiplyLabels, x, y, constant, infinitesimal,
        Semiring.zero_mul, Semiring.mul_zero, Semiring.mul_one, Semiring.one_mul,
        Semiring.add_zero, AddCommMonoid.zero_add])

section Universal

variable {S : Type} [CommRing S]

structure CoefficientMap (R S : Type) [CommRing R] [CommRing S] where
  run : R → S
  zero : run 0 = 0
  one : run 1 = 1
  add : ∀ a b, run (a + b) = run a + run b
  mul : ∀ a b, run (a * b) = run a * run b

def evaluate (f : CoefficientMap R S) (u v : S) (a : Rectangle R) : S :=
  f.run a.value.value + f.run a.tangent.value * v +
    f.run a.value.tangent * u + f.run a.tangent.tangent * (u * v)

theorem evaluate_scalar (f : CoefficientMap R S) (u v : S) (a : R) :
    evaluate f u v (scalar a) = f.run a := by
  simp [evaluate, scalar, constant, f.zero, Semiring.zero_mul, Semiring.add_zero]

theorem evaluate_x (f : CoefficientMap R S) (u v : S) :
    evaluate f u v x = u := by
  simp [evaluate, x, constant, infinitesimal, f.zero, f.one, Semiring.zero_mul,
    Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul]

theorem evaluate_y (f : CoefficientMap R S) (u v : S) :
    evaluate f u v y = v := by
  simp [evaluate, y, constant, infinitesimal, f.zero, f.one, Semiring.zero_mul,
    Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul]

theorem evaluate_add (f : CoefficientMap R S) (u v : S) (a b : Rectangle R) :
    evaluate f u v (a + b) = evaluate f u v a + evaluate f u v b := by
  simp only [evaluate, DualNumbers.value_add, DualNumbers.tangent_add, f.add]
  grind only

theorem evaluate_mul (f : CoefficientMap R S) (u v : S) (uZero : u * u = 0)
    (vZero : v * v = 0) (a b : Rectangle R) :
    evaluate f u v (a * b) = evaluate f u v a * evaluate f u v b := by
  have valEq : (a * b).tangent.value =
      a.value.value * b.tangent.value + a.tangent.value * b.value.value := by
    rw [DualNumbers.tangent_mul, DualNumbers.value_add, DualNumbers.value_mul,
      DualNumbers.value_mul]
  have tanEq : (a * b).tangent.tangent =
      (a.value.value * b.tangent.tangent + a.value.tangent * b.tangent.value) +
      (a.tangent.value * b.value.tangent + a.tangent.tangent * b.value.value) := by
    rw [DualNumbers.tangent_mul, DualNumbers.tangent_add,
      DualNumbers.tangent_mul, DualNumbers.tangent_mul]
  unfold evaluate
  rw [valEq, tanEq]
  simp only [DualNumbers.value_mul, f.add, f.mul, DualNumbers.tangent_mul]
  grind only

/-- Multiplicative additive extensions with the specified values on R,
X and Y are unique. -/
theorem evaluate_unique (f : CoefficientMap R S) (u v : S) (g : Rectangle R → S)
    (add : ∀ a b, g (a + b) = g a + g b)
    (mul : ∀ a b, g (a * b) = g a * g b)
    (agreeScalars : ∀ a, g (scalar a) = f.run a)
    (agreeX : g x = u) (agreeY : g y = v) (a : Rectangle R) :
    g a = evaluate f u v a := by
  have h := congrArg g (coordinate_expansion a)
  simpa only [add, mul, agreeScalars, agreeX, agreeY, evaluate] using h

end Universal
end RectangleCoordinateAlgebra

#print axioms RectangleCoordinateAlgebra.coordinate_expansion
#print axioms RectangleCoordinateAlgebra.basis_product
#print axioms RectangleCoordinateAlgebra.evaluate_mul
#print axioms RectangleCoordinateAlgebra.evaluate_unique
