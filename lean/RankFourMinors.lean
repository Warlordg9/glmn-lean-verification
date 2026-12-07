import Lean

/-! Determinants of the gl(2|2) blocks after clearing column denominators.
The row data are computed in `verification/gl22_module.py`. -/
namespace RankFourMinors
open Lean.Grind

variable {K : Type} [CommRing K]

def det2 (a b c d : K) : K := a*d - b*c

def det3 (a b c d e f g h i : K) : K :=
  a * det2 e f h i - b * det2 d f g i + c * det2 d e g h

def det4 (a b c d e f g h i j k l m n o p : K) : K :=
  a * det3 f g h j k l n o p - b * det3 e g h i k l m o p +
  c * det3 e f h i j l m n p - d * det3 e f g i j k m n o

/-- Column denominators: a. -/
theorem degree2 (b : K) : 2 - 2 * b = -2 * (b - 1) := by
  grind

/-- Column denominators: 1, 1. -/
theorem degree3 (a b : K) :
    det2
    (-3) (-4 * a - 4)
    (-3) (-4 * b - 4) =
      -12 * (a - b) := by
  simp only [det2]
  grind

/-- Column denominators: a*b, a*b. -/
theorem degree4 (a b : K) :
    det2
    (0) (4 * a * b)
    (-8 * b ^ 2 + 16 * b - 8) (-8 * a * b + 4 * a + 4 * b ^ 2 + 4 * b - 4) =
      32 * a * b * (b - 1) ^ 2 := by
  simp only [det2]
  grind

/-- Column denominators: a*b, a*b. -/
theorem degree5 (a b : K) :
    det2
    (-6 * b ^ 2 + 6 * b) (-8 * b ^ 3 + 8 * b)
    (6 * a * b - 6 * a) (8 * a ^ 2 * b - 8 * a ^ 2 + 8 * a * b - 8 * a) =
      -48 * a * b * (a - b) * (b - 1) ^ 2 := by
  simp only [det2]
  grind

/-- Column denominators: a**2*b - a*b, a**2*b - a*b, a*b - b, a*b - b. -/
theorem degree6 (a b : K) :
    det4
    (0) (0) (-18 * a * b + 18 * b) (-12 * a ^ 2 * b - 12 * a * b ^ 2 - 12 * a * b + 12 * b ^ 2 + 24 * b)
    (0) (8 * a * b ^ 2 - 8 * a * b - 8 * b ^ 2 + 8 * b) (-18 * a * b + 18 * b) (-24 * a ^ 2 * b - 12 * a * b ^ 2 + 12 * a * b + 12 * b ^ 2 + 12 * b)
    (0) (-8 * a ^ 2 * b + 8 * a ^ 2 + 8 * a * b - 8 * a) (18 * a * b - 18 * b) (12 * a ^ 2 * b + 24 * a * b ^ 2 - 24 * b ^ 2 - 12 * b)
    (-48 * b ^ 3 + 144 * b ^ 2 - 144 * b + 48) (-24 * a * b ^ 2 + 48 * a * b - 24 * a + 24 * b ^ 3 - 24 * b ^ 2 - 24 * b + 24) (18 * a * b - 18 * a - 18 * b ^ 2 + 18) (24 * a ^ 2 * b - 24 * a ^ 2 - 24 * b ^ 3 + 24) =
      -82944 * b ^ 2 * (a - 1) ^ 3 * (a - b) * (b - 1) ^ 4 * (a + b - 1) := by
  simp only [det4, det3, det2]
  grind

/-- Column denominators: a**2*b - a*b, a**2*b - a*b. -/
theorem degree7 (a b : K) :
    det2
    (24 * b ^ 3 - 48 * b ^ 2 + 24 * b) (32 * b ^ 4 - 32 * b ^ 3 - 32 * b ^ 2 + 32 * b)
    (-24 * a ^ 2 * b + 24 * a ^ 2 + 24 * a * b - 24 * a) (-32 * a ^ 3 * b + 32 * a ^ 3 + 32 * a * b - 32 * a) =
      -768 * a * b * (a - 1) * (a - b) * (b - 1) ^ 3 := by
  simp only [det2]
  grind

/-- Column denominators: a**2*b - a*b, a**2*b - a*b. -/
theorem degree8 (a b : K) :
    det2
    (0) (-32 * a * b ^ 2 + 32 * a * b + 32 * b ^ 2 - 32 * b)
    (-384 * b ^ 3 + 1152 * b ^ 2 - 1152 * b + 384) (-192 * a * b ^ 2 + 384 * a * b - 192 * a + 192 * b ^ 3 - 192 * b ^ 2 - 192 * b + 192) =
      -12288 * b * (a - 1) * (b - 1) ^ 4 := by
  simp only [det2]
  grind

/-- Column denominators: a**2*b - a*b, a**2*b - a*b, a*b - b, a*b - b. -/
theorem degree6Alternative (a b : K) :
    det4
    (0) (0) (-18 * a * b + 18 * b) (-32 * a ^ 2 * b ^ 2 - 32 * a ^ 2 * b + 32 * b ^ 2 + 32 * b)
    (0) (8 * a * b ^ 2 - 8 * a * b - 8 * b ^ 2 + 8 * b) (-18 * a * b + 18 * b) (-32 * a ^ 3 * b - 32 * a ^ 2 * b ^ 2 + 32 * a * b + 32 * b ^ 2)
    (0) (-8 * a ^ 2 * b + 8 * a ^ 2 + 8 * a * b - 8 * a) (18 * a * b - 18 * b) (32 * a ^ 2 * b ^ 2 + 32 * a ^ 2 * b + 32 * a * b ^ 3 - 32 * a * b - 32 * b ^ 3 - 32 * b ^ 2)
    (-48 * b ^ 3 + 144 * b ^ 2 - 144 * b + 48) (-24 * a * b ^ 2 + 48 * a * b - 24 * a + 24 * b ^ 3 - 24 * b ^ 2 - 24 * b + 24) (18 * a * b - 18 * a - 18 * b ^ 2 + 18) (32 * a ^ 3 * b - 32 * a ^ 3 + 32 * a ^ 2 * b ^ 2 - 32 * a ^ 2 - 32 * a * b ^ 3 + 32 * a - 32 * b ^ 4 + 32) =
      -221184 * b ^ 2 * (a - 1) ^ 3 * (a - b) * (b - 1) ^ 4 * (a ^ 2 + a * b + b ^ 2 - 1) := by
  simp only [det4, det3, det2]
  grind

theorem cover {F : Type} [Field F] (a b : F) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    a + b - 1 ≠ 0 ∨ a*a + a*b + b*b - 1 ≠ 0 := by
  by_cases zero : a + b - 1 = 0
  · right
    intro eq0
    have factor : a*a + a*b + b*b - 1 = a * (a - 1) := by grind
    rw [factor] at eq0
    have inv := Field.mul_inv_cancel ha
    grind
  · exact Or.inl zero

end RankFourMinors

#print axioms RankFourMinors.degree2
#print axioms RankFourMinors.degree3
#print axioms RankFourMinors.degree4
#print axioms RankFourMinors.degree5
#print axioms RankFourMinors.degree6
#print axioms RankFourMinors.degree7
#print axioms RankFourMinors.degree8
#print axioms RankFourMinors.degree6Alternative
#print axioms RankFourMinors.cover
