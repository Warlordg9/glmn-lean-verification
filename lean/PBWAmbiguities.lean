import Lean

/-! Signed cubic expressions arising in the adjacent-swap presentation
of the universal enveloping algebra. The theorem on distinct letters
identifies the difference of the two reorderings with the three nested
bracket discrepancies. This is the local overlap calculation used in
the PBW argument. It does not construct a global rewriting normal form. -/

namespace PBWAmbiguities
open Lean.Grind

variable {R : Type} [Ring R]

def signed (p : Bool) (x : R) : R := if p then -x else x

def leftReorder (p q r : Bool) (x y z bxy bxz byz : R) : R :=
  signed (xor (xor (p && q) (p && r)) (q && r)) (z * y * x) +
    signed (xor (p && q) (p && r)) (byz * x) +
    signed (p && q) (y * bxz) + bxy * z

def rightReorder (p q r : Bool) (x y z bxy bxz byz : R) : R :=
  signed (xor (xor (p && q) (p && r)) (q && r)) (z * y * x) +
    signed (xor (q && r) (p && r)) (z * bxy) +
    signed (q && r) (bxz * y) + x * byz

def superComm (p q : Bool) (x y : R) : R :=
  x * y - signed (p && q) (y * x)

theorem triple_difference (p q r : Bool) (x y z bxy bxz byz : R) :
    leftReorder p q r x y z bxy bxz byz - rightReorder p q r x y z bxy bxz byz =
      superComm (xor p q) r bxy z - superComm p (xor q r) x byz +
        signed (p && q) (superComm q (xor p r) y bxz) := by
  cases p <;> cases q <;> cases r <;>
    simp [leftReorder, rightReorder, superComm, signed] <;> grind

/-- In the distinct-letter overlap the remaining degree-two pairs can
be reduced using the short relations, leaving the graded Jacobi sum. -/
theorem triple_from_short_relations (p q r : Bool) (x y z bxy bxz byz l m n : R)
    (first : superComm (xor p q) r bxy z = l)
    (second : superComm p (xor q r) x byz = m)
    (third : superComm q (xor p r) y bxz = n)
    (jacobi : m = l + signed (p && q) n) :
    leftReorder p q r x y z bxy bxz byz = rightReorder p q r x y z bxy bxz byz := by
  have h := triple_difference p q r x y z bxy bxz byz
  rw [first, second, third, jacobi] at h
  grind

/-- In the overlap `x x y`, where the odd letter `x` squares to zero,
the path swapping the last pair leaves `[x,[x,y]]` after deleting the
square. The nested commutator vanishes for a square-zero letter. -/
theorem left_repeat_identity (q : Bool) (x y : R) :
    x * superComm true q x y + signed q (superComm true q x y * x) =
      x * x * y - y * (x * x) := by
  cases q <;> simp [superComm, signed] <;> grind

theorem left_repeat_resolves (q : Bool) (x y : R) (squareZero : x*x = 0) :
    x * superComm true q x y + signed q (superComm true q x y * x) = 0 := by
  rw [left_repeat_identity, squareZero]
  grind

/-- The mirror expression for the overlap `x y y`. -/
theorem right_repeat_identity (p : Bool) (x y : R) :
    superComm p true x y * y + signed p (y * superComm p true x y) =
      x * (y * y) - y * y * x := by
  cases p <;> simp [superComm, signed] <;> grind

theorem right_repeat_resolves (p : Bool) (x y : R) (squareZero : y*y = 0) :
    superComm p true x y * y + signed p (y * superComm p true x y) = 0 := by
  rw [right_repeat_identity, squareZero]
  grind

end PBWAmbiguities

#print axioms PBWAmbiguities.triple_difference
#print axioms PBWAmbiguities.triple_from_short_relations
#print axioms PBWAmbiguities.left_repeat_resolves
#print axioms PBWAmbiguities.right_repeat_resolves
