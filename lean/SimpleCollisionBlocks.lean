import Lean

/-!
Coordinate commutants at a simple collision. The rank-two block is
the regular action of R[u]/(u²-s). On all other blocks the action is
scalar. Diagonal markers separating the blocks eliminate every
off-block matrix entry, over an arbitrary commutative base ring.
-/
namespace SimpleCollisionBlocks
open Lean.Grind

variable {R : Type} [CommRing R]

structure Matrix2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

namespace Matrix2

omit [CommRing R] in
theorem extensional {M N : Matrix2 R}
    (a : M.a = N.a) (b : M.b = N.b) (c : M.c = N.c) (d : M.d = N.d) : M = N := by
  cases M
  cases N
  cases a
  cases b
  cases c
  cases d
  rfl

def comp (X Y : Matrix2 R) : Matrix2 R :=
  ⟨X.a*Y.a+X.b*Y.c,X.a*Y.b+X.b*Y.d,X.c*Y.a+X.d*Y.c,X.c*Y.b+X.d*Y.d⟩

def generator (s : R) : Matrix2 R := ⟨0,s,1,0⟩

def multiplication (s : R) (u : R × R) : Matrix2 R :=
  ⟨u.1,s*u.2,u.2,u.1⟩

def coefficients (X : Matrix2 R) : R × R := (X.a,X.c)

theorem coefficients_multiplication (s : R) (u : R × R) :
    coefficients (multiplication s u) = u := by cases u; rfl

def quadraticProduct (s : R) (x y : R × R) : R × R :=
  (x.1*y.1+s*x.2*y.2,x.2*y.1+x.1*y.2)

theorem multiplication_product (s : R) (x y : R × R) :
    comp (multiplication s x) (multiplication s y) =
      multiplication s (quadraticProduct s x y) := by
  apply extensional <;> simp only [comp,multiplication,quadraticProduct] <;> grind

/-- A rank-two block commuting with the generator is multiplication by
a unique element. No regularity of the ramification parameter is needed. -/
theorem commutes_generator_iff (s : R) (X : Matrix2 R) :
    comp (generator s) X = comp X (generator s) ↔
      X = multiplication s (coefficients X) := by
  constructor
  · intro eq
    have top := congrArg Matrix2.a eq
    have bottom := congrArg Matrix2.c eq
    simp only [comp,generator,Semiring.zero_mul,Semiring.one_mul,Semiring.mul_zero,
      Semiring.mul_one,AddCommMonoid.zero_add,AddCommMonoid.add_zero] at top bottom
    exact extensional rfl top.symm rfl bottom.symm
  · intro eq
    rw [eq]
    apply extensional <;> simp only [comp,generator,multiplication,coefficients,
      Semiring.mul_zero,Semiring.mul_one,
      AddCommMonoid.zero_add,AddCommMonoid.add_zero,CommSemiring.mul_comm]

def trace (X : Matrix2 R) : R := X.a+X.d
def determinant (X : Matrix2 R) : R := X.a*X.d-X.b*X.c

/-- The trace pairing in the basis 1,u has discriminant 4s. -/
theorem quadratic_trace_discriminant (s : R) :
    let one := multiplication s (1,0)
    let u := multiplication s (0,1)
    determinant ⟨trace (comp one one),trace (comp one u),
      trace (comp u one),trace (comp u u)⟩ = (1+1)*(1+1)*s := by
  simp only [trace,determinant,comp,multiplication,Semiring.zero_mul,Semiring.one_mul,
    Semiring.mul_zero,Semiring.mul_one,AddCommMonoid.zero_add,AddCommMonoid.add_zero]
  grind

end Matrix2

section Separated

variable {A B L : Type}

abbrev Place (A B : Type) := Sum A (B × Bool)
abbrev Entries (R A B : Type) := Place A B → Place A B → R

def block : Place A B → Sum A B
  | .inl a => .inl a
  | .inr (b,_) => .inr b

def marker (marks : L → Sum A B → Bool) (k : L) (x : Place A B) : R :=
  if marks k (block x) then 1 else 0

def CommutesMarkers (marks : L → Sum A B → Bool) (X : Entries R A B) : Prop :=
  ∀ k x y, marker marks k x * X x y = X x y * marker marks k y

def quadrant (X : Entries R A B) (b : B) : Matrix2 R :=
  ⟨X (.inr (b,false)) (.inr (b,false)),X (.inr (b,false)) (.inr (b,true)),
   X (.inr (b,true)) (.inr (b,false)),X (.inr (b,true)) (.inr (b,true))⟩

def CommutesCollision (s : R) (X : Entries R A B) : Prop :=
  ∀ b : B, Matrix2.comp (Matrix2.generator s) (quadrant X b) =
    Matrix2.comp (quadrant X b) (Matrix2.generator s)

theorem zero_off_block {marks : L → Sum A B → Bool} {X : Entries R A B}
    (separates : ∀ i j : Sum A B, i ≠ j → ∃ k, marks k i ≠ marks k j)
    (commutes : CommutesMarkers marks X) {x y : Place A B} (different : block x ≠ block y) :
    X x y = 0 := by
  obtain ⟨k,diff⟩ := separates _ _ different
  have eq := commutes k x y
  cases hx : marks k (block x) <;> cases hy : marks k (block y)
  · exact False.elim (diff (hx.trans hy.symm))
  · simpa only [marker,hx,hy,Bool.false_eq_true,ite_true,ite_false,
      Semiring.zero_mul,Semiring.mul_one] using eq.symm
  · simpa only [marker,hx,hy,Bool.false_eq_true,ite_true,ite_false,
      Semiring.one_mul,Semiring.mul_zero] using eq
  · exact False.elim (diff (hx.trans hy.symm))

variable [DecidableEq A] [DecidableEq B]

def matrix2Entry (M : Matrix2 R) : Bool → Bool → R
  | false,false => M.a
  | false,true => M.b
  | true,false => M.c
  | true,true => M.d

/-- The formal product over choices of the other points. The indices
A and B refer to fixed subsets and to ramified pairs respectively. -/
def normal (s : R) (single : A → R) (pair : B → R × R) : Entries R A B
  | .inl a₁,.inl a₂ => if a₁ = a₂ then single a₁ else 0
  | .inr (b₁,i),.inr (b₂,j) =>
      if b₁ = b₂ then matrix2Entry (Matrix2.multiplication s (pair b₁)) i j else 0
  | _,_ => 0

def singleCoefficients (X : Entries R A B) (a : A) : R := X (.inl a) (.inl a)

def pairCoefficients (X : Entries R A B) (b : B) : R × R :=
  Matrix2.coefficients (quadrant X b)

theorem normal_single (s : R) (single : A → R) (pair : B → R × R) :
    singleCoefficients (normal s single pair) = single := by
  funext a
  simp [singleCoefficients,normal]

theorem quadrant_normal (s : R) (single : A → R) (pair : B → R × R) (b : B) :
    quadrant (normal s single pair) b = Matrix2.multiplication s (pair b) := by
  apply Matrix2.extensional <;> simp [quadrant,normal,matrix2Entry]

theorem normal_pair (s : R) (single : A → R) (pair : B → R × R) :
    pairCoefficients (normal s single pair) = pair := by
  funext b
  rw [pairCoefficients,quadrant_normal,Matrix2.coefficients_multiplication]

private theorem normal_zero_off (s : R) (single : A → R) (pair : B → R × R) (x y : Place A B)
    (different : block x ≠ block y) : normal s single pair x y = 0 := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have ne : a ≠ b := fun h => different (congrArg Sum.inl h)
      simp [normal,ne]
    | inr b => rfl
  | inr p =>
    cases y with
    | inl a => rfl
    | inr q =>
      have ne : p.1 ≠ q.1 := fun h => different (congrArg Sum.inr h)
      simp [normal,ne]

theorem normal_commutes_markers (s : R) (single : A → R) (pair : B → R × R)
    (marks : L → Sum A B → Bool) : CommutesMarkers marks (normal s single pair) := by
  intro k x y
  by_cases same : block x = block y
  · have eq : marker (R := R) marks k x = marker marks k y := by unfold marker; rw [same]
    rw [eq,CommSemiring.mul_comm]
  · rw [normal_zero_off s single pair x y same,Semiring.mul_zero,Semiring.zero_mul]

theorem normal_commutes_collision (s : R) (single : A → R) (pair : B → R × R) :
    CommutesCollision s (normal s single pair) := by
  intro b
  rw [quadrant_normal]
  exact (Matrix2.commutes_generator_iff _ _).2 (by rw [Matrix2.coefficients_multiplication])

/-- The commutant is exactly the product of scalar and quadratic
blocks, with the parameters recovered from their first columns. -/
theorem commutant_iff_normal (s : R) (marks : L → Sum A B → Bool) (X : Entries R A B)
    (separates : ∀ i j : Sum A B, i ≠ j → ∃ k, marks k i ≠ marks k j) :
    CommutesMarkers marks X ∧ CommutesCollision s X ↔
      X = normal s (singleCoefficients X) (pairCoefficients X) := by
  constructor
  · intro h
    funext x y
    by_cases same : block x = block y
    · cases x with
      | inl a =>
        cases y with
        | inl b =>
          have eq : a = b := Sum.inl.inj same
          subst b
          simp [normal,singleCoefficients]
        | inr b => contradiction
      | inr x =>
        obtain ⟨b,i⟩ := x
        cases y with
        | inl a => contradiction
        | inr y =>
          obtain ⟨b',j⟩ := y
          have eq : b = b' := Sum.inr.inj same
          subst b'
          have q := (Matrix2.commutes_generator_iff s (quadrant X b)).1 (h.2 b)
          have coord := congrArg (fun M => matrix2Entry M i j) q
          cases i <;> cases j <;> simpa [normal,quadrant,matrix2Entry,pairCoefficients] using coord
    · rw [zero_off_block separates h.1 same,normal_zero_off _ _ _ _ _ same]
  · intro h
    rw [h]
    exact ⟨normal_commutes_markers _ _ _ _,normal_commutes_collision _ _ _⟩

theorem unique_normal (s : R) {single single' : A → R} {pair pair' : B → R × R}
    (eq : normal s single pair = normal s single' pair') :
    single = single' ∧ pair = pair' := by
  constructor
  · simpa only [normal_single] using congrArg singleCoefficients eq
  · simpa only [normal_pair] using congrArg pairCoefficients eq

end Separated

end SimpleCollisionBlocks

#print axioms SimpleCollisionBlocks.Matrix2.commutes_generator_iff
#print axioms SimpleCollisionBlocks.Matrix2.quadratic_trace_discriminant
#print axioms SimpleCollisionBlocks.commutant_iff_normal
#print axioms SimpleCollisionBlocks.unique_normal
