import DegenerateFiber

/-! A rank-six finite-free algebra across the rectangular collision.
For parameter `s` invertible its coordinates are functions on the six
unordered pairs of points of `{0,s}²`. The origin retains all six
module coordinates and has a nonzero nilpotent ideal. -/
namespace RectangularSubsetCover
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

structure Cover (R : Type) (s : R) where
  unit : R
  x : R
  y : R
  z : R
  xx : R
  yy : R

variable {R : Type} [CommRing R] {s : R}

def scalar (r : R) : Cover R s := ⟨r,0,0,0,0,0⟩

omit [CommRing R] in
@[ext] theorem extensional {a b : Cover R s} (h₀ : a.unit = b.unit) (hx : a.x = b.x)
    (hy : a.y = b.y) (hz : a.z = b.z) (hxx : a.xx = b.xx) (hyy : a.yy = b.yy) : a = b := by
  cases a; cases b; cases h₀; cases hx; cases hy; cases hz; cases hxx; cases hyy; rfl

private def plus (a b : Cover R s) : Cover R s :=
  ⟨a.unit+b.unit,a.x+b.x,a.y+b.y,a.z+b.z,a.xx+b.xx,a.yy+b.yy⟩
private def neg (a : Cover R s) : Cover R s :=
  ⟨-a.unit,-a.x,-a.y,-a.z,-a.xx,-a.yy⟩
private def mixed (a b : Cover R s) (f g : Cover R s → R) : R := f a * g b + g a * f b

/-- Products in a homogeneous basis with degrees `0,1,1,2,2,2`.
The six basis polynomials on pairs are `1, Σx, Σy, Σxy, x₁x₂, y₁y₂`. -/
private def times (a b : Cover R s) : Cover R s :=
  let xy := mixed a b Cover.x Cover.y
  let xz := mixed a b Cover.x Cover.z
  let yz := mixed a b Cover.y Cover.z
  let two := (1 + 1 : R)
  ⟨a.unit*b.unit - s*s*xy,
   mixed a b Cover.unit Cover.x + s*(a.x*b.x+xy),
   mixed a b Cover.unit Cover.y + s*(a.y*b.y+xy),
   mixed a b Cover.unit Cover.z + s*(xz+yz) + s*s*a.z*b.z,
   mixed a b Cover.unit Cover.xx + two*a.x*b.x +
     s*(xz+two*mixed a b Cover.x Cover.xx+mixed a b Cover.y Cover.xx) +
     s*s*(mixed a b Cover.z Cover.xx+a.xx*b.xx),
   mixed a b Cover.unit Cover.yy + two*a.y*b.y +
     s*(yz+mixed a b Cover.x Cover.yy+two*mixed a b Cover.y Cover.yy) +
     s*s*(mixed a b Cover.z Cover.yy+a.yy*b.yy)⟩

private def power (a : Cover R s) : Nat → Cover R s
  | 0 => scalar 1
  | n+1 => times (power a n) a

private theorem scalar_times (r : R) (a : Cover R s) :
    times (scalar r) a = ⟨r*a.unit,r*a.x,r*a.y,r*a.z,r*a.xx,r*a.yy⟩ := by
  ext <;> simp only [times,mixed,scalar] <;> grind

set_option maxHeartbeats 9000000 in
private theorem times_assoc (a b c : Cover R s) :
    times (times a b) c = times a (times b c) := by
  ext <;> simp only [times,mixed] <;> grind only

instance : CommRing (Cover R s) where
  add := plus
  mul := times
  neg := neg
  sub a b := plus a (neg b)
  natCast := ⟨fun n => scalar (Nat.cast n)⟩
  ofNat n := ⟨scalar (OfNat.ofNat n)⟩
  intCast := ⟨fun i => scalar (Int.cast i)⟩
  nsmul := ⟨fun n a => times (scalar (Nat.cast n)) a⟩
  zsmul := ⟨fun i a => times (scalar (Int.cast i)) a⟩
  npow := ⟨power⟩
  add_zero a := by
    change plus a (scalar 0) = a
    ext <;> simp only [plus,scalar,Semiring.add_zero]
  add_comm a b := by
    change plus a b = plus b a
    ext <;> simp only [plus,Semiring.add_comm]
  add_assoc a b c := by
    change plus (plus a b) c = plus a (plus b c)
    ext <;> simp only [plus,AddCommMonoid.add_assoc]
  mul_assoc := times_assoc
  mul_comm a b := by
    change times a b = times b a
    ext <;> simp only [times,mixed] <;> grind only
  mul_one a := by
    change times a (scalar 1) = a
    ext <;> simp only [times,mixed,scalar] <;> grind
  one_mul a := by
    change times (scalar 1) a = a
    rw [scalar_times]
    ext <;> simp only [Semiring.one_mul]
  zero_mul a := by
    change times (scalar 0) a = scalar 0
    rw [scalar_times]
    ext <;> simp only [scalar,Semiring.zero_mul]
  mul_zero a := by
    change times a (scalar 0) = scalar 0
    ext <;> simp only [times,mixed,scalar] <;> grind
  left_distrib a b c := by
    change times a (plus b c) = plus (times a b) (times a c)
    ext <;> simp only [plus,times,mixed] <;> grind only
  right_distrib a b c := by
    change times (plus a b) c = plus (times a c) (times b c)
    ext <;> simp only [plus,times,mixed] <;> grind only
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change scalar (OfNat.ofNat (α := R) (n+1)) = plus (scalar (OfNat.ofNat n)) (scalar 1)
    ext
    · exact Semiring.ofNat_succ n
    all_goals exact (AddCommMonoid.add_zero (0 : R)).symm
  ofNat_eq_natCast n := congrArg scalar (Semiring.ofNat_eq_natCast (α := R) n)
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := by
    change plus (neg a) a = scalar 0
    ext <;> simp only [plus,neg,scalar,Ring.neg_add_cancel]
  sub_eq_add_neg _ _ := rfl
  neg_zsmul a b := by
    change times (scalar (Int.cast (-a))) b = neg (times (scalar (Int.cast a)) b)
    rw [Ring.intCast_neg,scalar_times,scalar_times]
    ext <;> simp only [neg,Ring.neg_mul]
  zsmul_natCast_eq_nsmul n a :=
    congrArg (fun r : R => times (scalar r) a)
      ((Ring.intCast_ofNat (α := R) n).trans (Semiring.ofNat_eq_natCast n))
  intCast_ofNat n := congrArg scalar (Ring.intCast_ofNat (α := R) n)
  intCast_neg i := by
    change scalar (Int.cast (-i)) = neg (scalar (Int.cast i))
    rw [Ring.intCast_neg]
    ext <;> simp only [scalar,neg,AddCommGroup.neg_zero]

/-- Read the six basis coordinates. -/
def coordinates (a : Cover R s) : Fin 6 → R := fun i => match i.val with
  | 0 => a.unit | 1 => a.x | 2 => a.y | 3 => a.z | 4 => a.xx | _ => a.yy

def ofCoordinates (a : Fin 6 → R) : Cover R s := ⟨a 0,a 1,a 2,a 3,a 4,a 5⟩

private theorem cases6 (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

omit [CommRing R] in
theorem coordinates_roundtrip (a : Fin 6 → R) : coordinates (ofCoordinates (s := s) a) = a := by
  funext i
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [CommRing R] in
theorem cover_roundtrip (a : Cover R s) : ofCoordinates (coordinates a) = a := rfl

theorem coordinates_add (a b : Cover R s) : coordinates (a+b) = fun i => coordinates a i+coordinates b i := by
  funext i
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem coordinates_scale (r : R) (a : Cover R s) :
    coordinates (scalar r*a) = fun i => r*coordinates a i := by
  change coordinates (times (scalar r) a) = _
  rw [scalar_times]
  funext i
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Labels are the unordered pairs of the four rectangle vertices,
in the same order as the exterior-basis calculation. -/
def evaluate (a : Cover R s) (i : Fin 6) : R :=
  if i = 0 then a.unit+s*a.x
  else if i = 1 then a.unit+s*a.y
  else if i = 2 then a.unit+s*a.x+s*a.y+s*s*a.z
  else if i = 3 then a.unit+s*a.x+s*a.y
  else if i = 4 then a.unit+s*(a.x+a.x)+s*a.y+s*s*(a.z+a.xx)
  else a.unit+s*a.x+s*(a.y+a.y)+s*s*(a.z+a.yy)

def fromValues (inv : R) (a : Fin 6 → R) : Cover R s :=
  ⟨a 0+a 1-a 3, inv*(a 3-a 1), inv*(a 3-a 0), inv*inv*(a 2-a 3),
   inv*inv*(a 1-a 2-a 3+a 4), inv*inv*(a 0-a 2-a 3+a 5)⟩

theorem evaluate_add (a b : Cover R s) : evaluate (a+b) = fun i => evaluate a i+evaluate b i := by
  funext i
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    change evaluate (plus a b) _ = _ <;> simp (config := {decide := true}) [evaluate,plus] <;> grind only

theorem evaluate_mul (a b : Cover R s) : evaluate (a*b) = fun i => evaluate a i*evaluate b i := by
  funext i
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    change evaluate (times a b) _ = _ <;> simp (config := {decide := true}) [evaluate,times,mixed] <;> grind only

/-- After inverting the separation parameter, evaluation at the six
pairs of distinct vertices is bijective. -/
theorem cover_over_distinct_pairs (inv : R) (unit : inv*s = 1) :
    Function.Injective (evaluate (R := R) (s := s)) ∧
      Function.Surjective (evaluate (R := R) (s := s)) := by
  constructor
  · intro a b eq
    have reconstitute (v : Cover R s) : fromValues inv (evaluate v) = v := by
      ext <;> simp (config := {decide := true}) [fromValues,evaluate] <;> grind
    exact (reconstitute a).symm.trans ((congrArg (fromValues inv) eq).trans (reconstitute b))
  · intro a
    refine ⟨fromValues inv a, ?_⟩
    funext i
    rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [evaluate,fromValues] <;> grind

/-- At the collision point the six-dimensional cover is nonreduced.
The third power of any element of the augmentation ideal vanishes. -/
theorem collided_nilpotent (a : Cover R 0) (h : a.unit = 0) : (a*a)*a = 0 := by
  change times (times a a) a = scalar 0
  ext <;> simp only [times,mixed,scalar,h] <;> grind

def collisionWitness : Cover R 0 := ⟨0,1,0,0,0,0⟩

theorem collision_witness_ne_zero (one_ne_zero : (1 : R) ≠ 0) :
    collisionWitness (R := R) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Cover.x h)

/-- The basis is the second exterior power of 1,x,y,xy, with products
reduced by x²=sx and y²=sy. -/
def asMatrix (a : Cover R s) : DegenerateFiber.Mat R := fun i j =>
  if i = j then evaluate a i
  else if i = 2 ∧ j = 0 then a.y+s*a.z
  else if i = 2 ∧ j = 1 then a.x+s*a.z
  else if i = 3 ∧ j = 0 then -a.y
  else if i = 3 ∧ j = 1 then a.x
  else if i = 4 ∧ j = 0 then -a.z
  else if i = 4 ∧ j = 1 then a.xx
  else if i = 4 ∧ j = 2 then a.x+s*a.xx
  else if i = 4 ∧ j = 3 then a.x+s*a.xx+s*a.z
  else if i = 5 ∧ j = 0 then a.yy
  else if i = 5 ∧ j = 1 then -a.z
  else if i = 5 ∧ j = 2 then a.y+s*a.yy
  else if i = 5 ∧ j = 3 then -(a.y+s*a.yy+s*a.z)
  else 0

def readMatrix (M : DegenerateFiber.Mat R) : Cover R s :=
  ⟨M 0 0-s*M 3 1,M 3 1,-M 3 0,-M 4 0,M 4 1,M 5 0⟩

theorem read_asMatrix (a : Cover R s) : readMatrix (asMatrix a) = a := by
  ext <;> simp (config := {decide := true}) [readMatrix,asMatrix,evaluate] <;> grind

theorem asMatrix_injective : Function.Injective (asMatrix (R := R) (s := s)) := by
  intro a b eq
  rw [← read_asMatrix a,← read_asMatrix b,eq]

macro "cover_cases6" i:ident : tactic =>
  `(tactic| rcases cases6 $i with eq | eq | eq | eq | eq | eq <;> subst $i)

set_option maxHeartbeats 16000000 in
/-- The family acts faithfully on the second exterior power. -/
theorem asMatrix_mul (a b : Cover R s) : asMatrix (a*b) = DegenerateFiber.mul (asMatrix a) (asMatrix b) := by
  funext i j
  change asMatrix (times a b) i j = _
  cover_cases6 i <;> cover_cases6 j
  all_goals simp (config := {decide := true}) [asMatrix,evaluate,times,mixed,DegenerateFiber.mul,
    Semiring.mul_zero,Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.add_zero]
  all_goals grind only

/-- Under specialization to zero the module is precisely the
six-coordinate normal form of the tensor action. -/
theorem asMatrix_at_origin (a : Cover R 0) :
    asMatrix a = DegenerateFiber.normalForm ⟨a.unit,a.x,a.y,-a.z,a.xx,a.yy,-a.z⟩ := by
  funext i j
  cover_cases6 i <;> cover_cases6 j
  all_goals simp (config := {decide := true}) [asMatrix,evaluate,DegenerateFiber.normalForm,
    Semiring.zero_mul,Semiring.add_zero]

theorem origin_image (M : DegenerateFiber.Mat R) :
    (∃ a : Cover R 0, asMatrix a = M) ↔
    (∃ terms : List (R × (Fin 4 × Fin 4)), DegenerateFiber.linearCombination terms = M) := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [asMatrix_at_origin]
    exact DegenerateFiber.constrained_form_is_in_image _ rfl
  · intro h
    obtain ⟨form,constraint⟩ := (DegenerateFiber.image_iff_normalForm_constraint M).1 h
    let c := DegenerateFiber.Coords.of M
    refine ⟨⟨c.diagonal,c.x,c.y,-c.lowerLeft,c.xSquared,c.ySquared⟩, ?_⟩
    rw [asMatrix_at_origin,form]
    change DegenerateFiber.normalForm
      ⟨c.diagonal,c.x,c.y,-(-c.lowerLeft),c.xSquared,c.ySquared,-(-c.lowerLeft)⟩ =
      DegenerateFiber.normalForm c
    rw [AddCommGroup.neg_neg]
    exact congrArg (fun r => DegenerateFiber.normalForm
      ⟨c.diagonal,c.x,c.y,c.lowerLeft,c.xSquared,c.ySquared,r⟩) constraint

theorem origin_commutant_strict (one_ne_zero : (1 : R) ≠ 0) :
    ∃ M : DegenerateFiber.Mat R,
      DegenerateFiber.Commutes (DegenerateFiber.symmetricAction 0 1) M ∧
      DegenerateFiber.Commutes (DegenerateFiber.symmetricAction 0 2) M ∧
      DegenerateFiber.Commutes (DegenerateFiber.symmetricAction 0 3) M ∧
      ¬ ∃ a : Cover R 0, asMatrix a = M := by
  obtain ⟨h₁,h₂,h₃⟩ := DegenerateFiber.extra_commutes (K := R)
  exact ⟨DegenerateFiber.extra,h₁,h₂,h₃,fun h =>
    DegenerateFiber.extra_not_in_image one_ne_zero ((origin_image _).1 h)⟩

end RectangularSubsetCover

#print axioms RectangularSubsetCover.coordinates_scale
#print axioms RectangularSubsetCover.evaluate_mul
#print axioms RectangularSubsetCover.cover_over_distinct_pairs
#print axioms RectangularSubsetCover.collided_nilpotent
#print axioms RectangularSubsetCover.collision_witness_ne_zero
#print axioms RectangularSubsetCover.read_asMatrix
#print axioms RectangularSubsetCover.asMatrix_mul
#print axioms RectangularSubsetCover.origin_image
#print axioms RectangularSubsetCover.origin_commutant_strict
