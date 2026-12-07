import RectangularSubsetCover

/-! Identifies the finite-free rectangle cover with the actual image
of symmetric tensor multiplication on the second exterior power at
every parameter, including the collision. -/
namespace RectangularSubsetAction
open Lean.Grind RectangularSubsetCover

variable {R : Type} [CommRing R] {s : R}

private theorem cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
private theorem cases6 (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

macro "subset_action_cases4" i:ident : tactic =>
  `(tactic| rcases cases4 $i with eq | eq | eq | eq <;> subst $i)
macro "subset_action_cases6" i:ident : tactic =>
  `(tactic| rcases cases6 $i with eq | eq | eq | eq | eq | eq <;> subst $i)

/-- The basis labels are 1,x,y,xy. The second component records a
power of s introduced by x²=sx. -/
def multiplyX (s : R) (i : Fin 4) : Fin 4 × R :=
  if i = 0 then (1,1) else if i = 1 then (1,s) else if i = 2 then (3,1) else (3,s)

def multiplyY (s : R) (i : Fin 4) : Fin 4 × R :=
  if i = 0 then (2,1) else if i = 1 then (3,1) else if i = 2 then (2,s) else (3,s)

def multiplyMonomials (s : R) (a b : Fin 4) : Fin 4 × R :=
  if a = 0 then (b,1)
  else if a = 1 then multiplyX s b
  else if a = 2 then multiplyY s b
  else let c := multiplyX s b; let d := multiplyY s c.1; (d.1,c.2*d.2)

def tensorTerm (s : R) (a b : Fin 4) : DegenerateFiber.Mat R := fun i j =>
  let p := DegenerateFiber.wedgeBasis j
  let x := multiplyMonomials s a p.1
  let y := multiplyMonomials s b p.2
  x.2 * y.2 * DegenerateFiber.wedgeCoeff i (some x.1) (some y.1)

def orbitAction (s : R) (a b : Fin 4) : DegenerateFiber.Mat R := fun i j =>
  if a = b then tensorTerm s a b i j else tensorTerm s a b i j + tensorTerm s b a i j

private def pairIs (p q i j : Fin 4) : Prop := (p = i ∧ q = j) ∨ (p = j ∧ q = i)
private instance (p q i j : Fin 4) : Decidable (pairIs p q i j) := by
  unfold pairIs
  infer_instance

def orbitCoordinates (s : R) (p q : Fin 4) : Cover R s :=
  if pairIs p q 0 0 then ⟨1,0,0,0,0,0⟩
  else if pairIs p q 0 1 then ⟨0,1,0,0,0,0⟩
  else if pairIs p q 0 2 then ⟨0,0,1,0,0,0⟩
  else if pairIs p q 0 3 then ⟨0,0,0,1,0,0⟩
  else if pairIs p q 1 1 then ⟨0,0,0,0,1,0⟩
  else if pairIs p q 2 2 then ⟨0,0,0,0,0,1⟩
  else if pairIs p q 1 2 then ⟨-(s*s),s,s,-1,0,0⟩
  else if pairIs p q 1 3 then ⟨0,0,0,0,s,0⟩
  else if pairIs p q 2 3 then ⟨0,0,0,0,0,s⟩
  else ⟨0,0,0,0,0,0⟩

set_option maxHeartbeats 36000000 in
/-- The ten symmetric tensor orbits are in the indicated basis. -/
theorem orbitAction_eq (s : R) (a b : Fin 4) :
    orbitAction s a b = asMatrix (orbitCoordinates s a b) := by
  funext i j
  subset_action_cases4 a <;> subset_action_cases4 b <;>
    subset_action_cases6 i <;> subset_action_cases6 j
  all_goals simp (config := {decide := true}) [orbitAction,tensorTerm,multiplyMonomials,multiplyX,
    multiplyY,DegenerateFiber.wedgeBasis,DegenerateFiber.wedgeCoeff,orbitCoordinates,
    asMatrix,evaluate,Semiring.one_mul,Semiring.mul_one,Semiring.mul_zero,
    AddCommMonoid.zero_add,Semiring.add_zero,AddCommGroup.neg_zero]
  all_goals grind only

private theorem scalar_plus_coordinates (r : R) (a b : Cover R s) :
    scalar r*a+b = ⟨r*a.unit+b.unit,r*a.x+b.x,r*a.y+b.y,r*a.z+b.z,r*a.xx+b.xx,r*a.yy+b.yy⟩ := by
  have eq := coordinates_add (scalar r*a) b
  rw [coordinates_scale] at eq
  apply extensional
  · exact congrFun eq 0
  · exact congrFun eq 1
  · exact congrFun eq 2
  · exact congrFun eq 3
  · exact congrFun eq 4
  · exact congrFun eq 5

set_option maxHeartbeats 8000000 in
private theorem matrix_linear (r : R) (a b : Cover R s) (i j : Fin 6) :
    asMatrix (scalar r*a+b) i j = r*asMatrix a i j+asMatrix b i j := by
  rw [scalar_plus_coordinates]
  subset_action_cases6 i <;> subset_action_cases6 j
  all_goals simp (config := {decide := true}) [asMatrix,evaluate,Semiring.mul_zero,Semiring.add_zero]
  all_goals grind only

def linearCombination (s : R) (terms : List (R × (Fin 4 × Fin 4))) : DegenerateFiber.Mat R :=
  fun i j => (terms.map (fun p => p.1*orbitAction s p.2.1 p.2.2 i j)).sum

set_option maxHeartbeats 12000000 in
/-- The matrix image of the cover is precisely the span of the
symmetric tensor operators for the deformed fibers. -/
theorem image_eq_span (s : R) (M : DegenerateFiber.Mat R) :
    (∃ a : Cover R s, asMatrix a = M) ↔
    (∃ terms : List (R × (Fin 4 × Fin 4)), linearCombination s terms = M) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨[(a.unit,(0,0)),(a.x,(0,1)),(a.y,(0,2)),(a.z,(0,3)),(a.xx,(1,1)),(a.yy,(2,2))],?_⟩
    funext i j
    simp only [linearCombination,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      orbitAction_eq]
    subset_action_cases6 i <;> subset_action_cases6 j
    all_goals simp (config := {decide := true}) [orbitCoordinates,asMatrix,evaluate,
      Semiring.mul_zero,Semiring.mul_one,Semiring.add_zero,
      AddCommMonoid.zero_add,AddCommGroup.neg_zero]
    all_goals grind only
  · rintro ⟨terms,rfl⟩
    induction terms with
    | nil =>
      refine ⟨scalar 0,?_⟩
      funext i j
      subset_action_cases6 i <;> subset_action_cases6 j
      all_goals simp (config := {decide := true}) [asMatrix,evaluate,scalar,linearCombination,
        Semiring.mul_zero,Semiring.add_zero,AddCommGroup.neg_zero]
    | cons h tail ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨scalar h.1 * orbitCoordinates s h.2.1 h.2.2+a,?_⟩
      funext i j
      rw [matrix_linear,← orbitAction_eq,ha]
      rfl

end RectangularSubsetAction

#print axioms RectangularSubsetAction.orbitAction_eq

#print axioms RectangularSubsetAction.image_eq_span
