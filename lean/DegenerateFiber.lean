import Lean

/-! Exact calculation on the second exterior power of
`K[x,y]/(x²,y²)`, the nonreduced spectral fiber of the (2|2) example. -/
namespace DegenerateFiber
open Lean.Grind

abbrev Mat (K : Type) := Fin 6 → Fin 6 → K

/-- The basis is 1, x, y, xy, encoded by the two exponents. -/
def monomialProduct (a b : Fin 4) : Option (Fin 4) :=
  let x := a.val % 2 + b.val % 2
  let y := a.val / 2 + b.val / 2
  if h : x < 2 ∧ y < 2 then some ⟨x + 2*y, by omega⟩ else none

/-- Ordered wedge basis: 1∧x, 1∧y, 1∧xy, x∧y, x∧xy, y∧xy. -/
def wedgeBasis (i : Fin 6) : Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

def wedgeCoeff {K : Type} [Ring K] (r : Fin 6) :
    Option (Fin 4) → Option (Fin 4) → K
  | some a, some b =>
    if (a,b) = wedgeBasis r then 1
    else if (b,a) = wedgeBasis r then -1
    else 0
  | _, _ => 0

def tensorTerm {K : Type} [Ring K] (p q : Fin 4) : Mat K := fun r c =>
  let (a,b) := wedgeBasis c
  wedgeCoeff r (monomialProduct p a) (monomialProduct q b)

/-- A diagonal basis tensor or an off-diagonal symmetric orbit sum. -/
def symmetricAction {K : Type} [Ring K] (p q : Fin 4) : Mat K := fun r c =>
  if p = q then tensorTerm p q r c else tensorTerm p q r c + tensorTerm q p r c

def mul {K : Type} [Ring K] (A B : Mat K) : Mat K := fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c +
  A r 3 * B 3 c + A r 4 * B 4 c + A r 5 * B 5 c

def Commutes {K : Type} [Ring K] (A B : Mat K) : Prop :=
  ∀ r c, mul A B r c = mul B A r c

/-- Seven coordinate functionals on the full commutant. -/
structure Coordinates (K : Type) where
  diagonal : K
  x : K
  y : K
  lowerLeft : K
  xSquared : K
  ySquared : K
  lowerRight : K

def Coords.of {K : Type} (A : Mat K) : Coordinates K :=
  ⟨A 5 5, A 4 3, A 5 2, A 4 0, A 4 1, A 5 0, A 5 1⟩

def normalForm {K : Type} [Ring K] (p : Coordinates K) : Mat K := fun r c =>
  if r = c then p.diagonal
  else if (r = 2 ∧ c = 1) ∨ (r = 3 ∧ c = 1) ∨
      (r = 4 ∧ c = 2) ∨ (r = 4 ∧ c = 3) then p.x
  else if (r = 2 ∧ c = 0) ∨ (r = 5 ∧ c = 2) then p.y
  else if (r = 3 ∧ c = 0) ∨ (r = 5 ∧ c = 3) then -p.y
  else if r = 4 ∧ c = 0 then p.lowerLeft
  else if r = 4 ∧ c = 1 then p.xSquared
  else if r = 5 ∧ c = 0 then p.ySquared
  else if r = 5 ∧ c = 1 then p.lowerRight
  else 0

private theorem indices6 (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

private theorem indices4 (i : Fin 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

macro "cases6" i:ident : tactic =>
  `(tactic| rcases indices6 $i with h0 | h1 | h2 | h3 | h4 | h5 <;> subst $i)

macro "cases4" i:ident : tactic =>
  `(tactic| rcases indices4 $i with h0 | h1 | h2 | h3 <;> subst $i)

macro "fiber_entries" : tactic =>
  `(tactic| simp (config := {decide := true}) [normalForm, Coords.of, mul, symmetricAction,
    tensorTerm, wedgeBasis, monomialProduct, wedgeCoeff, Semiring.zero_mul, Semiring.mul_zero,
    Semiring.one_mul, Semiring.mul_one, AddCommMonoid.zero_add, AddCommMonoid.add_zero])

/-- The seven parameters are uniquely recovered by reading matrix entries. -/
theorem coordinates_normalForm {K : Type} [Ring K] (p : Coordinates K) :
    Coords.of (normalForm p) = p := by
  cases p
  rfl

set_option maxHeartbeats 4000000 in
theorem normalForm_commutes {K : Type} [Ring K] (p : Coordinates K) :
    Commutes (symmetricAction 0 1) (normalForm p) ∧
    Commutes (symmetricAction 0 2) (normalForm p) ∧
    Commutes (symmetricAction 0 3) (normalForm p) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> cases6 i <;> cases6 j <;>
    fiber_entries <;> try grind

set_option maxHeartbeats 6000000 in
/-- The selected coordinate equations suffice for the seven-parameter
normal form. Each equation is taken from a displayed commutator. -/
theorem commutant_normalForm {K : Type} [Field K] [IsCharP K 0] (A : Mat K)
    (hx : Commutes (symmetricAction 0 1) A)
    (hy : Commutes (symmetricAction 0 2) A)
    (hz : Commutes (symmetricAction 0 3) A) :
    A = normalForm (Coords.of A) := by
  have x01 := hx 0 1
  have x02 := hx 0 2
  have x11 := hx 1 1
  have x12 := hx 1 2
  have x20 := hx 2 0
  have x21 := hx 2 1
  have x22 := hx 2 2
  have x23 := hx 2 3
  have x25 := hx 2 5
  have x31 := hx 3 1
  have x32 := hx 3 2
  have x40 := hx 4 0
  have x41 := hx 4 1
  have x42 := hx 4 2
  have x43 := hx 4 3
  have x45 := hx 4 5
  have x51 := hx 5 1
  have x52 := hx 5 2
  have y00 := hy 0 0
  have y02 := hy 0 2
  have y20 := hy 2 0
  have y21 := hy 2 1
  have y22 := hy 2 2
  have y40 := hy 4 0
  have y42 := hy 4 2
  have y50 := hy 5 0
  have y51 := hy 5 1
  have y52 := hy 5 2
  have z40 := hz 4 0
  clear hx hy hz
  simp (config := {decide := true}) [mul, symmetricAction, tensorTerm, wedgeBasis,
    monomialProduct, wedgeCoeff, Semiring.mul_zero, Semiring.mul_one] at *
  funext i j
  cases6 i <;> cases6 j <;>
    simp (config := {decide := true}) [normalForm, Coords.of] <;> try grind

def extra {K : Type} [Ring K] : Mat K := fun r c =>
  if r = 4 ∧ c = 0 then 1 else 0

def imageConstraint {K : Type} (A : Mat K) : Prop := A 4 0 = A 5 1

/-- An orbit-sum image has equal (4,0) and (5,1) entries. -/
theorem symmetricAction_constraint {K : Type} [Ring K] (p q : Fin 4) :
    imageConstraint (symmetricAction (K := K) p q) := by
  cases4 p <;> cases4 q <;>
    simp (config := {decide := true}) [imageConstraint, symmetricAction,
      tensorTerm, wedgeBasis, monomialProduct, wedgeCoeff,
      AddCommMonoid.add_zero, AddCommMonoid.zero_add]

def linearCombination {K : Type} [Ring K] (terms : List (K × (Fin 4 × Fin 4))) :
    Mat K := fun r c =>
  (terms.map fun term => term.1 * symmetricAction term.2.1 term.2.2 r c).sum

theorem linearCombination_constraint {K : Type} [Ring K]
    (terms : List (K × (Fin 4 × Fin 4))) : imageConstraint (linearCombination terms) := by
  induction terms with
  | nil => rfl
  | cons p tail ih =>
    change p.1 * symmetricAction p.2.1 p.2.2 4 0 + linearCombination tail 4 0 =
      p.1 * symmetricAction p.2.1 p.2.2 5 1 + linearCombination tail 5 1
    rw [symmetricAction_constraint p.2.1 p.2.2, ih]

set_option maxHeartbeats 6000000 in
/-- Each symmetric orbit generator lies in the displayed normal form. -/
theorem symmetricAction_normalForm {K : Type} [Ring K] (p q : Fin 4) :
    symmetricAction (K := K) p q = normalForm (Coords.of (symmetricAction p q)) := by
  funext i j
  cases4 p <;> cases4 q <;> cases6 i <;> cases6 j <;>
    fiber_entries <;> rw [AddCommGroup.neg_zero]

private theorem normalForm_combination {K : Type} [Ring K] (a : K) (P Q : Coordinates K) :
    (fun r c => a * normalForm P r c + normalForm Q r c) =
      normalForm (Coords.of (fun r c => a * normalForm P r c + normalForm Q r c)) := by
  change _ = normalForm ⟨a*P.diagonal + Q.diagonal, a*P.x + Q.x,
    a*P.y + Q.y, a*P.lowerLeft + Q.lowerLeft, a*P.xSquared + Q.xSquared,
    a*P.ySquared + Q.ySquared, a*P.lowerRight + Q.lowerRight⟩
  funext i j
  unfold normalForm
  repeat' (split <;> simp_all [Ring.mul_neg] <;> try grind)

theorem linearCombination_normalForm {K : Type} [Ring K]
    (terms : List (K × (Fin 4 × Fin 4))) :
    linearCombination terms = normalForm (Coords.of (linearCombination terms)) := by
  induction terms with
  | nil =>
    funext i j
    simp [linearCombination, normalForm, Coords.of, AddCommGroup.neg_zero]
  | cons p tail ih =>
    let M := symmetricAction (K := K) p.2.1 p.2.2
    let N := linearCombination tail
    change (fun r c => p.1*M r c + N r c) =
      normalForm (Coords.of (fun r c => p.1*M r c + N r c))
    have hm : M = normalForm (Coords.of M) := symmetricAction_normalForm _ _
    rw [hm, show N = normalForm (Coords.of N) from ih]
    apply normalForm_combination

set_option maxHeartbeats 4000000 in
/-- The extra constraint cuts out exactly the six-parameter tensor image. -/
theorem constrained_form_is_in_image {K : Type} [Ring K] (p : Coordinates K)
    (h : p.lowerLeft = p.lowerRight) :
    ∃ terms : List (K × (Fin 4 × Fin 4)), linearCombination terms = normalForm p := by
  refine ⟨[(p.diagonal, (0,0)), (p.x, (0,1)), (p.y, (0,2)),
    (-p.lowerLeft, (0,3)), (p.xSquared, (1,1)), (p.ySquared, (2,2))], ?_⟩
  funext i j
  cases6 i <;> cases6 j <;>
    simp only [linearCombination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals fiber_entries <;> try (rw [h]) <;> try grind
  all_goals simp only [Ring.mul_neg, Semiring.mul_one]

theorem image_iff_normalForm_constraint {K : Type} [Ring K] (A : Mat K) :
    (∃ terms : List (K × (Fin 4 × Fin 4)), linearCombination terms = A) ↔
      A = normalForm (Coords.of A) ∧ (Coords.of A).lowerLeft = (Coords.of A).lowerRight := by
  constructor
  · intro ⟨terms, ht⟩
    subst A
    exact ⟨linearCombination_normalForm terms, linearCombination_constraint terms⟩
  · intro ⟨hform, hcoord⟩
    obtain ⟨terms, ht⟩ := constrained_form_is_in_image _ hcoord
    exact ⟨terms, ht.trans hform.symm⟩

theorem extra_commutes {K : Type} [Ring K] :
    Commutes (symmetricAction 0 1) (extra (K := K)) ∧
    Commutes (symmetricAction 0 2) (extra (K := K)) ∧
    Commutes (symmetricAction 0 3) (extra (K := K)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> cases6 i <;> cases6 j <;>
    simp (config := {decide := true}) [mul, extra, symmetricAction, tensorTerm,
      wedgeBasis, monomialProduct, wedgeCoeff, Semiring.zero_mul, Semiring.mul_zero,
      Semiring.one_mul, Semiring.mul_one]
    <;> try grind

theorem extra_not_in_image {K : Type} [Ring K] (one_ne_zero : (1 : K) ≠ 0) :
    ¬ ∃ terms : List (K × (Fin 4 × Fin 4)), linearCombination terms = extra := by
  rintro ⟨terms, ht⟩
  have hc := linearCombination_constraint terms
  rw [ht] at hc
  exact one_ne_zero (show (1 : K) = 0 from hc)

end DegenerateFiber

#print axioms DegenerateFiber.extra_commutes
#print axioms DegenerateFiber.extra_not_in_image

#print axioms DegenerateFiber.coordinates_normalForm
#print axioms DegenerateFiber.normalForm_commutes
#print axioms DegenerateFiber.commutant_normalForm

#print axioms DegenerateFiber.symmetricAction_normalForm
#print axioms DegenerateFiber.linearCombination_normalForm
#print axioms DegenerateFiber.constrained_form_is_in_image

#print axioms DegenerateFiber.image_iff_normalForm_constraint
