import FinitePairingCoordinates
import HessenbergMultiplicationBridge
import RectangularSubsetCover

/-! A homogeneous coordinate pivot can be transported from the graded
origin without a determinant computation. After multiplying by the
degree-zero inverse, all off-diagonal corrections go strictly upward
in the column degree, so a finite back substitution gives a left
inverse over the original coefficient ring. -/

namespace PlanarPairingReduction

open Lean.Grind
open SaturatedImage ConstantRankPivot

variable {R I J : Type} [CommRing R]

private theorem sum_congr (indices : List I) {a b : I → R}
    (equal : ∀ i, i ∈ indices → a i = b i) : sumOn indices a = sumOn indices b := by
  unfold sumOn
  exact congrArg List.sum (List.map_congr_left equal)

private theorem sum_sub (indices : List I) (a b : I → R) :
    sumOn indices (fun i => a i - b i) = sumOn indices a - sumOn indices b := by
  induction indices with
  | nil => simp only [sumOn_nil, AddCommGroup.sub_self]
  | cons i rest ih =>
    simp only [sumOn_cons, ih]
    grind

private theorem sum_eq_zero (indices : List I) (a : I → R)
    (zero : ∀ i, i ∈ indices → a i = 0) : sumOn indices a = 0 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [sumOn_cons, zero i (by simp), ih (fun j hj => zero j (by simp [hj]))]
    exact AddCommMonoid.zero_add _

private theorem sum_delta [DecidableEq I] (indices : List I) (distinct : indices.Nodup) (j : I) (a : I → R) :
    sumOn indices (fun i => a i * (if i = j then 1 else 0)) =
      if j ∈ indices then a j else 0 := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    by_cases same : i = j
    · subst j
      simp only [sumOn_cons, ite_true, Semiring.mul_one, ih tail, ite_eq_right absent,
        Semiring.add_zero, List.mem_cons_self]
    · have flipped : j ≠ i := Ne.symm same
      simp only [sumOn_cons, ih tail, same, ite_false, Semiring.mul_zero,
        AddCommMonoid.zero_add, List.mem_cons, flipped, false_or]

private theorem finite_weight_bound (indices : List I) (weight : I → Nat) :
    ∃ bound, ∀ i ∈ indices, weight i ≤ bound := by
  induction indices with
  | nil => exact ⟨0, by simp⟩
  | cons i rest ih =>
    obtain ⟨limit, hl⟩ := ih
    refine ⟨max (weight i) limit, ?_⟩
    intro j member
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hl j tail) (Nat.le_max_right _ _)

private def equalWeightPart (rowWeight colWeight : I → Nat)
    (inverse : I → I → R) (i j : I) : R :=
  if colWeight i = rowWeight j then inverse i j else 0

private theorem equalWeight_left_inverse [DecidableEq I]
    (indices : List I) (rowWeight colWeight : I → Nat) (inverse origin : I → I → R)
    (supported : ∀ i j, rowWeight i ≠ colWeight j → origin i j = 0)
    (leftInverse : ∀ i j, mulMatrix indices inverse origin i j = if i = j then 1 else 0)
    (i j : I) :
    mulMatrix indices (equalWeightPart rowWeight colWeight inverse) origin i j =
      if i = j then 1 else 0 := by
  by_cases same : colWeight i = colWeight j
  · rw [← leftInverse i j]
    unfold mulMatrix
    apply sum_congr indices
    intro k _
    by_cases weight : colWeight i = rowWeight k
    · simp [equalWeightPart, weight]
    · have hz := supported k j (by omega)
      simp [hz, Semiring.mul_zero]
  · have ne : i ≠ j := fun h => same (congrArg colWeight h)
    simp only [ne, ite_false]
    unfold mulMatrix
    apply sum_eq_zero indices
    intro k _
    by_cases weight : colWeight i = rowWeight k
    · have hz := supported k j (by omega)
      simp [hz, Semiring.mul_zero]
    · simp [equalWeightPart, weight, Semiring.zero_mul]

private theorem normalized_at_lower_weight
    (indices : List I) (rowWeight colWeight : I → Nat) (inverse origin pivot : I → I → R)
    (degreeZero : ∀ i j, colWeight j ≤ rowWeight i → pivot i j = origin i j)
    (i j : I) (lower : colWeight j ≤ colWeight i) :
    mulMatrix indices (equalWeightPart rowWeight colWeight inverse) pivot i j =
      mulMatrix indices (equalWeightPart rowWeight colWeight inverse) origin i j := by
  unfold mulMatrix
  apply sum_congr indices
  intro k _
  by_cases weight : colWeight i = rowWeight k
  · rw [degreeZero k j (by omega)]
  · simp [equalWeightPart, weight, Semiring.zero_mul]

private def inverseApprox (indices : List I) (inverse correction : I → I → R) :
    Nat → I → I → R
  | 0 => inverse
  | n + 1 => fun i j =>
      inverse i j - mulMatrix indices correction (inverseApprox indices inverse correction n) i j

private theorem mul_inverseApprox_succ
    (indices : List I) (inverse correction pivot : I → I → R) (n : Nat) (i j : I) :
    mulMatrix indices (inverseApprox indices inverse correction (n+1)) pivot i j =
      mulMatrix indices inverse pivot i j -
        mulMatrix indices correction
          (mulMatrix indices (inverseApprox indices inverse correction n) pivot) i j := by
  unfold mulMatrix at ⊢

  have distributes (a b c : R) : (a - b) * c = a*c-b*c := by grind
  simp only [inverseApprox, distributes, sum_sub]
  congr 1
  exact (applyMatrix_mulMatrix indices indices correction
    (inverseApprox indices inverse correction n) (fun k => pivot k j) i).symm

private theorem stabilized_inverse [DecidableEq I] (indices : List I)
    (complete : ∀ i, i ∈ indices) (distinct : indices.Nodup)
    (weight : I → Nat) (bound : Nat) (bounded : ∀ i, weight i ≤ bound)
    (inverse correction pivot : I → I → R)
    (positive : ∀ i j, weight j ≤ weight i → correction i j = 0)
    (normalized : ∀ i j, mulMatrix indices inverse pivot i j =
      (if i = j then 1 else 0) + correction i j)
    (n : Nat) (i j : I) (budget : bound ≤ weight i + n) :
    mulMatrix indices (inverseApprox indices inverse correction n) pivot i j =
      if i = j then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    rw [inverseApprox, normalized, positive i j (by have := bounded j; omega),
      Semiring.add_zero]
  | succ n ih =>
    rw [mul_inverseApprox_succ, normalized]
    have correctionProduct :
        mulMatrix indices correction
          (mulMatrix indices (inverseApprox indices inverse correction n) pivot) i j =
        correction i j := by
      change sumOn indices (fun k => correction i k *
        mulMatrix indices (inverseApprox indices inverse correction n) pivot k j) =
        correction i j
      have replace : sumOn indices (fun k => correction i k *
          mulMatrix indices (inverseApprox indices inverse correction n) pivot k j) =
          sumOn indices (fun k => correction i k * (if k = j then 1 else 0)) := by
        apply sum_congr indices
        intro k _
        by_cases le : weight k ≤ weight i
        · rw [positive i k le, Semiring.zero_mul, Semiring.zero_mul]
        · rw [ih k (by omega)]
      rw [replace, sum_delta indices distinct j _, ite_eq_left (complete j)]
    rw [correctionProduct]
    grind

/-- An invertible origin submatrix gives a unit pivot for the whole
homogeneous deformation. The origin matrix is embedded back into the
coefficient ring. Its entries can be nonzero only between equal row and
column weights. Entries of nonpositive degree agree with it. -/
theorem unitPivot_of_graded_origin [DecidableEq I]
    (indices : List I) (complete : ∀ i, i ∈ indices) (distinct : indices.Nodup)
    (A : J → I → R) (rows : I → J) (rowWeight colWeight : I → Nat)
    (origin inverse : I → I → R)
    (supported : ∀ i j, rowWeight i ≠ colWeight j → origin i j = 0)
    (degreeZero : ∀ i j, colWeight j ≤ rowWeight i → A (rows i) j = origin i j)
    (originInverse : ∀ i j, mulMatrix indices inverse origin i j = if i = j then 1 else 0) :
    Nonempty (UnitPivot indices A) := by
  obtain ⟨bound, bounded⟩ := finite_weight_bound indices colWeight
  let L := equalWeightPart rowWeight colWeight inverse
  let pivot (i j : I) := A (rows i) j
  let correction (i j : I) :=
    if colWeight i < colWeight j then mulMatrix indices L pivot i j else 0
  have positive (i j : I) (le : colWeight j ≤ colWeight i) : correction i j = 0 := by
    exact ite_eq_right (by omega)
  have normalized (i j : I) : mulMatrix indices L pivot i j =
      (if i = j then 1 else 0) + correction i j := by
    by_cases lower : colWeight j ≤ colWeight i
    · rw [positive i j lower, Semiring.add_zero]
      exact (normalized_at_lower_weight indices rowWeight colWeight inverse origin pivot degreeZero i j lower).trans
        (equalWeight_left_inverse indices rowWeight colWeight inverse origin supported originInverse i j)
    · have different : i ≠ j := fun h => lower (Nat.le_of_eq (congrArg colWeight h).symm)
      simp [correction, ite_eq_left (show colWeight i < colWeight j by omega), different, AddCommMonoid.zero_add]
  have inverseIdentity (i j : I) :
      mulMatrix indices (inverseApprox indices L correction bound) pivot i j =
          if i = j then 1 else 0 :=
    stabilized_inverse indices complete distinct colWeight bound
      (fun i => bounded i (complete i)) L correction pivot positive normalized bound i j (by omega)
  refine ⟨⟨⟨rows, inverseApprox indices L correction bound, 1, inverseIdentity⟩, 1, ?_⟩⟩
  exact Semiring.one_mul (1 : R)

/-- Descent from a splitting field can also be applied directly to
columns of a proposed commutant image, without first passing to the
radical quotient. The origin chart supplies the integral retraction. -/
theorem commutant_image_of_graded_origin {F : Type} [Field F] [DecidableEq I]
    (indices : List I) (complete : ∀ i, i ∈ indices) (distinct : indices.Nodup)
    (A : J → I → R) (rows : I → J) (rowWeight colWeight : I → Nat)
    (origin inverse : I → I → R)
    (supported : ∀ i j, rowWeight i ≠ colWeight j → origin i j = 0)
    (degreeZero : ∀ i j, colWeight j ≤ rowWeight i → A (rows i) j = origin i j)
    (originInverse : ∀ i j, mulMatrix indices inverse origin i j = if i = j then 1 else 0)
    (extension : RingMap R F) (injective : Function.Injective extension.run)
    (centralizes : (J → R) → Prop)
    (inside : ∀ x, centralizes (applyMatrix indices A x))
    (genericSpan : ∀ y, centralizes y →
      ∃ x, applyMatrix indices (mapMatrix extension A) x = fun j => extension.run (y j))
    (y : J → R) :
    centralizes y ↔ ∃ x, applyMatrix indices A x = y := by
  obtain ⟨pivot⟩ := unitPivot_of_graded_origin indices complete distinct A rows rowWeight
    colWeight origin inverse supported degreeZero originInverse
  constructor
  · intro commutes
    obtain ⟨x, span⟩ := genericSpan y commutes
    exact ⟨pivot.readCoordinates y,
      pivot.of_generic_span complete distinct extension injective y x span⟩
  · rintro ⟨x, rfl⟩
    exact inside x

section PairingCoordinates

open FinitePairingCoordinates AlternatingRadicalQuotient

variable {A E F : Type} [CommRing A] [Field F] [DecidableEq I]

/-- At every graded deformation with an invertible origin submatrix,
a matching generic rank bound makes the actual radical quotient free
in the pivot coordinates. The rank bound is expressed as dependence of
each extra column on the pivot columns over a field extension. -/
theorem pairing_coordinates_of_graded_origin
    (basis : SplitBasis R A I E) (trace : AdditiveFunctional A R)
    (linear : ∀ r z, trace.run (basis.scalars.run r * z) = r * trace.run z)
    (complete : ∀ i, i ∈ basis.pivots) (distinct : basis.pivots.Nodup)
    (rows : I → I ⊕ E) (rowWeight colWeight : I → Nat)
    (origin inverse : I → I → R)
    (supported : ∀ i j, rowWeight i ≠ colWeight j → origin i j = 0)
    (degreeZero : ∀ i j, colWeight j ≤ rowWeight i →
      pivotMatrix basis trace (rows i) j = origin i j)
    (originInverse : ∀ i j, mulMatrix basis.pivots inverse origin i j =
      if i = j then 1 else 0)
    (extension : RingMap R F) (injective : Function.Injective extension.run)
    (rankBound : ∀ e : E, ∃ coefficients : I → F, ∃ c : F,
      (c ≠ 0 ∨ ∃ i, coefficients i ≠ 0) ∧ ∀ j,
      applyMatrix basis.pivots (mapMatrix extension (pivotMatrix basis trace)) coefficients j +
        c * extension.run (extraMatrix basis trace j e) = 0) :
    ∃ read : PairingQuotient trace → (I → R), (Function.Injective read ∧ Function.Surjective read) ∧
      (∀ a b i, read (a+b) i = read a i + read b i) ∧
      (∀ r a i, read (mk trace (basis.scalars.run r) * a) i = r * read a i) := by
  obtain ⟨pivot⟩ := unitPivot_of_graded_origin basis.pivots complete distinct
    (pivotMatrix basis trace) rows rowWeight colWeight origin inverse supported degreeZero originInverse
  have factor := pivot.factorization_of_generic_rank complete distinct extension injective
    (extraMatrix basis trace) rankBound
  let read := quotientCoordinates basis trace linear pivot complete distinct factor
  refine ⟨read, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b equal
    have recon := congrArg (reconstructQuotient basis trace) equal
    change reconstructQuotient basis trace (quotientCoordinates basis trace linear pivot complete distinct factor a) =
      reconstructQuotient basis trace (quotientCoordinates basis trace linear pivot complete distinct factor b) at recon
    simpa only [reconstruct_read basis trace linear pivot complete distinct factor] using recon
  · intro coordinates
    exact ⟨reconstructQuotient basis trace coordinates,
      read_reconstructed basis trace linear pivot complete distinct factor coordinates⟩
  · intro a b i
    exact congrFun (coordinates_add basis trace linear pivot complete distinct factor a b) i
  · intro r a i
    exact congrFun (coordinates_scale basis trace linear pivot complete distinct factor r a) i

end PairingCoordinates

section FirstExteriorDegree

open SpectralOddMultiplication

variable {A : Type} [CommRing A] [DecidableEq I]
variable {scalarMap : RectangleCoordinateAlgebra.CoefficientMap R A} {indices : Indices I}
variable (B C : Basis scalarMap indices) (difference : I → R)

private theorem dual_commutant (inverse : I → R)
    (units : ∀ i, difference i * inverse i = 1)
    (balanced : Balanced B C difference) (action : Dual scalarMap → Dual scalarMap)
    (commutes : ∀ a x, action (x.dualMul a) = (action x).dualMul a) :
    ∃ b : A, ∀ x, action x = x.dualMul b := by
  obtain ⟨injective, surjective⟩ := tau_bijective B C difference inverse units
  obtain ⟨unit, one⟩ := surjective 1
  let b := tau B C difference (action unit)
  refine ⟨b, ?_⟩
  intro x
  have generation : unit.dualMul (tau B C difference x) = x := by
    apply injective
    rw [balanced, one, Semiring.mul_one]
  apply injective
  calc
    tau B C difference (action x) =
        tau B C difference (action (unit.dualMul (tau B C difference x))) :=
      congrArg (fun y => tau B C difference (action y)) generation.symm
    _ = tau B C difference x * b := by rw [commutes, balanced]
    _ = tau B C difference (x.dualMul b) := by
      rw [balanced, CommSemiring.mul_comm]

/-- At exterior degree one, the commutant of the dual multiplications is
the image of the quadratic coordinate actions. Through the balanced
identification with the regular representation, each operator is
determined by its value on the preimage of one. No condition on the
sign pairing at higher exterior degrees enters the argument. -/
theorem first_exterior_commutant (inverse : I → R)
    (units : ∀ i, difference i * inverse i = 1)
    (balanced : Balanced B C difference) (action : Dual scalarMap → Dual scalarMap) :
    (∀ a x, action (x.dualMul a) = (action x).dualMul a) ↔
      ∃ q : Dual scalarMap, ∀ x, action x = positiveAction B C difference q x := by
  constructor
  · intro commutes
    obtain ⟨b, hb⟩ := dual_commutant B C difference inverse units balanced action commutes
    obtain ⟨q, hq⟩ := (tau_bijective B C difference inverse units).2 b
    refine ⟨q, fun x => ?_⟩
    rw [positive_action_is_dual_mul B C difference balanced, hq]
    exact hb x
  · rintro ⟨q, hq⟩ a x
    simp only [hq, positive_action_is_dual_mul B C difference balanced]
    apply Dual.extensional
    intro z
    change x.run ((z * tau B C difference q) * a) =
      x.run ((z * a) * tau B C difference q)
    rw [Semiring.mul_assoc, Semiring.mul_assoc, CommSemiring.mul_comm a]

section Hessenberg

open HessenbergOddCoordinateBasis (Pair)
open HessenbergMultiplicationBridge (Physical physicalEntries beta gamma
  inverseDifference difference_unit actual_balance)
open SpectralFactorGenerators (coefficientMap)

variable {K : Type} [Field K] [IsCharP K 0]

/-- First exterior degree in the two Hessenberg coefficient bases.
This is the commutant computation on the spectral side of the
quadratic lifting step. -/
theorem hessenberg_first_exterior_commutant (H : Pair K R) (rl rr : Bool)
    {table : Indices (Physical H)}
    (B C : Basis (coefficientMap (H.data rl rr)) table)
    (indices_eq : table.entries = physicalEntries H)
    (leftBasis : B.entry = beta H rl rr) (rightBasis : C.entry = gamma H rl rr)
    (action : Dual (coefficientMap (H.data rl rr)) → Dual (coefficientMap (H.data rl rr))) :
    (∀ a x, action (x.dualMul a) = (action x).dualMul a) ↔
      ∃ q : Dual (coefficientMap (H.data rl rr)), ∀ x,
        action x = positiveAction B C (HessenbergMultiplicationBridge.difference H) q x :=
  first_exterior_commutant B C (HessenbergMultiplicationBridge.difference H) (inverseDifference H) (difference_unit H)
    (actual_balance H rl rr B C indices_eq leftBasis rightBasis) action

end Hessenberg

end FirstExteriorDegree

section Rectangle

open RectangularSubsetCover

/-- The extra direction in the double collision cannot be the
specialization of a commuting matrix over a domain where the
deformation parameter is regular. The two entries are equal before
specialization, giving a concrete obstruction with no appeal to a
splitting field. -/
theorem rectangular_collision_constraint {s : R}
    (regular : ∀ a b : R, s*a = s*b → a = b) (A : DegenerateFiber.Mat R)
    (hx : DegenerateFiber.Commutes (asMatrix (⟨0,1,0,0,0,0⟩ : Cover R s)) A)
    (hy : DegenerateFiber.Commutes (asMatrix (⟨0,0,1,0,0,0⟩ : Cover R s)) A)
    (hz : DegenerateFiber.Commutes (asMatrix (⟨0,0,0,1,0,0⟩ : Cover R s)) A) :
    A 4 0 = A 5 1 := by
  have x10 := hx 1 0
  have x21 := hx 2 1
  have x22 := hx 2 2
  have x31 := hx 3 1
  have x32 := hx 3 2
  have x40 := hx 4 0
  have y20 := hy 2 0
  have y30 := hy 3 0
  have y51 := hy 5 1
  have z20 := hz 2 0
  have z30 := hz 3 0
  clear hx hy hz
  simp (config := {decide := true}) [DegenerateFiber.mul, asMatrix, evaluate,
    Semiring.mul_zero, Semiring.zero_mul, Semiring.mul_one, Semiring.one_mul,
    AddCommGroup.neg_zero, Semiring.add_zero, AddCommMonoid.zero_add] at *
  have zero10 : A 1 0 = 0 := regular _ _ (by
    simp only [CommSemiring.mul_comm s, Semiring.zero_mul]
    exact x10.symm)
  have joined : A 2 4 = A 3 4 := by
    clear regular x10 x21 x31 x40 y20 y30 y51 z20 z30 zero10
    grind only
  have third : s * A 3 2 = A 3 4 := by
    clear regular x10 x21 x22 x31 x32 x40 y20 y30 y51 z20 zero10 joined
    grind only
  have second : s * A 2 3 = A 2 4 := by
    rw [zero10, Semiring.mul_zero, Semiring.add_zero] at z20
    have scaled : s * (A 0 0 + s * A 2 0) = s * (A 2 2 + A 2 3 * -1) :=
      congrArg (s * ·) y20
    clear regular x10 x21 x22 x31 x32 x40 y20 y30 y51 z30 zero10 joined third
    grind only
  have inner : A 2 3 = A 3 2 :=
    regular _ _ ((second.trans joined).trans third.symm)
  have outer : A 2 1 - A 3 1 = A 2 0 + A 3 0 := by
    apply regular
    clear regular x10 x22 x32 x40 y51 z20 z30 zero10 joined second third
    grind only
  apply regular
  clear regular x10 x21 x22 x31 x32 y20 y30 z20 z30 zero10 joined second third inner
  grind only

end Rectangle

end PlanarPairingReduction

#print axioms PlanarPairingReduction.unitPivot_of_graded_origin
#print axioms PlanarPairingReduction.pairing_coordinates_of_graded_origin
#print axioms PlanarPairingReduction.first_exterior_commutant
#print axioms PlanarPairingReduction.hessenberg_first_exterior_commutant
#print axioms PlanarPairingReduction.commutant_image_of_graded_origin
#print axioms PlanarPairingReduction.rectangular_collision_constraint
