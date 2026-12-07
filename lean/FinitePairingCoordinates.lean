import ConstantRankPivot
import AlternatingRadicalQuotient

/-! Read the radical of a multiplication trace in explicit finite
coordinates. In a unit pivot chart with a generic rank certificate,
its quotient has an explicit coordinate basis, so construction of the
quotient no longer needs a geometric interpretation of its sheaf. -/
namespace FinitePairingCoordinates
open Lean.Grind
open SaturatedImage ConstantRankPivot AlternatingRadicalQuotient

variable {R A I E : Type} [CommRing R] [CommRing A]

/-- Coefficients and a finite expansion of the tensor algebra, with
indices separated into the chosen pivot columns and the other ones. -/
structure SplitBasis (R A I E : Type) [CommRing R] [CommRing A] where
  scalars : RingMap R A
  pivots : List I
  extras : List E
  left : I → A
  right : E → A
  x : A → I → R
  y : A → E → R
  expansion : ∀ a, a =
    sumOn pivots (fun i => scalars.run (x a i) * left i) +
    sumOn extras (fun e => scalars.run (y a e) * right e)

variable (b : SplitBasis R A I E) (f : AdditiveFunctional A R)

def testVector : Sum I E → A
  | .inl i => b.left i
  | .inr e => b.right e

def traceColumn (a : A) (j : Sum I E) : R := f.run (a * testVector b j)

def pivotMatrix (j : Sum I E) (i : I) : R := traceColumn b f (b.left i) j

def extraMatrix (j : Sum I E) (e : E) : R := traceColumn b f (b.right e) j

variable (linear : ∀ r : R, ∀ z : A, f.run (b.scalars.run r * z) = r * f.run z)

include linear in
private theorem trace_sum_mul {X : Type} (indices : List X) (v : X → A)
    (coeff : X → R) (z : A) :
    f.run (sumOn indices (fun i => b.scalars.run (coeff i) * v i) * z) =
      sumOn indices (fun i => coeff i * f.run (v i * z)) := by
  induction indices with
  | nil => rw [sumOn_nil, sumOn_nil, Semiring.zero_mul, f.map_zero]
  | cons i rest ih =>
    rw [sumOn_cons, sumOn_cons, Semiring.right_distrib, f.map_add, Semiring.mul_assoc,
      linear, ih]

include linear in
theorem traceColumn_expansion (a : A) :
    traceColumn b f a = UnitPivot.fullMap (cols := b.pivots) (A := pivotMatrix b f)
      b.extras (extraMatrix b f) (b.x a) (b.y a) := by
  funext j
  change f.run (a * testVector b j) = _
  calc
    f.run (a * testVector b j) = f.run ((
        sumOn b.pivots (fun i => b.scalars.run (b.x a i) * b.left i) +
        sumOn b.extras (fun e => b.scalars.run (b.y a e) * b.right e)) * testVector b j) := by
      exact congrArg (fun z => f.run (z * testVector b j)) (b.expansion a)
    _ = _ := by
      rw [Semiring.right_distrib, f.map_add]
      rw [trace_sum_mul b f linear, trace_sum_mul b f linear]
      simp only [UnitPivot.fullMap, applyMatrix, pivotMatrix, extraMatrix, traceColumn,
        CommSemiring.mul_comm]

private theorem sum_const_zero {X : Type} (indices : List X) :
    sumOn indices (fun _ => (0 : R)) = 0 := by
  induction indices with
  | nil => rfl
  | cons i rest ih => rw [sumOn_cons, ih, Semiring.add_zero]

include linear in
/-- Testing against every basis vector is sufficient to detect the
radical of the actual multiplication pairing. -/
theorem radical_iff_trace_zero (a : A) :
    InRadical f a ↔ traceColumn b f a = fun _ => 0 := by
  constructor
  · intro h
    funext j
    exact h (testVector b j)
  · intro h z
    have pivot_zero (i : I) : f.run (b.left i * a) = 0 := by
      rw [CommSemiring.mul_comm]
      exact congrFun h (.inl i)
    have extra_zero (e : E) : f.run (b.right e * a) = 0 := by
      rw [CommSemiring.mul_comm]
      exact congrFun h (.inr e)
    rw [CommSemiring.mul_comm a z, b.expansion z, Semiring.right_distrib, f.map_add,
      trace_sum_mul b f linear, trace_sum_mul b f linear]
    simp only [pivot_zero, extra_zero, Semiring.mul_zero, sum_const_zero, Semiring.add_zero]

section Pivot
variable [DecidableEq I]
variable (p : UnitPivot b.pivots (pivotMatrix b f))
variable (complete : ∀ i, i ∈ b.pivots) (nodup : b.pivots.Nodup)
variable (factor : extraMatrix b f = mulMatrix b.pivots (pivotMatrix b f)
  (p.extraCoordinates (extraMatrix b f)))

include linear complete nodup factor in
/-- In a split chart, the radical is the same explicit graph as the
kernel of the matrix of the multiplication trace. -/
theorem radical_graph (a : A) :
    InRadical f a ↔ b.x a = fun i => -(applyMatrix b.extras
      (p.extraCoordinates (extraMatrix b f)) (b.y a) i) := by
  rw [radical_iff_trace_zero b f linear, traceColumn_expansion b f linear]
  exact p.full_kernel b.extras _ complete nodup factor _ _

def reducedCoordinates (a : A) : I → R := p.readCoordinates (traceColumn b f a)

include linear complete nodup factor in
theorem reconstructed_trace (a : A) :
    applyMatrix b.pivots (pivotMatrix b f) (reducedCoordinates b f p a) = traceColumn b f a := by
  apply (p.full_image b.extras (extraMatrix b f) complete nodup factor _).1
  exact ⟨b.x a, b.y a, (traceColumn_expansion b f linear a).symm⟩

omit [DecidableEq I] in
private theorem traceColumn_sub (a c : A) :
    traceColumn b f (a - c) = fun j => traceColumn b f a j - traceColumn b f c j := by
  funext j
  unfold traceColumn
  have same : (a - c) * testVector b j = a * testVector b j - c * testVector b j := by grind
  rw [same, map_sub f]

theorem reduced_sub (a c : A) :
    reducedCoordinates b f p (a - c) =
      fun i => reducedCoordinates b f p a i - reducedCoordinates b f p c i := by
  unfold reducedCoordinates
  rw [traceColumn_sub b f, p.read_sub]

include linear complete nodup factor in
theorem same_class_iff (a c : A) :
    Rel f a c ↔ reducedCoordinates b f p a = reducedCoordinates b f p c := by
  change InRadical f (a - c) ↔ _
  rw [radical_iff_trace_zero b f linear, traceColumn_sub b f]
  constructor
  · intro h
    have eq : traceColumn b f a = traceColumn b f c := by
      funext j
      have point := congrFun h j
      grind
    exact congrArg p.readCoordinates eq
  · intro eq
    have same := congrArg (applyMatrix b.pivots (pivotMatrix b f)) eq
    rw [reconstructed_trace b f linear p complete nodup factor,
      reconstructed_trace b f linear p complete nodup factor] at same
    funext j
    have point := congrFun same j
    grind

/-- Read rank-r quotient coordinates on the actual radical quotient. -/
def quotientCoordinates : PairingQuotient f → I → R :=
  Quot.lift (reducedCoordinates b f p) (fun a c h =>
    (same_class_iff b f linear p complete nodup factor a c).1 h)

def pivotCombination (v : I → R) : A :=
  sumOn b.pivots (fun i => b.scalars.run (v i) * b.left i)

def reconstructQuotient (v : I → R) : PairingQuotient f := mk f (pivotCombination b v)

theorem read_reconstructed (v : I → R) :
    quotientCoordinates b f linear p complete nodup factor (reconstructQuotient b f v) = v := by
  change p.readCoordinates (traceColumn b f (pivotCombination b v)) = v
  have eq : traceColumn b f (pivotCombination b v) = applyMatrix b.pivots (pivotMatrix b f) v := by
    funext j
    change f.run (sumOn b.pivots (fun i => b.scalars.run (v i) * b.left i) * testVector b j) = _
    rw [trace_sum_mul b f linear]
    simp only [applyMatrix, pivotMatrix, traceColumn, CommSemiring.mul_comm]
  rw [eq, p.read_image complete nodup]

theorem reconstruct_read (q : PairingQuotient f) :
    reconstructQuotient b f (quotientCoordinates b f linear p complete nodup factor q) = q := by
  obtain ⟨a, rfl⟩ := mk_surjective f q
  apply Quot.sound
  apply (same_class_iff b f linear p complete nodup factor _ a).2
  exact read_reconstructed b f linear p complete nodup factor (reducedCoordinates b f p a)

theorem coordinates_add (q q' : PairingQuotient f) :
    quotientCoordinates b f linear p complete nodup factor (q + q') = fun i =>
      quotientCoordinates b f linear p complete nodup factor q i +
        quotientCoordinates b f linear p complete nodup factor q' i := by
  obtain ⟨a, rfl⟩ := mk_surjective f q
  obtain ⟨c, rfl⟩ := mk_surjective f q'
  change reducedCoordinates b f p (a + c) = _
  have traceAdd : traceColumn b f (a + c) = fun j => traceColumn b f a j + traceColumn b f c j := by
    funext j
    unfold traceColumn
    rw [Semiring.right_distrib, f.map_add]
  unfold reducedCoordinates
  rw [traceAdd, p.read_add]
  rfl

theorem coordinates_scale (r : R) (q : PairingQuotient f) :
    quotientCoordinates b f linear p complete nodup factor (mk f (b.scalars.run r) * q) = fun i =>
      r * quotientCoordinates b f linear p complete nodup factor q i := by
  obtain ⟨a, rfl⟩ := mk_surjective f q
  change reducedCoordinates b f p (b.scalars.run r * a) = _
  have traceScale : traceColumn b f (b.scalars.run r * a) = fun j => r * traceColumn b f a j := by
    funext j
    unfold traceColumn
    rw [Semiring.mul_assoc, linear]
  unfold reducedCoordinates
  rw [traceScale, p.read_scale]
  rfl

end Pivot
end FinitePairingCoordinates

#print axioms FinitePairingCoordinates.radical_iff_trace_zero
#print axioms FinitePairingCoordinates.radical_graph
#print axioms FinitePairingCoordinates.same_class_iff
#print axioms FinitePairingCoordinates.read_reconstructed
#print axioms FinitePairingCoordinates.reconstruct_read
#print axioms FinitePairingCoordinates.coordinates_add
#print axioms FinitePairingCoordinates.coordinates_scale
