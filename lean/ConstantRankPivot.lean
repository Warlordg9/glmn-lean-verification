import SaturatedImage

/-! Coordinate splitting for a matrix of constant rank. A unit pivot
minor supplies a retraction. Dependence over an injective field
extension computes the missing columns over the base ring, and the
resulting block identities survive any specialization. -/

namespace ConstantRankPivot
open Lean.Grind
open SaturatedImage

variable {R S K I J E : Type} [CommRing R] [CommRing S]

structure RingMap (R S : Type) [CommRing R] [CommRing S] where
  run : R → S
  zero : run 0 = 0
  one : run 1 = 1
  add : ∀ a b, run (a + b) = run a + run b
  mul : ∀ a b, run (a * b) = run a * run b

def mapMatrix (f : RingMap R S) (A : J → I → R) : J → I → S :=
  fun j i => f.run (A j i)

theorem map_sum (f : RingMap R S) (indices : List I) (a : I → R) :
    f.run (sumOn indices a) = sumOn indices (fun i => f.run (a i)) := by
  induction indices with
  | nil => exact f.zero
  | cons i rest ih => rw [sumOn_cons, f.add, ih, sumOn_cons]

theorem map_apply (f : RingMap R S) (indices : List I) (A : J → I → R)
    (x : I → R) (j : J) :
    f.run (applyMatrix indices A x j) =
      applyMatrix indices (mapMatrix f A) (fun i => f.run (x i)) j := by
  simp only [applyMatrix, map_sum, f.mul, mapMatrix]

theorem map_mulMatrix (f : RingMap R S) (indices : List I) (A : J → I → R)
    (B : I → E → R) (j : J) (e : E) :
    f.run (mulMatrix indices A B j e) =
      mulMatrix indices (mapMatrix f A) (mapMatrix f B) j e := by
  simp only [mulMatrix, map_sum, f.mul, mapMatrix]

section Pivot
variable [DecidableEq I] {cols : List I} {A : J → I → R}

structure UnitPivot (cols : List I) (A : J → I → R) where
  minor : Minor cols A
  inverseDet : R
  unit : inverseDet * minor.determinant = 1

namespace UnitPivot

def readCoordinates (p : UnitPivot cols A) (y : J → R) : I → R :=
  fun i => p.inverseDet * p.minor.numerator y i

theorem read_image (p : UnitPivot cols A) (complete : ∀ i, i ∈ cols)
    (nodup : cols.Nodup) (x : I → R) :
    p.readCoordinates (applyMatrix cols A x) = x := by
  funext i
  rw [readCoordinates, p.minor.numerator_apply complete nodup, ← Semiring.mul_assoc,
    p.unit, Semiring.one_mul]

theorem read_scale (p : UnitPivot cols A) (a : R) (y : J → R) :
    p.readCoordinates (fun j => a * y j) = fun i => a * p.readCoordinates y i := by
  funext i
  simp only [readCoordinates, p.minor.numerator_scaled]
  grind

theorem read_add (p : UnitPivot cols A) (y z : J → R) :
    p.readCoordinates (fun j => y j + z j) =
      fun i => p.readCoordinates y i + p.readCoordinates z i := by
  funext i
  simp only [readCoordinates, p.minor.numerator_add, Semiring.left_distrib]

theorem read_zero (p : UnitPivot cols A) :
    p.readCoordinates (fun _ => 0) = fun _ => 0 := by
  have h := p.read_scale 0 (fun _ => 0)
  simpa only [Semiring.zero_mul] using h

theorem read_sub (p : UnitPivot cols A) (y z : J → R) :
    p.readCoordinates (fun j => y j - z j) =
      fun i => p.readCoordinates y i - p.readCoordinates z i := by
  have add := p.read_add (fun j => y j - z j) z
  have eq : (fun j => y j - z j + z j) = y := by
    funext j
    grind
  rw [eq] at add
  funext i
  have point := congrFun add i
  grind

def specialize (p : UnitPivot cols A) (f : RingMap R S) : UnitPivot cols (mapMatrix f A) where
  minor := {
    rows := p.minor.rows
    adjugate := mapMatrix f p.minor.adjugate
    determinant := f.run p.minor.determinant
    adjugate_mul := by
      intro i j
      have h := map_mulMatrix f cols p.minor.adjugate (fun i k => A (p.minor.rows i) k) i j
      rw [p.minor.adjugate_mul] at h
      change mulMatrix cols (mapMatrix f p.minor.adjugate)
        (mapMatrix f (fun k l => A (p.minor.rows k) l)) i j = _
      rw [← h]
      by_cases eq : i = j <;> simp [eq, f.zero]
  }
  inverseDet := f.run p.inverseDet
  unit := by
    rw [← f.mul, p.unit, f.one]

theorem specialize_read (p : UnitPivot cols A) (f : RingMap R S) (y : J → R) :
    (p.specialize f).readCoordinates (fun j => f.run (y j)) =
      fun i => f.run (p.readCoordinates y i) := by
  funext i
  unfold readCoordinates
  rw [f.mul]
  have eq := map_apply f cols p.minor.adjugate (fun j => y (p.minor.rows j)) i
  exact congrArg (f.run p.inverseDet * ·) eq.symm

/-- In a unit pivot chart, a column in the generic span is already in
the original span. Its coefficients are the pivot coordinates. -/
theorem of_generic_span (p : UnitPivot cols A) (complete : ∀ i, i ∈ cols)
    (nodup : cols.Nodup) (f : RingMap R S) (injective : Function.Injective f.run)
    (b : J → R) (coefs : I → S)
    (generic : applyMatrix cols (mapMatrix f A) coefs = fun j => f.run (b j)) :
    applyMatrix cols A (p.readCoordinates b) = b := by
  have trace := congrArg (p.specialize f).readCoordinates generic
  rw [(p.specialize f).read_image complete nodup, p.specialize_read f b] at trace
  funext j
  apply injective
  rw [map_apply, ← trace, generic]

/-- A nontrivial relation over the extension field must involve the
extra column with a nonzero coefficient. Solving that relation proves
membership in the generic span. -/
theorem generic_span_of_dependence [Field K] (p : UnitPivot cols A)
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup) (f : RingMap R K)
    (b : J → R) (coefs : I → K) (c : K)
    (nontrivial : c ≠ 0 ∨ ∃ i, coefs i ≠ 0)
    (dependence : ∀ j, applyMatrix cols (mapMatrix f A) coefs j + c * f.run (b j) = 0) :
    ∃ coefficients : I → K,
      applyMatrix cols (mapMatrix f A) coefficients = fun j => f.run (b j) := by
  have hn : c ≠ 0 := by
    intro hc
    have allZero : applyMatrix cols (mapMatrix f A) coefs = fun _ => 0 := by
      funext j
      simpa only [hc, Semiring.zero_mul, Semiring.add_zero] using dependence j
    have allCoefficientsZero := congrArg (p.specialize f).readCoordinates allZero
    rw [(p.specialize f).read_image complete nodup, (p.specialize f).read_zero] at allCoefficientsZero
    rcases nontrivial with h | ⟨i, hi⟩
    · exact h hc
    · exact hi (congrFun allCoefficientsZero i)
  refine ⟨fun i => (-c⁻¹) * coefs i, ?_⟩
  funext j
  rw [applyMatrix_scaled]
  have inverse := Field.inv_mul_cancel hn
  have point := dependence j
  calc
    (-c⁻¹) * applyMatrix cols (mapMatrix f A) coefs j =
        (-c⁻¹) * (-(c * f.run (b j))) := by grind
    _ = _ := by grind

def extraCoordinates (p : UnitPivot cols A) (B : J → E → R) : I → E → R :=
  fun i e => p.readCoordinates (fun j => B j e) i

/-- This is the concrete consequence of the generic rank bound for all
extra columns of a matrix in a unit pivot chart. -/
theorem factorization_of_generic_rank [Field K] (p : UnitPivot cols A)
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup) (f : RingMap R K)
    (injective : Function.Injective f.run) (B : J → E → R)
    (rankBound : ∀ e : E, ∃ coefs : I → K, ∃ c : K,
      (c ≠ 0 ∨ ∃ i, coefs i ≠ 0) ∧
      ∀ j, applyMatrix cols (mapMatrix f A) coefs j + c * f.run (B j e) = 0) :
    B = mulMatrix cols A (p.extraCoordinates B) := by
  funext j e
  obtain ⟨coefs, c, nontrivial, relation⟩ := rankBound e
  obtain ⟨solution, eq⟩ := p.generic_span_of_dependence complete nodup f
    (fun j => B j e) coefs c nontrivial relation
  have descend := p.of_generic_span complete nodup f injective (fun j => B j e) solution eq
  exact (congrFun descend j).symm

/-- Unlike membership in the generic span, the split column equations
are preserved by arbitrary ring maps, including injectivity failures
on the specialized base. -/
theorem specialize_factorization (p : UnitPivot cols A) (B : J → E → R)
    (factor : B = mulMatrix cols A (p.extraCoordinates B)) (f : RingMap R S) :
    mapMatrix f B = mulMatrix cols (mapMatrix f A)
      ((p.specialize f).extraCoordinates (mapMatrix f B)) := by
  have projection :
      (p.specialize f).extraCoordinates (mapMatrix f B) =
        mapMatrix f (p.extraCoordinates B) := by
    funext i e
    exact congrFun (p.specialize_read f (fun j => B j e)) i
  rw [projection]
  funext j e
  rw [← map_mulMatrix]
  apply congrArg f.run
  exact congrFun (congrFun factor j) e

def fullMap (extras : List E) (B : J → E → R)
    (x : I → R) (y : E → R) : J → R :=
  fun j => applyMatrix cols A x j + applyMatrix extras B y j

/-- In the split pivot chart the full map is exactly A(x+Cy). -/
theorem full_factorization (p : UnitPivot cols A) (extras : List E) (B : J → E → R)
    (factor : B = mulMatrix cols A (p.extraCoordinates B)) (x : I → R) (y : E → R) :
    fullMap (cols := cols) (A := A) extras B x y =
      applyMatrix cols A (fun i => x i + applyMatrix extras (p.extraCoordinates B) y i) := by
  have secondary (j : J) : applyMatrix extras B y j =
      applyMatrix cols A (applyMatrix extras (p.extraCoordinates B) y) j := by
    rw [applyMatrix_mulMatrix, ← factor]
  funext j
  unfold fullMap
  rw [applyMatrix_add, secondary]

omit [DecidableEq I] in
private theorem applied_zero (B : J → I → R) :
    applyMatrix cols B (fun _ => 0) = fun _ => 0 := by
  funext j
  have h := applyMatrix_scaled cols B 0 (fun _ => 0) j
  simpa only [Semiring.zero_mul] using h

theorem full_kernel (p : UnitPivot cols A) (extras : List E) (B : J → E → R)
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (factor : B = mulMatrix cols A (p.extraCoordinates B)) (x : I → R) (y : E → R) :
    fullMap (cols := cols) (A := A) extras B x y = (fun _ => 0) ↔
      x = fun i => -(applyMatrix extras (p.extraCoordinates B) y i) := by
  rw [p.full_factorization extras B factor x y]
  constructor
  · intro h
    have hread := congrArg p.readCoordinates h
    rw [p.read_image complete nodup, p.read_zero] at hread
    funext i
    have eq := congrFun hread i
    grind
  · intro hx
    have sumZero : (fun i => x i + applyMatrix extras (p.extraCoordinates B) y i) = fun _ => 0 := by
      rw [hx]
      funext i
      exact Ring.neg_add_cancel _
    rw [sumZero, applied_zero]

/-- The image of the full map is the image of the pivot columns. It
has the canonical splitting given by reading the pivot coordinates. -/
theorem full_image (p : UnitPivot cols A) (extras : List E) (B : J → E → R)
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (factor : B = mulMatrix cols A (p.extraCoordinates B)) (z : J → R) :
    (∃ (x : I → R) (y : E → R), fullMap (cols := cols) (A := A) extras B x y = z) ↔
      applyMatrix cols A (p.readCoordinates z) = z := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [p.full_factorization extras B factor x y] at h
    rw [← h, p.read_image complete nodup]
  · intro h
    refine ⟨p.readCoordinates z, fun _ => 0, ?_⟩
    have zero := applied_zero (cols := extras) B
    funext j
    unfold fullMap
    rw [zero, Semiring.add_zero]
    exact congrFun h j

theorem split_complement (p : UnitPivot cols A)
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup) (z : J → R) :
    p.readCoordinates (fun j => z j - applyMatrix cols A (p.readCoordinates z) j) = fun _ => 0 := by
  rw [p.read_sub, p.read_image complete nodup]
  funext i
  grind

/-- Once the pivot chart is split, its full image is saturated with
respect to every regular scalar in the base ring. -/
theorem full_image_saturated (p : UnitPivot cols A) (extras : List E) (B : J → E → R)
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (factor : B = mulMatrix cols A (p.extraCoordinates B))
    (s : R) (regular : ∀ a b, s * a = s * b → a = b) (z : J → R)
    (scaled : ∃ (x : I → R) (y : E → R), fullMap (cols := cols) (A := A) extras B x y =
      fun j => s * z j) :
    ∃ (x : I → R) (y : E → R), fullMap (cols := cols) (A := A) extras B x y = z := by
  apply (p.full_image extras B complete nodup factor z).2
  have h := (p.full_image extras B complete nodup factor (fun j => s * z j)).1 scaled
  rw [p.read_scale] at h
  funext j
  apply regular
  rw [← applyMatrix_scaled]
  exact congrFun h j

/-- The explicit description of the kernel as a graph survives
specialization. No separate flatness premise is used at the chosen
unit pivot chart. -/
theorem specialized_kernel (p : UnitPivot cols A) (extras : List E) (B : J → E → R)
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (factor : B = mulMatrix cols A (p.extraCoordinates B)) (f : RingMap R S)
    (x : I → S) (y : E → S) :
    fullMap (cols := cols) (A := mapMatrix f A) extras (mapMatrix f B) x y = (fun _ => 0) ↔
      x = fun i => -(applyMatrix extras (mapMatrix f (p.extraCoordinates B)) y i) := by
  have factorS := p.specialize_factorization B factor f
  have coordinatesS :
      (p.specialize f).extraCoordinates (mapMatrix f B) =
        mapMatrix f (p.extraCoordinates B) := by
    funext i e
    exact congrFun (p.specialize_read f (fun j => B j e)) i
  rw [← coordinatesS]
  exact (p.specialize f).full_kernel extras (mapMatrix f B) complete nodup factorS x y

end UnitPivot
end Pivot
end ConstantRankPivot

#print axioms ConstantRankPivot.UnitPivot.read_image
#print axioms ConstantRankPivot.UnitPivot.specialize_read
#print axioms ConstantRankPivot.UnitPivot.of_generic_span
#print axioms ConstantRankPivot.UnitPivot.factorization_of_generic_rank
#print axioms ConstantRankPivot.UnitPivot.specialize_factorization
#print axioms ConstantRankPivot.UnitPivot.full_kernel
#print axioms ConstantRankPivot.UnitPivot.full_image
#print axioms ConstantRankPivot.UnitPivot.split_complement
#print axioms ConstantRankPivot.UnitPivot.full_image_saturated
#print axioms ConstantRankPivot.UnitPivot.specialized_kernel
