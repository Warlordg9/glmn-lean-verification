import Lean

/-! Patching a finite free matrix by its maximal minors. The input
consists of explicit adjugate identities and a unit-ideal combination
of the minors. The conclusion constructs a retraction and proves
saturation over the original ring. -/

namespace SaturatedImage
open Lean.Grind

variable {R : Type} [CommRing R]

def sumOn {I : Type} (indices : List I) (f : I → R) : R :=
  (indices.map f).sum

@[simp] theorem sumOn_nil {I : Type} (f : I → R) : sumOn [] f = 0 := rfl

@[simp] theorem sumOn_cons {I : Type} (a : I) (indices : List I) (f : I → R) :
    sumOn (a :: indices) f = f a + sumOn indices f := rfl

private theorem sumOn_add {I : Type} (indices : List I) (f g : I → R) :
    sumOn indices (fun x => f x + g x) = sumOn indices f + sumOn indices g := by
  induction indices with
  | nil => simp only [sumOn_nil, Semiring.add_zero]
  | cons a rest ih =>
    simp only [sumOn_cons, ih]
    grind

private theorem mul_sumOn {I : Type} (indices : List I) (a : R) (f : I → R) :
    a * sumOn indices f = sumOn indices (fun x => a * f x) := by
  induction indices with
  | nil => simp only [sumOn_nil, Semiring.mul_zero]
  | cons x rest ih => simp only [sumOn_cons, Semiring.left_distrib, ih]

private theorem sumOn_mul {I : Type} (indices : List I) (a : R) (f : I → R) :
    sumOn indices f * a = sumOn indices (fun x => f x * a) := by
  rw [CommSemiring.mul_comm, mul_sumOn]
  simp only [CommSemiring.mul_comm a]

private theorem sumOn_zero {I : Type} (indices : List I) :
    sumOn indices (fun _ => (0 : R)) = 0 := by
  induction indices with
  | nil => rfl
  | cons x rest ih => simp only [sumOn_cons, ih, Semiring.add_zero]

private theorem sumOn_congr {I : Type} (indices : List I) {f g : I → R}
    (h : ∀ i ∈ indices, f i = g i) : sumOn indices f = sumOn indices g := by
  induction indices with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumOn_cons, h x (by simp), ih (fun i hi => h i (by simp [hi]))]

private theorem sumOn_swap {I J : Type} (l : List I) (k : List J) (f : I → J → R) :
    sumOn l (fun i => sumOn k (f i)) = sumOn k (fun j => sumOn l (fun i => f i j)) := by
  induction l with
  | nil => simp only [sumOn_nil, sumOn_zero]
  | cons i rest ih => simp only [sumOn_cons, sumOn_add, ih]

private theorem sumOn_diagonal {I : Type} [DecidableEq I] (indices : List I)
    (nodup : indices.Nodup) (i : I) (d : R) (x : I → R) :
    sumOn indices (fun j => (if i = j then d else 0) * x j) =
      if i ∈ indices then d * x i else 0 := by
  induction indices with
  | nil => simp only [sumOn_nil, List.not_mem_nil, ite_false]
  | cons j rest ih =>
    obtain ⟨hj, hrest⟩ := List.nodup_cons.mp nodup
    by_cases h : i = j
    · subst j
      simp only [sumOn_cons, ih hrest, ite_eq_right hj, Semiring.add_zero,
        List.mem_cons_self, ite_true]
    · simp only [sumOn_cons, ite_false, Semiring.zero_mul, AddCommMonoid.zero_add,
        ih hrest, List.mem_cons, h, false_or]

def applyMatrix {I J : Type} (indices : List I) (A : J → I → R) (x : I → R) (j : J) : R :=
  sumOn indices (fun i => A j i * x i)

def mulMatrix {I J K : Type} (middle : List J)
    (B : K → J → R) (A : J → I → R) (k : K) (i : I) : R :=
  sumOn middle (fun j => B k j * A j i)

theorem applyMatrix_mulMatrix {I J K : Type} (cols : List I) (middle : List J)
    (B : K → J → R) (A : J → I → R) (x : I → R) (k : K) :
    applyMatrix middle B (applyMatrix cols A x) k =
      applyMatrix cols (mulMatrix middle B A) x k := by
  unfold applyMatrix mulMatrix
  simp only [mul_sumOn, sumOn_mul, Semiring.mul_assoc]
  exact sumOn_swap middle cols (fun j i => B k j * (A j i * x i))

theorem applyMatrix_scaled {I J : Type} (cols : List I) (A : J → I → R)
    (a : R) (x : I → R) (j : J) :
    applyMatrix cols A (fun i => a * x i) j = a * applyMatrix cols A x j := by
  rw [applyMatrix, applyMatrix, mul_sumOn]
  apply sumOn_congr
  intro i _
  grind

theorem applyMatrix_add {I J : Type} (cols : List I) (A : J → I → R)
    (x y : I → R) (j : J) :
    applyMatrix cols A (fun i => x i + y i) j =
      applyMatrix cols A x j + applyMatrix cols A y j := by
  simp only [applyMatrix, Semiring.left_distrib, sumOn_add]

/-- A square restriction of the rectangular matrix together with the
coefficient identity satisfied by its adjugate. -/
structure Minor {I J : Type} [DecidableEq I] (cols : List I) (A : J → I → R) where
  rows : I → J
  adjugate : I → I → R
  determinant : R
  adjugate_mul : ∀ i j,
    mulMatrix cols adjugate (fun k l => A (rows k) l) i j =
      if i = j then determinant else 0

namespace Minor

variable {I J : Type} [DecidableEq I] {cols : List I} {A : J → I → R}

def numerator (m : Minor cols A) (y : J → R) (i : I) : R :=
  applyMatrix cols m.adjugate (fun j => y (m.rows j)) i

theorem numerator_apply (m : Minor cols A) (complete : ∀ i, i ∈ cols)
    (nodup : cols.Nodup) (x : I → R) (i : I) :
    m.numerator (applyMatrix cols A x) i = m.determinant * x i := by
  change applyMatrix cols m.adjugate (applyMatrix cols (fun j k => A (m.rows j) k) x) i = _
  rw [applyMatrix_mulMatrix]
  unfold applyMatrix
  simp only [m.adjugate_mul, sumOn_diagonal cols nodup, complete i, ite_true]

theorem numerator_scaled (m : Minor cols A) (a : R) (y : J → R) (i : I) :
    m.numerator (fun j => a * y j) i = a * m.numerator y i :=
  applyMatrix_scaled cols m.adjugate a (fun j => y (m.rows j)) i

theorem numerator_add (m : Minor cols A) (x y : J → R) (i : I) :
    m.numerator (fun j => x j + y j) i = m.numerator x i + m.numerator y i :=
  applyMatrix_add cols m.adjugate (fun j => x (m.rows j)) (fun j => y (m.rows j)) i

/-- A unit-ideal combination of the maximal minors gives an explicit
global retraction by adding their scaled adjugates. -/
def retraction (patch : List (R × Minor cols A)) (y : J → R) (i : I) : R :=
  sumOn patch (fun entry => entry.1 * entry.2.numerator y i)

theorem retraction_apply (patch : List (R × Minor cols A))
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (unitIdeal : sumOn patch (fun entry => entry.1 * entry.2.determinant) = 1)
    (x : I → R) : retraction patch (applyMatrix cols A x) = x := by
  funext i
  unfold retraction
  simp only [numerator_apply _ complete nodup, ← Semiring.mul_assoc,
    ← sumOn_mul, unitIdeal, Semiring.one_mul]

theorem retraction_scaled (patch : List (R × Minor cols A)) (a : R) (y : J → R) :
    retraction patch (fun j => a * y j) = fun i => a * retraction patch y i := by
  funext i
  simp only [retraction, numerator_scaled, mul_sumOn]
  apply sumOn_congr
  intro entry _
  grind

theorem retraction_add (patch : List (R × Minor cols A)) (x y : J → R) :
    retraction patch (fun j => x j + y j) = fun i => retraction patch x i + retraction patch y i := by
  funext i
  simp only [retraction, numerator_add, Semiring.left_distrib, sumOn_add]

/-- If multiplying a vector by a regular scalar puts it in the matrix
image, the vector was already in the image. No inversion of the scalar
or specialization of the image is involved. -/
theorem saturated_image (patch : List (R × Minor cols A))
    (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (unitIdeal : sumOn patch (fun entry => entry.1 * entry.2.determinant) = 1)
    (a : R) (regular : ∀ x y, a * x = a * y → x = y) (y : J → R)
    (mulMem : ∃ x, applyMatrix cols A x = fun j => a * y j) :
    ∃ x, applyMatrix cols A x = y := by
  obtain ⟨x, hx⟩ := mulMem
  have recover := retraction_apply patch complete nodup unitIdeal x
  rw [hx, retraction_scaled] at recover
  refine ⟨retraction patch y, ?_⟩
  funext j
  apply regular
  rw [← applyMatrix_scaled, recover]
  exact congrFun hx j

end Minor
end SaturatedImage

#print axioms SaturatedImage.applyMatrix_mulMatrix
#print axioms SaturatedImage.Minor.numerator_apply
#print axioms SaturatedImage.Minor.retraction_apply
#print axioms SaturatedImage.Minor.saturated_image
