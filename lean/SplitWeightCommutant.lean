import ConstantRankPivot
import PolynomialEquality

/-! From separated joint weights in a splitting field to the image of
a matrix over the original coefficient ring. The diagonal interpolation
is explicit, and the descent uses only a unit-ideal certificate for the
maximal minors. This argument makes no assertion about the commutant of
a singular specialization. -/
namespace SplitWeightCommutant
open Lean.Grind
open SaturatedImage ConstantRankPivot

section Interpolation
variable {K W T : Type} [Field K]

/-- The diagonal functions that belong to a candidate algebra in a
joint eigenbasis. The operations are pointwise. -/
structure DiagonalAlgebra (member : (W → K) → Prop) : Prop where
  constants : ∀ a : K, member (fun _ => a)
  add : ∀ v w, member v → member w → member (fun i => v i + w i)
  sub : ∀ v w, member v → member w → member (fun i => v i - w i)
  mul : ∀ v w, member v → member w → member (fun i => v i * w i)

variable {member : (W → K) → Prop} (d : DiagonalAlgebra member)
variable (weights : T → W → K) (inside : ∀ t, member (weights t))
variable (separate : ∀ i j, i ≠ j → ∃ t, weights t i ≠ weights t j)

include d inside separate in
private theorem projectors_on (i : W) (indices : List W) :
    ∃ e : W → K, member e ∧ e i = 1 ∧ ∀ j ∈ indices, j ≠ i → e j = 0 := by
  classical
  induction indices with
  | nil => exact ⟨fun _ => 1, d.constants 1, rfl, by simp⟩
  | cons j rest ih =>
    obtain ⟨e, he, hei, hezero⟩ := ih
    by_cases same : j = i
    · refine ⟨e, he, hei, ?_⟩
      intro k hk hki
      rcases List.mem_cons.1 hk with eq | tail
      · exact False.elim (hki (eq.trans same))
      · exact hezero k tail hki
    · obtain ⟨t, distinct⟩ := separate i j (Ne.symm same)
      let c := weights t i - weights t j
      have cn : c ≠ 0 := by dsimp [c]; grind
      let factor := fun k => c⁻¹ * (weights t k - weights t j)
      have hf : member factor := d.mul _ _ (d.constants _) (d.sub _ _ (inside t) (d.constants _))
      have hfi : factor i = 1 := Field.inv_mul_cancel cn
      have hfj : factor j = 0 := by simp [factor, AddCommGroup.sub_self, Semiring.mul_zero]
      refine ⟨fun k => e k * factor k, d.mul _ _ he hf, ?_, ?_⟩
      · change e i * factor i = 1
        rw [hei, hfi, Semiring.one_mul]
      · intro k hk hki
        change e k * factor k = 0
        rcases List.mem_cons.1 hk with rfl | tail
        · rw [hfj, Semiring.mul_zero]
        · rw [hezero k tail hki, Semiring.zero_mul]

private theorem sum_on_single [DecidableEq W] (indices : List W) (i : W) (x : K)
    (nodup : indices.Nodup) :
    sumOn indices (fun j => if i = j then x else 0) = if i ∈ indices then x else 0 := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.1 nodup
    by_cases same : i = j
    · subst j
      simp only [sumOn_cons, ite_true, ih distinct, ite_eq_right absent,
        List.mem_cons_self, Semiring.add_zero]
    · simp only [sumOn_cons, ih distinct, List.mem_cons, same, false_or, ite_false,
        AddCommMonoid.zero_add]

include d inside separate in
/-- The jointly separating weights generate all functions on a finite
set of joint eigenlines. -/
theorem all_diagonals (indices : List W) (complete : ∀ i, i ∈ indices)
    (nodup : indices.Nodup) (x : W → K) : member x := by
  classical
  have isolate (i : W) : ∃ e : W → K, member e ∧ ∀ j, e j = if j = i then 1 else 0 := by
    obtain ⟨e, he, hei, hezero⟩ := projectors_on d weights inside separate i indices
    refine ⟨e, he, ?_⟩
    intro j
    by_cases eq : j = i
    · subst j
      simpa only [ite_true] using hei
    · simpa only [eq, ite_false] using hezero j (complete j) eq
  let e (i : W) := Classical.choose (isolate i)
  have he (i : W) : member (e i) ∧ ∀ j, e i j = if j = i then 1 else 0 :=
    Classical.choose_spec (isolate i)
  have sumMember (ls : List W) : member (fun j => sumOn ls (fun i => x i * e i j)) := by
    induction ls with
    | nil => exact d.constants 0
    | cons i rest ih => exact d.add _ _ (d.mul _ _ (d.constants (x i)) (he i).1) ih
  have sumEq : (fun j => sumOn indices (fun i => x i * e i j)) = x := by
    funext j
    have term (i : W) : x i * e i j = if j = i then x j else 0 := by
      rw [(he i).2]
      by_cases eq : j = i
      · subst i
        simp [Semiring.mul_one]
      · simp [eq, Semiring.mul_zero]
    simp only [term, sum_on_single indices j (x j) nodup, complete j, ite_true]
  exact sumEq ▸ sumMember indices

end Interpolation

section Descent
variable {R K I J : Type} [CommRing R] [CommRing K] [DecidableEq I]
variable {cols : List I} {A : J → I → R}

private def extendMinor (s : RingMap R K) (m : Minor cols A) : Minor cols (mapMatrix s A) where
  rows := m.rows
  adjugate := mapMatrix s m.adjugate
  determinant := s.run m.determinant
  adjugate_mul := by
    intro i j
    change mulMatrix cols (mapMatrix s m.adjugate)
      (mapMatrix s (fun k l => A (m.rows k) l)) i j = _
    rw [← map_mulMatrix s cols m.adjugate (fun k l => A (m.rows k) l), m.adjugate_mul]
    by_cases eq : i = j <;> simp [eq, s.zero]

private def extendPatch (s : RingMap R K) (patch : List (R × Minor cols A)) :
    List (K × Minor cols (mapMatrix s A)) :=
  patch.map (fun entry => (s.run entry.1, extendMinor s entry.2))

private theorem extendPatch_unit (s : RingMap R K) (patch : List (R × Minor cols A))
    (unitIdeal : sumOn patch (fun entry => entry.1 * entry.2.determinant) = 1) :
    sumOn (extendPatch s patch) (fun entry => entry.1 * entry.2.determinant) = 1 := by
  have eq := congrArg s.run unitIdeal
  rw [map_sum, s.one] at eq
  simpa only [extendPatch, extendMinor, sumOn, List.map_map, Function.comp_def, s.mul] using eq

private theorem extendPatch_retraction (s : RingMap R K)
    (patch : List (R × Minor cols A)) (y : J → R) :
    Minor.retraction (extendPatch s patch) (fun j => s.run (y j)) =
      fun i => s.run (Minor.retraction patch y i) := by
  funext i
  unfold Minor.retraction
  rw [map_sum]
  simp only [extendPatch, extendMinor, sumOn, List.map_map, Function.comp_def, s.mul]
  congr 1
  apply List.map_congr_left
  intro entry _
  apply congrArg (s.run entry.1 * ·)
  exact (map_apply s cols entry.2.adjugate (fun j => y (entry.2.rows j)) i).symm

/-- Descend actual generic membership in the image using the glued
retraction over the original ring. The extension need not be the
fraction field, and no choice of denominators is required. -/
theorem membership_of_extension (s : RingMap R K) (injective : Function.Injective s.run)
    (patch : List (R × Minor cols A)) (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (unitIdeal : sumOn patch (fun entry => entry.1 * entry.2.determinant) = 1)
    (y : J → R) (v : I → K)
    (generic : applyMatrix cols (mapMatrix s A) v = fun j => s.run (y j)) :
    applyMatrix cols A (Minor.retraction patch y) = y := by
  have h := congrArg (Minor.retraction (extendPatch s patch)) generic
  rw [Minor.retraction_apply _ complete nodup (extendPatch_unit s patch unitIdeal),
    extendPatch_retraction] at h
  funext j
  apply injective
  rw [map_apply, ← h, generic]

end Descent

section Commutant
variable {R K I J W T : Type} [CommRing R] [Field K] [DecidableEq I] [DecidableEq W]
variable {cols : List I} {A : J → I → R}

def diagonal (x : W → K) (i j : W) : K := if i = j then x i else 0

def genericDiagonalImage (s : RingMap R K) (cols : List I) (A : J → I → R)
    (asMatrix : (J → K) → W → W → K) (x : W → K) : Prop :=
  ∃ v : I → K, asMatrix (applyMatrix cols (mapMatrix s A) v) = diagonal x

/-- A base-ring centralizer equals the candidate matrix image when
commuting implies entrywise commutation in a separating split basis,
and a unit-ideal minor certificate glues the image over the base. -/
theorem eq_commutant_of_split_weights (s : RingMap R K) (injective : Function.Injective s.run)
    (patch : List (R × Minor cols A)) (complete : ∀ i, i ∈ cols) (nodup : cols.Nodup)
    (unitIdeal : sumOn patch (fun entry => entry.1 * entry.2.determinant) = 1)
    (asMatrix : (J → K) → W → W → K) (matrixInjective : Function.Injective asMatrix)
    (weights : T → W → K) (lines : List W) (allLines : ∀ i, i ∈ lines) (distinctLines : lines.Nodup)
    (separate : ∀ i j, i ≠ j → ∃ t, weights t i ≠ weights t j)
    (diagAlgebra : DiagonalAlgebra (genericDiagonalImage s cols A asMatrix))
    (containsWeights : ∀ t, genericDiagonalImage s cols A asMatrix (weights t))
    (centralizes : (J → R) → Prop)
    (baseInside : ∀ v, centralizes (applyMatrix cols A v))
    (genericCommutes : ∀ y, centralizes y → ∀ t i j,
      weights t i * asMatrix (fun j => s.run (y j)) i j =
        asMatrix (fun j => s.run (y j)) i j * weights t j) (y : J → R) :
    centralizes y ↔ ∃ v, applyMatrix cols A v = y := by
  constructor
  · intro commutes
    let mat := asMatrix (fun j => s.run (y j))
    have diagonalOnly := PolynomialEquality.joint_weight_entry_zero T weights separate mat
      (genericCommutes y commutes)
    have diag : diagonal (fun i => mat i i) = mat := by
      funext i j
      by_cases eq : i = j
      · subst j
        simp [diagonal]
      · simp [diagonal, eq, diagonalOnly i j eq]
    obtain ⟨v, e⟩ := all_diagonals diagAlgebra weights containsWeights separate lines allLines
      distinctLines (fun i => mat i i)
    have generic : applyMatrix cols (mapMatrix s A) v = fun j => s.run (y j) :=
      matrixInjective (e.trans diag)
    exact ⟨_, membership_of_extension s injective patch complete nodup unitIdeal y v generic⟩
  · rintro ⟨v, rfl⟩
    exact baseInside v

end Commutant
end SplitWeightCommutant

#print axioms SplitWeightCommutant.all_diagonals
#print axioms SplitWeightCommutant.membership_of_extension
#print axioms SplitWeightCommutant.eq_commutant_of_split_weights
