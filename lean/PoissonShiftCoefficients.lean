import PoissonShiftCommutation
import SpectralCoefficients

/-! Distinct numerical shifts imply coefficientwise commutation. The
root bound is applied to each actual PBW coordinate of the symmetric
superalgebra, so no finite-dimensionality assumption is needed. -/
namespace PoissonShiftCoefficients

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonLaws PoissonShiftCommutation
open SymmetricTranslation (Offset shift)
open PBWBasisCoordinates (coefficient sumAt representative)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

/-- Horner evaluation of coefficients in increasing order of parameter
degree, with scalars acting through the concrete coefficient embedding. -/
def eval (t : K) : List (S K m n) → S K m n
  | [] => 0
  | a :: xs => a + (coeff t : S K m n)*eval t xs

private theorem nodes_distinct (s : K) (d : Nat) :
    ((List.range d).map (fun i => s + ((i+1 : Nat) : K))).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j neq h
  have cast : (((i+1 : Nat) : K)) = (((j+1 : Nat) : K)) := by grind
  have h := (IsCharP.natCast_ext_iff (α := K) (p := 0)).mp cast
  simp only [Nat.mod_zero] at h
  exact neq (Nat.succ.inj h)

private theorem nodes_off (s : K) (d : Nat) :
    ∀ x ∈ (List.range d).map (fun i => s + ((i+1 : Nat) : K)), x ≠ s := by
  intro x hx same
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  have h : (((i+1 : Nat) : K)) = 0 := by grind
  exact Field.natCast_ne_zero (Nat.succ_ne_zero i) h

private theorem coordinate_zero (w : RootWord m n) : coefficient false (0 : S K m n) w = 0 :=
  PBWBasisCoordinates.coefficient_eq_sumAt false (MatrixPBWTheorem.independent false) 0 [] rfl w

private theorem coordinate_add (x y : S K m n) (w : RootWord m n) :
    coefficient false (x+y) w = coefficient false x w + coefficient false y w := by
  let xs := representative false x
  let ys := representative false y
  have he : combination false (xs++ys) = x+y := by
    rw [combination_append, PBWBasisCoordinates.representative_combination,
      PBWBasisCoordinates.representative_combination]
  rw [PBWBasisCoordinates.coefficient_eq_sumAt false (MatrixPBWTheorem.independent false) _ _ he,
    PBWBasisCoordinates.sumAt_append]
  rfl

omit [IsCharP K 0] in
private theorem sumAt_scale (t : K) (xs : List (K × RootWord m n)) (w : RootWord m n) :
    sumAt (xs.map fun a => (t*a.1,a.2)) w = t*sumAt xs w := by
  induction xs with
  | nil => exact (Semiring.mul_zero _).symm
  | cons a xs ih =>
    simp only [List.map_cons, PBWBasisCoordinates.sumAt_cons, ih, Semiring.left_distrib]
    by_cases h : a.2 = w <;> simp [h, Semiring.mul_zero]

private theorem coordinate_scale (t : K) (x : S K m n) (w : RootWord m n) :
    coefficient false ((coeff t : S K m n)*x) w = t*coefficient false x w := by
  let xs := representative false x
  have he : combination false (xs.map fun a => (t*a.1,a.2)) = (coeff t : S K m n)*x := by
    rw [combination_scale, PBWBasisCoordinates.representative_combination]
  rw [PBWBasisCoordinates.coefficient_eq_sumAt false (MatrixPBWTheorem.independent false) _ _ he,
    sumAt_scale]
  rfl

private theorem coordinate_eval (t : K) (xs : List (S K m n)) (w : RootWord m n) :
    coefficient false (eval t xs) w =
      SpectralCoefficients.evaluate t (xs.map fun x => coefficient false x w) := by
  induction xs with
  | nil => exact coordinate_zero w
  | cons a xs ih =>
    simp only [eval, coordinate_add, coordinate_scale, ih, List.map_cons,
      SpectralCoefficients.evaluate]

private theorem coordinate_ext_zero (x : S K m n) (h : ∀ w, coefficient false x w = 0) : x = 0 := by
  have eq := PBWBasisCoordinates.representative_combination false x
  rw [← eq]
  exact (PBWBasisCoordinates.combination_eq_zero_iff_sumAt false
    (MatrixPBWTheorem.independent false) _).mpr h

/-- A symmetric-algebra valued polynomial which vanishes away from one
parameter has all coefficients zero. -/
theorem coefficients_zero_off (s : K) (xs : List (S K m n))
    (h : ∀ t, t ≠ s → eval t xs = 0) : ∀ a ∈ xs, a = 0 := by
  intro a ha
  apply coordinate_ext_zero
  intro w
  let nodes := (List.range xs.length).map (fun i => s + ((i+1 : Nat) : K))
  let coords := xs.map (fun x => coefficient false x w)
  have size : coords.length ≤ nodes.length := by simp [coords, nodes]
  refine SpectralCoefficients.coefficients_vanish_of_distinct_roots nodes coords
    (nodes_distinct s xs.length) size ?_ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  intro t ht
  change SpectralCoefficients.evaluate t (xs.map fun x => coefficient false x w) = 0
  rw [← coordinate_eval, h t (nodes_off s xs.length t ht), coordinate_zero]

omit [IsCharP K 0] in
private theorem eval_map (f : S K m n → S K m n)
    (add : ∀ a b, f (a+b) = f a+f b)
    (scale : ∀ (t : K) a, f ((coeff t : S K m n)*a) = (coeff t : S K m n)*f a)
    (t : K) (xs : List (S K m n)) : f (eval t xs) = eval t (xs.map f) := by
  induction xs with
  | nil =>
    change f 0 = 0
    have hz := add 0 0
    rw [AddCommMonoid.zero_add] at hz
    grind
  | cons a xs ih =>
    rw [eval, add, scale, ih]
    rfl

omit [IsCharP K 0] in
private theorem bracket_eval_left (B : S K m n → S K m n → S K m n)
    (add : ∀ a b z, B (a+b) z = B a z+B b z)
    (scale : ∀ (t : K) a z, B ((coeff t : S K m n)*a) z = (coeff t : S K m n)*B a z)
    (a : K) (xs : List (S K m n)) (y : S K m n) :
    B (eval a xs) y = eval a (xs.map fun x => B x y) :=
  eval_map (fun x => B x y) (fun u v => add u v y) (fun t x => scale t x y) a xs

omit [IsCharP K 0] in
private theorem bracket_eval_right (B : S K m n → S K m n → S K m n)
    (add : ∀ x a b, B x (a+b) = B x a+B x b)
    (scale : ∀ (t : K) x a, B x ((coeff t : S K m n)*a) = (coeff t : S K m n)*B x a)
    (b : K) (x : S K m n) (ys : List (S K m n)) :
    B x (eval b ys) = eval b (ys.map fun y => B x y) :=
  eval_map (fun y => B x y) (fun u v => add x u v) (fun t y => scale t x y) b ys

theorem coefficients_commute_of_off_diagonal
    (B : S K m n → S K m n → S K m n)
    (al : ∀ a b z, B (a+b) z = B a z+B b z)
    (ar : ∀ x a b, B x (a+b) = B x a+B x b)
    (sl : ∀ (t : K) a z, B ((coeff t : S K m n)*a) z = (coeff t : S K m n)*B a z)
    (sr : ∀ (t : K) x a, B x ((coeff t : S K m n)*a) = (coeff t : S K m n)*B x a)
    (xs ys : List (S K m n)) (zero : ∀ t s, t ≠ s → B (eval t xs) (eval s ys) = 0) :
    ∀ x ∈ xs, ∀ y ∈ ys, B x y = 0 := by
  intro x hx y hy
  apply coefficients_zero_off (0 : K) (ys.map fun z => B x z) ?_ _
    (List.mem_map.mpr ⟨y, hy, rfl⟩)
  intro s _
  rw [← bracket_eval_right B ar sr]
  apply coefficients_zero_off s (xs.map fun z => B z (eval s ys)) ?_ _
    (List.mem_map.mpr ⟨x, hx, rfl⟩)
  intro t distinct
  rw [← bracket_eval_left B al sl]
  exact zero t s distinct

/-- Every coefficient of one shifted invariant commutes with every
coefficient of the other for both Poisson brackets. The hypotheses
describe the polynomial coefficients by their ordinary Horner evaluation. -/
theorem shifted_invariant_coefficients_commute
    (c : Offset K m n) (p q : Bool) {x y : S K m n} (px : Homogeneous p x) (py : Homogeneous q y)
    (ix : Invariant x) (iy : Invariant y) (xs ys : List (S K m n))
    (ex : ∀ t, eval t xs = shift (fun i => t*c i) x)
    (ey : ∀ s, eval s ys = shift (fun i => s*c i) y) :
    ∀ a ∈ xs, ∀ b ∈ ys, poisson a b = 0 ∧ frozen c a b = 0 := by
  have ordinary : ∀ a ∈ xs, ∀ b ∈ ys, poisson a b = 0 := by
    apply coefficients_commute_of_off_diagonal poisson poisson_add_left poisson_add_right
      poisson_scale_left poisson_scale_right xs ys
    intro t s distinct
    rw [ex, ey]
    exact (shifted_invariants_commute c t s distinct p q px py ix iy).1
  have constant : ∀ a ∈ xs, ∀ b ∈ ys, frozen c a b = 0 := by
    apply coefficients_commute_of_off_diagonal (frozen c) (frozen_add_left c) (frozen_add_right c)
      (frozen_scale_left c) (frozen_scale_right c) xs ys
    intro t s distinct
    rw [ex, ey]
    exact (shifted_invariants_commute c t s distinct p q px py ix iy).2
  exact fun a ha b hb => ⟨ordinary a ha b hb, constant a ha b hb⟩

end PoissonShiftCoefficients

#print axioms PoissonShiftCoefficients.coefficients_zero_off
#print axioms PoissonShiftCoefficients.shifted_invariant_coefficients_commute
