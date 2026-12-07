import SymmetricPoissonParity

/-! The full affine pencil on the concrete symmetric superalgebra.
The proof extends the generator calculation by the signed Leibniz rule. -/
namespace AffinePoissonPencil

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonLaws SymmetricPoissonParity
open SymmetricTranslation (Offset shift shift_add shift_mul shift_coeff shift_neg shift_compose shift_inverse)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

omit [IsCharP K 0] in
private theorem shift_signed (c : Offset K m n) (p : Bool) (x : S K m n) :
    shift c (Signed p x) = Signed p (shift c x) := by
  cases p <;> simp [Signed, PBWSupercommutator.signed, shift_neg]

omit [IsCharP K 0] in
private theorem inverse_shift (c : Offset K m n) (x : S K m n) :
    shift (fun i => -c i) (shift c x) = x := by
  rw [shift_compose]
  simpa only [AddCommGroup.neg_add_cancel] using SymmetricTranslation.shift_zero x

theorem translated_add_left (c : Offset K m n) (x y z : S K m n) :
    translated c (x+y) z = translated c x z + translated c y z := by
  simp only [translated, shift_add, poisson_add_left]

theorem translated_add_right (c : Offset K m n) (x y z : S K m n) :
    translated c x (y+z) = translated c x y + translated c x z := by
  simp only [translated, shift_add, poisson_add_right]

theorem translated_scale_right (c : Offset K m n) (t : K) (x y : S K m n) :
    translated c x ((coeff t : S K m n)*y) = (coeff t : S K m n)*translated c x y := by
  simp only [translated, shift_mul, shift_coeff, poisson_scale_right]

private theorem translated_coeff_right (c : Offset K m n) (x : S K m n) (t : K) :
    translated c x (coeff t) = 0 := by
  simp only [translated, shift_coeff, poisson_coeff_right]
  exact shift_coeff _ (0 : K)

theorem translated_super_skew (c : Offset K m n) (p q : Bool) {x y : S K m n}
    (px : Homogeneous p x) (py : Homogeneous q y) :
    translated c x y = Signed (!(p && q)) (translated c y x) := by
  unfold translated
  rw [poisson_super_skew p q (homogeneous_shift _ p px) (homogeneous_shift _ q py), shift_signed]

theorem translated_super_leibniz (c : Offset K m n) (p q : Bool) {x y : S K m n} (z : S K m n)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    translated c x (y*z) = translated c x y*z + Signed (p && q) (y*translated c x z) := by
  unfold translated
  rw [shift_mul, poisson_super_leibniz p q _ (homogeneous_shift _ p px) (homogeneous_shift _ q py),
    shift_add, shift_mul, shift_signed, shift_mul, shift_inverse, shift_inverse]

theorem translated_super_jacobi (c : Offset K m n) (p q : Bool) {x y : S K m n} (z : S K m n)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    translated c x (translated c y z) = translated c (translated c x y) z +
      Signed (p && q) (translated c y (translated c x z)) := by
  unfold translated
  simp only [inverse_shift]
  rw [poisson_super_jacobi p q _ (homogeneous_shift _ p px) (homogeneous_shift _ q py),
    shift_add, shift_signed]

private theorem frozen_coeff_right (c : Offset K m n) (x : S K m n) (t : K) :
    frozen c x (coeff t) = 0 := by
  rw [frozen, translated_coeff_right, poisson_coeff_right, AddCommGroup.sub_self]

theorem frozen_super_skew (c : Offset K m n) (p q : Bool) {x y : S K m n}
    (px : Homogeneous p x) (py : Homogeneous q y) :
    frozen c x y = Signed (!(p && q)) (frozen c y x) := by
  unfold frozen
  rw [translated_super_skew c p q px py, poisson_super_skew p q px py]
  cases p <;> cases q <;> simp [Signed, PBWSupercommutator.signed] <;> grind

theorem frozen_super_leibniz (c : Offset K m n) (p q : Bool) {x y : S K m n} (z : S K m n)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    frozen c x (y*z) = frozen c x y*z + Signed (p && q) (y*frozen c x z) := by
  unfold frozen
  rw [translated_super_leibniz c p q z px py, poisson_super_leibniz p q z px py]
  cases p <;> cases q <;>
    simp [Signed, PBWSupercommutator.signed, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib,
      Semiring.left_distrib, Ring.neg_mul, Ring.mul_neg] <;> grind

private theorem translated_generator_left (c : Offset K m n) (a : Root m n) (x : S K m n) :
    translated c (sGen a) x = SymmetricTranslation.transported c a x := by
  unfold translated SymmetricTranslation.transported
  have eg : shift (fun i => -c i) (sGen (K := K) a) =
      sGen a + coeff (SymmetricTranslation.evenOffset (fun i => -c i) a) :=
    SymmetricTranslation.shift_gen _ _
  rw [eg, poisson_add_left, poisson_coeff_left, AddCommMonoid.add_zero, poisson_generator_left]

private theorem affine_generator_left (t : K) (c : Offset K m n) (a : Root m n) (x : S K m n) :
    translated (fun i => t*c i) (sGen a) x =
      poisson (sGen a) x + (coeff t : S K m n)*frozen c (sGen a) x := by
  rw [translated_generator_left, SymmetricTranslation.linear_pencil, poisson_generator_left,
    frozen_generator_left]

private theorem affine_generator_right (t : K) (c : Offset K m n) (a : Root m n)
    (p : Bool) {x : S K m n} (px : Homogeneous p x) :
    translated (fun i => t*c i) x (sGen a) =
      poisson x (sGen a) + (coeff t : S K m n)*frozen c x (sGen a) := by
  have pa := homogeneous_generator (K := K) a
  rw [translated_super_skew _ p (rootParity a) px pa, affine_generator_left,
    poisson_super_skew p (rootParity a) px pa, frozen_super_skew c p (rootParity a) px pa]
  cases p <;> cases rootParity a <;>
    simp [Signed, PBWSupercommutator.signed, AddCommGroup.neg_add, Ring.mul_neg]

omit [IsCharP K 0] in
private theorem signed_sum_scale (p : Bool) (t : K) (a b c d x z : S K m n) :
    (a + (coeff t : S K m n)*c)*z + Signed p (x*(b + (coeff t : S K m n)*d)) =
      (a*z + Signed p (x*b)) + (coeff t : S K m n)*(c*z + Signed p (x*d)) := by
  have move : x*((coeff t : S K m n)*d) = (coeff t : S K m n)*(x*d) := by
    rw [← Semiring.mul_assoc, ← coeff_central _ t x, Semiring.mul_assoc]
  simp only [Semiring.right_distrib, Semiring.left_distrib, move, Semiring.mul_assoc]
  cases p <;> simp [Signed, PBWSupercommutator.signed, AddCommGroup.neg_add, Ring.mul_neg] <;> grind

private theorem affine_word_right (t : K) (c : Offset K m n)
    (p : Bool) {x : S K m n} (px : Homogeneous p x) (w : List (Root m n)) :
    translated (fun i => t*c i) x (sWord w) =
      poisson x (sWord w) + (coeff t : S K m n)*frozen c x (sWord w) := by
  induction w with
  | nil =>
    change translated (fun i => t*c i) x (coeff (1 : K)) =
      poisson x (coeff (1 : K)) + (coeff t : S K m n)*frozen c x (coeff (1 : K))
    rw [translated_coeff_right, poisson_coeff_right, frozen_coeff_right,
      Semiring.mul_zero, AddCommMonoid.zero_add]
  | cons a w ih =>
    let A : S K m n := sGen a
    let W : S K m n := sWord w
    have pa : Homogeneous (rootParity a) A := homogeneous_generator a
    change translated (fun i => t*c i) x (A*W) =
      poisson x (A*W) + (coeff t : S K m n)*frozen c x (A*W)
    rw [translated_super_leibniz _ p (rootParity a) W px pa, poisson_super_leibniz p (rootParity a) W px pa,
      frozen_super_leibniz c p (rootParity a) W px pa, affine_generator_right t c a p px]
    have hw : translated (fun i => t*c i) x W = poisson x W + (coeff t : S K m n)*frozen c x W := ih
    rw [hw]
    exact signed_sum_scale _ t _ _ _ _ _ _

private theorem affine_of_homogeneous_left (t : K) (c : Offset K m n)
    (p : Bool) {x : S K m n} (px : Homogeneous p x) (y : S K m n) :
    translated (fun i => t*c i) x y = poisson x y + (coeff t : S K m n)*frozen c x y := by
  obtain ⟨ys, nodup, rfl⟩ := PBWBasisCoordinates.finite_combination false y
  clear nodup
  induction ys with
  | nil =>
    change translated (fun i => t*c i) x (coeff (0 : K)) =
      poisson x (coeff (0 : K)) + (coeff t : S K m n)*frozen c x (coeff (0 : K))
    rw [translated_coeff_right, poisson_coeff_right, frozen_coeff_right,
      Semiring.mul_zero, AddCommMonoid.zero_add]
  | cons a ys ih =>
    let A : S K m n := sWord a.2.val
    let Y : S K m n := combination false ys
    change translated (fun i => t*c i) x ((coeff a.1 : S K m n)*A+Y) =
      poisson x ((coeff a.1 : S K m n)*A+Y) +
        (coeff t : S K m n)*frozen c x ((coeff a.1 : S K m n)*A+Y)
    have hA : translated (fun i => t*c i) x A = poisson x A + (coeff t : S K m n)*frozen c x A :=
      affine_word_right t c p px a.2.val
    have hY : translated (fun i => t*c i) x Y = poisson x Y + (coeff t : S K m n)*frozen c x Y := ih
    rw [translated_add_right, translated_scale_right, poisson_add_right, poisson_scale_right,
      frozen_add_right, frozen_scale_right, hA, hY]
    simp only [Semiring.left_distrib]
    rw [← Semiring.mul_assoc (coeff a.1), ← Semiring.mul_assoc (coeff t),
      coeff_central _ a.1 (coeff t)]
    grind

/-- On the full concrete symmetric superalgebra, translation of the
ordinary bracket is affine in the pencil parameter. -/
theorem affine_pencil (t : K) (c : Offset K m n) (x y : S K m n) :
    translated (fun i => t*c i) x y = poisson x y + (coeff t : S K m n)*frozen c x y := by
  obtain ⟨xs, _, eval⟩ := PBWBasisCoordinates.finite_combination false x
  let A : S K m n := combination false (parityWords false xs)
  let B : S K m n := combination false (parityWords true xs)
  have value : x = A+B := eval.symm.trans (split_parity xs)
  have ea : Homogeneous false A :=
    ⟨_, rfl, fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  have eb : Homogeneous true B :=
    ⟨_, rfl, fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  rw [value, translated_add_left, poisson_add_left, frozen_add_left, Semiring.left_distrib,
    affine_of_homogeneous_left t c false ea y, affine_of_homogeneous_left t c true eb y]
  grind

/-- For every scalar, the affine pencil obeys the checked Jacobi identity
on the actual symmetric presentation. -/
theorem affine_pencil_jacobi (t : K) (c : Offset K m n) (p q : Bool) {x y : S K m n} (z : S K m n)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    let B := fun a b => poisson a b + (coeff t : S K m n)*frozen c a b
    B x (B y z) = B (B x y) z + Signed (p && q) (B y (B x z)) := by
  have h := translated_super_jacobi (fun i => t*c i) p q z px py
  simpa only [affine_pencil] using h

end AffinePoissonPencil

#print axioms AffinePoissonPencil.translated_super_jacobi
#print axioms AffinePoissonPencil.frozen_super_skew
#print axioms AffinePoissonPencil.frozen_super_leibniz
#print axioms AffinePoissonPencil.affine_pencil
#print axioms AffinePoissonPencil.affine_pencil_jacobi
