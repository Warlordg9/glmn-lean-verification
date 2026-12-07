import SymmetricPoissonIdentities

/-! Extension of the checked word identities to all parity-homogeneous
elements of the concrete symmetric algebra. -/
namespace SymmetricPoissonLaws

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonIdentities
open PBWSupercommutator (bracket wordParity)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

abbrev Signed (p : Bool) (x : S K m n) : S K m n := PBWSupercommutator.signed p x

/-- An expansion may have different polynomial degrees, provided all its
nonzero terms have the same super parity. -/
def Homogeneous (p : Bool) (x : S K m n) : Prop :=
  ∃ xs : List (K × RootWord m n), combination false xs = x ∧
    ∀ t ∈ xs, wordParity t.2.val = p

private structure Linear (f : S K m n → S K m n) : Prop where
  add : ∀ x y, f (x+y) = f x + f y
  scale : ∀ (c : K) x, f ((coeff c : S K m n)*x) = (coeff c : S K m n)*f x

omit [IsCharP K 0] in
private theorem Linear.zero {f : S K m n → S K m n} (L : Linear f) : f 0 = 0 := by
  have h := L.add 0 0
  rw [AddCommMonoid.zero_add] at h
  grind

omit [IsCharP K 0] in
private theorem Linear.comp {f g : S K m n → S K m n} (F : Linear f) (G : Linear g) :
    Linear (fun x => f (g x)) := by
  constructor
  · intro x y
    rw [G.add, F.add]
  · intro c x
    rw [G.scale, F.scale]

omit [IsCharP K 0] in
private theorem Linear.sum {f g : S K m n → S K m n} (F : Linear f) (G : Linear g) :
    Linear (fun x => f x + g x) := by
  constructor
  · intro x y
    rw [F.add, G.add]
    grind
  · intro c x
    rw [F.scale, G.scale, Semiring.left_distrib]

omit [IsCharP K 0] in
private theorem Linear.diff {f g : S K m n → S K m n} (F : Linear f) (G : Linear g) :
    Linear (fun x => f x - g x) := by
  constructor
  · intro x y
    rw [F.add, G.add]
    grind
  · intro c x
    simp only [F.scale, G.scale, AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

omit [IsCharP K 0] in
private theorem linear_signed (p : Bool) : Linear (fun x : S K m n => Signed p x) := by
  constructor
  · intro x y
    cases p <;> simp [Signed, PBWSupercommutator.signed, AddCommGroup.neg_add]
  · intro c x
    cases p <;> simp [Signed, PBWSupercommutator.signed, Ring.mul_neg]

omit [IsCharP K 0] in
private theorem linear_mul_left (y : S K m n) : Linear (fun x : S K m n => x*y) := by
  exact ⟨fun x z => Semiring.right_distrib x z y, fun c x => Semiring.mul_assoc _ x y⟩

omit [IsCharP K 0] in
private theorem linear_mul_right (x : S K m n) : Linear (fun y : S K m n => x*y) := by
  refine ⟨fun y z => Semiring.left_distrib x y z, ?_⟩
  intro c y
  rw [← Semiring.mul_assoc, ← coeff_central _ c x, Semiring.mul_assoc]

private theorem linear_poisson_left (y : S K m n) : Linear (fun x => poisson x y) :=
  ⟨fun x z => poisson_add_left x z y, fun c x => poisson_scale_left c x y⟩

private theorem linear_poisson_right (x : S K m n) : Linear (fun y => poisson x y) :=
  ⟨fun y z => poisson_add_right x y z, fun c y => poisson_scale_right c x y⟩

omit [IsCharP K 0] in
private theorem combination_zero {f : S K m n → S K m n} (L : Linear f)
    (xs : List (K × RootWord m n)) (h : ∀ t ∈ xs, f (sWord t.2.val) = 0) :
    f (combination false xs) = 0 := by
  induction xs with
  | nil => exact L.zero
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change f ((coeff a.1 : S K m n)*W+V) = 0
    rw [L.add, L.scale, h a (by simp), Semiring.mul_zero,
      ih (fun t ht => h t (by simp [ht])), AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem combination₃_zero {f : S K m n → S K m n → S K m n → S K m n}
    (L₁ : ∀ y z, Linear (fun x => f x y z)) (L₂ : ∀ x z, Linear (fun y => f x y z))
    (L₃ : ∀ x y, Linear (fun z => f x y z)) (xs ys zs : List (K × RootWord m n))
    (h : ∀ a ∈ xs, ∀ b ∈ ys, ∀ c ∈ zs, f (sWord a.2.val) (sWord b.2.val) (sWord c.2.val) = 0) :
    f (combination false xs) (combination false ys) (combination false zs) = 0 := by
  apply combination_zero (L₁ _ _) xs
  intro a ha
  apply combination_zero (L₂ _ _) ys
  intro b hb
  apply combination_zero (L₃ _ _) zs
  intro c hc
  exact h a ha b hb c hc

private theorem poisson_zero_left (x : S K m n) : poisson 0 x = 0 := (linear_poisson_left x).zero
private theorem poisson_zero_right (x : S K m n) : poisson x 0 = 0 := (linear_poisson_right x).zero

omit [IsCharP K 0] in
private theorem signed_zero (p : Bool) : Signed p (0 : S K m n) = 0 := (linear_signed p).zero

omit [IsCharP K 0] in
private theorem empty_word : sWord (K := K) (m := m) (n := n) [] = coeff (1 : K) := rfl

private theorem word_skew (a b : List (Root m n)) :
    poisson (sWord (K := K) a) (sWord b) =
      Signed (!(wordParity a && wordParity b)) (poisson (sWord b) (sWord a)) := by
  exact (by
    rw [← symbol_word a, ← symbol_word b]
    exact poisson_skew (wordParity a) (wordParity b) (uWord_span a) (uWord_span b)
      (PBWSupercommutator.parity_word a) (PBWSupercommutator.parity_word b))

private theorem word_leibniz (a b c : List (Root m n)) :
    poisson (sWord (K := K) a) (sWord b * sWord c) =
      poisson (sWord a) (sWord b) * sWord c +
      Signed (wordParity a && wordParity b) (sWord b * poisson (sWord a) (sWord c)) := by
  cases a with
  | nil => simp only [empty_word, poisson_coeff_left, Semiring.zero_mul, Semiring.mul_zero,
      signed_zero, AddCommMonoid.zero_add]
  | cons h t =>
    rw [← symbol_word (h::t), ← symbol_word b, ← symbol_word c]
    exact poisson_leibniz_right (wordParity (h::t)) (wordParity b) (wordParity c)
      (uWord_span _) (uWord_span _) (uWord_span _)
      (PBWSupercommutator.parity_word _) (PBWSupercommutator.parity_word _)
      (PBWSupercommutator.parity_word _) (Nat.zero_lt_succ _)

private theorem word_jacobi (a b c : List (Root m n)) :
    poisson (sWord (K := K) a) (poisson (sWord b) (sWord c)) =
      poisson (poisson (sWord a) (sWord b)) (sWord c) +
      Signed (wordParity a && wordParity b) (poisson (sWord b) (poisson (sWord a) (sWord c))) := by
  cases a with
  | nil => simp only [empty_word, poisson_coeff_left, poisson_zero_left, poisson_zero_right,
      signed_zero, AddCommMonoid.zero_add]
  | cons a as =>
    cases b with
    | nil => simp only [empty_word, poisson_coeff_left, poisson_coeff_right, poisson_zero_left,
        poisson_zero_right, signed_zero, AddCommMonoid.zero_add]
    | cons b bs =>
      cases c with
      | nil => simp only [empty_word, poisson_coeff_right, poisson_zero_right,
          signed_zero, AddCommMonoid.zero_add]
      | cons c cs =>
        rw [← symbol_word (a::as), ← symbol_word (b::bs), ← symbol_word (c::cs)]
        exact poisson_jacobi (wordParity (a::as)) (wordParity (b::bs)) (wordParity (c::cs))
          (uWord_span _) (uWord_span _) (uWord_span _) (PBWSupercommutator.parity_word _)
          (PBWSupercommutator.parity_word _) (PBWSupercommutator.parity_word _)
          (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)

/-- Super skew-symmetry on arbitrary elements of fixed parity. -/
theorem poisson_super_skew (p q : Bool) {x y : S K m n}
    (px : Homogeneous p x) (py : Homogeneous q y) :
    poisson x y = Signed (!(p && q)) (poisson y x) := by
  obtain ⟨xs, rfl, pXs⟩ := px
  obtain ⟨ys, rfl, pYs⟩ := py
  apply (AddCommGroup.sub_eq_zero_iff).mp
  apply combination_zero ((linear_poisson_left _).diff
    ((linear_signed _).comp (linear_poisson_right _))) xs
  intro a ha
  apply combination_zero ((linear_poisson_right _).diff
    ((linear_signed _).comp (linear_poisson_left _))) ys
  intro b hb
  exact (AddCommGroup.sub_eq_zero_iff).mpr (by
    simpa only [pXs a ha, pYs b hb] using word_skew (K := K) a.2.val b.2.val)

/-- Super-Leibniz on all parity-homogeneous elements. The third argument
is arbitrary, since its parity does not occur in the right Leibniz sign. -/
theorem poisson_super_leibniz (p q : Bool) {x y : S K m n} (z : S K m n)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    poisson x (y*z) = poisson x y*z + Signed (p && q) (y*poisson x z) := by
  obtain ⟨xs, rfl, pXs⟩ := px
  obtain ⟨ys, rfl, pYs⟩ := py
  obtain ⟨zs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false z
  apply (AddCommGroup.sub_eq_zero_iff).mp
  apply combination₃_zero (xs := xs) (ys := ys) (zs := zs)
      (f := fun a b c =>
        poisson a (b*c) - (poisson a b*c + Signed (p && q) (b*poisson a c)))
  · intro b c
    exact (linear_poisson_left _).diff (((linear_mul_left _).comp (linear_poisson_left _)).sum
      ((linear_signed _).comp ((linear_mul_right _).comp (linear_poisson_left _))))
  · intro a c
    exact ((linear_poisson_right _).comp (linear_mul_left _)).diff
      (((linear_mul_left _).comp (linear_poisson_right _)).sum
        ((linear_signed _).comp (linear_mul_left _)))
  · intro a b
    exact ((linear_poisson_right _).comp (linear_mul_right _)).diff
      ((linear_mul_right _).sum ((linear_signed _).comp
        ((linear_mul_right _).comp (linear_poisson_right _))))
  · intro a ha b hb c _
    exact (AddCommGroup.sub_eq_zero_iff).mpr (by
      simpa only [pXs a ha, pYs b hb] using word_leibniz (K := K) a.2.val b.2.val c.2.val)

/-- The Jacobi identity for arbitrary elements of fixed super parity,
with no restriction on the polynomial degrees of their terms. -/
theorem poisson_super_jacobi (p q : Bool) {x y : S K m n} (z : S K m n)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    poisson x (poisson y z) = poisson (poisson x y) z +
      Signed (p && q) (poisson y (poisson x z)) := by
  obtain ⟨xs, rfl, pXs⟩ := px
  obtain ⟨ys, rfl, pYs⟩ := py
  obtain ⟨zs, _, rfl⟩ := PBWBasisCoordinates.finite_combination false z
  apply (AddCommGroup.sub_eq_zero_iff).mp
  apply combination₃_zero (xs := xs) (ys := ys) (zs := zs)
      (f := fun a b c =>
        poisson a (poisson b c) - (poisson (poisson a b) c +
          Signed (p && q) (poisson b (poisson a c))))
  · intro b c
    exact (linear_poisson_left _).diff (((linear_poisson_left _).comp (linear_poisson_left _)).sum
      ((linear_signed _).comp ((linear_poisson_right _).comp (linear_poisson_left _))))
  · intro a c
    exact ((linear_poisson_right _).comp (linear_poisson_left _)).diff
      (((linear_poisson_left _).comp (linear_poisson_right _)).sum
        ((linear_signed _).comp (linear_poisson_left _)))
  · intro a b
    exact ((linear_poisson_right _).comp (linear_poisson_right _)).diff
      ((linear_poisson_right _).sum
        ((linear_signed _).comp ((linear_poisson_right _).comp (linear_poisson_right _))))
  · intro a ha b hb c _
    exact (AddCommGroup.sub_eq_zero_iff).mpr (by
      simpa only [pXs a ha, pYs b hb] using word_jacobi (K := K) a.2.val b.2.val c.2.val)

end SymmetricPoissonLaws

#print axioms SymmetricPoissonLaws.poisson_super_skew
#print axioms SymmetricPoissonLaws.poisson_super_leibniz
#print axioms SymmetricPoissonLaws.poisson_super_jacobi
