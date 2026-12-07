import Lean

/-! Signed Reynolds operators on two blocks. Their input is a commutative
quotient algebra with explicit group actions. No geometric construction of
that quotient or perfectness of its full sign pairing is assumed implicitly. -/

namespace SignPairing
open Lean.Grind

private theorem sum_map_hom {P Q : Type} [Semiring P] [Semiring Q] {X : Type}
    (f : P → Q) (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b)
    (l : List X) (v : X → P) :
    f (l.map v).sum = (l.map fun x => f (v x)).sum := by
  induction l with
  | nil => exact h0
  | cons x l ih => simp only [List.map_cons, List.sum_cons, hadd, ih]

private theorem sum_map_add {P : Type} [Semiring P] {X : Type}
    (l : List X) (a b : X → P) :
    (l.map fun x => a x + b x).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => exact (Semiring.add_zero _).symm
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem sum_perm {P : Type} [Semiring P] {a b : List P}
    (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sum_map_zero {P X : Type} [Semiring P]
    (l : List X) (v : X → P) (h : ∀ x ∈ l, v x = 0) : (l.map v).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp)]
    rw [ih (fun a ha => h a (by simp [ha])), Semiring.add_zero]

/-- Data for a finite action with an order-two character. The list is
an enumeration stable under left translation, and `scale` is the inverse
of its length in the algebra. -/
structure SignedAction (P G : Type) [CommRing P] where
  elements : List G
  product : G → G → G
  act : G → P → P
  sign : G → P
  scale : P
  reindex : ∀ h, (elements.map (product h)).Perm elements
  act_comp : ∀ h g x, act h (act g x) = act (product h g) x
  map_zero : ∀ g, act g 0 = 0
  map_add : ∀ g x y, act g (x + y) = act g x + act g y
  map_mul : ∀ g x y, act g (x * y) = act g x * act g y
  sign_product : ∀ h g, sign (product h g) = sign h * sign g
  sign_square : ∀ g, sign g * sign g = 1
  act_sign : ∀ h g, act h (sign g) = sign g
  act_scale : ∀ h, act h scale = scale
  normalized : scale * (elements.map fun _ => (1 : P)).sum = 1

namespace SignedAction

variable {P F G H : Type} [CommRing P]

def average (s : SignedAction P G) (x : P) : P :=
  s.scale * (s.elements.map fun g => s.sign g * s.act g x).sum

def IsSigned (s : SignedAction P G) (x : P) : Prop :=
  ∀ g, s.act g x = s.sign g * x

def IsFixed (s : SignedAction P G) (x : P) : Prop :=
  ∀ g, s.act g x = x

theorem average_zero (s : SignedAction P G) : s.average 0 = 0 := by
  unfold average
  rw [sum_map_zero _ _ (fun g _ => by rw [s.map_zero, Semiring.mul_zero]), Semiring.mul_zero]

theorem average_add (s : SignedAction P G) (x y : P) :
    s.average (x + y) = s.average x + s.average y := by
  simp only [average, s.map_add, Semiring.left_distrib, sum_map_add]

theorem average_mul_right (s : SignedAction P G) (x y : P) (hy : s.IsFixed y) :
    s.average (x * y) = s.average x * y := by
  have hy' : ∀ g, s.act g y = y := hy
  have h := sum_map_hom (· * y) (Semiring.zero_mul y)
    (fun a b => Semiring.right_distrib a b y) s.elements (fun g => s.sign g * s.act g x)
  simp only [Semiring.mul_assoc] at h
  simp only [average, Semiring.mul_assoc, s.map_mul, hy']
  rw [h]

theorem average_mul_left (s : SignedAction P G) (x y : P) (hx : s.IsFixed x) :
    s.average (x * y) = x * s.average y := by
  rw [CommSemiring.mul_comm x y, s.average_mul_right y x hx, CommSemiring.mul_comm]

/-- The averaged element belongs to the sign eigenspace. Translation
reindexes the orbit sum and contributes exactly one character factor. -/
theorem average_signed (s : SignedAction P G) (x : P) : s.IsSigned (s.average x) := by
  intro h
  let term (g : G) := s.sign g * s.act g x
  have hp := sum_perm ((s.reindex h).map term)
  rw [List.map_map] at hp
  have hm := sum_map_hom (s.act h) (s.map_zero h) (s.map_add h) s.elements term
  have hg (g : G) : s.act h (term g) = s.sign h * term (s.product h g) := by
    unfold term
    rw [s.map_mul, s.act_sign, s.act_comp, s.sign_product]
    have hs := s.sign_square h
    calc
      s.sign g * s.act (s.product h g) x =
          (s.sign h * s.sign h) * (s.sign g * s.act (s.product h g) x) := by
            rw [hs, Semiring.one_mul]
      _ = s.sign h * ((s.sign h * s.sign g) * s.act (s.product h g) x) := by
        grind
  have hs := sum_map_hom (s.sign h * ·) (Semiring.mul_zero _)
    (Semiring.left_distrib _) s.elements (fun g => term (s.product h g))
  change s.act h (s.scale * (s.elements.map term).sum) =
    s.sign h * (s.scale * (s.elements.map term).sum)
  rw [s.map_mul, s.act_scale, hm]
  simp only [hg]
  rw [← hs]
  change (s.elements.map fun g => term (s.product h g)).sum = (s.elements.map term).sum at hp
  rw [hp]
  grind

/-- An element transforming by the character is fixed by the normalized
signed average. -/
theorem average_eq_of_signed (s : SignedAction P G) {x : P} (hx : s.IsSigned x) :
    s.average x = x := by
  have ht (g : G) : s.sign g * s.act g x = 1 * x := by
    rw [hx, ← Semiring.mul_assoc, s.sign_square]
  have hm := sum_map_hom (· * x) (Semiring.zero_mul x)
    (fun a b => Semiring.right_distrib a b x) s.elements (fun _ => (1 : P))
  simp only [average, ht]
  rw [← hm, ← Semiring.mul_assoc, s.normalized, Semiring.one_mul]

/-- Averaging after applying a group element gives the corresponding
character multiple. This is right-translation reindexing. -/
theorem average_act (s : SignedAction P G)
    (rightReindex : ∀ h, (s.elements.map (fun g => s.product g h)).Perm s.elements)
    (h : G) (x : P) : s.average (s.act h x) = s.sign h * s.average x := by
  let term (g : G) := s.sign g * s.act g x
  have hp := sum_perm ((rightReindex h).map term)
  rw [List.map_map] at hp
  have hg (g : G) : s.sign g * s.act g (s.act h x) = s.sign h * term (s.product g h) := by
    unfold term
    rw [s.act_comp, s.sign_product]
    calc
      s.sign g * s.act (s.product g h) x =
          (s.sign h * s.sign h) * (s.sign g * s.act (s.product g h) x) := by
            rw [s.sign_square, Semiring.one_mul]
      _ = s.sign h * ((s.sign g * s.sign h) * s.act (s.product g h) x) := by
        grind
  have hm := sum_map_hom (s.sign h * ·) (Semiring.mul_zero _)
    (Semiring.left_distrib _) s.elements (fun g => term (s.product g h))
  simp only [average, hg]
  change s.scale * (s.elements.map fun g => s.sign h * term (s.product g h)).sum =
    s.sign h * (s.scale * (s.elements.map term).sum)
  change (s.elements.map fun g => term (s.product g h)).sum = (s.elements.map term).sum at hp
  rw [← hm, hp]
  grind

/-- Compatible actions are the commuting actions of the two blocks.
The scalar coefficients of each signed average are fixed by the other
block. -/
structure Compatible (s : SignedAction P G) (t : SignedAction P H) : Prop where
  commute : ∀ g h x, s.act g (t.act h x) = t.act h (s.act g x)
  left_sign : ∀ g h, t.act h (s.sign g) = s.sign g
  right_sign : ∀ g h, s.act g (t.sign h) = t.sign h
  left_scale : ∀ h, t.act h s.scale = s.scale
  right_scale : ∀ g, s.act g t.scale = t.scale

theorem Compatible.symm {s : SignedAction P G} {t : SignedAction P H} (c : Compatible s t) :
    Compatible t s where
  commute h g x := (c.commute g h x).symm
  left_sign h g := c.right_sign g h
  right_sign h g := c.left_sign g h
  left_scale := c.right_scale
  right_scale := c.left_scale

theorem average_fixed_other {s : SignedAction P G} {t : SignedAction P H}
    (c : Compatible s t) {x : P} (hx : t.IsFixed x) : t.IsFixed (s.average x) := by
  intro h
  have hx' := hx h
  unfold average
  rw [t.map_mul, c.left_scale, sum_map_hom (t.act h) (t.map_zero h) (t.map_add h)]
  simp only [t.map_mul, c.left_sign, ← c.commute, hx']

/-- Averaging any finite sum of products from the two block images gives
an explicit sum of products of their partial-sign projections. Each
factor transforms with sign under its block and is fixed by the other. -/
theorem product_factorisation {s : SignedAction P G} {t : SignedAction P H}
    (c : Compatible s t) (l : List (P × P))
    (firstFixed : ∀ z ∈ l, t.IsFixed z.1) (secondFixed : ∀ z ∈ l, s.IsFixed z.2) :
    let projected := l.map fun z => (s.average z.1, t.average z.2)
    (∀ z ∈ projected, s.IsSigned z.1 ∧ t.IsFixed z.1 ∧ t.IsSigned z.2 ∧ s.IsFixed z.2) ∧
      s.average (t.average (l.map fun z => z.1 * z.2).sum) =
        (projected.map fun z => z.1 * z.2).sum := by
  dsimp only
  constructor
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact ⟨s.average_signed _, average_fixed_other c (firstFixed w hw), t.average_signed _,
      average_fixed_other c.symm (secondFixed w hw)⟩
  · rw [sum_map_hom t.average t.average_zero t.average_add,
        sum_map_hom s.average s.average_zero s.average_add]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    simp only [Function.comp_apply]
    rw [t.average_mul_left _ _ (firstFixed z hz),
        s.average_mul_right _ _ (average_fixed_other c.symm (secondFixed z hz))]

/-- Multiplication of elements in the partial-sign spaces spans the
simultaneous sign space, provided arbitrary elements of the quotient
are finite sums of products from the two block images. -/
theorem signed_product_span {s : SignedAction P G} {t : SignedAction P H}
    (c : Compatible s t) {b : P} (hs : s.IsSigned b) (ht : t.IsSigned b)
    (span : ∃ l : List (P × P), (∀ z ∈ l, t.IsFixed z.1 ∧ s.IsFixed z.2) ∧
      b = (l.map fun z => z.1 * z.2).sum) :
    ∃ l : List (P × P),
      (∀ z ∈ l, s.IsSigned z.1 ∧ t.IsFixed z.1 ∧ t.IsSigned z.2 ∧ s.IsFixed z.2) ∧
      b = (l.map fun z => z.1 * z.2).sum := by
  obtain ⟨l, hl, hb⟩ := span
  obtain ⟨signed, products⟩ := product_factorisation c l
    (fun z hz => (hl z hz).1) (fun z hz => (hl z hz).2)
  refine ⟨l.map fun z => (s.average z.1, t.average z.2), signed, ?_⟩
  rw [← products, ← hb, t.average_eq_of_signed ht, s.average_eq_of_signed hs]

/-- For the first partial-sign component, average the second block with
trivial character. If averaged elements from the second block belong to
the first block image, both factors in each projected product lie in
that image. This gives the surjectivity step before comparing ranks. -/
theorem first_image_contains_partial_sign {s : SignedAction P G} {t : SignedAction P H}
    (c : Compatible s t) (trivial : ∀ h, t.sign h = 1)
    (leftImage rightImage : P → Prop)
    (leftZero : leftImage 0)
    (leftAdd : ∀ a b, leftImage a → leftImage b → leftImage (a + b))
    (leftMul : ∀ a b, leftImage a → leftImage b → leftImage (a * b))
    (leftAverage : ∀ a, leftImage a → leftImage (s.average a))
    (rightAverage : ∀ b, rightImage b → leftImage (t.average b))
    {x : P} (hx₁ : s.IsSigned x) (hx₂ : t.IsFixed x)
    (span : ∃ l : List (P × P),
      (∀ z ∈ l, leftImage z.1 ∧ t.IsFixed z.1 ∧ rightImage z.2 ∧ s.IsFixed z.2) ∧
      x = (l.map fun z => z.1 * z.2).sum) : leftImage x := by
  have hsigned : t.IsSigned x := fun h => by rw [hx₂ h, trivial, Semiring.one_mul]
  obtain ⟨l, hl, heq⟩ := span
  have hp := (product_factorisation c l
    (fun z hz => (hl z hz).2.1) (fun z hz => (hl z hz).2.2.2)).2
  rw [← heq, t.average_eq_of_signed hsigned, s.average_eq_of_signed hx₁, List.map_map] at hp
  rw [hp]
  clear hp heq
  induction l with
  | nil => exact leftZero
  | cons z rest ih =>
    have hz := hl z (by simp)
    exact leftAdd _ _
      (leftMul _ _ (leftAverage _ hz.1) (rightAverage _ hz.2.2.1))
      (ih (fun u hu => hl u (by simp [hu])))

/-- Equivariant maps carry the signed average to the signed average. -/
theorem map_average {Q : Type} [CommRing Q]
    (s : SignedAction P G) (t : SignedAction Q G) (q : P → Q)
    (qzero : q 0 = 0) (qadd : ∀ a b, q (a + b) = q a + q b)
    (qmul : ∀ a b, q (a * b) = q a * q b)
    (elements : s.elements = t.elements) (scale : q s.scale = t.scale)
    (sign : ∀ g, q (s.sign g) = t.sign g)
    (equivariant : ∀ g x, q (s.act g x) = t.act g (q x)) (x : P) :
    q (s.average x) = t.average (q x) := by
  simp only [average, qmul, scale, sum_map_hom q qzero qadd, elements, sign, equivariant]

/-- If an element of the sign space has any preimage, averaging that
preimage gives a lift that also belongs to the sign space. -/
theorem lift_to_signed_component {Q : Type} [CommRing Q]
    (s : SignedAction P G) (t : SignedAction Q G) (q : P → Q)
    (qzero : q 0 = 0) (qadd : ∀ a b, q (a + b) = q a + q b)
    (qmul : ∀ a b, q (a * b) = q a * q b)
    (elements : s.elements = t.elements) (scale : q s.scale = t.scale)
    (sign : ∀ g, q (s.sign g) = t.sign g)
    (equivariant : ∀ g x, q (s.act g x) = t.act g (q x))
    {x : Q} (hx : t.IsSigned x) (hasPreimage : ∃ y, q y = x) :
    ∃ y, s.IsSigned y ∧ q y = x := by
  obtain ⟨y, hy⟩ := hasPreimage
  refine ⟨s.average y, s.average_signed y, ?_⟩
  rw [map_average s t q qzero qadd qmul elements scale sign equivariant, hy,
      t.average_eq_of_signed hx]

/-- The full sign projection is linear over the scalar coefficients of
the block average and transforms by the corresponding restricted sign. -/
structure RespectsSign (s : SignedAction P G) (f : P → P) : Prop where
  scale : ∀ x, f (s.scale * x) = s.scale * f x
  sign : ∀ g x, f (s.sign g * x) = s.sign g * f x
  transform : ∀ g x, f (s.act g x) = s.sign g * f x

/-- The sign average for a bigger group respects the sign of a subgroup
when the character is the restricted character. -/
theorem respects_sign_of_restriction (s : SignedAction P G) (full : SignedAction P F)
    (rightReindex : ∀ h, (full.elements.map (fun g => full.product g h)).Perm full.elements)
    (inclusion : G → F)
    (act_restriction : ∀ g x, s.act g x = full.act (inclusion g) x)
    (sign_restriction : ∀ g, s.sign g = full.sign (inclusion g))
    (scale_fixed : full.IsFixed s.scale) : s.RespectsSign full.average where
  scale x := full.average_mul_left _ _ scale_fixed
  sign g x := full.average_mul_left _ _ (fun h => by rw [sign_restriction, full.act_sign])
  transform g x := by
    rw [act_restriction, sign_restriction, full.average_act rightReindex]

theorem projection_average (s : SignedAction P G) (f : P → P)
    (fzero : f 0 = 0) (fadd : ∀ a b, f (a + b) = f a + f b)
    (h : s.RespectsSign f) (x : P) : f (s.average x) = f x := by
  have hm := sum_map_hom (· * f x) (Semiring.zero_mul (f x))
    (fun a b => Semiring.right_distrib a b (f x)) s.elements (fun _ => (1 : P))
  unfold average
  rw [h.scale, sum_map_hom f fzero fadd]
  simp only [h.sign, h.transform, ← Semiring.mul_assoc, s.sign_square]
  rw [← hm, ← Semiring.mul_assoc, s.normalized, Semiring.one_mul]

/-- In a quotient with a nondegenerate full sign pairing, multiplication
of an invariant element on the first partial-sign component detects the
element. The factorisation and projection steps use the given group
actions and the block-product span. The geometric pairing itself remains
an explicit hypothesis. -/
theorem faithful_on_first_sign {s : SignedAction P G} {t : SignedAction P H}
    (c : Compatible s t) (f : P → P)
    (fzero : f 0 = 0) (fadd : ∀ a b, f (a + b) = f a + f b)
    (sf : s.RespectsSign f) (tf : t.RespectsSign f)
    (perfect : ∀ x, (∀ y, f (x * y) = 0) → x = 0)
    (span : ∀ b : P, ∃ l : List (P × P), (∀ z ∈ l, t.IsFixed z.1 ∧ s.IsFixed z.2) ∧
      b = (l.map fun z => z.1 * z.2).sum)
    {a : P} (hs : s.IsFixed a) (ht : t.IsFixed a)
    (annihilates : ∀ x, s.IsSigned x → t.IsFixed x → a * x = 0) : a = 0 := by
  apply perfect a
  intro b
  have reduce : f (a * s.average (t.average b)) = f (a * b) := by
    rw [← s.average_mul_left _ _ hs, s.projection_average f fzero fadd sf,
        ← t.average_mul_left _ _ ht, t.projection_average f fzero fadd tf]
  obtain ⟨l, hl, hb⟩ := span b
  obtain ⟨signed, products⟩ := product_factorisation c l
    (fun z hz => (hl z hz).1) (fun z hz => (hl z hz).2)
  let m := l.map fun z => (s.average z.1, t.average z.2)
  have kills : ∀ z ∈ m, a * (z.1 * z.2) = 0 := by
    intro z hz
    obtain ⟨h₁, h₂, _, _⟩ := signed z hz
    rw [← Semiring.mul_assoc, annihilates z.1 h₁ h₂, Semiring.zero_mul]
  rw [← reduce, hb, products]
  change f (a * (m.map fun z => z.1 * z.2).sum) = 0
  rw [sum_map_hom (a * ·) (Semiring.mul_zero a) (Semiring.left_distrib a),
      sum_map_zero _ _ kills, fzero]

/-- Faithfulness using the explicitly defined full-group sign average.
Nondegeneracy and the span of products are the two geometric inputs. -/
theorem faithful_from_full_average {s : SignedAction P G} {t : SignedAction P H}
    (c : Compatible s t) (full : SignedAction P F)
    (rightReindex : ∀ h, (full.elements.map (fun g => full.product g h)).Perm full.elements)
    (leftInclusion : G → F) (rightInclusion : H → F)
    (leftAction : ∀ g x, s.act g x = full.act (leftInclusion g) x)
    (rightAction : ∀ h x, t.act h x = full.act (rightInclusion h) x)
    (leftSign : ∀ g, s.sign g = full.sign (leftInclusion g))
    (rightSign : ∀ h, t.sign h = full.sign (rightInclusion h))
    (leftScale : full.IsFixed s.scale) (rightScale : full.IsFixed t.scale)
    (perfect : ∀ x, (∀ y, full.average (x * y) = 0) → x = 0)
    (span : ∀ b : P, ∃ l : List (P × P), (∀ z ∈ l, t.IsFixed z.1 ∧ s.IsFixed z.2) ∧
      b = (l.map fun z => z.1 * z.2).sum)
    {a : P} (hs : s.IsFixed a) (ht : t.IsFixed a)
    (annihilates : ∀ x, s.IsSigned x → t.IsFixed x → a * x = 0) : a = 0 :=
  faithful_on_first_sign c full.average full.average_zero full.average_add
    (s.respects_sign_of_restriction full rightReindex leftInclusion leftAction leftSign leftScale)
    (t.respects_sign_of_restriction full rightReindex rightInclusion rightAction rightSign rightScale)
    perfect span hs ht annihilates

end SignedAction
end SignPairing

#print axioms SignPairing.SignedAction.average_signed
#print axioms SignPairing.SignedAction.product_factorisation
#print axioms SignPairing.SignedAction.signed_product_span
#print axioms SignPairing.SignedAction.first_image_contains_partial_sign
#print axioms SignPairing.SignedAction.lift_to_signed_component
#print axioms SignPairing.SignedAction.respects_sign_of_restriction
#print axioms SignPairing.SignedAction.faithful_on_first_sign
#print axioms SignPairing.SignedAction.faithful_from_full_average
