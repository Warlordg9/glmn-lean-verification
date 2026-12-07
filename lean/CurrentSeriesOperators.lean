import TensorPresentation

/-! Operators on series in `w = z⁻¹` with coefficients in a presented
algebra. Composition is the product, and scalars act centrally because
the operators are linear over the coefficient ring. -/
namespace CurrentSeriesOperators

open Lean.Grind TensorPresentation
attribute [local instance] Semiring.natCast Ring.intCast

variable {K I : Type} [CommRing K] {P : Presentation K I}

abbrev Series (P : Presentation K I) := Nat → Algebra P

structure Operator (P : Presentation K I) where
  apply : Series P → Series P
  zero : ∀ d, apply (fun _ => 0) d = 0
  add : ∀ f g d, apply (fun i => f i + g i) d = apply f d + apply g d
  scale : ∀ (c : K) f d, apply (fun i => coeff c * f i) d = coeff c * apply f d

@[ext] theorem Operator.ext {F G : Operator P} (h : ∀ f d, F.apply f d = G.apply f d) : F = G := by
  have he : F.apply = G.apply := funext fun f => funext (h f)
  cases F
  cases G
  cases he
  rfl

private def add (F G : Operator P) : Operator P where
  apply f d := F.apply f d + G.apply f d
  zero d := by rw [F.zero, G.zero, Semiring.add_zero]
  add f g d := by rw [F.add, G.add]; grind
  scale c f d := by rw [F.scale, G.scale, Semiring.left_distrib]

private def neg (F : Operator P) : Operator P where
  apply f d := -F.apply f d
  zero d := by rw [F.zero, AddCommGroup.neg_zero]
  add f g d := by rw [F.add, AddCommGroup.neg_add]
  scale c f d := by rw [F.scale, Ring.mul_neg]

private def composition (F G : Operator P) : Operator P where
  apply f d := F.apply (G.apply f) d
  zero d := by
    have hz : G.apply (fun _ => 0) = fun _ => 0 := funext G.zero
    rw [hz, F.zero]
  add f g d := by
    have ha : G.apply (fun i => f i + g i) = fun i => G.apply f i + G.apply g i :=
      funext (G.add f g)
    rw [ha, F.add]
  scale c f d := by
    have hs : G.apply (fun i => coeff c * f i) = fun i => coeff c * G.apply f i :=
      funext (G.scale c f)
    rw [hs, F.scale]

/-- Multiplication by the monomial `w^r x` on series. -/
def monomial (r : Nat) (x : Algebra P) : Operator P where
  apply f d := if r ≤ d then x * f (d-r) else 0
  zero d := by
    by_cases h : r ≤ d <;> simp [h, Semiring.mul_zero]
  add f g d := by
    by_cases h : r ≤ d <;> simp [h, Semiring.left_distrib, Semiring.add_zero]
  scale c f d := by
    by_cases h : r ≤ d
    · simp only [h, ite_true]
      rw [← Semiring.mul_assoc, ← coeff_central P c x, Semiring.mul_assoc]
    · simp [h, Semiring.mul_zero]

/-- Coefficients embed as constant multiplication operators. -/
abbrev constant (x : Algebra P) : Operator P := monomial 0 x

private def pow (F : Operator P) : Nat → Operator P
  | 0 => constant 1
  | n+1 => composition (pow F n) F

instance : Ring (Operator P) where
  add := add
  mul := composition
  neg := neg
  sub F G := add F (neg G)
  natCast := ⟨fun n => constant (coeff (Nat.cast n))⟩
  ofNat n := ⟨constant (coeff (OfNat.ofNat n))⟩
  nsmul := ⟨fun n F => composition (constant (coeff (Nat.cast n))) F⟩
  intCast := ⟨fun i => constant (coeff (Int.cast i))⟩
  zsmul := ⟨fun i F => composition (constant (coeff (Int.cast i))) F⟩
  npow := ⟨pow⟩
  add_zero F := by
    apply Operator.ext
    intro f d
    change F.apply f d + (0 : Algebra P) * f d = F.apply f d
    rw [Semiring.zero_mul, Semiring.add_zero]
  add_comm F G := Operator.ext fun f d => Semiring.add_comm _ _
  add_assoc F G H := Operator.ext fun f d => Semiring.add_assoc _ _ _
  mul_assoc _ _ _ := rfl
  mul_one F := by
    apply Operator.ext
    intro f d
    change F.apply ((constant (1 : Algebra P)).apply f) d = F.apply f d
    have h : (constant (1 : Algebra P)).apply f = f := by
      funext i
      simp [monomial, Nat.sub_zero, Semiring.one_mul]
    rw [h]
  one_mul F := by
    apply Operator.ext
    intro f d
    change (1 : Algebra P) * F.apply f d = F.apply f d
    exact Semiring.one_mul _
  left_distrib F G H := Operator.ext fun f d => F.add (G.apply f) (H.apply f) d
  right_distrib _ _ _ := rfl
  zero_mul F := by
    apply Operator.ext
    intro f d
    change (0 : Algebra P) * F.apply f d = 0 * f d
    rw [Semiring.zero_mul, Semiring.zero_mul]
  mul_zero F := by
    apply Operator.ext
    intro f d
    change F.apply ((constant (0 : Algebra P)).apply f) d = (constant (0 : Algebra P)).apply f d
    have hz : (constant (0 : Algebra P)).apply f = fun _ => 0 := by
      funext i
      simp [monomial, Semiring.zero_mul]
    rw [hz, F.zero]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply Operator.ext
    intro f d
    change (constant (coeff (OfNat.ofNat (α := K) (n+1)))).apply f d =
      (add (constant (coeff (OfNat.ofNat (α := K) n))) (constant (coeff (1 : K)))).apply f d
    change coeff (OfNat.ofNat (α := K) (n+1)) * f d =
      coeff (OfNat.ofNat (α := K) n) * f d + coeff (1 : K) * f d
    rw [Semiring.ofNat_succ, coeff_add, Semiring.right_distrib]
  ofNat_eq_natCast n := by
    change constant (coeff (OfNat.ofNat (α := K) n)) = constant (coeff (Nat.cast n))
    rw [Semiring.ofNat_eq_natCast]
  neg_add_cancel F := by
    apply Operator.ext
    intro f d
    change -F.apply f d + F.apply f d = (0 : Algebra P) * f d
    rw [Ring.neg_add_cancel, Semiring.zero_mul]
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i F := by
    apply Operator.ext
    intro f d
    change coeff (Int.cast (R := K) (-i)) * F.apply f d =
      -(coeff (Int.cast (R := K) i) * F.apply f d)
    rw [Ring.intCast_neg, coeff_neg, Ring.neg_mul]
  zsmul_natCast_eq_nsmul n F := by
    apply congrArg (fun c : K => composition (constant (coeff c)) F)
    change Int.cast (R := K) (OfNat.ofNat (α := Int) n) = Nat.cast (R := K) n
    exact (Ring.intCast_ofNat (α := K) n).trans (Semiring.ofNat_eq_natCast n)
  intCast_ofNat n := by
    change constant (coeff (Int.cast (R := K) (Int.ofNat n))) = constant (coeff (OfNat.ofNat (α := K) n))
    exact congrArg (fun c : K => constant (P := P) (coeff c)) (Ring.intCast_ofNat (α := K) n)
  intCast_neg i := by
    apply Operator.ext
    intro f d
    change coeff (Int.cast (R := K) (-i)) * f d = -(coeff (Int.cast (R := K) i) * f d)
    rw [Ring.intCast_neg, coeff_neg, Ring.neg_mul]

@[simp] theorem apply_add (F G : Operator P) (f : Series P) (d : Nat) :
    (F+G).apply f d = F.apply f d + G.apply f d := rfl

@[simp] theorem apply_mul (F G : Operator P) (f : Series P) (d : Nat) :
    (F*G).apply f d = F.apply (G.apply f) d := rfl

@[simp] theorem apply_neg (F : Operator P) (f : Series P) (d : Nat) :
    (-F).apply f d = -F.apply f d := rfl

@[simp] theorem apply_sub (F G : Operator P) (f : Series P) (d : Nat) :
    (F-G).apply f d = F.apply f d - G.apply f d := rfl

@[simp] theorem apply_constant (x : Algebra P) (f : Series P) (d : Nat) :
    (constant x).apply f d = x * f d := rfl

theorem scalar_central (c : K) (F : Operator P) :
    constant (coeff c) * F = F * constant (coeff c) := by
  apply Operator.ext
  intro f d
  change coeff c * F.apply f d = F.apply (fun i => coeff c * f i) d
  exact (F.scale c f d).symm

theorem monomial_zero (r : Nat) : monomial r (0 : Algebra P) = 0 := by
  apply Operator.ext
  intro f d
  change (if r ≤ d then (0 : Algebra P) * f (d-r) else 0) = (0 : Algebra P) * f d
  simp [Semiring.zero_mul]

theorem monomial_add (r : Nat) (x y : Algebra P) :
    monomial r (x+y) = monomial r x + monomial r y := by
  apply Operator.ext
  intro f d
  by_cases h : r ≤ d <;> simp [monomial, h, Semiring.right_distrib, Semiring.add_zero]

theorem monomial_neg (r : Nat) (x : Algebra P) :
    monomial r (-x) = -monomial r x := by
  apply Operator.ext
  intro f d
  by_cases h : r ≤ d <;> simp [monomial, h, Ring.neg_mul, AddCommGroup.neg_zero]

theorem monomial_mul (r s : Nat) (x y : Algebra P) :
    monomial r x * monomial s y = monomial (r+s) (x*y) := by
  apply Operator.ext
  intro f d
  by_cases h : r+s ≤ d
  · have hr : r ≤ d := by omega
    have hs : s ≤ d-r := by omega
    simp [monomial, h, hr, hs, Semiring.mul_assoc, ← Nat.sub_add_eq]
  · by_cases hr : r ≤ d
    · have hs : ¬ s ≤ d-r := by omega
      simp [monomial, h, hr, hs, Semiring.mul_zero]
    · simp [monomial, h, hr]

/-- The translation `-∂_z = w²∂_w` on series in `w = z⁻¹`. -/
def translation : Operator P where
  apply f d := coeff (Nat.cast (d-1)) * f (d-1)
  zero _ := Semiring.mul_zero _
  add _ _ _ := Semiring.left_distrib _ _ _
  scale c f d := by
    rw [← Semiring.mul_assoc, coeff_central P (Nat.cast (R := K) (d-1)) (coeff c),
      Semiring.mul_assoc]

theorem apply_translation (f : Series P) (d : Nat) :
    (translation (P := P)).apply f d = coeff (Nat.cast (R := K) (d-1)) * f (d-1) := rfl

/-- The Ore relation for moving `-∂_z` to the right of `z⁻ʳ x`. -/
theorem translation_monomial (r : Nat) (x : Algebra P) :
    translation * monomial r x =
      monomial r x * translation + monomial (r+1) (coeff (Nat.cast (R := K) r) * x) := by
  apply Operator.ext
  intro f d
  simp only [apply_mul, apply_add, apply_translation, monomial]
  by_cases h : r+1 ≤ d
  · have hr : r ≤ d := by omega
    have hrs : r ≤ d-1 := by omega
    have offset : d-1-r = d-r-1 := by omega
    have offset' : d-(r+1) = d-r-1 := by omega
    have hc : d-1 = r + (d-r-1) := by omega
    have hc' : coeff (S := P) (Nat.cast (R := K) (d-1)) =
        coeff (Nat.cast (R := K) r) + coeff (Nat.cast (R := K) (d-r-1)) := by
      calc
        _ = coeff (S := P) (Nat.cast (R := K) (r+(d-r-1))) :=
          congrArg (fun a : Nat => coeff (Nat.cast (R := K) a)) hc
        _ = _ := by rw [Semiring.natCast_add, coeff_add]
    simp only [h, hr, hrs, ite_true, offset, offset', hc', Semiring.right_distrib]
    rw [Semiring.mul_assoc, ← Semiring.mul_assoc x, ← coeff_central P _ x, Semiring.mul_assoc]
    exact AddCommMonoid.add_comm _ _
  · have hfirst : coeff (S := P) (Nat.cast (R := K) (d-1)) *
        (if r ≤ d-1 then x * f (d-1-r) else 0) = 0 := by
      by_cases hp : r ≤ d-1
      · have hd : d-1 = 0 := by omega
        simp [hd, Semiring.natCast_zero, Semiring.zero_mul]
      · simp [hp, Semiring.mul_zero]
    have hsecond : (if r ≤ d then x *
        (coeff (Nat.cast (R := K) (d-r-1)) * f (d-r-1)) else 0) = 0 := by
      have hd : d-r-1 = 0 := by omega
      simp [hd, Semiring.natCast_zero, Semiring.zero_mul, Semiring.mul_zero]
    rw [hfirst, hsecond]
    simp [h, AddCommMonoid.zero_add]

def vacuum : Series P := fun i => if i = 0 then 1 else 0

theorem translation_vacuum : (translation (P := P)).apply vacuum = fun _ => 0 := by
  funext d
  by_cases h : d-1 = 0
  · simp [apply_translation, vacuum, h, Semiring.natCast_zero, Semiring.zero_mul]
  · simp [apply_translation, vacuum, h, Semiring.mul_zero]

/-- The right-normal constant coefficient of a differential operator
is recovered by applying it to the constant series `1`. -/
def noDerivative (F : Operator P) : Series P := F.apply vacuum

theorem noDerivative_right_translation (F : Operator P) (d : Nat) :
    noDerivative (F * translation) d = 0 := by
  rw [noDerivative, apply_mul, translation_vacuum, F.zero]

end CurrentSeriesOperators

#print axioms CurrentSeriesOperators.scalar_central
#print axioms CurrentSeriesOperators.monomial_mul

#print axioms CurrentSeriesOperators.translation_monomial
#print axioms CurrentSeriesOperators.noDerivative_right_translation
