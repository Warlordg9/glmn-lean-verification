import Lean

/-! Algebraic identities for the two-copy computation in the quantum appendix.
The tensor product, the partial supertraces and the concrete generators of
`U(gl(m|n))` enter through named hypotheses. -/
namespace QuantumDefect
open Lean.Grind

universe u v w

/-- The properties of the two coproduct evaluations used by the argument. -/
structure Evaluation (A : Type u) (B : Type v) [Ring A] [Ring B] where
  apply : A → B
  map_add : ∀ a b, apply (a + b) = apply a + apply b
  map_mul : ∀ a b, apply (a * b) = apply a * apply b
  map_one : apply 1 = 1

/-- An additive map such as a partial trace. -/
structure Additive (A : Type u) (B : Type v) [Ring A] [Ring B] where
  apply : A → B
  map_add : ∀ a b, apply (a + b) = apply a + apply b

variable {A : Type u} {B : Type v} {C : Type w} [Ring A] [Ring B] [Ring C]

@[simp] theorem Additive.map_zero (p : Additive A B) : p.apply 0 = 0 := by
  have h := p.map_add 0 0
  rw [Semiring.add_zero] at h
  grind

@[simp] theorem Additive.map_sub (p : Additive A B) (a b : A) :
    p.apply (a - b) = p.apply a - p.apply b := by
  have eq : a - b + b = a := by grind
  have h := p.map_add (a - b) b
  rw [eq] at h
  grind

/-- The ordinary commutator on the underlying associative ring. Its use for
homogeneous even tensors does not interchange any odd tensor factors. -/
def bracket {R : Type u} [Ring R] (a b : R) : R := a * b - b * a

private theorem sub_zero (a : A) : a - 0 = a := by grind

/-- Difference of the trivial embedding and the translated evaluation. -/
def diff (ι θ : Evaluation A B) (a : A) : B := ι.apply a - θ.apply a

@[simp] theorem diff_one (ι θ : Evaluation A B) : diff ι θ 1 = 0 := by
  unfold diff
  rw [ι.map_one, θ.map_one]
  grind

@[simp] theorem diff_zero (ι θ : Evaluation A B) : diff ι θ 0 = 0 := by
  have hι : ι.apply 0 = 0 := (Additive.mk _ ι.map_add).map_zero
  have hθ : θ.apply 0 = 0 := (Additive.mk _ θ.map_add).map_zero
  unfold diff
  rw [hι, hθ]
  grind

theorem diff_add (ι θ : Evaluation A B) (a b : A) :
    diff ι θ (a + b) = diff ι θ a + diff ι θ b := by
  unfold diff
  rw [ι.map_add, θ.map_add]
  grind

theorem diff_sub (ι θ : Evaluation A B) (a b : A) :
    diff ι θ (a - b) = diff ι θ a - diff ι θ b :=
  (Additive.mk _ (diff_add ι θ)).map_sub _ _

/-- The quadratic Leibniz correction is forced by multiplicativity of both evaluations. -/
theorem diff_mul (ι θ : Evaluation A B) (a b : A) :
    diff ι θ (a * b) = diff ι θ a * ι.apply b + ι.apply a * diff ι θ b -
      diff ι θ a * diff ι θ b := by
  unfold diff
  simp only [ι.map_mul, θ.map_mul, Ring.sub_eq_add_neg, Semiring.left_distrib,
    Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg]
  grind

/-- Ring identity underlying both commutator calculations in the appendix. -/
theorem diff_bracket (ι θ : Evaluation A B) (a b : A) :
    diff ι θ (bracket a b) = bracket (diff ι θ a) (ι.apply b) +
      bracket (ι.apply a) (diff ι θ b) - bracket (diff ι θ a) (diff ι θ b) := by
  unfold bracket
  rw [diff_sub, diff_mul, diff_mul]
  grind

/-- The parity attached to the contragredient matrix unit. -/
def dualParity (p q : Bool) : Bool := q && !p

/-- Multiplication by the sign represented by a parity bit. -/
def signed {R : Type u} [Ring R] (p : Bool) (x : R) : R := if p then -x else x

private theorem signed_mul {R : Type u} [Ring R] (p q : Bool) (x y : R) :
    signed p x * signed q y = signed (p ^^ q) (x * y) := by
  cases p <;> cases q <;> simp only [signed, Bool.xor, Bool.false_eq_true,
    ↓reduceIte, Ring.neg_mul, Ring.mul_neg] <;> grind

/-- The product of the two dual-representation signs is the product of the
original row and column signs. -/
theorem dualParity_xor (p q : Bool) : (dualParity p q ^^ dualParity q p) = (p ^^ q) := by
  cases p <;> cases q <;> rfl

/-- Computation of the matrix derivative of one ordered quadratic term.
`matrixUnit` expresses the product of two opposite numerical matrix units. -/
theorem diff_generator_product (ι θ : Evaluation A B) (p q : Bool) (x y : A)
    (ex ey e : B) (dx : diff ι θ x = signed (dualParity p q) ex)
    (dy : diff ι θ y = signed (dualParity q p) ey) (matrixUnit : ex * ey = e) :
    diff ι θ (x * y) = signed (dualParity p q) (ex * ι.apply y) +
      signed (dualParity q p) (ι.apply x * ey) - signed (p ^^ q) e := by
  rw [diff_mul, dx, dy, signed_mul, dualParity_xor, matrixUnit]
  cases p <;> cases q <;>
    simp only [dualParity, signed, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, Ring.neg_mul, Ring.mul_neg]

private theorem bracket_mul {R : Type u} [Ring R] (a b f : R) :
    bracket (a * b) f = a * bracket b f + bracket a f * b := by
  unfold bracket
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc]
  grind

private theorem bracket_sub {R : Type u} [Ring R] (a b f : R) :
    bracket (a - b) f = bracket a f - bracket b f := by
  unfold bracket
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Ring.neg_mul, Ring.mul_neg]
  grind

private theorem bracket_add {R : Type u} [Ring R] (a b f : R) :
    bracket (a + b) f = bracket a f + bracket b f := by
  unfold bracket
  simp only [Semiring.left_distrib, Semiring.right_distrib]
  grind

private theorem bracket_signed {R : Type u} [Ring R] (p : Bool) (a f : R) :
    bracket (signed p a) f = signed p (bracket a f) := by
  cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, bracket,
    Ring.neg_mul, Ring.mul_neg] <;> grind

/-- Cancellation for the seed of the defect induction. For `F` commuting
with the contragredient evaluation of each generator, the numerical
matrix-unit terms cancel before taking the weighted trace. -/
theorem seed_quadratic_commutator (ι θ : Evaluation A B) (p q : Bool) (x y : A)
    (ex ey e f : B) (dx : diff ι θ x = signed (dualParity p q) ex)
    (dy : diff ι θ y = signed (dualParity q p) ey) (matrixUnit : ex * ey = e)
    (hx : bracket (θ.apply x) f = 0) (hy : bracket (θ.apply y) f = 0) :
    bracket (diff ι θ (x * y)) f =
      signed (dualParity p q) (bracket ex f * ι.apply y) +
      signed (dualParity q p) (ι.apply x * bracket ey f) := by
  have hdfx : bracket (ι.apply x) f = signed (dualParity p q) (bracket ex f) := by
    have hb := congrArg (fun a => bracket a f) dx
    rw [diff, bracket_sub, hx, sub_zero, bracket_signed] at hb
    exact hb
  have hdfy : bracket (ι.apply y) f = signed (dualParity q p) (bracket ey f) := by
    have hb := congrArg (fun a => bracket a f) dy
    rw [diff, bracket_sub, hy, sub_zero, bracket_signed] at hb
    exact hb
  rw [diff_generator_product ι θ p q x y ex ey e dx dy matrixUnit, bracket_sub, bracket_add]
  simp only [bracket_signed, bracket_mul, hdfx, hdfy]
  rw [← matrixUnit, bracket_mul]
  cases p <;> cases q <;>
    simp only [dualParity, signed, Bool.xor, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Ring.neg_mul, Ring.mul_neg] <;> grind

private theorem diff_signed (ι θ : Evaluation A B) (p : Bool) (x : A) :
    diff ι θ (signed p x) = signed p (diff ι θ x) := by
  cases p with
  | false => rfl
  | true =>
    have negA : -x = 0 - x := by grind
    have negB : 0 - diff ι θ x = -diff ι θ x := by grind
    change diff ι θ (-x) = -diff ι θ x
    rw [negA, diff_sub, diff_zero, negB]

/-- The two-copy derivative of an ordered quadratic term contains precisely
an exchange of opposite matrix units in the two numerical slots. -/
theorem mixed_generator_product (ι θ : Evaluation A B) (j φ : Evaluation B C)
    (p q : Bool) (x y : A) (ex ey e : B) (fx fy : C)
    (dx : diff ι θ x = signed (dualParity p q) ex)
    (dy : diff ι θ y = signed (dualParity q p) ey) (matrixUnit : ex * ey = e)
    (fixX : diff j φ ex = 0) (fixY : diff j φ ey = 0) (fixE : diff j φ e = 0)
    (ddx : diff j φ (ι.apply x) = signed (dualParity p q) fx)
    (ddy : diff j φ (ι.apply y) = signed (dualParity q p) fy) :
    diff j φ (diff ι θ (x * y)) =
      signed (p ^^ q) (j.apply ex * fy + fx * j.apply ey) := by
  rw [diff_generator_product ι θ p q x y ex ey e dx dy matrixUnit]
  simp only [diff_sub, diff_add, diff_signed, diff_mul, fixX, fixY, fixE, ddx, ddy,
    Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, sub_zero]
  cases p <;> cases q <;>
    simp only [dualParity, signed, Bool.xor, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Ring.neg_mul, Ring.mul_neg] <;> grind

/-- The tensor sign in the diagonal supertrace of the canonical invariant
matrix agrees with both of the signed contractions of an ordered term. -/
theorem canonical_tensor_trace_signs (p q : Bool) :
    ((p && q) ^^ (p ^^ q)) = (q ^^ dualParity q p) ∧
      ((p && q) ^^ (p ^^ q)) = (p ^^ dualParity p q) := by
  cases p <;> cases q <;> decide

/-- Opposite matrix units in distinct slots commute with the product of the
two diagonal weights. `u` and `v` represent the two central eigenvalues. -/
theorem diagonal_weight_commutes_with_exchange (w₀ w₁ x₀ x₁ u v : C)
    (weightLeft₀ : w₀ * x₀ = u * x₀) (weightLeft₁ : w₁ * x₁ = v * x₁)
    (weightRight₀ : x₀ * w₀ = x₀ * v) (weightRight₁ : x₁ * w₁ = x₁ * u)
    (cross₀ : w₁ * x₀ = x₀ * w₁) (cross₁ : x₁ * w₀ = w₀ * x₁)
    (uCentral : ∀ a, a * u = u * a) (vCentral : ∀ a, a * v = v * a) :
    (w₀ * w₁) * (x₀ * x₁) = (x₀ * x₁) * (w₀ * w₁) := by
  have left : (w₀ * w₁) * (x₀ * x₁) = (u * v) * (x₀ * x₁) := calc
    _ = w₀ * ((w₁ * x₀) * x₁) := by simp only [Semiring.mul_assoc]
    _ = (w₀ * x₀) * (w₁ * x₁) := by rw [cross₀]; simp only [Semiring.mul_assoc]
    _ = (u * x₀) * (v * x₁) := by rw [weightLeft₀, weightLeft₁]
    _ = u * ((x₀ * v) * x₁) := by simp only [Semiring.mul_assoc]
    _ = _ := by rw [vCentral x₀]; simp only [Semiring.mul_assoc]
  have right : (x₀ * x₁) * (w₀ * w₁) = (v * u) * (x₀ * x₁) := calc
    _ = x₀ * ((x₁ * w₀) * w₁) := by simp only [Semiring.mul_assoc]
    _ = (x₀ * w₀) * (x₁ * w₁) := by rw [cross₁]; simp only [Semiring.mul_assoc]
    _ = (x₀ * v) * (x₁ * u) := by rw [weightRight₀, weightRight₁]
    _ = (v * x₀) * (u * x₁) := by rw [vCentral x₀, uCentral x₁]
    _ = v * ((x₀ * u) * x₁) := by simp only [Semiring.mul_assoc]
    _ = _ := by rw [uCentral x₀]; simp only [Semiring.mul_assoc]
  rw [left, right, vCentral u]

/-- Bimodule property of a partial trace along the embedding of the retained copy. -/
structure BimoduleTrace (ι : Evaluation A B) where
  additive : Additive B A
  map_left : ∀ a b, additive.apply (ι.apply a * b) = a * additive.apply b
  map_right : ∀ b a, additive.apply (b * ι.apply a) = additive.apply b * a

theorem BimoduleTrace.trace_embedded_bracket {ι : Evaluation A B}
    (p : BimoduleTrace ι) (a : A) (b : B) :
    p.additive.apply (bracket (ι.apply a) b) = bracket a (p.additive.apply b) := by
  unfold bracket
  rw [p.additive.map_sub, p.map_left, p.map_right]

theorem BimoduleTrace.trace_bracket_embedded {ι : Evaluation A B}
    (p : BimoduleTrace ι) (b : B) (a : A) :
    p.additive.apply (bracket b (ι.apply a)) = bracket (p.additive.apply b) a := by
  unfold bracket
  rw [p.additive.map_sub, p.map_left, p.map_right]

def directional {ι : Evaluation A B} (θ : Evaluation A B)
    (p : BimoduleTrace ι) (a : A) : A := p.additive.apply (diff ι θ a)

def defect {ι : Evaluation A B} (θ : Evaluation A B)
    (p : BimoduleTrace ι) (T a : A) : A :=
  p.additive.apply (bracket (diff ι θ T) (diff ι θ a))

@[simp] theorem directional_zero {ι : Evaluation A B} (θ : Evaluation A B)
    (p : BimoduleTrace ι) : directional θ p 0 = 0 := by simp [directional]

/-- Directional Leibniz defect for an element whose directional derivative is central. -/
theorem directional_bracket {ι : Evaluation A B} (θ : Evaluation A B)
    (p : BimoduleTrace ι) (T a : A)
    (central : bracket (directional θ p T) a = 0) :
    directional θ p (bracket T a) =
      bracket T (directional θ p a) - defect θ p T a := by
  simp only [directional, defect, diff_bracket, p.additive.map_sub,
    p.additive.map_add, p.trace_embedded_bracket, p.trace_bracket_embedded]
  rw [show bracket (p.additive.apply (diff ι θ T)) a = 0 from central]
  rw [AddCommMonoid.zero_add]

private theorem Additive.map_signed {R : Type u} {S : Type v} [Ring R] [Ring S]
    (p : Additive R S) (sign : Bool) (x : R) :
    p.apply (signed sign x) = signed sign (p.apply x) := by
  cases sign with
  | false => rfl
  | true =>
    have negR : -x = 0 - x := by grind
    have negS : 0 - p.apply x = -p.apply x := by grind
    change p.apply (-x) = -p.apply x
    rw [negR, p.map_sub, p.map_zero, negS]

/-- The diagonal weighted trace of a commutator with a numerical matrix
unit picks up the difference of the corresponding left and right weights. -/
theorem weighted_matrix_unit_bracket {ι : Evaluation A B}
    (weighted ordinary : BimoduleTrace ι) (W e F : B) (left right : A)
    (weighted_spec : ∀ b, weighted.additive.apply b = ordinary.additive.apply (W * b))
    (we : W * e = ι.apply left * e) (ew : e * W = ι.apply right * e)
    (cyclic : ordinary.additive.apply (e * (W * F)) =
      ordinary.additive.apply ((W * F) * e)) :
    weighted.additive.apply (bracket e F) =
      (left - right) * ordinary.additive.apply (e * F) := by
  have first : weighted.additive.apply (e * F) = left * ordinary.additive.apply (e * F) := by
    rw [weighted_spec, ← Semiring.mul_assoc, we, Semiring.mul_assoc, ordinary.map_left]
  have second : weighted.additive.apply (F * e) = right * ordinary.additive.apply (e * F) := by
    rw [weighted_spec, ← Semiring.mul_assoc, ← cyclic, ← Semiring.mul_assoc, ew,
      Semiring.mul_assoc, ordinary.map_left]
  rw [bracket, weighted.additive.map_sub, first, second]
  simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]

/-- Weighted seed contraction for a single ordered quadratic term. Both
spectral gaps arise from the diagonal weights on the opposite matrix units. -/
theorem seed_quadratic_trace {ι : Evaluation A B} (θ : Evaluation A B)
    (weighted ordinary : BimoduleTrace ι) (W : B) (p q : Bool) (x y : A)
    (ex ey e f : B) (μi μj : A)
    (dx : diff ι θ x = signed (dualParity p q) ex)
    (dy : diff ι θ y = signed (dualParity q p) ey) (matrixUnit : ex * ey = e)
    (hx : bracket (θ.apply x) f = 0) (hy : bracket (θ.apply y) f = 0)
    (weighted_spec : ∀ b, weighted.additive.apply b = ordinary.additive.apply (W * b))
    (wex : W * ex = ι.apply μj * ex) (exw : ex * W = ι.apply μi * ex)
    (wey : W * ey = ι.apply μi * ey) (eyw : ey * W = ι.apply μj * ey)
    (cyclicX : ordinary.additive.apply (ex * (W * f)) =
      ordinary.additive.apply ((W * f) * ex))
    (cyclicY : ordinary.additive.apply (ey * (W * f)) =
      ordinary.additive.apply ((W * f) * ey)) :
    weighted.additive.apply (bracket (diff ι θ (x * y)) f) =
      signed (dualParity p q) (((μj - μi) * ordinary.additive.apply (ex * f)) * y) +
      signed (dualParity q p) (x * ((μi - μj) * ordinary.additive.apply (ey * f))) := by
  rw [seed_quadratic_commutator ι θ p q x y ex ey e f dx dy matrixUnit hx hy,
    weighted.additive.map_add, weighted.additive.map_signed, weighted.additive.map_signed,
    weighted.map_right, weighted.map_left,
    weighted_matrix_unit_bracket weighted ordinary W ex f μj μi weighted_spec wex exw cyclicX,
    weighted_matrix_unit_bracket weighted ordinary W ey f μi μj weighted_spec wey eyw cyclicY]

/-- The factor in `Tᵢ` cancels the two opposite spectral gaps in the seed
contraction. The result is the summand in the diagonal canonical trace. -/
theorem normalize_seed_trace {R : Type u} [Ring R]
    (p q : Bool) (x y u v coefficient gap : R)
    (gapCentral : ∀ a, a * gap = gap * a)
    (coefficient_gap : coefficient * gap = signed (p ^^ q) 1) :
    coefficient * (signed (dualParity p q) (((-gap) * u) * y) +
      signed (dualParity q p) (x * (gap * v))) =
      signed (p ^^ q) (signed (dualParity q p) (x * v) -
        signed (dualParity p q) (u * y)) := by
  have left : coefficient * ((gap * u) * y) = (coefficient * gap) * (u * y) := by
    simp only [Semiring.mul_assoc]
  have right : coefficient * (x * (gap * v)) = (coefficient * gap) * (x * v) := by
    rw [← Semiring.mul_assoc x gap, gapCentral x]
    simp only [Semiring.mul_assoc]
  cases p <;> cases q <;>
    simp only [dualParity, signed, Bool.xor, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at coefficient_gap ⊢ <;>
    simp only [Semiring.left_distrib, Ring.neg_mul, Ring.mul_neg, left, right,
      coefficient_gap] <;> grind

/-- A numerical tensor commuting with the weight can be commuted through
its weighted trace. `cyclic` applies to the unweighted partial supertrace. -/
theorem weighted_commutator_zero (ordinary weighted : Additive C A) (weight K a : C)
    (weighted_spec : ∀ x, weighted.apply x = ordinary.apply (weight * x))
    (cyclic : ∀ x, ordinary.apply (K * x) = ordinary.apply (x * K))
    (hK : weight * K = K * weight) : weighted.apply (bracket K a) = 0 := by
  unfold bracket
  rw [weighted.map_sub, weighted_spec, weighted_spec, ← Semiring.mul_assoc,
    hK, Semiring.mul_assoc, cyclic]
  grind [Semiring.mul_assoc]

/-- The two-copy expansion. The two contraction identities are the
interchange of the independent partial traces/derivatives. The numerical
second derivative has zero weighted trace commutator by cyclicity. -/
theorem directional_defect_commute {ι : Evaluation A B} (θ : Evaluation A B)
    (p : BimoduleTrace ι) {j : Evaluation B C} (φ : Evaluation B C)
    (q : BimoduleTrace j) (T a : A)
    (contractTrace : ∀ b, directional θ p (p.additive.apply b) =
      p.additive.apply (q.additive.apply (diff j φ b)))
    (contractDiff : ∀ x, q.additive.apply (diff j φ (diff ι θ x)) =
      diff ι θ (directional θ p x))
    (secondScalar : diff ι θ (directional θ p T) = 0)
    (ordinary : Additive C A) (weight : C)
    (weighted_spec : ∀ x, p.additive.apply (q.additive.apply x) = ordinary.apply (weight * x))
    (cyclic : ∀ x, ordinary.apply (diff j φ (diff ι θ T) * x) =
      ordinary.apply (x * diff j φ (diff ι θ T)))
    (hK : weight * diff j φ (diff ι θ T) = diff j φ (diff ι θ T) * weight) :
    directional θ p (defect θ p T a) = defect θ p T (directional θ p a) := by
  let weighted : Additive C A := ⟨fun x => p.additive.apply (q.additive.apply x), by
    intro x y
    rw [q.additive.map_add, p.additive.map_add]⟩
  have vanishes := weighted_commutator_zero ordinary weighted weight
    (diff j φ (diff ι θ T)) (diff j φ (diff ι θ a)) weighted_spec cyclic hK
  change p.additive.apply (q.additive.apply
    (bracket (diff j φ (diff ι θ T)) (diff j φ (diff ι θ a)))) = 0 at vanishes
  -- Separate the two one-copy commutator terms from the mixed correction.
  simp only [defect, contractTrace, diff_bracket, q.additive.map_add,
    q.additive.map_sub, q.trace_embedded_bracket, q.trace_bracket_embedded,
    p.additive.map_add, p.additive.map_sub, contractDiff, vanishes]
  rw [secondScalar]
  simp only [bracket, Semiring.zero_mul, Semiring.mul_zero, AddCommGroup.sub_self,
    p.additive.map_zero, AddCommMonoid.zero_add, sub_zero]

/-- Iteration of the directional difference. -/
def iterate (D : A → A) (z : A) (r : Nat) : A :=
  Nat.rec (motive := fun _ => A) z (fun _ a => D a) r

/-- The preceding identities reduce centralization of every iterate to the
single seed calculation in the appendix. -/
theorem iterates_centralize {ι : Evaluation A B} (θ : Evaluation A B)
    (p : BimoduleTrace ι) {j : Evaluation B C} (φ : Evaluation B C)
    (q : BimoduleTrace j) (T z : A)
    (contractTrace : ∀ b, directional θ p (p.additive.apply b) =
      p.additive.apply (q.additive.apply (diff j φ b)))
    (contractDiff : ∀ x, q.additive.apply (diff j φ (diff ι θ x)) =
      diff ι θ (directional θ p x))
    (scalarCentral : ∀ a, bracket (directional θ p T) a = 0)
    (secondScalar : diff ι θ (directional θ p T) = 0)
    (ordinary : Additive C A) (weight : C)
    (weighted_spec : ∀ x, p.additive.apply (q.additive.apply x) = ordinary.apply (weight * x))
    (cyclic : ∀ x, ordinary.apply (diff j φ (diff ι θ T) * x) =
      ordinary.apply (x * diff j φ (diff ι θ T)))
    (hK : weight * diff j φ (diff ι θ T) = diff j φ (diff ι θ T) * weight)
    (initialCommute : bracket T z = 0)
    (initialDefect : defect θ p T z = 0) :
    ∀ r, bracket T (iterate (directional θ p) z r) = 0 := by
  have step : ∀ r, let a := iterate (directional θ p) z r
      bracket T a = 0 ∧ defect θ p T a = 0 := by
    intro r
    induction r with
    | zero => exact ⟨initialCommute, initialDefect⟩
    | succ r ih =>
      let a := iterate (directional θ p) z r
      change bracket T a = 0 ∧ defect θ p T a = 0 at ih
      change bracket T (directional θ p a) = 0 ∧ defect θ p T (directional θ p a) = 0
      have zero := directional_bracket θ p T a (scalarCentral a)
      rw [ih.1, ih.2, directional_zero, sub_zero] at zero
      have stable := directional_defect_commute θ p φ q T a contractTrace contractDiff
        secondScalar ordinary weight weighted_spec cyclic hK
      rw [ih.2, directional_zero] at stable
      exact ⟨zero.symm, stable.symm⟩
  exact fun r => (step r).1

end QuantumDefect

#print axioms QuantumDefect.diff_mul
#print axioms QuantumDefect.diff_generator_product
#print axioms QuantumDefect.seed_quadratic_commutator
#print axioms QuantumDefect.mixed_generator_product
#print axioms QuantumDefect.canonical_tensor_trace_signs
#print axioms QuantumDefect.seed_quadratic_trace
#print axioms QuantumDefect.normalize_seed_trace
#print axioms QuantumDefect.diagonal_weight_commutes_with_exchange
#print axioms QuantumDefect.directional_bracket
#print axioms QuantumDefect.directional_defect_commute
#print axioms QuantumDefect.iterates_centralize
