import MatrixSuperalgebra
import QuantumDefect

/-! Explicit coordinates for homogeneous supermatrix tensors and for
partial supertraces. Coefficients may lie in a noncommutative ring. -/
namespace SuperTensorTrace

open Lean.Grind
open QuantumDefect (signed)

section Signs

variable {R : Type u} [Ring R]

@[simp] theorem signed_zero (p : Bool) : signed p (0 : R) = 0 := by
  cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem sign_composition (p q : Bool) (x : R) :
    signed p (signed q x) = signed (xor p q) x := by
  cases p <;> cases q <;> simp only [signed, Bool.xor, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem sign_involution (p : Bool) (x : R) : signed p (signed p x) = x := by
  cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem sign_product (p q : Bool) (x y : R) :
    signed p (signed q (x * y)) = signed p x * signed q y := by
  cases p <;> cases q <;> simp only [signed, Bool.false_eq_true, ↓reduceIte,
    Ring.neg_mul, Ring.mul_neg] <;> grind

private theorem sign_add (p : Bool) (x y : R) :
    signed p (x + y) = signed p x + signed p y := by
  cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem sign_left_mul (p : Bool) (x y : R) : signed p (x * y) = x * signed p y := by
  cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, Ring.mul_neg]

private theorem sign_right_mul (p : Bool) (x y : R) : signed p (x * y) = signed p x * y := by
  cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, Ring.neg_mul]

end Signs

section Sums
variable {R : Type u} [Ring R]

/-- Finite sums over an explicitly listed index set. -/
def summation {I : Type v} (indices : List I) (f : I → R) : R := (indices.map f).sum

private theorem sum_congr {I : Type v} (xs : List I) (f g : I → R)
    (eq : ∀ i ∈ xs, f i = g i) : summation xs f = summation xs g := by
  simp only [summation, List.map_congr_left eq]

private theorem sum_zero {I : Type v} (xs : List I) : summation xs (fun _ => (0 : R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simpa only [summation, List.map_cons, List.sum_cons,
      AddCommMonoid.zero_add] using ih

private theorem sum_add {I : Type v} (xs : List I) (f g : I → R) :
    summation xs (fun i => f i + g i) = summation xs f + summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i xs ih =>
    change (f i + g i) + summation xs (fun j => f j + g j) =
      (f i + summation xs f) + (g i + summation xs g)
    rw [ih]
    grind

private theorem sum_signed {I : Type v} (xs : List I) (p : Bool) (f : I → R) :
    signed p (summation xs f) = summation xs (fun i => signed p (f i)) := by
  induction xs with
  | nil => exact signed_zero p
  | cons i xs ih =>
    change signed p (f i + summation xs f) = signed p (f i) + _
    rw [sign_add, ih]
    rfl

private theorem sum_mul_left {I : Type v} (xs : List I) (a : R) (f : I → R) :
    a * summation xs f = summation xs (fun i => a * f i) := by
  induction xs with
  | nil => exact Semiring.mul_zero a
  | cons i xs ih =>
    change a * (f i + summation xs f) = a * f i + _
    rw [Semiring.left_distrib, ih]
    rfl

private theorem sum_mul_right {I : Type v} (xs : List I) (a : R) (f : I → R) :
    summation xs f * a = summation xs (fun i => f i * a) := by
  induction xs with
  | nil => exact Semiring.zero_mul a
  | cons i xs ih =>
    change (f i + summation xs f) * a = f i * a + _
    rw [Semiring.right_distrib, ih]
    rfl

private theorem sum_swap {I : Type v} {J : Type w} (xs : List I) (ys : List J) (f : I → J → R) :
    summation xs (fun i => summation ys (f i)) =
      summation ys (fun j => summation xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons i xs ih =>
    change summation ys (f i) + summation xs (fun k => summation ys (f k)) =
      summation ys (fun j => f i j + summation xs (fun k => f k j))
    rw [ih, sum_add]

private theorem sum_point {I : Type v} [DecidableEq I] (xs : List I) (a : I) (v : R)
    (unique : xs.Nodup) (present : a ∈ xs) :
    summation xs (fun i => if i = a then v else 0) = v := by
  induction xs with
  | nil => simp at present
  | cons i xs ih =>
    obtain ⟨notmem, tailUnique⟩ := List.nodup_cons.mp unique
    by_cases h : i = a
    · subst i
      have zero : summation xs (fun j => if j = a then v else 0) = 0 := by
        have noHit : ∀ j ∈ xs, (if j = a then v else 0) = 0 := by
          intro j hj
          have ne : j ≠ a := fun h => notmem (h ▸ hj)
          simp [ne]
        exact (sum_congr xs _ (fun _ => 0) noHit).trans (sum_zero xs)
      change (if a = a then v else 0) + summation xs _ = _
      simp only [ite_true, zero, AddCommMonoid.add_zero]
    · have mem : a ∈ xs := by simpa [List.mem_cons, Ne.symm h] using present
      change (if i = a then v else 0) + summation xs _ = _
      simp only [h, ite_false, ih tailUnique mem, AddCommMonoid.zero_add]

end Sums

section Product

variable {m n : Nat} {R : Type} [Ring R]

private abbrev parity (i : Fin (m+n)) : Bool := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

/-- The coefficient of `eᵢⱼ` in a homogeneous tensor has total degree
minus the degree of the numerical matrix unit. -/
def coefficientParity (degree pi pj : Bool) : Bool := xor degree (xor pi pj)

/-- Coordinate product of two homogeneous tensors in the convention
`(eᵢⱼ ⊗ a)(eⱼₖ ⊗ b) = (-1)^(|a||eⱼₖ|) eᵢₖ ⊗ ab`. -/
def tensorProduct (xDegree : Bool) (x y : MatrixSuperalgebra.Matrix m n R) :
    MatrixSuperalgebra.Matrix m n R := fun i k =>
  summation (List.finRange (m+n)) (fun j =>
    signed (coefficientParity xDegree (parity i) (parity j) && xor (parity j) (parity k))
      (x i j * y j k))

/-- Moving the sign into each coefficient converts tensor multiplication
into the ordinary matrix multiplication of the signed coefficients. -/
def untwist (degree : Bool) (x : MatrixSuperalgebra.Matrix m n R) :
    MatrixSuperalgebra.Matrix m n R := fun i j =>
  signed (coefficientParity degree (parity i) (parity j) && parity j) (x i j)

private theorem untwist_exponents (a b i j k : Bool) :
    xor (coefficientParity (xor a b) i k && k) (coefficientParity a i j && xor j k) =
      xor (coefficientParity a i j && j) (coefficientParity b j k && k) := by
  cases a <;> cases b <;> cases i <;> cases j <;> cases k <;> rfl

/-- Explicit multiplication compatibility of the tensor and matrix conventions. -/
theorem untwist_product (a b : Bool) (x y : MatrixSuperalgebra.Matrix m n R) :
    untwist (xor a b) (tensorProduct a x y) =
      MatrixSuperalgebra.mMul (untwist a x) (untwist b y) := by
  funext i k
  simp only [untwist, tensorProduct, MatrixSuperalgebra.mMul, sum_signed]
  apply sum_congr
  intro j _
  rw [sign_composition, untwist_exponents, ← sign_composition, sign_product]

/-- Associativity with the homogeneous parity of the intermediate product. -/
theorem tensorProduct_assoc (a b c : Bool) (x y z : MatrixSuperalgebra.Matrix m n R) :
    tensorProduct (xor a b) (tensorProduct a x y) z =
      tensorProduct a x (tensorProduct b y z) := by
  have deg : xor (xor a b) c = xor a (xor b c) := by cases a <;> cases b <;> cases c <;> rfl
  have eq : untwist (xor (xor a b) c) (tensorProduct (xor a b) (tensorProduct a x y) z) =
      untwist (xor (xor a b) c) (tensorProduct a x (tensorProduct b y z)) := by
    conv => rhs; rw [deg, untwist_product, untwist_product]
    rw [untwist_product, untwist_product, MatrixSuperalgebra.mMul_assoc]
  funext i j
  have point := congrFun (congrFun eq i) j
  simp only [untwist] at point
  have undo := congrArg (signed (coefficientParity (xor (xor a b) c) (parity i) (parity j) && parity j)) point
  simpa only [sign_involution] using undo

/-- The diagonal weighted partial supertrace in raw tensor coordinates. -/
def weightedTrace (weight : Fin (m+n) → R) (x : MatrixSuperalgebra.Matrix m n R) : R :=
  summation (List.finRange (m+n)) (fun k => signed (parity k) (weight k * x k k))

private theorem degree_point (p q : Bool) : coefficientParity (xor p q) p q = false := by
  cases p <;> cases q <;> rfl

/-- Left multiplication by a numerical matrix unit in raw tensor coordinates. -/
theorem tensor_left_unit (i j k l : Fin (m+n)) (x : MatrixSuperalgebra.Matrix m n R) :
    tensorProduct (xor (parity i) (parity j)) (MatrixSuperalgebra.matrixUnit i j) x k l =
      if k = i then x j l else 0 := by
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl, tensorProduct, ← sum_point (List.finRange (m+n)) j (x j l)
      (List.nodup_finRange _) (List.mem_finRange j)]
    apply sum_congr
    intro t _
    by_cases ht : t = j
    · subst t
      simp [MatrixSuperalgebra.matrixUnit, degree_point, signed, Semiring.one_mul]
    · simp [MatrixSuperalgebra.matrixUnit, ht, Ne.symm ht, Semiring.zero_mul]
  · rw [ite_eq_right hk, tensorProduct, ← sum_zero (List.finRange (m+n))]
    apply sum_congr
    intro t _
    simp [MatrixSuperalgebra.matrixUnit, Ne.symm hk, Semiring.zero_mul]

/-- Right multiplication by a numerical matrix unit includes the Koszul sign. -/
theorem tensor_right_unit (a : Bool) (i j k l : Fin (m+n)) (x : MatrixSuperalgebra.Matrix m n R) :
    tensorProduct a x (MatrixSuperalgebra.matrixUnit i j) k l =
      if l = j then signed (coefficientParity a (parity k) (parity i) && xor (parity i) (parity j))
        (x k i) else 0 := by
  by_cases hl : l = j
  · subst l
    rw [ite_eq_left rfl, tensorProduct, ← sum_point (List.finRange (m+n)) i
      (signed (coefficientParity a (parity k) (parity i) && xor (parity i) (parity j)) (x k i))
      (List.nodup_finRange _) (List.mem_finRange i)]
    apply sum_congr
    intro t _
    by_cases ht : t = i
    · subst t
      simp [MatrixSuperalgebra.matrixUnit, Semiring.mul_one]
    · simp [MatrixSuperalgebra.matrixUnit, ht, Ne.symm ht, Semiring.mul_zero]
  · rw [ite_eq_right hl, tensorProduct, ← sum_zero (List.finRange (m+n))]
    apply sum_congr
    intro t _
    simp [MatrixSuperalgebra.matrixUnit, Ne.symm hl, Semiring.mul_zero]

/-- The supertrace of a left matrix-unit product has one nonzero possible diagonal coefficient. -/
theorem trace_left_unit (weight : Fin (m+n) → R) (i j : Fin (m+n))
    (x : MatrixSuperalgebra.Matrix m n R) :
    weightedTrace weight (tensorProduct (xor (parity i) (parity j))
      (MatrixSuperalgebra.matrixUnit i j) x) = signed (parity i) (weight i * x j i) := by
  rw [weightedTrace, ← sum_point (List.finRange (m+n)) i (signed (parity i) (weight i * x j i))
    (List.nodup_finRange _) (List.mem_finRange i)]
  apply sum_congr
  intro k _
  rw [tensor_left_unit]
  by_cases h : k = i
  · subst k
    simp
  · simp [h, Semiring.mul_zero]

private theorem cyclic_exponent (a p q : Bool) :
    xor q (coefficientParity a q p && xor p q) = xor (a && xor p q) p := by
  cases a <;> cases p <;> cases q <;> rfl

/-- The necessary Koszul sign for the partial supertrace of a right matrix-unit product. -/
theorem trace_right_unit (weight : Fin (m+n) → R) (a : Bool) (i j : Fin (m+n))
    (x : MatrixSuperalgebra.Matrix m n R) :
    weightedTrace weight (tensorProduct a x (MatrixSuperalgebra.matrixUnit i j)) =
      signed (a && xor (parity i) (parity j)) (signed (parity i) (weight j * x j i)) := by
  rw [weightedTrace, ← sum_point (List.finRange (m+n)) j
    (signed (a && xor (parity i) (parity j)) (signed (parity i) (weight j * x j i)))
    (List.nodup_finRange _) (List.mem_finRange j)]
  apply sum_congr
  intro k _
  rw [tensor_right_unit]
  by_cases h : k = j
  · subst k
    simp only [ite_true, eq_self, ← sign_left_mul, sign_composition, cyclic_exponent]
  · simp [h, Semiring.mul_zero]

/-- A numerical matrix unit can be cycled past an even tensor in the unweighted partial supertrace. -/
theorem trace_even_matrix_unit_cyclic (i j : Fin (m+n)) (x : MatrixSuperalgebra.Matrix m n R) :
    weightedTrace (fun _ => 1) (tensorProduct (xor (parity i) (parity j))
      (MatrixSuperalgebra.matrixUnit i j) x) =
    weightedTrace (fun _ => 1) (tensorProduct false x (MatrixSuperalgebra.matrixUnit i j)) := by
  rw [trace_left_unit, trace_right_unit]
  simp [signed]

/-- The two weights appear with opposite signs in the commutator trace of an even tensor. -/
theorem trace_even_matrix_unit_weighted_commutator (weight : Fin (m+n) → R)
    (i j : Fin (m+n)) (x : MatrixSuperalgebra.Matrix m n R) :
    weightedTrace weight (tensorProduct (xor (parity i) (parity j)) (MatrixSuperalgebra.matrixUnit i j) x) -
      weightedTrace weight (tensorProduct false x (MatrixSuperalgebra.matrixUnit i j)) =
        signed (parity i) ((weight i - weight j) * x j i) := by
  rw [trace_left_unit, trace_right_unit]
  simp only [Bool.false_and, signed]
  cases parity i <;> simp only [ Bool.false_eq_true, ↓reduceIte,
    Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul] <;> grind

/-- The diagonal embedding of an element of the coefficient algebra. -/
def diagonalEmbedding (a : R) : MatrixSuperalgebra.Matrix m n R := fun i j =>
  if i = j then a else 0

private theorem equal_coefficient_degree (a p : Bool) : coefficientParity a p p = a := by
  cases a <;> cases p <;> rfl

/-- The left embedded product includes the sign of moving the embedded
coefficient through the numerical matrix unit. -/
theorem tensor_left_embedded (degree : Bool) (a : R)
    (x : MatrixSuperalgebra.Matrix m n R) (i j : Fin (m+n)) :
    tensorProduct degree (diagonalEmbedding a) x i j =
      signed (degree && xor (parity i) (parity j)) (a * x i j) := by
  rw [tensorProduct, ← sum_point (List.finRange (m+n)) i
    (signed (degree && xor (parity i) (parity j)) (a * x i j))
    (List.nodup_finRange _) (List.mem_finRange i)]
  apply sum_congr
  intro k _
  by_cases h : k = i
  · subst k
    simp [diagonalEmbedding, equal_coefficient_degree]
  · simp [diagonalEmbedding, h, Ne.symm h, Semiring.zero_mul]

/-- The right embedded product is coefficientwise multiplication. -/
theorem tensor_right_embedded (degree : Bool) (x : MatrixSuperalgebra.Matrix m n R)
    (a : R) (i j : Fin (m+n)) :
    tensorProduct degree x (diagonalEmbedding a) i j = x i j * a := by
  rw [tensorProduct, ← sum_point (List.finRange (m+n)) j (x i j * a)
    (List.nodup_finRange _) (List.mem_finRange j)]
  apply sum_congr
  intro k _
  by_cases h : k = j
  · subst k
    simp [diagonalEmbedding, signed]
  · simp [diagonalEmbedding, h, Semiring.mul_zero]

/-- Multiplication of two diagonal embeddings is the original ring product. -/
theorem tensor_embedded_mul (degree : Bool) (a b : R) :
    tensorProduct (m := m) (n := n) degree (diagonalEmbedding a) (diagonalEmbedding b) =
      diagonalEmbedding (a * b) := by
  funext i j
  rw [tensor_right_embedded]
  by_cases h : i = j <;> simp [diagonalEmbedding, h, Semiring.zero_mul]

/-- Left bimodule identity for an even partial supertrace with central weights. -/
theorem weightedTrace_left_embedding (degree : Bool) (a : R)
    (w : Fin (m+n) → R) (weightCommutes : ∀ i, w i * a = a * w i)
    (x : MatrixSuperalgebra.Matrix m n R) :
    weightedTrace w (tensorProduct degree (diagonalEmbedding a) x) = a * weightedTrace w x := by
  simp only [weightedTrace, tensor_left_embedded, Bool.xor_self, Bool.and_false,
    signed, Bool.false_eq_true, ↓reduceIte]
  rw [sum_mul_left]
  apply sum_congr
  intro i _
  have reorder : w i * (a * x i i) = a * (w i * x i i) := by
    rw [← Semiring.mul_assoc, weightCommutes, Semiring.mul_assoc]
  rw [reorder]
  cases parity i <;> simp only [Bool.false_eq_true, ↓reduceIte, Ring.mul_neg]

/-- Right bimodule identity of the partial supertrace. -/
theorem weightedTrace_right_embedding (degree : Bool) (x : MatrixSuperalgebra.Matrix m n R)
    (a : R) (w : Fin (m+n) → R) :
    weightedTrace w (tensorProduct degree x (diagonalEmbedding a)) = weightedTrace w x * a := by
  rw [weightedTrace, weightedTrace, sum_mul_right]
  apply sum_congr
  intro i _
  rw [tensor_right_embedded, ← Semiring.mul_assoc, sign_right_mul]

end Product

section Contragredient

variable {m n : Nat} {R : Type} [CommRing R]

/-- The supertranspose whose effect on a single matrix unit is `y_ij e_ji`. -/
def supertranspose (x : MatrixSuperalgebra.Matrix m n R) : MatrixSuperalgebra.Matrix m n R :=
  fun i j => signed (parity i && !parity j) (x j i)

private theorem transpose_exponent (p q r : Bool) :
    xor (xor (xor q r && xor r p) (p && !r)) (r && !q) = (p && !q) := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem matrix_sign_apply (p : Bool) (x : MatrixSuperalgebra.Matrix m n R)
    (i j : Fin (m+n)) : MatrixSuperalgebra.signed p x i j = signed p (x i j) := by
  cases p <;> rfl

/-- The finite-matrix supertranspose is a graded anti-automorphism on
homogeneous products. -/
theorem supertranspose_mul (a b : Bool) (x y : MatrixSuperalgebra.Matrix m n R)
    (hx : MatrixSuperalgebra.homogeneous a x) (hy : MatrixSuperalgebra.homogeneous b y) :
    supertranspose (MatrixSuperalgebra.mMul x y) =
      MatrixSuperalgebra.signed (a && b)
        (MatrixSuperalgebra.mMul (supertranspose y) (supertranspose x)) := by
  funext i j
  simp only [matrix_sign_apply]
  change signed (parity i && !parity j)
      (summation (List.finRange (m+n)) (fun k => x j k * y k i)) =
    signed (a && b) (summation (List.finRange (m+n)) (fun k =>
      signed (parity i && !parity k) (y k i) * signed (parity k && !parity j) (x j k)))
  simp only [sum_signed]
  apply sum_congr
  intro k _
  by_cases xp : xor (parity j) (parity k) = a
  · by_cases yp : xor (parity k) (parity i) = b
    · rw [← sign_product, sign_composition, sign_composition, ← xp, ← yp,
        transpose_exponent, CommSemiring.mul_comm (y k i)]
    · simp [hy k i yp, Semiring.zero_mul, Semiring.mul_zero]
  · simp [hx j k xp, Semiring.zero_mul, Semiring.mul_zero]

private theorem mMul_sign (p q : Bool) (x y : MatrixSuperalgebra.Matrix m n R) :
    MatrixSuperalgebra.mMul (MatrixSuperalgebra.signed p x) (MatrixSuperalgebra.signed q y) =
      MatrixSuperalgebra.signed (xor p q) (MatrixSuperalgebra.mMul x y) := by
  funext i j
  simp only [MatrixSuperalgebra.mMul, matrix_sign_apply]
  change summation (List.finRange (m+n)) (fun k => signed p (x i k) * signed q (y k j)) =
    signed (xor p q) (summation (List.finRange (m+n)) (fun k => x i k * y k j))
  rw [sum_signed]
  apply sum_congr
  intro k _
  rw [← sign_product, sign_composition]

private theorem supertranspose_add (x y : MatrixSuperalgebra.Matrix m n R) :
    supertranspose (MatrixSuperalgebra.mAdd x y) =
      MatrixSuperalgebra.mAdd (supertranspose x) (supertranspose y) := by
  funext i j
  exact sign_add _ _ _

private theorem supertranspose_sign (p : Bool) (x : MatrixSuperalgebra.Matrix m n R) :
    supertranspose (MatrixSuperalgebra.signed p x) =
      MatrixSuperalgebra.signed p (supertranspose x) := by
  funext i j
  simp only [supertranspose, matrix_sign_apply]
  change signed (parity i && !parity j) (signed p (x j i)) =
    signed p (signed (parity i && !parity j) (x j i))
  rw [sign_composition, sign_composition, Bool.xor_comm]

/-- The negative supertranspose used for the numerical term of the shifted evaluation. -/
def contragredient (x : MatrixSuperalgebra.Matrix m n R) : MatrixSuperalgebra.Matrix m n R :=
  MatrixSuperalgebra.signed true (supertranspose x)

/-- The contragredient numerical action respects all homogeneous Lie
superbrackets. Together with the tensor commutation of distinct slots,
this is the generator compatibility required for `Θ₋`. -/
theorem contragredient_bracket (a b : Bool) (x y : MatrixSuperalgebra.Matrix m n R)
    (hx : MatrixSuperalgebra.homogeneous a x) (hy : MatrixSuperalgebra.homogeneous b y) :
    contragredient (MatrixSuperalgebra.bracket a b x y) =
      MatrixSuperalgebra.bracket a b (contragredient x) (contragredient y) := by
  unfold contragredient MatrixSuperalgebra.bracket
  rw [supertranspose_add, supertranspose_sign, supertranspose_mul a b x y hx hy,
    supertranspose_mul b a y x hy hx, mMul_sign, mMul_sign]
  funext i j
  cases a <;> cases b <;>
    simp only [MatrixSuperalgebra.signed, MatrixSuperalgebra.mAdd, MatrixSuperalgebra.mNeg,
      Bool.xor, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte] <;> grind

end Contragredient

section Contraction

open QuantumDefect (Additive)

variable {R S : Type} [Ring R] [Ring S]

private theorem additive_signed (D : Additive R S) (p : Bool) (x : R) :
    D.apply (signed p x) = signed p (D.apply x) := by
  cases p with
  | false => rfl
  | true =>
    change D.apply (-x) = -D.apply x
    have left : -x = 0 - x := by grind
    have right : 0 - D.apply x = -D.apply x := by grind
    rw [left, D.map_sub, D.map_zero, right]

private theorem additive_sum {I : Type} (D : Additive R S) (xs : List I) (f : I → R) :
    D.apply (summation xs f) = summation xs (fun x => D.apply (f x)) := by
  induction xs with
  | nil => exact D.map_zero
  | cons i xs ih =>
    change D.apply (f i + summation xs f) =
      D.apply (f i) + summation xs (fun x => D.apply (f x))
    rw [D.map_add, ih]

/-- A coefficientwise additive map compatible with the weights commutes with the weighted trace. -/
theorem weightedTrace_map {m n : Nat} (D : Additive R S)
    (wR : Fin (m+n) → R) (wS : Fin (m+n) → S)
    (weightCompat : ∀ i x, D.apply (wR i * x) = wS i * D.apply x)
    (X : MatrixSuperalgebra.Matrix m n R) :
    D.apply (weightedTrace wR X) = weightedTrace wS (fun i j => D.apply (X i j)) := by
  rw [weightedTrace, additive_sum, weightedTrace]
  apply sum_congr
  intro i _
  rw [additive_signed, weightCompat]

/-- The diagonal contraction over one slot after extending a map into a second
slot acts on each coefficient by the originally contracted map. -/
theorem contractTrace_after_extension {m₀ n₀ m₁ n₁ : Nat}
    (D : Additive R R) (extended : R → MatrixSuperalgebra.Matrix m₁ n₁ R)
    (w₀ : Fin (m₀+n₀) → R) (w₁ : Fin (m₁+n₁) → R)
    (oneSlot : ∀ x, D.apply x = weightedTrace w₁ (extended x))
    (weightCompat : ∀ i x, D.apply (w₀ i * x) = w₀ i * D.apply x)
    (X : MatrixSuperalgebra.Matrix m₀ n₀ R) :
    D.apply (weightedTrace w₀ X) =
      weightedTrace w₀ (fun i j => weightedTrace w₁ (extended (X i j))) := by
  rw [weightedTrace_map D w₀ w₀ weightCompat X]
  congr 1
  funext i j
  exact oneSlot (X i j)

/-- Simultaneous contraction of two numerical slots is independent of the order.
This does not require the coefficient algebra to be commutative. -/
theorem two_contracts_commute {m₀ n₀ m₁ n₁ : Nat}
    (w₀ : Fin (m₀+n₀) → R) (w₁ : Fin (m₁+n₁) → R)
    (commute : ∀ i j, w₀ i * w₁ j = w₁ j * w₀ i)
    (X : MatrixSuperalgebra.Matrix m₀ n₀ (MatrixSuperalgebra.Matrix m₁ n₁ R)) :
    weightedTrace w₀ (fun i j => weightedTrace w₁ (X i j)) =
      weightedTrace w₁ (fun a b => weightedTrace w₀ (fun i j => X i j a b)) := by
  simp only [weightedTrace, sum_mul_left, sum_signed, ← sign_left_mul, sign_composition,
    ← Semiring.mul_assoc]
  rw [sum_swap]
  apply sum_congr
  intro j _
  apply sum_congr
  intro i _
  rw [commute, Bool.xor_comm]

end Contraction

section IndependentSlots

open QuantumDefect (Evaluation Additive diff)

variable {A B C I : Type} [Ring A] [Ring B] [Ring C]

/-- The subring generated by the given atoms. Scalars may be included in the
atom type when applying the statement to an enveloping algebra over a field. -/
inductive GeneratedBy (atoms : I → A) : A → Prop where
  | atom (i : I) : GeneratedBy atoms (atoms i)
  | one : GeneratedBy atoms 1
  | add {a b : A} : GeneratedBy atoms a → GeneratedBy atoms b → GeneratedBy atoms (a + b)
  | sub {a b : A} : GeneratedBy atoms a → GeneratedBy atoms b → GeneratedBy atoms (a - b)
  | mul {a b : A} : GeneratedBy atoms a → GeneratedBy atoms b → GeneratedBy atoms (a * b)

private theorem evaluation_sub (f : Evaluation A B) (a b : A) :
    f.apply (a - b) = f.apply a - f.apply b :=
  (Additive.mk _ f.map_add).map_sub _ _

/-- Two algebra evaluations that agree on all generators agree on every
finite algebra expression in the generators. -/
theorem evaluations_agree_on_generated (atoms : I → A) (f g : Evaluation A B)
    (agree : ∀ i, f.apply (atoms i) = g.apply (atoms i)) {a : A}
    (generated : GeneratedBy atoms a) : f.apply a = g.apply a := by
  induction generated with
  | atom i => exact agree i
  | one => rw [f.map_one, g.map_one]
  | add ha hb iha ihb => rw [f.map_add, g.map_add, iha, ihb]
  | sub ha hb iha ihb => rw [evaluation_sub, evaluation_sub, iha, ihb]
  | mul ha hb iha ihb => rw [f.map_mul, g.map_mul, iha, ihb]

private def compose (g : Evaluation B C) (f : Evaluation A B) : Evaluation A C where
  apply := fun x => g.apply (f.apply x)
  map_add a b := by rw [f.map_add, g.map_add]
  map_mul a b := by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]

/-- Interchange for the two mixed differences on the generator subring.
The two output spaces have already been put in the same slot order using
the signed swap. The four primitive generator values determine the maps on
every finite expression. -/
theorem independent_slot_differences (atoms : I → A)
    (ι₀ θ₀ ι₁ θ₁ : Evaluation A B) (j₀ φ₀ j₁ φ₁ : Evaluation B C)
    (base slot₀ slot₁ : I → C)
    (firstBase : ∀ i, j₀.apply (ι₁.apply (atoms i)) = base i)
    (secondBase : ∀ i, j₁.apply (ι₀.apply (atoms i)) = base i)
    (numeric₁ : ∀ i, j₀.apply (θ₁.apply (atoms i)) = base i + slot₁ i)
    (numeric₁' : ∀ i, φ₁.apply (ι₀.apply (atoms i)) = base i + slot₁ i)
    (numeric₀ : ∀ i, φ₀.apply (ι₁.apply (atoms i)) = base i + slot₀ i)
    (numeric₀' : ∀ i, j₁.apply (θ₀.apply (atoms i)) = base i + slot₀ i)
    (firstBoth : ∀ i, φ₀.apply (θ₁.apply (atoms i)) = base i + slot₀ i + slot₁ i)
    (secondBoth : ∀ i, φ₁.apply (θ₀.apply (atoms i)) = base i + slot₁ i + slot₀ i)
    {a : A} (generated : GeneratedBy atoms a) :
    diff j₀ φ₀ (diff ι₁ θ₁ a) = diff j₁ φ₁ (diff ι₀ θ₀ a) := by
  have hBase := evaluations_agree_on_generated atoms (compose j₀ ι₁) (compose j₁ ι₀)
    (fun i => (firstBase i).trans (secondBase i).symm) generated
  have h₀ := evaluations_agree_on_generated atoms (compose φ₀ ι₁) (compose j₁ θ₀)
    (fun i => (numeric₀ i).trans (numeric₀' i).symm) generated
  have h₁ := evaluations_agree_on_generated atoms (compose j₀ θ₁) (compose φ₁ ι₀)
    (fun i => (numeric₁ i).trans (numeric₁' i).symm) generated
  have hBoth := evaluations_agree_on_generated atoms (compose φ₀ θ₁) (compose φ₁ θ₀)
    (fun i => (firstBoth i).trans ((by grind : base i + slot₀ i + slot₁ i =
      base i + slot₁ i + slot₀ i).trans (secondBoth i).symm)) generated
  change j₀.apply (ι₁.apply a) = j₁.apply (ι₀.apply a) at hBase
  change φ₀.apply (ι₁.apply a) = j₁.apply (θ₀.apply a) at h₀
  change j₀.apply (θ₁.apply a) = φ₁.apply (ι₀.apply a) at h₁
  change φ₀.apply (θ₁.apply a) = φ₁.apply (θ₀.apply a) at hBoth
  simp only [diff, evaluation_sub, hBase, h₀, h₁, hBoth]
  grind

end IndependentSlots

end SuperTensorTrace

#print axioms SuperTensorTrace.untwist_product
#print axioms SuperTensorTrace.tensorProduct_assoc
#print axioms SuperTensorTrace.trace_even_matrix_unit_cyclic
#print axioms SuperTensorTrace.trace_even_matrix_unit_weighted_commutator
#print axioms SuperTensorTrace.contractTrace_after_extension
#print axioms SuperTensorTrace.two_contracts_commute
#print axioms SuperTensorTrace.weightedTrace_left_embedding
#print axioms SuperTensorTrace.weightedTrace_right_embedding
#print axioms SuperTensorTrace.supertranspose_mul
#print axioms SuperTensorTrace.contragredient_bracket
#print axioms SuperTensorTrace.independent_slot_differences
