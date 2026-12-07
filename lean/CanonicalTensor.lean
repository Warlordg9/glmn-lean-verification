import SuperTensorTrace
import TensorPresentation

/-! Coordinate verification of the canonical invariant tensor used to start
 the defect induction in the quantum appendix. -/
namespace CanonicalTensor

open Lean.Grind
open QuantumDefect (signed dualParity)
open SuperTensorTrace (tensorProduct diagonalEmbedding coefficientParity)

variable {m n : Nat} {R : Type} [Ring R]

abbrev Index (m n : Nat) := Fin (m+n)

private abbrev parity (i : Index m n) : Bool :=
  MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

private abbrev unit (i j : Index m n) : MatrixSuperalgebra.Matrix m n R :=
  MatrixSuperalgebra.matrixUnit i j

/-- The supercommutator relation of the actual matrix-unit generators. -/
def MatrixUnitRelations (E : Index m n → Index m n → R) : Prop :=
  ∀ i j k l, E i j * E k l - signed (xor (parity i) (parity j) && xor (parity k) (parity l))
      (E k l * E i j) =
    (if j = k then E i l else 0) - signed (xor (parity i) (parity j) && xor (parity k) (parity l))
      (if l = i then E k j else 0)

/-- Raw tensor coefficients of the even canonical matrix `E₀`. -/
def invariantTensor (E : Index m n → Index m n → R) : MatrixSuperalgebra.Matrix m n R :=
  fun k l => signed (parity k && parity l) (E k l)

private theorem conjugate_comm_sign (d c : Bool) (x y : R) :
    signed d (x * signed c y) - signed c y * x =
      signed (xor d c) (x * y - signed d (y * x)) := by
  cases d <;> cases c <;> simp only [signed, Bool.xor, Bool.false_eq_true, ↓reduceIte,
    Ring.neg_mul, Ring.mul_neg] <;> grind

private theorem signed_delta_pattern (pi pj pk pl : Bool) (a b : R) (left right : Prop)
    [Decidable left] [Decidable right]
    (matchLeft : left → pj = pk) (matchRight : right → pl = pi) :
    let g := xor (xor pi pj && xor pk pl) (pk && pl)
    signed g ((if left then a else 0) - signed (xor pi pj && xor pk pl) (if right then b else 0)) =
      signed (dualParity pi pj) ((if left then signed (pi && pl) a else 0) -
        if right then signed (coefficientParity false pk pj && xor pj pi) (signed (pk && pj) b) else 0) := by
  dsimp only
  by_cases hL : left <;> by_cases hR : right
  · have hk := matchLeft hL
    have hl := matchRight hR
    subst pk
    subst pl
    cases pi <;> cases pj <;> simp only [hL, hR, signed, dualParity, coefficientParity,
      Bool.xor, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and] <;> grind
  · have hk := matchLeft hL
    subst pk
    cases pi <;> cases pj <;> cases pl <;>
      simp only [hL, hR, signed, dualParity,
        Bool.xor, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.true_and] <;> grind
  · have hl := matchRight hR
    subst pl
    cases pi <;> cases pj <;> cases pk <;>
      simp only [hL, hR, signed, dualParity, coefficientParity,
        Bool.xor, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.true_and] <;> grind
  · cases pi <;> cases pj <;> cases pk <;> cases pl <;>
      simp only [hL, hR, signed, dualParity,
        Bool.xor, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.true_and] <;> grind

/-- The generator canonical-tensor identity, in actual supermatrix
coordinates rather than as an abstract centrality assumption. -/
theorem generator_commutator_eq_dual (E : Index m n → Index m n → R)
    (relations : MatrixUnitRelations E) (i j k l : Index m n) :
    tensorProduct (xor (parity i) (parity j)) (diagonalEmbedding (E i j)) (invariantTensor E) k l -
      tensorProduct false (invariantTensor E) (diagonalEmbedding (E i j)) k l =
    signed (dualParity (parity i) (parity j)) (
      tensorProduct (xor (parity j) (parity i)) (unit j i) (invariantTensor E) k l -
      tensorProduct false (invariantTensor E) (unit j i) k l) := by
  rw [SuperTensorTrace.tensor_left_embedded, SuperTensorTrace.tensor_right_embedded,
    SuperTensorTrace.tensor_left_unit, SuperTensorTrace.tensor_right_unit]
  simp only [invariantTensor]
  rw [conjugate_comm_sign, relations]
  have signs := signed_delta_pattern (parity i) (parity j) (parity k) (parity l)
    (E i l) (E k j) (j = k) (l = i) (congrArg parity) (congrArg parity)
  simpa only [eq_comm (a := j) (b := k)] using signs

private theorem sum_sub {I : Type} (indices : List I) (f g : I → R) :
    SuperTensorTrace.summation indices (fun i => f i - g i) =
      SuperTensorTrace.summation indices f - SuperTensorTrace.summation indices g := by
  induction indices with
  | nil => exact (AddCommGroup.sub_self (0 : R)).symm
  | cons i indices ih =>
    change (f i - g i) + SuperTensorTrace.summation indices (fun j => f j - g j) =
      (f i + SuperTensorTrace.summation indices f) - (g i + SuperTensorTrace.summation indices g)
    rw [ih]
    grind

private theorem sum_signed {I : Type} (indices : List I) (f : I → R) (q : Bool) :
    signed q (SuperTensorTrace.summation indices f) =
      SuperTensorTrace.summation indices (fun i => signed q (f i)) := by
  induction indices with
  | nil => exact SuperTensorTrace.signed_zero q
  | cons i indices ih =>
    change signed q (f i + SuperTensorTrace.summation indices f) =
      signed q (f i) + SuperTensorTrace.summation indices (fun j => signed q (f j))
    have addLaw : ∀ a b : R, signed q (a+b) = signed q a + signed q b := by
      intro a b
      cases q <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> grind
    rw [addLaw, ih]

private theorem left_piece (p q : Bool) (x y z : R) :
    signed p ((x - signed q y) * z) = signed p (x * z) - signed q (signed p (y * z)) := by
  cases p <;> cases q <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, Ring.sub_eq_add_neg,
    Semiring.right_distrib, Ring.neg_mul] <;> grind

private theorem right_piece (p q : Bool) (x y z : R) :
    signed p (z * (x - signed q y)) = signed p (z * x) - signed q (signed p (z * y)) := by
  cases p <;> cases q <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, Ring.sub_eq_add_neg,
    Semiring.left_distrib, Ring.mul_neg] <;> grind

private theorem tensor_signed_difference_left (degree q : Bool)
    (x y z : MatrixSuperalgebra.Matrix m n R) (k l : Index m n) :
    tensorProduct degree (fun i j => x i j - signed q (y i j)) z k l =
      tensorProduct degree x z k l - signed q (tensorProduct degree y z k l) := by
  simp only [tensorProduct, left_piece, sum_sub, sum_signed]

private theorem tensor_signed_difference_right (degree q : Bool)
    (x y z : MatrixSuperalgebra.Matrix m n R) (k l : Index m n) :
    tensorProduct degree z (fun i j => x i j - signed q (y i j)) k l =
      tensorProduct degree z x k l - signed q (tensorProduct degree z y k l) := by
  simp only [tensorProduct, right_piece, sum_sub, sum_signed]

/-- The actual matrix coefficients of `Θ₋(Eᵢⱼ)`. -/
def shiftedGenerator (E : Index m n → Index m n → R) (i j : Index m n) :
    MatrixSuperalgebra.Matrix m n R := fun k l =>
  diagonalEmbedding (E i j) k l - signed (dualParity (parity i) (parity j)) (unit j i k l)

/-- The canonical tensor commutes with the shifted images of the matrix-unit
 generators in every rank, using their defining supercommutator relations. -/
theorem shifted_generator_commutes (E : Index m n → Index m n → R)
    (relations : MatrixUnitRelations E) (i j : Index m n) :
    tensorProduct (xor (parity i) (parity j)) (shiftedGenerator E i j) (invariantTensor E) =
      tensorProduct false (invariantTensor E) (shiftedGenerator E i j) := by
  funext k l
  unfold shiftedGenerator
  rw [tensor_signed_difference_left, tensor_signed_difference_right]
  have unitDegree : xor (parity j) (parity i) = xor (parity i) (parity j) := Bool.xor_comm _ _
  have comm := generator_commutator_eq_dual E relations i j k l
  rw [unitDegree] at comm
  have signSub : ∀ (p : Bool) (x y : R), signed p (x - y) = signed p x - signed p y := by
    intro p x y
    cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> grind
  rw [signSub] at comm
  grind

private theorem tensor_units_product (i j k l r s : Index m n) :
    tensorProduct (xor (parity i) (parity j)) (unit (R := R) i j) (unit k l) r s =
      if j = k then unit i l r s else 0 := by
  rw [SuperTensorTrace.tensor_left_unit]
  by_cases jr : j = k <;> by_cases ir : r = i <;>
    simp [MatrixSuperalgebra.matrixUnit, jr, ir, eq_comm (a := i) (b := r), eq_comm (a := k) (b := j)]

private theorem embedded_unit_supercommutes (p : Bool) (x : R) (i j r s : Index m n) :
    tensorProduct p (diagonalEmbedding x) (unit i j) r s =
      signed (p && xor (parity i) (parity j))
        (tensorProduct (xor (parity i) (parity j)) (unit i j) (diagonalEmbedding x) r s) := by
  rw [SuperTensorTrace.tensor_left_embedded, SuperTensorTrace.tensor_right_embedded]
  by_cases ir : i = r <;> by_cases js : j = s <;>
    simp [MatrixSuperalgebra.matrixUnit, ir, js, Semiring.one_mul, Semiring.mul_one,
      Semiring.zero_mul, Semiring.mul_zero]

private theorem cancel_cross_terms (d e g : Bool) (a a' b b' c c' n n' : R)
    (cross₀ : c = signed g b') (cross₁ : c' = signed g b) :
    (a - signed e c - signed d (b - signed e n)) -
      signed g (a' - signed d c' - signed e (b' - signed d n')) =
    a - signed g a' + (signed d (signed e n) - signed g (signed e (signed d n'))) := by
  rw [cross₀, cross₁]
  cases d <;> cases e <;> cases g <;>
    simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem numerical_sign_relation (pi pj pk pl : Bool) (x y : R) (left right : Prop)
    [Decidable left] [Decidable right]
    (matchLeft : left → pj = pk) (matchRight : right → pl = pi) :
    let g := xor pi pj && xor pk pl
    let d := dualParity pi pj
    let e := dualParity pk pl
    signed d (signed e (if right then y else 0)) - signed g (signed e (signed d (if left then x else 0))) =
      (if left then -signed (dualParity pi pl) x else 0) -
        signed g (if right then -signed (dualParity pk pj) y else 0) := by
  dsimp only
  by_cases hL : left <;> by_cases hR : right
  · have hk := matchLeft hL
    have hl := matchRight hR
    subst pk
    subst pl
    cases pi <;> cases pj <;> simp only [hL, hR, signed, dualParity, Bool.xor,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and] <;> grind
  · have hk := matchLeft hL
    subst pk
    cases pi <;> cases pj <;> cases pl <;>
      simp only [hL, hR, signed, dualParity, Bool.xor, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and] <;> grind
  · have hl := matchRight hR
    subst pl
    cases pi <;> cases pj <;> cases pk <;>
      simp only [hL, hR, signed, dualParity, Bool.xor, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and] <;> grind
  · cases pi <;> cases pj <;> cases pk <;> cases pl <;>
      simp only [hL, hR, signed, dualParity, Bool.xor, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and] <;> grind

/-- The actual shifted matrices satisfy the same defining relations as the
source generators, with respect to the homogeneous tensor multiplication. -/
theorem shifted_generator_relation (E : Index m n → Index m n → R)
    (relations : MatrixUnitRelations E) (i j k l r s : Index m n) :
    let p := xor (parity i) (parity j)
    let q := xor (parity k) (parity l)
    tensorProduct p (shiftedGenerator E i j) (shiftedGenerator E k l) r s -
      signed (p && q) (tensorProduct q (shiftedGenerator E k l) (shiftedGenerator E i j) r s) =
    (if j = k then shiftedGenerator E i l r s else 0) -
      signed (p && q) (if l = i then shiftedGenerator E k j r s else 0) := by
  dsimp only
  unfold shiftedGenerator
  rw [tensor_signed_difference_left, tensor_signed_difference_left,
    tensor_signed_difference_right, tensor_signed_difference_right,
    tensor_signed_difference_right, tensor_signed_difference_right]
  have swapFirst := embedded_unit_supercommutes (xor (parity i) (parity j)) (E i j) l k r s
  have swapSecond := embedded_unit_supercommutes (xor (parity k) (parity l)) (E k l) j i r s
  rw [Bool.xor_comm (parity l) (parity k)] at swapFirst
  rw [Bool.xor_comm (parity j) (parity i)] at swapSecond
  rw [Bool.and_comm (xor (parity k) (parity l)) (xor (parity i) (parity j))] at swapSecond
  rw [cancel_cross_terms _ _ _ _ _ _ _ _ _ _ _ swapFirst swapSecond]
  rw [SuperTensorTrace.tensor_embedded_mul, SuperTensorTrace.tensor_embedded_mul]
  have u₀ := tensor_units_product (R := R) j i l k r s
  have u₁ := tensor_units_product (R := R) l k j i r s
  rw [Bool.xor_comm (parity j) (parity i)] at u₀
  rw [Bool.xor_comm (parity l) (parity k)] at u₁
  rw [u₀, u₁]
  have signs := numerical_sign_relation (parity i) (parity j) (parity k) (parity l)
    (unit (R := R) l i r s) (unit j k r s) (j = k) (l = i) (congrArg parity) (congrArg parity)
  simp only [eq_comm (a := i) (b := l), eq_comm (a := k) (b := j)]
  rw [signs]
  have diag : diagonalEmbedding (m := m) (n := n) (E i j * E k l) r s -
      signed (xor (parity i) (parity j) && xor (parity k) (parity l))
        (diagonalEmbedding (E k l * E i j) r s) =
      (if j = k then diagonalEmbedding (E i l) r s else 0) -
        signed (xor (parity i) (parity j) && xor (parity k) (parity l))
          (if l = i then diagonalEmbedding (E k j) r s else 0) := by
    by_cases h : r = s
    · simpa only [diagonalEmbedding, h, ite_true] using relations i j k l
    · unfold diagonalEmbedding
      simp only [h, ite_false, SuperTensorTrace.signed_zero]
      split <;> split <;> simp only [SuperTensorTrace.signed_zero]
  rw [diag]
  by_cases L : j = k <;> by_cases R : l = i <;>
    cases (xor (parity i) (parity j) && xor (parity k) (parity l)) <;>
    simp only [L, R, signed, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- Parity of a word in the matrix-unit generators. -/
def wordParity : List (Index m n × Index m n) → Bool
  | [] => false
  | (i,j) :: w => xor (xor (parity i) (parity j)) (wordParity w)

/-- Ordered evaluation of a homogeneous word by the explicit shifted matrices. -/
def shiftedWord (E : Index m n → Index m n → R) :
    List (Index m n × Index m n) → MatrixSuperalgebra.Matrix m n R
  | [] => diagonalEmbedding 1
  | (i,j) :: w => tensorProduct (xor (parity i) (parity j)) (shiftedGenerator E i j) (shiftedWord E w)

/-- Commutation with an even tensor is closed under homogeneous multiplication. -/
theorem even_centralizer_product (p q : Bool) (x y T : MatrixSuperalgebra.Matrix m n R)
    (hx : tensorProduct p x T = tensorProduct false T x)
    (hy : tensorProduct q y T = tensorProduct false T y) :
    tensorProduct (xor p q) (tensorProduct p x y) T = tensorProduct false T (tensorProduct p x y) := by
  calc
    _ = tensorProduct p x (tensorProduct q y T) := SuperTensorTrace.tensorProduct_assoc p q false x y T
    _ = tensorProduct p x (tensorProduct false T y) := by rw [hy]
    _ = tensorProduct p (tensorProduct p x T) y := by
      simpa only [Bool.xor_false] using (SuperTensorTrace.tensorProduct_assoc p false q x T y).symm
    _ = tensorProduct p (tensorProduct false T x) y := by rw [hx]
    _ = _ := by
      simpa only [Bool.false_xor] using SuperTensorTrace.tensorProduct_assoc false p q T x y

/-- Invariance under the shifted evaluation of every finite word follows
from the matrix-unit identity and the signed multiplication law. -/
theorem shifted_word_commutes (E : Index m n → Index m n → R)
    (relations : MatrixUnitRelations E) (w : List (Index m n × Index m n)) :
    tensorProduct (wordParity w) (shiftedWord E w) (invariantTensor E) =
      tensorProduct false (invariantTensor E) (shiftedWord E w) := by
  induction w with
  | nil =>
    funext k l
    simp only [wordParity, shiftedWord, SuperTensorTrace.tensor_left_embedded,
      SuperTensorTrace.tensor_right_embedded, Bool.false_and, signed, Bool.false_eq_true,
      ↓reduceIte, Semiring.one_mul, Semiring.mul_one]
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    exact even_centralizer_product _ _ _ _ _ (shifted_generator_commutes E relations i j) ih

section ConcreteEnveloping

variable {K : Type} [CommRing K]

/-- The matrix entries of the canonical tensor correspond to the actual
word classes of the standard enveloping-algebra presentation. -/
def envelopingUnits (K : Type) [CommRing K] {m n : Nat} (i j : Index m n) :
    TensorPresentation.Enveloping K m n := TensorPresentation.gen (i,j)

private theorem mk_sign (x : TensorPresentation.Expr K (TensorPresentation.Root m n)) (p : Bool) :
    TensorPresentation.mk (S := TensorPresentation.envelopingRelations m n) (TensorPresentation.signed p x) =
      signed p (TensorPresentation.mk (S := TensorPresentation.envelopingRelations m n) x) := by
  cases p <;> rfl

private theorem mk_delta (P : Prop) [Decidable P] (k l : Index m n) :
    TensorPresentation.mk (S := TensorPresentation.envelopingRelations m n)
      (if P then .generator (k,l) else .scalar (0 : K)) =
    (if P then envelopingUnits K k l else 0) := by
  by_cases h : P <;> simp [h, envelopingUnits, TensorPresentation.gen]

private theorem subtract_signed (p : Bool) (a b c d : R)
    (h : a = signed p b + (c + signed (!p) d)) : a - signed p b = c - signed p d := by
  rw [h]
  cases p <;> simp only [signed, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, Bool.not_false] <;> grind

theorem enveloping_matrix_unit_relations :
    MatrixUnitRelations (envelopingUnits K (m := m) (n := n)) := by
  intro i j k l
  have h := TensorPresentation.defining_relation
    (TensorPresentation.envelopingRelations (K := K) m n) (i,j) (k,l)
  change envelopingUnits K i j * envelopingUnits K k l =
      signed (xor (parity i) (parity j) && xor (parity k) (parity l))
        (envelopingUnits K k l * envelopingUnits K i j) +
      TensorPresentation.mk (S := TensorPresentation.envelopingRelations m n)
        (TensorPresentation.bracketOfUnits m n (i,j) (k,l)) at h
  simp only [TensorPresentation.bracketOfUnits, TensorPresentation.mk_add, mk_sign, mk_delta] at h
  exact subtract_signed _ _ _ _ _ h

/-- Actual generator invariance in the presented `U(gl(m|n))`, with the
parity on each homogeneous matrix operation taken from its generator. -/
theorem enveloping_shifted_generator_commutes (i j : Index m n) :
    let E := envelopingUnits K (m := m) (n := n)
    tensorProduct (xor (parity i) (parity j)) (shiftedGenerator E i j) (invariantTensor E) =
      tensorProduct false (invariantTensor E) (shiftedGenerator E i j) :=
  shifted_generator_commutes _ enveloping_matrix_unit_relations i j

/-- The presented enveloping algebra's explicit shifted matrices satisfy
all defining generator relations. -/
theorem enveloping_shifted_generator_relation (i j k l r s : Index m n) :
    let E := envelopingUnits K (m := m) (n := n)
    let p := xor (parity i) (parity j)
    let q := xor (parity k) (parity l)
    tensorProduct p (shiftedGenerator E i j) (shiftedGenerator E k l) r s -
      signed (p && q) (tensorProduct q (shiftedGenerator E k l) (shiftedGenerator E i j) r s) =
    (if j = k then shiftedGenerator E i l r s else 0) -
      signed (p && q) (if l = i then shiftedGenerator E k j r s else 0) :=
  shifted_generator_relation _ enveloping_matrix_unit_relations i j k l r s

/-- The concrete canonical tensor commutes with the image of every shifted word. -/
theorem enveloping_shifted_word_commutes (w : List (Index m n × Index m n)) :
    let E := envelopingUnits K (m := m) (n := n)
    tensorProduct (wordParity w) (shiftedWord E w) (invariantTensor E) =
      tensorProduct false (invariantTensor E) (shiftedWord E w) :=
  shifted_word_commutes _ enveloping_matrix_unit_relations w

end ConcreteEnveloping

end CanonicalTensor

#print axioms CanonicalTensor.generator_commutator_eq_dual
#print axioms CanonicalTensor.shifted_generator_commutes
#print axioms CanonicalTensor.enveloping_shifted_generator_commutes
#print axioms CanonicalTensor.shifted_word_commutes
#print axioms CanonicalTensor.shifted_generator_relation
#print axioms CanonicalTensor.enveloping_shifted_generator_relation
#print axioms CanonicalTensor.enveloping_shifted_word_commutes
