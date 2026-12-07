import Lean

/-!
Square matrices on the graded coordinate space of dimension `m|n`.
Matrix multiplication is the finite sum over `Fin (m+n)`. The
graded Jacobi identity is proved for this multiplication.
-/
namespace MatrixSuperalgebra

open Lean.Grind

abbrev Matrix (m n : Nat) (K : Type) := Fin (m+n) → Fin (m+n) → K

def coordinateParity {m n : Nat} (i : Fin (m+n)) : Bool := decide (m ≤ i.val)

section ListSums

variable {K : Type} [Ring K]

private theorem sumAdd {I : Type} (xs : List I) (f g : I → K) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [AddCommMonoid.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem sumNeg {I : Type} (xs : List I) (f : I → K) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem leftSum {I : Type} (xs : List I) (a : K) (f : I → K) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => exact (Semiring.mul_zero a).symm
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Semiring.left_distrib, ih]

private theorem rightSum {I : Type} (xs : List I) (a : K) (f : I → K) :
    (xs.map (fun x => f x * a)).sum = (xs.map f).sum * a := by
  induction xs with
  | nil => exact (Semiring.zero_mul a).symm
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Semiring.right_distrib, ih]

private theorem sumZeros {I : Type} (xs : List I) :
    (xs.map (fun _ => (0 : K))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, AddCommMonoid.add_zero]

private theorem sumSwap {I J : Type} (xs : List I) (ys : List J) (f : I → J → K) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, sumZeros]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sumAdd]

private theorem sumPoint {I : Type} [DecidableEq I] (xs : List I) (x : I)
    (value : K) (nodup : xs.Nodup) (mem : x ∈ xs) :
    (xs.map (fun k => if k = x then value else 0)).sum = value := by
  induction xs with
  | nil => simp at mem
  | cons k ks ih =>
    rw [List.nodup_cons] at nodup
    by_cases h : k = x
    · subst k
      have tail : (ks.map (fun j => if j = x then value else 0)).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => (0 : K))]
        · exact sumZeros _
        · intro j hj
          refine ite_eq_right ?_
          intro eq
          subst j
          exact nodup.1 hj
      simp [tail, AddCommMonoid.add_zero]
    · have htail : x ∈ ks := by simpa [List.mem_cons, Ne.symm h] using mem
      simp [h, ih nodup.2 htail, AddCommMonoid.zero_add]


end ListSums

section MatrixBracket

variable {m n : Nat} {K : Type} [Ring K]

def mAdd (x y : Matrix m n K) : Matrix m n K := fun i j => x i j + y i j

def mNeg (x : Matrix m n K) : Matrix m n K := fun i j => -x i j

def mMul (x y : Matrix m n K) : Matrix m n K :=
  fun i j => ((List.finRange (m+n)).map (fun k => x i k * y k j)).sum

theorem mMul_assoc (x y z : Matrix m n K) : mMul (mMul x y) z = mMul x (mMul y z) := by
  funext i j
  simp only [mMul, ← leftSum, ← rightSum, Semiring.mul_assoc]
  apply sumSwap

private theorem mMul_add (x y z : Matrix m n K) :
    mMul x (mAdd y z) = mAdd (mMul x y) (mMul x z) := by
  funext i j
  simp only [mMul, mAdd, Semiring.left_distrib, sumAdd]

private theorem add_mMul (x y z : Matrix m n K) :
    mMul (mAdd x y) z = mAdd (mMul x z) (mMul y z) := by
  funext i j
  simp only [mMul, mAdd, Semiring.right_distrib, sumAdd]

private theorem mMul_neg (x y : Matrix m n K) : mMul x (mNeg y) = mNeg (mMul x y) := by
  funext i j
  simp only [mMul, mNeg, Ring.mul_neg, sumNeg]

private theorem neg_mMul (x y : Matrix m n K) : mMul (mNeg x) y = mNeg (mMul x y) := by
  funext i j
  simp only [mMul, mNeg, Ring.neg_mul, sumNeg]

def signed (p : Bool) (x : Matrix m n K) : Matrix m n K :=
  if p then mNeg x else x

/-- Graded matrix commutator with homogeneous parity labels. -/
def bracket (p q : Bool) (x y : Matrix m n K) : Matrix m n K :=
  mAdd (mMul x y) (signed (!(p && q)) (mMul y x))

theorem super_jacobi (p q r : Bool) (x y z : Matrix m n K) :
    bracket p (xor q r) x (bracket q r y z) =
      mAdd (bracket (xor p q) r (bracket p q x y) z)
        (signed (p && q) (bracket q (xor p r) y (bracket p r x z))) := by
  funext i j
  cases p <;> cases q <;> cases r <;>
    simp [bracket, signed, mMul_add, add_mMul, mMul_neg, neg_mMul,
      mMul_assoc, mAdd, mNeg] <;> grind

/-- The grading is imposed by the block decomposition (K^{m|n}). -/
def homogeneous (p : Bool) (x : Matrix m n K) : Prop :=
  ∀ i j, xor (coordinateParity (m := m) (n := n) i)
      (coordinateParity (m := m) (n := n) j) ≠ p → x i j = 0

private theorem term_eq_zero_of_wrong_parity (a b c p q : Bool) :
    xor a c ≠ xor p q → xor a b ≠ p ∨ xor b c ≠ q := by
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> decide

theorem homogeneous_mMul (p q : Bool) (x y : Matrix m n K)
    (hx : homogeneous p x) (hy : homogeneous q y) :
    homogeneous (xor p q) (mMul x y) := by
  intro i j h
  have zeroTerms : ∀ k, x i k * y k j = 0 := by
    intro k
    rcases term_eq_zero_of_wrong_parity _ (coordinateParity (m := m) (n := n) k)
      _ _ _ h with hi | hj
    · rw [hx i k hi, Semiring.zero_mul]
    · rw [hy k j hj, Semiring.mul_zero]
  unfold mMul
  rw [List.map_congr_left (fun k _ => zeroTerms k)]
  exact sumZeros _

private theorem xorComm (p q : Bool) : xor p q = xor q p := by
  cases p <;> cases q <;> rfl

theorem homogeneous_bracket (p q : Bool) (x y : Matrix m n K)
    (hx : homogeneous p x) (hy : homogeneous q y) :
    homogeneous (xor p q) (bracket p q x y) := by
  intro i j h
  have first := homogeneous_mMul p q x y hx hy i j h
  rw [xorComm p q] at h
  have second := homogeneous_mMul q p y x hy hx i j h
  cases e : p && q <;> simp [bracket, signed, e, mAdd, mNeg, first, second] <;> grind

theorem super_antisymmetry (p q : Bool) (x y : Matrix m n K) :
    bracket p q x y = signed (!(p && q)) (bracket q p y x) := by
  funext i j
  cases p <;> cases q <;> simp [bracket, signed, mAdd, mNeg] <;> grind

def homogeneousComponent (p : Bool) (x : Matrix m n K) : Matrix m n K :=
  fun i j =>
    if xor (coordinateParity (m := m) (n := n) i)
      (coordinateParity (m := m) (n := n) j) = p then x i j else 0

theorem homogeneous_component_has_parity (p : Bool) (x : Matrix m n K) :
    homogeneous p (homogeneousComponent p x) := by
  intro i j h
  simp [homogeneousComponent, h]

theorem matrix_eq_sum_of_homogeneous_components (x : Matrix m n K) :
    x = mAdd (homogeneousComponent false x) (homogeneousComponent true x) := by
  funext i j
  simp only [homogeneousComponent, mAdd]
  cases xor (coordinateParity (m := m) (n := n) i)
      (coordinateParity (m := m) (n := n) j) <;>
    simp [AddCommMonoid.add_zero, AddCommMonoid.zero_add]

def matrixUnit (i j : Fin (m+n)) : Matrix m n K :=
  fun u v => if i = u ∧ j = v then 1 else 0

def zeroMatrix : Matrix m n K := fun _ _ => 0

theorem matrix_unit_homogeneous (a b : Fin (m+n)) :
    homogeneous (xor (coordinateParity (m := m) (n := n) a)
      (coordinateParity (m := m) (n := n) b)) (matrixUnit (K := K) (m := m) (n := n) a b) := by
  intro i j h
  unfold matrixUnit
  refine ite_eq_right ?_
  rintro ⟨rfl,rfl⟩
  exact h rfl

theorem matrix_unit_mul (a b c d : Fin (m+n)) :
    mMul (matrixUnit (m := m) (n := n) (K := K) a b) (matrixUnit c d) =
      if b = c then matrixUnit a d else zeroMatrix := by
  by_cases h : b = c
  · subst c
    simp only [ite_true, eq_self]
    funext i j
    unfold mMul
    rw [← sumPoint (List.finRange (m+n)) b (matrixUnit a d i j)
      (List.nodup_finRange _) (List.mem_finRange b)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases hk : k = b
    · subst k
      by_cases ha : a = i <;> by_cases hd : d = j <;>
        simp [matrixUnit, ha, hd, Semiring.one_mul, Semiring.zero_mul, Semiring.mul_zero]
    · simp [matrixUnit, hk, Ne.symm hk, Semiring.zero_mul]
  · simp only [ite_eq_right h]
    funext i j
    unfold mMul zeroMatrix
    rw [List.map_congr_left (g := fun _ => (0 : K))]
    · exact sumZeros _
    · intro k _
      by_cases hk : k = b
      · subst k
        simp [matrixUnit, Ne.symm h, Semiring.mul_zero]
      · simp [matrixUnit, Ne.symm hk, Semiring.zero_mul]

/-- Realization of the structure constants
`[Eᵢⱼ,Eₖₗ] = δⱼₖ Eᵢₗ - (-1)^(|Eᵢⱼ| |Eₖₗ|) δₗᵢ Eₖⱼ`. -/
theorem matrix_unit_bracket (a b c d : Fin (m+n)) :
    let p := xor (coordinateParity (m := m) (n := n) a) (coordinateParity (m := m) (n := n) b)
    let q := xor (coordinateParity (m := m) (n := n) c) (coordinateParity (m := m) (n := n) d)
    bracket p q (matrixUnit (m := m) (n := n) (K := K) a b) (matrixUnit c d) =
      mAdd (if b = c then matrixUnit a d else zeroMatrix)
        (if d = a then signed (!(p && q)) (matrixUnit c b) else zeroMatrix) := by
  dsimp only
  rw [bracket, matrix_unit_mul, matrix_unit_mul]
  by_cases h : d = a
  · simp [h]
  · have sign_zero : ∀ p : Bool, signed p (zeroMatrix : Matrix m n K) = zeroMatrix := by
      intro p
      funext i j
      cases p <;> simp [signed, zeroMatrix, mNeg] <;> grind
    simp [h, sign_zero]

theorem bracket_mAdd_left (p q : Bool) (x y z : Matrix m n K) :
    bracket p q (mAdd x y) z = mAdd (bracket p q x z) (bracket p q y z) := by
  funext i j
  cases h : p && q <;>
    simp [bracket, signed, h, mMul_add, add_mMul, mAdd, mNeg] <;> grind

theorem bracket_mAdd_right (p q : Bool) (x y z : Matrix m n K) :
    bracket p q x (mAdd y z) = mAdd (bracket p q x y) (bracket p q x z) := by
  funext i j
  cases h : p && q <;>
    simp [bracket, signed, h, mMul_add, add_mMul, mAdd, mNeg] <;> grind


/-- The super-Jacobi identity on the actual finite matrix-unit basis. -/
theorem matrix_unit_super_jacobi (a b c d e f : Fin (m+n)) :
    let x := matrixUnit (m := m) (n := n) (K := K) a b
    let y := matrixUnit c d
    let z := matrixUnit e f
    let p := xor (coordinateParity (m := m) (n := n) a) (coordinateParity (m := m) (n := n) b)
    let q := xor (coordinateParity (m := m) (n := n) c) (coordinateParity (m := m) (n := n) d)
    let r := xor (coordinateParity (m := m) (n := n) e) (coordinateParity (m := m) (n := n) f)
    bracket p (xor q r) x (bracket q r y z) =
      mAdd (bracket (xor p q) r (bracket p q x y) z)
        (signed (p && q) (bracket q (xor p r) y (bracket p r x z))) :=
  super_jacobi _ _ _ _ _ _


end MatrixBracket
end MatrixSuperalgebra

#print axioms MatrixSuperalgebra.mMul_assoc
#print axioms MatrixSuperalgebra.super_jacobi
#print axioms MatrixSuperalgebra.homogeneous_bracket

#print axioms MatrixSuperalgebra.super_antisymmetry
#print axioms MatrixSuperalgebra.matrix_eq_sum_of_homogeneous_components
#print axioms MatrixSuperalgebra.matrix_unit_homogeneous
#print axioms MatrixSuperalgebra.matrix_unit_mul
#print axioms MatrixSuperalgebra.matrix_unit_super_jacobi

#print axioms MatrixSuperalgebra.matrix_unit_bracket
#print axioms MatrixSuperalgebra.bracket_mAdd_left
#print axioms MatrixSuperalgebra.bracket_mAdd_right
