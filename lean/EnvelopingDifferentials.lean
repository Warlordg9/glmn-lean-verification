import EnvelopingParity
import MatrixPBWSpanning

/-! Concrete coordinate quasiderivatives in the presented enveloping algebra.
The normalized coordinate indexed by `(i,j)` sends `Eᵢⱼ` to one. -/
namespace EnvelopingDifferentials

open Lean.Grind TensorPresentation EnvelopingParity
open QuantumDefect (signed dualParity Additive)
open SuperTensorTrace (diagonalEmbedding summation)

variable {K : Type} [CommRing K] {m n : Nat}

abbrev U (K : Type) [CommRing K] (m n : Nat) := Enveloping K m n
abbrev Index (m n : Nat) := Fin (m+n)

private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

def rootSign (a : Root m n) : Bool := dualParity (p a.1) (p a.2)

def E (a : Root m n) : U K m n := gen a

def delta (x : U K m n) : Mat K m n := fun i j => diagonalEmbedding x i j - theta x i j

def coordinate (a : Root m n) (x : U K m n) : U K m n := signed (rootSign a) (delta x a.2 a.1)

/-- The order-two term in the coordinate product rule for multiplying by a generator. -/
def append_correction (a b : Root m n) (x : U K m n) : U K m n :=
  if a.1 = b.1 then signed (rootSign a) (signed (rootSign b)
    (parityPower (rootParity b) (delta x a.2 b.2))) else 0

private theorem sign_add {R : Type} [Ring R] (p : Bool) (x y : R) :
    signed p (x+y) = signed p x + signed p y := by
  cases p <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem sign_sub {R : Type} [Ring R] (p : Bool) (x y : R) :
    signed p (x-y) = signed p x - signed p y := by
  cases p <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem sign_mul_right {R : Type} [Ring R] (p : Bool) (x y : R) :
    signed p (x*y) = signed p x * y := by
  cases p <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte, Ring.neg_mul]

private theorem sign_mul_left {R : Type} [Ring R] (p : Bool) (x y : R) :
    signed p (x*y) = x * signed p y := by
  cases p <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte, Ring.mul_neg]

private theorem power_sign (p q : Bool) (x : U K m n) :
    parityPower p (signed q x) = signed q (parityPower p x) := by
  cases p <;> cases q <;> first | rfl | exact parity_neg x

private theorem power_sub (p : Bool) (x y : U K m n) :
    parityPower p (x-y) = parityPower p x - parityPower p y := by
  cases p with
  | false => rfl
  | true => exact (Additive.mk _ parity_add).map_sub _ _

private theorem power_zero (bit : Bool) : parityPower bit (0 : U K m n) = 0 := by
  cases bit <;> rfl

private theorem sumSub {I : Type} (l : List I) (f g : I → U K m n) :
    summation l (fun i => f i - g i) = summation l f - summation l g := by
  induction l with
  | nil => exact (AddCommGroup.sub_self (0 : U K m n)).symm
  | cons i l ih =>
    change (f i - g i) + summation l (fun j => f j - g j) =
      (f i + summation l f) - (g i + summation l g)
    rw [ih]
    grind

private theorem sumSigned {I : Type} (l : List I) (f : I → U K m n) (t : Bool) :
    summation l (fun i => signed t (f i)) = signed t (summation l f) := by
  induction l with
  | nil => exact (SuperTensorTrace.signed_zero t).symm
  | cons i l ih =>
    change signed t (f i) + summation l (fun j => signed t (f j)) = signed t (f i + summation l f)
    rw [ih, sign_add]

private theorem sumZeros {I : Type} (l : List I) : summation l (fun _ => (0 : U K m n)) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 0 + summation l (fun _ => (0 : U K m n)) = 0
    rw [AddCommMonoid.zero_add, ih]

private theorem sumPoint {I : Type} [DecidableEq I] (l : List I) (a : I) (v : U K m n)
    (nodup : l.Nodup) (mem : a ∈ l) : summation l (fun j => if j = a then v else 0) = v := by
  induction l with
  | nil => simp at mem
  | cons i l ih =>
    obtain ⟨avoid, unique⟩ := List.nodup_cons.mp nodup
    by_cases h : i = a
    · subst i
      have zero : summation l (fun t => if t = a then v else 0) = 0 := by
        unfold summation
        rw [List.map_congr_left (g := fun _ => 0)]
        · exact sumZeros _
        · intro t ht
          have neq : t ≠ a := fun e => avoid (e ▸ ht)
          simp only [neq, ite_false]
      change (if a = a then v else 0) + summation l (fun t => if t = a then v else 0) = v
      simp only [ite_true, zero, Semiring.add_zero]
    · have tail : a ∈ l := by simpa [List.mem_cons, Ne.symm h] using mem
      change (if i = a then v else 0) + summation l (fun t => if t = a then v else 0) = v
      simp only [h, ite_false, AddCommMonoid.zero_add, ih unique tail]

private theorem product_signed_diff_right (x y z : Mat K m n) (t : Bool) (i j : Index m n) :
    arbitraryProduct x (fun r s => y r s - signed t (z r s)) i j =
      arbitraryProduct x y i j - signed t (arbitraryProduct x z i j) := by
  have split : ∀ a b c : U K m n, a * (b - signed t c) = a*b - signed t (a*c) := by
    intro a b c
    rw [sign_mul_left]
    simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
  simp only [arbitraryProduct, split, sumSub, sumSigned]

private theorem product_right_diag (x : Mat K m n) (a : U K m n) (i j : Index m n) :
    arbitraryProduct x (diagonalEmbedding a) i j = x i j * a := by
  rw [arbitraryProduct, ← sumPoint (List.finRange (m+n)) j (x i j * a)
    (List.nodup_finRange _) (List.mem_finRange j)]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases h : t = j
  · subst t
    simp only [diagonalEmbedding, eq_self, Bool.xor_self, parityPower, Bool.false_eq_true, ↓reduceIte]
  · simp only [diagonalEmbedding, h, ite_false, Semiring.mul_zero]

private theorem product_right_unit (x : Mat K m n) (a b i j : Index m n) :
    arbitraryProduct x (MatrixSuperalgebra.matrixUnit a b) i j =
      if j = b then parityPower (xor (p a) (p b)) (x i a) else 0 := by
  by_cases h : j = b
  · subst j
    rw [ite_eq_left rfl, arbitraryProduct, ← sumPoint (List.finRange (m+n)) a
      (parityPower (xor (p a) (p b)) (x i a)) (List.nodup_finRange _) (List.mem_finRange a)]
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    by_cases h : t = a
    · subst t
      simp only [MatrixSuperalgebra.matrixUnit, eq_self, and_self, ite_true, Semiring.mul_one]
    · simp [MatrixSuperalgebra.matrixUnit, h, Ne.symm h, Semiring.mul_zero]
  · rw [ite_eq_right h, arbitraryProduct, ← sumZeros (List.finRange (m+n))]
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    simp [MatrixSuperalgebra.matrixUnit, Ne.symm h, Semiring.mul_zero]

private theorem diag_mul (x y : U K m n) (i j : Index m n) :
    diagonalEmbedding (x*y) i j = diagonalEmbedding x i j * y := by
  by_cases h : i = j <;> simp only [diagonalEmbedding, h, ite_true, ite_false, Semiring.zero_mul]

/-- Exact, unnormalized product rule for the coefficient of a right multiplication by a generator. -/
theorem delta_mul_gen (x : U K m n) (b : Root m n) (i j : Index m n) :
    delta (x * E b) i j = delta x i j * E b +
      (if j = b.1 ∧ i = b.2 then signed (rootSign b) (parityPower (rootParity b) x) else 0) -
      (if j = b.1 then signed (rootSign b) (parityPower (rootParity b) (delta x i b.2)) else 0) := by
  unfold delta
  rw [theta_mul, diag_mul]
  change diagonalEmbedding x i j * E b -
      arbitraryProduct (theta x) (fun r s => diagonalEmbedding (E b) r s -
        signed (rootSign b) (MatrixSuperalgebra.matrixUnit b.2 b.1 r s)) i j = _
  rw [product_signed_diff_right, product_right_diag, product_right_unit, Bool.xor_comm (p b.2) (p b.1)]
  by_cases hb : j = b.1 <;> by_cases hi : i = b.2
  · simp only [hb, hi, eq_self, and_self, ite_true, rootParity, diagonalEmbedding, power_sub, sign_sub]
    simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
    grind
  · simp only [hb, hi, eq_self, and_false, ite_true, ite_false, rootParity, diagonalEmbedding,
      power_sub, sign_sub, power_zero, SuperTensorTrace.signed_zero]
    simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
    grind
  · simp only [hb, false_and, ite_false, SuperTensorTrace.signed_zero]
    simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
    grind
  · simp only [hb, false_and, ite_false, SuperTensorTrace.signed_zero]
    simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
    grind

/-- Right multiplication by a generator has exactly one leading contraction.
The final term retains a coefficient of the derivative of the shorter word. -/
theorem coordinate_mul_gen (a b : Root m n) (x : U K m n) :
    coordinate a (x * E b) = coordinate a x * E b +
      (if a = b then parityPower (rootParity b) x else 0) - append_correction a b x := by
  unfold coordinate append_correction
  rw [delta_mul_gen, sign_sub, sign_add, sign_mul_right]
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2
  · have eq : a = b := Prod.ext h₁ h₂
    subst b
    simp only [eq_self, and_self, ite_true, SuperTensorTrace.sign_involution]
  · have ne : a ≠ b := fun eq => h₂ (congrArg Prod.snd eq)
    simp only [h₁, h₂, ne, and_false, ite_true, ite_false, SuperTensorTrace.signed_zero]
  · have ne : a ≠ b := fun eq => h₁ (congrArg Prod.fst eq)
    simp only [h₁, ne, false_and, ite_false, SuperTensorTrace.signed_zero]
  · have ne : a ≠ b := fun eq => h₁ (congrArg Prod.fst eq)
    simp only [h₁, ne, false_and, ite_false, SuperTensorTrace.signed_zero]

/-- The correction can equivalently be read in normalized derivative coordinates. -/
theorem correction_eq_coordinate (a b : Root m n) (x : U K m n) :
    append_correction a b x =
      if a.1 = b.1 then signed (rootSign a) (signed (rootSign b) (signed (rootSign (b.2,a.2))
        (parityPower (rootParity b) (coordinate (b.2,a.2) x)))) else 0 := by
  unfold append_correction coordinate
  by_cases h : a.1 = b.1 <;> simp only [h, ite_true, ite_false, power_sign, SuperTensorTrace.sign_involution]

private theorem prod_left_coeff (x : Mat K m n) (c : K) (i j : Index m n) :
    arbitraryProduct (diagonalEmbedding (coeff (S := envelopingRelations m n) c)) x i j =
      coeff c * x i j := by
  have deg : HasDegree false
      (diagonalEmbedding (coeff (S := envelopingRelations m n) c)) := by
    intro r s
    by_cases h : r = s
    · subst s
      simp only [diagonalEmbedding, eq_self, parity_coeff, SuperTensorTrace.coefficientParity,
        Bool.xor_self, QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte]
    · have hzero : parityAutomorphism (0 : U K m n) = 0 := rfl
      simp only [diagonalEmbedding, h, ite_false, hzero, SuperTensorTrace.signed_zero]
  rw [arbitraryProduct_homogeneous _ _ _ deg, SuperTensorTrace.tensor_left_embedded]
  rfl

/-- Matrix differences vanish on all scalar elements. -/
theorem delta_coeff (c : K) (i j : Index m n) :
    delta (coeff (S := envelopingRelations m n) c) i j = 0 := by
  unfold delta
  change diagonalEmbedding (coeff (S := envelopingRelations m n) c) i j -
    diagonalEmbedding (coeff (S := envelopingRelations m n) c) i j = 0
  exact AddCommGroup.sub_self _

@[simp] theorem coordinate_coeff (a : Root m n) (c : K) :
    coordinate a (coeff (S := envelopingRelations m n) c) = 0 := by
  simp only [coordinate, delta_coeff, SuperTensorTrace.signed_zero]

@[simp] theorem coordinate_zero (a : Root m n) : coordinate a (0 : U K m n) = 0 :=
  coordinate_coeff a 0

private theorem diag_add (x y : U K m n) (i j : Index m n) :
    diagonalEmbedding (x+y) i j = diagonalEmbedding x i j + diagonalEmbedding y i j := by
  by_cases h : i = j <;> simp only [diagonalEmbedding, h, ite_true, ite_false, Semiring.add_zero]

theorem delta_add (x y : U K m n) (i j : Index m n) :
    delta (x+y) i j = delta x i j + delta y i j := by
  unfold delta
  rw [diag_add, theta_add]
  unfold MatrixSuperalgebra.mAdd
  grind

theorem coordinate_add (a : Root m n) (x y : U K m n) :
    coordinate a (x+y) = coordinate a x + coordinate a y := by
  simp only [coordinate, delta_add, sign_add]

theorem coordinate_neg (a : Root m n) (x : U K m n) : coordinate a (-x) = -coordinate a x := by
  have h := coordinate_add a (-x) x
  rw [Ring.neg_add_cancel, coordinate_zero] at h
  grind

theorem coordinate_sub (a : Root m n) (x y : U K m n) :
    coordinate a (x-y) = coordinate a x - coordinate a y :=
  (Additive.mk _ (coordinate_add a)).map_sub _ _

private theorem diag_mul_left (x y : U K m n) (i j : Index m n) :
    diagonalEmbedding (x*y) i j = x * diagonalEmbedding y i j := by
  by_cases h : i = j <;> simp only [diagonalEmbedding, h, ite_true, ite_false, Semiring.mul_zero]

theorem delta_coeff_mul (c : K) (x : U K m n) (i j : Index m n) :
    delta (coeff c * x) i j = coeff c * delta x i j := by
  unfold delta
  rw [theta_mul, diag_mul_left]
  change coeff c * diagonalEmbedding x i j - arbitraryProduct (diagonalEmbedding (coeff c)) (theta x) i j = _
  rw [prod_left_coeff]
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

theorem coordinate_coeff_mul (a : Root m n) (c : K) (x : U K m n) :
    coordinate a (coeff c * x) = coeff c * coordinate a x := by
  simp only [coordinate, delta_coeff_mul, sign_mul_left]

/-- A word uses the actual ordered multiplication of the enveloping quotient. -/
def wordValue (w : List (Root m n)) : U K m n := PBWSpanning.wordValue E w

abbrev wordParity : List (Root m n) → Bool := CanonicalTensor.wordParity

theorem wordValue_append_gen (w : List (Root m n)) (b : Root m n) :
    wordValue (K := K) (w ++ [b]) = wordValue w * E b := by
  simp only [wordValue, PBWSpanning.wordValue_append, PBWSpanning.wordValue, Semiring.mul_one]

private theorem signed_mul {R : Type} [Ring R] (p q : Bool) (x y : R) :
    signed p x * signed q y = signed (xor p q) (x*y) := by
  rw [← SuperTensorTrace.sign_product, SuperTensorTrace.sign_composition]

/-- A generator word is homogeneous with its syntactic parity. -/
theorem parity_word (w : List (Root m n)) :
    parityAutomorphism (wordValue (K := K) w) = signed (wordParity w) (wordValue w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change parityAutomorphism (gen b * wordValue w) =
      QuantumDefect.signed (xor (rootParity b) (wordParity w)) ((gen b : U K m n) * wordValue w)
    rw [parity_mul, parity_gen, ih, signed_mul]

private theorem word_power (t : Bool) (w : List (Root m n)) :
    parityPower t (wordValue (K := K) w) = signed (t && wordParity w) (wordValue w) := by
  cases t with
  | false => rfl
  | true => exact parity_word w

/-- Exact super-Leibniz append step on homogeneous words. -/
theorem coordinate_word_append (a b : Root m n) (w : List (Root m n)) :
    coordinate a (wordValue (K := K) (w ++ [b])) = coordinate a (wordValue w) * E b +
      (if a = b then signed (rootParity b && wordParity w) (wordValue w) else 0) -
      append_correction a b (wordValue w) := by
  rw [wordValue_append_gen, coordinate_mul_gen, word_power]

private theorem delta_one (i j : Index m n) : delta (1 : U K m n) i j = 0 := delta_coeff 1 i j

@[simp] theorem coordinate_one (a : Root m n) : coordinate a (1 : U K m n) = 0 := coordinate_coeff a 1

/-- The normalized coordinate of a generator is the Kronecker delta. -/
theorem coordinate_E (a b : Root m n) : coordinate a (E (K := K) b) = if a = b then 1 else 0 := by
  have p1 (t : Bool) : parityPower t (1 : U K m n) = 1 := by cases t <;> rfl
  have corr : append_correction a b (1 : U K m n) = 0 := by
    simp only [append_correction, delta_one, power_zero, SuperTensorTrace.signed_zero, ite_self]
  have exactRule := coordinate_mul_gen a b (1 : U K m n)
  rw [Semiring.one_mul, coordinate_one, Semiring.zero_mul, AddCommMonoid.zero_add, p1, corr] at exactRule
  have sub_zero (z : U K m n) : z - 0 = z := by grind
  rwa [sub_zero] at exactRule

section Degree

variable {F : Type} [Field F]

/-- The ordered-word span filtration on the concrete enveloping presentation. -/
abbrev Stage (F : Type) [Field F] (m n d : Nat) (x : U F m n) : Prop :=
  PBWSpanning.InOrderedSpan (fun c : U F m n => ∃ z, coeff (S := envelopingRelations m n) z = c)
    (E (K := F)) MatrixPBWSpanning.position rootParity d x

private theorem stage_sub {d : Nat} {x y : U F m n} (hx : Stage F m n d x) (hy : Stage F m n d y) :
    Stage F m n d (x-y) := by
  rw [Ring.sub_eq_add_neg]
  exact .add hx (.neg hy)

private theorem stage_sign (t : Bool) {d : Nat} {x : U F m n} (hx : Stage F m n d x) :
    Stage F m n d (signed t x) := by
  cases t with
  | false => exact hx
  | true => exact .neg hx

private theorem stage_power (t : Bool) {d : Nat} {x : U F m n} (hx : Stage F m n d x) :
    Stage F m n d (parityPower t x) := by
  cases t with
  | false => exact hx
  | true =>
    change Stage F m n d (parityAutomorphism x)
    induction hx with
    | zero => exact .zero
    | word w len ordered =>
      change Stage F m n d (parityAutomorphism (wordValue w))
      rw [parity_word]
      exact stage_sign _ (.word w len ordered)
    | add _ _ h₁ h₂ => rw [parity_add]; exact .add h₁ h₂
    | neg _ ih => rw [parity_neg]; exact .neg ih
    | smul hcoeff _ ih =>
      obtain ⟨c,rfl⟩ := hcoeff
      rw [parity_mul, parity_coeff]
      exact .smul ⟨c,rfl⟩ ih

private theorem stage_correction (a b : Root m n) (x : U F m n) (d : Nat)
    (lower : ∀ c : Root m n, Stage F m n d (coordinate c x)) :
    Stage F m n d (append_correction a b x) := by
  rw [correction_eq_coordinate]
  split
  · apply stage_sign
    apply stage_sign
    apply stage_sign
    exact stage_power _ (lower (b.2,a.2))
  · exact .zero

variable [IsCharP F 0]

private theorem stage_mul {d e : Nat} {x y : U F m n} (hx : Stage F m n d x) (hy : Stage F m n e y) :
    Stage F m n (d+e) (x*y) := by
  refine PBWSpanning.ordered_span_mul ?_ hx hy ?_
  · intro c hc
    obtain ⟨s,rfl⟩ := hc
    exact coeff_central _ s
  · intro w h
    exact MatrixPBWSpanning.word_spans true w _ h

private theorem stage_single_D (a b : Root m n) : Stage F m n 0 (coordinate a (E b)) := by
  rw [coordinate_E]
  split
  · exact MatrixPBWSpanning.word_spans true [] 0 (Nat.le_refl _)
  · exact .zero

/-- Every coordinate of a word is in the stage one below its word length.
For the empty word all coordinates vanish. -/
theorem coordinate_word_degree (w : List (Root m n)) (a : Root m n) :
    Stage F m n (w.length-1) (coordinate a (wordValue w)) := by
  have rev : ∀ w' : List (Root m n), ∀ a : Root m n,
      Stage F m n (w'.reverse.length-1) (coordinate a (wordValue w'.reverse)) := by
    intro w'
    induction w' with
    | nil =>
      intro a
      change Stage F m n 0 (coordinate a (1 : U F m n))
      rw [coordinate_one]
      exact .zero
    | cons b w' ih =>
      intro a
      simp only [List.reverse_cons, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      by_cases empty : w'.reverse = []
      · rw [empty, List.nil_append]
        change Stage F m n 0 (coordinate a (E b * 1))
        rw [Semiring.mul_one]
        exact stage_single_D a b
      · have positive : 0 < w'.reverse.length := List.length_pos_iff.mpr empty
        rw [coordinate_word_append]
        refine stage_sub (.add ?_ ?_) ?_
        · have hb : Stage F m n 1 (E b) := by
            have h : Stage F m n 1 (wordValue [b]) :=
              MatrixPBWSpanning.word_spans true [b] 1 (Nat.le_refl _)
            simpa only [wordValue, PBWSpanning.wordValue, Semiring.mul_one] using h
          exact (stage_mul (ih a) hb).mono (by omega)
        · split
          · exact stage_sign _ (MatrixPBWSpanning.word_spans true _ _ (Nat.le_refl _))
          · exact .zero
        · exact (stage_correction a b _ _ ih).mono (Nat.sub_le _ _)
  have h := rev w.reverse a
  simpa only [List.reverse_reverse] using h

/-- The error in the append rule is at least one degree below its leading terms. -/
theorem append_correction_word_degree (w : List (Root m n)) (a b : Root m n) :
    Stage F m n (w.length-1) (append_correction a b (wordValue w)) :=
  stage_correction a b _ _ (coordinate_word_degree w)

/-- Concrete coordinate quasiderivatives lower the ordered-word filtration. -/
theorem coordinate_degree_lower (a : Root m n) {d : Nat} {x : U F m n}
    (hx : Stage F m n d x) : Stage F m n (d-1) (coordinate a x) := by
  induction hx with
  | zero => rw [coordinate_zero]; exact .zero
  | word w len _ => exact (coordinate_word_degree w a).mono (Nat.sub_le_sub_right len 1)
  | add _ _ h₁ h₂ => rw [coordinate_add]; exact .add h₁ h₂
  | neg _ ih => rw [coordinate_neg]; exact .neg ih
  | smul hcoeff _ ih =>
    obtain ⟨c,rfl⟩ := hcoeff
    rw [coordinate_coeff_mul]
    exact .smul ⟨c,rfl⟩ ih

end Degree

end EnvelopingDifferentials

#print axioms EnvelopingDifferentials.delta_mul_gen
#print axioms EnvelopingDifferentials.coordinate_mul_gen
#print axioms EnvelopingDifferentials.correction_eq_coordinate
#print axioms EnvelopingDifferentials.coordinate_coeff_mul
#print axioms EnvelopingDifferentials.coordinate_word_append
#print axioms EnvelopingDifferentials.coordinate_E
#print axioms EnvelopingDifferentials.append_correction_word_degree
#print axioms EnvelopingDifferentials.coordinate_degree_lower
