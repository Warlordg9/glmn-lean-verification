import EnvelopingDifferentials
import PBWLeadingDifferential
import PBWBasisCoordinates
import PBWSeparation

/-!
# Independence of the ordered words in the enveloping quotient

Evaluate iterated coordinate quasiderivatives at the augmentation.
The appendix rule for the concrete coordinates gives the signed word
deletion pairing. These coefficient tests separate the ordered words.
-/
namespace EnvelopingPBWBasis

open Lean.Grind TensorPresentation
open EnvelopingDifferentials (coordinate coordinate_add coordinate_coeff_mul coordinate_one
  coordinate_zero coordinate_neg coordinate_degree_lower Stage append_correction E)
open EnvelopingAugmentation (augmentation augmentation_zero augmentation_add
  augmentation_mul augmentation_coeff)

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

omit [IsCharP K 0] in
private theorem below_mono {d e : Nat} {x : Enveloping K m n} (bound : d ≤ e)
    (hx : PBWFiltration.Below true d x) : PBWFiltration.Below true e x := by
  cases d with
  | zero =>
    change x = 0 at hx
    rw [hx]
    exact PBWFiltration.below_zero true e
  | succ d =>
    cases e with
    | zero => omega
    | succ e => exact hx.mono (by omega)

omit [IsCharP K 0] in
private theorem below_sub {d : Nat} {x y : Enveloping K m n}
    (hx : PBWFiltration.Below true d x) (hy : PBWFiltration.Below true d y) :
    PBWFiltration.Below true d (x - y) := by
  rw [Ring.sub_eq_add_neg]
  exact PBWFiltration.below_add true d hx (PBWFiltration.below_neg true d hy)

private theorem below_right_gen {d : Nat} {x : Enveloping K m n}
    (hx : PBWFiltration.Below true d x) (b : Root m n) :
    PBWFiltration.Below true (d + 1) (x * E b) := by
  have basis := MatrixPBWSpanning.word_spans (K := K) true [b] 1 (by simp)
  have letter : PBWFiltration.Span true 1 (E (K := K) b) := by
    change PBWFiltration.Span true 1 (MatrixPBWSpanning.unit true b)
    simpa only [PBWSpanning.wordValue, Semiring.mul_one] using basis
  exact PBWFiltration.below_mul_span true hx letter

omit [IsCharP K 0] in
private theorem coordinate_stage_zero (a : Root m n) {x : Enveloping K m n}
    (hx : Stage K m n 0 x) : coordinate a x = 0 := by
  induction hx with
  | zero => exact coordinate_zero a
  | word w hw ordered =>
    have empty : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact coordinate_one a
  | add _ _ ihu ihv =>
    rw [coordinate_add, ihu, ihv, AddCommMonoid.add_zero]
  | neg _ ih => rw [coordinate_neg, ih, AddCommGroup.neg_zero]
  | smul hc _ ih =>
    obtain ⟨c, rfl⟩ := hc
    rw [coordinate_coeff_mul, ih, Semiring.mul_zero]

private theorem coordinate_below (a : Root m n) {d : Nat} {x : Enveloping K m n}
    (hx : PBWFiltration.Below true (d+1) x) :
    PBWFiltration.Below true d (coordinate a x) := by
  cases d with
  | zero => exact coordinate_stage_zero a hx
  | succ d =>
    have lower := coordinate_degree_lower a (d := d + 1) hx
    change Stage K m n d (coordinate a x)
    simpa only [Nat.add_sub_cancel] using lower

omit [IsCharP K 0] in
private theorem correction_empty (a b : Root m n) :
    append_correction a b (EnvelopingDifferentials.wordValue (K := K) []) = 0 := by
  rw [EnvelopingDifferentials.correction_eq_coordinate]
  change (if a.1 = b.1 then _ else 0) = (0 : Enveloping K m n)
  simp only [EnvelopingDifferentials.wordValue, PBWSpanning.wordValue,
    coordinate_one]
  split
  · have degreeZero : EnvelopingParity.parityPower (rootParity b) (0 : Enveloping K m n) = 0 := by
      generalize rootParity b = t
      cases t <;> rfl
    simp only [degreeZero, SuperTensorTrace.signed_zero]
  · rfl

private theorem correction_below (a b : Root m n) (w : List (Root m n)) :
    PBWFiltration.Below true w.length (append_correction a b
      (EnvelopingDifferentials.wordValue (K := K) w)) := by
  cases w with
  | nil => exact correction_empty a b
  | cons x w =>
    have deg := EnvelopingDifferentials.append_correction_word_degree (F := K) (x :: w) a b
    change Stage K m n w.length (append_correction a b (EnvelopingDifferentials.wordValue (x :: w)))
    simpa only [List.length_cons, Nat.add_sub_cancel] using deg

private theorem word_parity_eq (w : List (Root m n)) :
    EnvelopingDifferentials.wordParity w = PBWDeletion.wordParity rootParity w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change xor (rootParity x) (EnvelopingDifferentials.wordParity w) =
      xor (rootParity x) (PBWDeletion.wordParity rootParity w)
    rw [ih]

omit [IsCharP K 0] in
private theorem append_rule (a b : Root m n) (w : List (Root m n)) :
    coordinate a (EnvelopingDifferentials.wordValue (K := K) (w ++ [b])) =
      coordinate a (EnvelopingDifferentials.wordValue w) * E b +
        (if b = a then
          coeff (PBWDeletion.signed (rootParity a && PBWDeletion.wordParity rootParity w) (1 : K)) *
            EnvelopingDifferentials.wordValue w
         else 0) - append_correction a b (EnvelopingDifferentials.wordValue w) := by
  rw [EnvelopingDifferentials.coordinate_word_append, word_parity_eq]
  by_cases same : b = a
  · subst b
    simp only [eq_self, ite_true]
    generalize (rootParity a && PBWDeletion.wordParity rootParity w) = bit
    cases bit <;>
      simp [QuantumDefect.signed, PBWDeletion.signed, coeff_neg, coeff_one, Ring.neg_mul,
        Semiring.one_mul]
  · simp [same, Ne.symm same]

/-- The leading differential model instantiated on the matrix-unit
enveloping quotient and its ordered-word filtration. -/
def differentialModel : PBWLeadingDifferential.Model K (Enveloping K m n) (Root m n) where
  odd := rootParity
  coefficient := coeff
  coefficient_zero := coeff_zero _
  coefficient_one := coeff_one _
  coefficient_add := coeff_add _
  coefficient_mul := coeff_mul _
  letter := E
  value := EnvelopingDifferentials.wordValue
  value_nil := rfl
  value_snoc := EnvelopingDifferentials.wordValue_append_gen
  below := PBWFiltration.Below true
  below_zero := PBWFiltration.below_zero true
  below_empty := fun _ h => h
  below_mono := below_mono
  below_sub := below_sub
  below_mul_letter := below_right_gen
  derivative := coordinate
  derivative_add := coordinate_add
  derivative_scale := coordinate_coeff_mul
  derivative_one := coordinate_one
  derivative_lower := coordinate_below
  correction := fun a b w => append_correction a b (EnvelopingDifferentials.wordValue w)
  correction_below := correction_below
  derivative_append := append_rule

abbrev Words (m n : Nat) := PBWBasisCoordinates.Words m n

def readCoefficient (w : Words m n) (x : Enveloping K m n) : K :=
  augmentation (PBWLeadingDifferential.iterate differentialModel w.val x)

theorem read_word (request source : Words m n) (len : source.val.length ≤ request.val.length) :
    readCoefficient (K := K) request (PBWFiltration.wordValue true source.val) =
      PBWDeletion.pairing rootParity request.val source.val := by
  change augmentation (PBWLeadingDifferential.iterate differentialModel request.val
    ((differentialModel (K := K)).value source.val)) = _
  rw [PBWLeadingDifferential.leading_pairing _ _ _ len]
  exact augmentation_coeff _

/-- Concrete tests separate the ordered matrix-unit words. -/
def tests : PBWSeparation.SeparatingFunctionals
    (coeff : K → Enveloping K m n) (fun w : Words m n => PBWFiltration.wordValue true w.val)
      (fun w => w.val.length) where
  read := readCoefficient
  map_zero := by
    intro w
    rw [readCoefficient, PBWLeadingDifferential.iterate_zero, augmentation_zero]
  map_add := by
    intro w x y
    rw [readCoefficient, readCoefficient, readCoefficient, PBWLeadingDifferential.iterate_add,
      augmentation_add]
  map_scale := by
    intro w c x
    change augmentation (PBWLeadingDifferential.iterate differentialModel w.val
      ((differentialModel (K := K)).coefficient c * x)) = _
    rw [PBWLeadingDifferential.iterate_scale, augmentation_mul]
    change augmentation (coeff (S := envelopingRelations m n) c) * readCoefficient w x = _
    rw [augmentation_coeff]
  lower_zero := by
    intro w v short
    rw [read_word w v (Nat.le_of_lt short)]
    exact PBWDeletion.pairing_zero_of_length_ne rootParity _ _ (by omega)
  off_diagonal_zero := by
    intro w v len unequal
    rw [read_word w v (Nat.le_of_eq len)]
    exact PBWDeletion.pairing_zero_of_ordered_ne MatrixPBWSpanning.position rootParity _ _
      w.property v.property (fun equal => unequal (Subtype.ext equal.symm))
  diagonal_ne_zero := by
    intro w
    rw [read_word w w (Nat.le_refl _)]
    exact PBWDeletion.pairing_diagonal_nonzero MatrixPBWSpanning.position rootParity _ w.property

/-- The actual ordered matrix-unit words are linearly independent in
`U(gl(m|n))`, using the concrete quasiderivative and augmentation. -/
theorem ordered_words_independent :
    PBWBasisCoordinates.Independent (K := K) (m := m) (n := n) true := by
  intro xs unique zero
  exact PBWSeparation.ordered_words_independent (tests (K := K)) xs unique zero

end EnvelopingPBWBasis

#print axioms EnvelopingPBWBasis.read_word
#print axioms EnvelopingPBWBasis.ordered_words_independent
