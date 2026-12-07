import HessenbergLeftContinuant

/-! The coefficients of the two odd contractions are product bases
of the actual spectral factor. The basis vectors here are the
normalized cyclic coordinates themselves, with their lower terms,
so projection to the leading homogeneous product is only one part
of the proof. -/
namespace HessenbergOddCoordinateBasis

open Lean.Grind
open RectangleCoordinateAlgebra (CoefficientMap)
open BivariateTotalDegree
open SpectralAlgebraIdeal
open HessenbergSpectralFactor
open HessenbergLeftContinuant
open HessenbergAdjugateOperator (leftVector)
open SpectralBezoutian (continuant)
open SpectralFilteredBasis (Candidates)
open SpectralAlgebraBasis (Label weight)

variable {K R : Type} [Field K] [CommRing R] (φ : CoefficientMap K R)

def orderSlopes (reversed : Bool) (roots : List K) : List K :=
  if reversed then roots.reverse else roots

omit [Field K] [CommRing R] in
theorem order_length (reversed : Bool) (roots : List K) :
    (orderSlopes reversed roots).length=roots.length := by
  cases reversed <;> simp [orderSlopes]

omit [Field K] [CommRing R] in
theorem order_mem (reversed : Bool) (roots : List K) (x : K) :
    x ∈ orderSlopes reversed roots ↔ x ∈ roots := by
  cases reversed <;> simp [orderSlopes]

omit [Field K] [CommRing R] in
theorem order_nodup (reversed : Bool) (roots : List K) (h : roots.Nodup) :
    (orderSlopes reversed roots).Nodup := by
  cases reversed
  · exact h
  · exact (List.reverse_perm roots).symm.nodup h

theorem leadingForm_reverse (roots : List K) :
    leadingForm φ roots.reverse=leadingForm φ roots := by
  induction roots with
  | nil => rfl
  | cons a roots ih =>
    rw [List.reverse_cons,leadingForm_append φ,ih]
    change leadingForm φ roots*(spectralLine (φ.run a)*1) =
      spectralLine (φ.run a)*leadingForm φ roots
    rw [Semiring.mul_one,CommSemiring.mul_comm]

theorem leadingForm_order (reversed : Bool) (roots : List K) :
    leadingForm φ (orderSlopes reversed roots)=leadingForm φ roots := by
  cases reversed
  · rfl
  · exact leadingForm_reverse φ roots

noncomputable def coordinate (reversed : Bool)
    (slope : Nat → K) (x : Nat → Nat → R) (last index : Nat) : Poly R :=
  if reversed then leftVector (lower φ slope x) last (last-index)
  else continuant (lower φ slope x) index

theorem coordinate_bound (reversed : Bool)
    (slope : Nat → K) (x : Nat → Nat → R) (last index : Nat) (hi : index≤last) :
    Low index (coordinate φ reversed slope x last index) := by
  cases reversed
  · change Low index (continuant (lower φ slope x) index)
    rw [← HessenbergDeterminant.determinant_eq_continuant]
    exact pencil_bound φ slope x index
  · have eq : last-(last-index)=index := by omega
    have low := left_coordinate_bound φ slope x last (last-index) (by omega)
    rw [eq] at low
    exact low

theorem coordinate_leading (reversed : Bool)
    (slope : Nat → K) (x : Nat → Nat → R) (last index : Nat) (hi : index≤last) :
    layer index (coordinate φ reversed slope x last index) =
      leadingForm φ ((orderSlopes reversed (initialSlopes slope (last+1))).take index) := by
  cases reversed
  · simp only [coordinate,Bool.false_eq_true,ite_false,orderSlopes]
    rw [initialSlopes_take slope index (last+1) (by omega)]
    exact right_coordinate_leading φ slope x index
  · have eq : last-(last-index)=index := by omega
    have h := left_coordinate_leading φ slope x last (last-index) (by omega)
    rw [eq] at h
    exact h

structure Pair (K R : Type) [Field K] [CommRing R] where
  scalarMap : CoefficientMap K R
  leftLast : Nat
  rightLast : Nat
  μ : Nat → K
  ν : Nat → K
  x : Nat → Nat → R
  y : Nat → Nat → R
  rightDistinct : (initialSlopes ν (rightLast+1)).Nodup
  disjoint : ∀ a ∈ initialSlopes ν (rightLast+1), a∉initialSlopes μ (leftLast+1)

namespace Pair
variable (H : Pair K R)

noncomputable def data (reverseLeft reverseRight : Bool) : Data K R where
  scalarMap := H.scalarMap
  leftSlopes := orderSlopes reverseLeft (initialSlopes H.μ (H.leftLast+1))
  rightSlopes := orderSlopes reverseRight (initialSlopes H.ν (H.rightLast+1))
  rightDistinct := order_nodup _ _ H.rightDistinct
  disjoint := fun a ha hb => H.disjoint a ((order_mem _ _ _).mp ha) ((order_mem _ _ _).mp hb)
  p := pencil H.scalarMap H.μ H.x (H.leftLast+1)
  q := pencil H.scalarMap H.ν H.y (H.rightLast+1)
  pBound := by simpa only [order_length,initialSlopes_length] using pencil_bound H.scalarMap H.μ H.x (H.leftLast+1)
  qBound := by simpa only [order_length,initialSlopes_length] using pencil_bound H.scalarMap H.ν H.y (H.rightLast+1)
  pLeading := by simpa only [order_length,initialSlopes_length,leadingForm_order] using pencil_leading H.scalarMap H.μ H.x (H.leftLast+1)
  qLeading := by simpa only [order_length,initialSlopes_length,leadingForm_order] using pencil_leading H.scalarMap H.ν H.y (H.rightLast+1)

noncomputable def lift (rl rr : Bool) (i : Label (H.data rl rr)) : Poly R :=
  coordinate H.scalarMap rl H.μ H.x H.leftLast i.1.val *
    coordinate H.scalarMap rr H.ν H.y H.rightLast i.2.val

private theorem left_index (rl rr : Bool) (i : Label (H.data rl rr)) : i.1.val≤H.leftLast := by
  have bound := i.1.isLt
  have len : (H.data rl rr).leftSlopes.length = H.leftLast+1 := by
    change (orderSlopes _ (initialSlopes _ _)).length = _
    rw [order_length,initialSlopes_length]
  omega

private theorem right_index (rl rr : Bool) (i : Label (H.data rl rr)) : i.2.val≤H.rightLast := by
  have bound := i.2.isLt
  have len : (H.data rl rr).rightSlopes.length = H.rightLast+1 := by
    change (orderSlopes _ (initialSlopes _ _)).length = _
    rw [order_length,initialSlopes_length]
  omega

theorem lift_bound (rl rr : Bool) (i : Label (H.data rl rr)) :
    Low (weight (H.data rl rr) i) (H.lift rl rr i) := by
  have h := low_mul (coordinate_bound H.scalarMap rl H.μ H.x H.leftLast i.1.val (H.left_index rl rr i))
    (coordinate_bound H.scalarMap rr H.ν H.y H.rightLast i.2.val (H.right_index rl rr i))
  rwa [← Int.natCast_add] at h

theorem lift_top (rl rr : Bool) (i : Label (H.data rl rr)) :
    layer (weight (H.data rl rr) i) (H.lift rl rr i) =
      SpectralAlgebraBasis.product (H.data rl rr) i := by
  have h := layer_mul
    (coordinate_bound H.scalarMap rl H.μ H.x H.leftLast i.1.val (H.left_index rl rr i))
    (coordinate_bound H.scalarMap rr H.ν H.y H.rightLast i.2.val (H.right_index rl rr i))
  rw [← Int.natCast_add,
    coordinate_leading H.scalarMap rl H.μ H.x H.leftLast i.1.val (H.left_index rl rr i),
    coordinate_leading H.scalarMap rr H.ν H.y H.rightLast i.2.val (H.right_index rl rr i)] at h
  exact h

noncomputable def candidates (rl rr : Bool) : Candidates (filtration (R := R)) R (Label (H.data rl rr)) :=
  { SpectralAlgebraBasis.candidates (H.data rl rr) with
    lift := H.lift rl rr
    liftBound := H.lift_bound rl rr }

theorem leading_agrees (rl rr : Bool) (d : Nat) (c : Label (H.data rl rr) → R) :
    (H.candidates rl rr).leading d c =
      (SpectralAlgebraBasis.candidates (H.data rl rr)).leading d c := by
  unfold Candidates.leading
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (if weight (H.data rl rr) i=d then scalar (c i)*layer d (H.lift rl rr i) else 0)
    = if weight (H.data rl rr) i=d then scalar (c i)*layer d
        (SpectralAlgebraBasis.product (H.data rl rr) i) else 0
  by_cases eq : weight (H.data rl rr) i=d
  · rw [ite_eq_left eq,ite_eq_left eq]
    have top := H.lift_top rl rr i
    have pure := SpectralAlgebraBasis.product_pure (H.data rl rr) i
    rw [eq] at top pure
    rw [top,pure]
  · rw [ite_eq_right eq,ite_eq_right eq]

variable [IsCharP K 0]

theorem spans_leading (rl rr : Bool) : (H.candidates rl rr).SpansLeading (H.data rl rr).equations := by
  intro d a ha
  obtain ⟨c,p,q,hc,hp,hq,relation⟩ :=
    SpectralAlgebraBasis.spans_leading (H.data rl rr) d a ha
  exact ⟨c,p,q,hc,hp,hq,by rwa [H.leading_agrees rl rr]⟩

theorem independent_leading (rl rr : Bool) : (H.candidates rl rr).IndependentLeading (H.data rl rr).equations := by
  intro d c p q hp hq relation
  rw [H.leading_agrees rl rr] at relation
  exact SpectralAlgebraBasis.independent_leading (H.data rl rr) d c p q hp hq relation

noncomputable def coordinates (rl rr : Bool) (c : Label (H.data rl rr) → R) :
    (H.data rl rr).SpectralFactor :=
  (H.candidates rl rr).quotientCoordinates (H.data rl rr).equations c

/-- In particular, `(true,false)` and `(false,true)` give the
coefficient bases of `u₀ᵀ B v₁` and `u₁ᵀ C v₀`, respectively.
Each left vector is indexed in the order of its increasing degree. -/
theorem coordinate_basis (rl rr : Bool) :
    Function.Injective (H.coordinates rl rr) ∧ Function.Surjective (H.coordinates rl rr) :=
  (H.candidates rl rr).coordinate_basis (H.data rl rr).equations
    (H.spans_leading rl rr) (H.independent_leading rl rr)

end Pair
end HessenbergOddCoordinateBasis

#print axioms HessenbergOddCoordinateBasis.Pair.lift_top
#print axioms HessenbergOddCoordinateBasis.Pair.coordinate_basis
