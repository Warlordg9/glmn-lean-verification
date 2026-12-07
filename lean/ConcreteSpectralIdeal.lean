import BivariateDehomogenization
import SpectralLeadingSyzygy
import SpectralFilteredBasis

/-!
# The concrete spectral factor over a field

The polynomials are elements of the literal bivariate coefficient
ring. The leading forms are products of prescribed spectral lines.
The proved one-variable syzygy is transported to homogeneous
components and hence gives the exact initial-ideal result.
-/
namespace ConcreteSpectralIdeal

open Lean.Grind
open BivariateTotalDegree
open BivariateDehomogenization
open SpectralFilteredLifting (TwoEquations)
open SuperMonomials (readCoefficient superPolynomial_ext scalarPolynomial
  scalar_polynomial_coefficient zeroPowers)
open SpectralCoefficients (characteristic)

variable {K : Type} [Field K]

abbrev Poly (K : Type) [Field K] := Polynomial K

def Pure (d : Int) (a : Poly K) : Prop := layer d a = a

theorem pure_zero (d : Int) : Pure d (0 : Poly K) := by
  apply superPolynomial_ext
  intro p
  simp only [layer_coefficient, zero_coefficient, ite_self]

theorem pure_neg {d : Int} {a : Poly K} (h : Pure d a) : Pure d (-a) := by
  change layer d (-a) = -a
  rw [layer_neg, h]

theorem pure_add {d : Int} {a b : Poly K} (ha : Pure d a) (hb : Pure d b) :
    Pure d (a+b) := by
  change layer d (a+b) = a+b
  rw [layer_add, ha, hb]

theorem pure_bound {d : Int} {a : Poly K} (h : Pure d a) : Low d a := by
  rw [← h]
  exact layer_bound _ _

theorem pure_mul {d e : Int} {a b : Poly K} (ha : Pure d a) (hb : Pure e b) :
    Pure (d+e) (a*b) := by
  change layer (d+e) (a*b) = a*b
  rw [layer_mul (pure_bound ha) (pure_bound hb), ha, hb]

theorem pure_negative {d : Int} {a : Poly K} (hn : d < 0) (h : Pure d a) : a = 0 := by
  exact filtration.negative hn (pure_bound h)

noncomputable def coefficientsAt (d : Int) (a : Poly K) : List K :=
  if d < 0 then [] else coefficientList d.toNat a

noncomputable def dehomAt (d : Int) (a : Poly K) (x : K) : K :=
  SpectralCoefficients.evaluate x (coefficientsAt d a)

theorem coefficientsAt_length (d : Int) (a : Poly K) :
    (coefficientsAt d a).length = (d+1).toNat := by
  by_cases h : d < 0
  · rw [coefficientsAt, ite_eq_left h]
    simp only [List.length_nil]
    omega
  · rw [coefficientsAt, ite_eq_right h, coefficientList_length]
    omega

theorem dehomAt_nonnegative (d : Int) (a : Poly K) (x : K) (hn : 0 ≤ d) :
    dehomAt d a x = dehom d.toNat a x := by
  rw [dehomAt, coefficientsAt, ite_eq_right (by omega : ¬d < 0)]
  exact (evaluate_eq_previous _ _).symm

theorem dehomAt_negative (d : Int) (a : Poly K) (x : K) (hn : d < 0) :
    dehomAt d a x = 0 := by
  rw [dehomAt, coefficientsAt, ite_eq_left hn]
  rfl

theorem dehomAt_zero (d : Int) (x : K) : dehomAt d (0 : Poly K) x = 0 := by
  by_cases hn : d < 0
  · exact dehomAt_negative _ _ _ hn
  · rw [dehomAt_nonnegative _ _ _ (by omega), dehom_zero]

theorem dehomAt_add (d : Int) (a b : Poly K) (x : K) :
    dehomAt d (a+b) x = dehomAt d a x+dehomAt d b x := by
  by_cases hn : d < 0
  · simp only [dehomAt_negative _ _ _ hn, AddCommMonoid.zero_add]
  · simp only [dehomAt_nonnegative _ _ _ (by omega : 0 ≤ d), dehom_add]

theorem dehomAt_neg (d : Int) (a : Poly K) (x : K) :
    dehomAt d (-a) x = -dehomAt d a x := by
  by_cases hn : d < 0
  · simp only [dehomAt_negative _ _ _ hn, AddCommGroup.neg_zero]
  · simp only [dehomAt_nonnegative _ _ _ (by omega : 0 ≤ d), dehom_neg]

theorem dehomAt_mul {d e : Int} {a b : Poly K} (ha : Pure d a) (hb : Pure e b) (x : K) :
    dehomAt (d+e) (a*b) x = dehomAt d a x*dehomAt e b x := by
  by_cases hd : d < 0
  · rw [pure_negative hd ha, Semiring.zero_mul, dehomAt_zero, dehomAt_zero, Semiring.zero_mul]
  by_cases he : e < 0
  · rw [pure_negative he hb, Semiring.mul_zero, dehomAt_zero, dehomAt_zero, Semiring.mul_zero]
  have sum : (d+e).toNat = d.toNat+e.toNat := by omega
  have pureA : layer (d.toNat : Int) a = a := by
    have eq : (d.toNat : Int) = d := by omega
    rwa [eq]
  have pureB : layer (e.toNat : Int) b = b := by
    have eq : (e.toNat : Int) = e := by omega
    rwa [eq]
  simp only [dehomAt_nonnegative _ _ _ (by omega : 0 ≤ d+e),
    dehomAt_nonnegative _ _ _ (by omega : 0 ≤ d), dehomAt_nonnegative _ _ _ (by omega : 0 ≤ e),
    sum]
  exact dehom_homogeneous_mul _ _ a b pureA pureB x

noncomputable def liftAt (d : Int) (f : List K) : Poly K :=
  if d < 0 then 0 else homogenize d.toNat f

theorem liftAt_pure (d : Int) (f : List K) : Pure d (liftAt d f) := by
  unfold liftAt
  by_cases h : d < 0
  · rw [ite_eq_left h]
    exact pure_zero d
  · rw [ite_eq_right h]
    have eq : (d.toNat : Int) = d := by omega
    have hPure := homogenize_pure d.toNat f
    rw [eq] at hPure
    exact hPure

theorem dehomAt_liftAt (d : Int) (f : List K) (hf : f.length ≤ (d+1).toNat) (x : K) :
    dehomAt d (liftAt d f) x = SpectralCoefficients.evaluate x f := by
  by_cases hd : d < 0
  · have empty : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [dehomAt_negative _ _ _ hd, empty]
    rfl
  · rw [liftAt, ite_eq_right hd, dehomAt_nonnegative _ _ _ (by omega),
      dehom_homogenize _ _ (by omega), evaluate_eq_previous]

noncomputable def scalar (a : K) : Poly K := scalarPolynomial a

theorem scalar_pure (a : K) : Pure 0 (scalar a) := by
  apply superPolynomial_ext
  intro p
  rw [layer_coefficient]
  by_cases h : degree p = 0
  · rw [ite_eq_left h]
  · have nonconstant : zeroPowers 2 ≠ p := by
      intro eq
      subst p
      exact h rfl
    change (if degree p = 0 then readCoefficient (scalarPolynomial a) p else 0) =
      readCoefficient (scalarPolynomial a) p
    rw [ite_eq_right h, scalar_polynomial_coefficient, ite_eq_right nonconstant]

theorem dehomAt_scalar (a x : K) : dehomAt 0 (scalar a) x = a := by
  rw [dehomAt_nonnegative _ _ _ (by omega)]
  have eq : powers 0 0 = zeroPowers 2 := by
    funext i
    simp [powers,zeroPowers]
  change readCoefficient (scalarPolynomial a) (powers 0 0) + x*0 = a
  simp only [eq, scalar_polynomial_coefficient, ite_true, Semiring.mul_zero, AddCommMonoid.add_zero]

noncomputable def spectralLine (a : K) : Poly K := homogenize 1 [-a,1]

theorem spectralLine_pure (a : K) : Pure 1 (spectralLine a) := homogenize_pure _ _

theorem dehomAt_line (a x : K) : dehomAt 1 (spectralLine a) x = x-a := by
  rw [dehomAt_nonnegative _ _ _ (by omega)]
  have eq := dehom_homogenize 1 [-a,1] (by simp) x
  change dehom 1 (homogenize 1 [-a,1]) x = _
  rw [eq]
  simp only [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero, Semiring.mul_one]
  grind only

noncomputable def leadingForm : List K → Poly K
  | [] => scalar 1
  | a :: roots => spectralLine a * leadingForm roots

theorem leadingForm_pure (roots : List K) : Pure roots.length (leadingForm roots) := by
  induction roots with
  | nil => exact scalar_pure _
  | cons a roots ih =>
    have eq : ((a::roots).length : Int) = 1+(roots.length : Int) := by
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
    rw [eq, leadingForm]
    exact pure_mul (spectralLine_pure a) ih

theorem dehomAt_leadingForm (roots : List K) (x : K) :
    dehomAt roots.length (leadingForm roots) x = characteristic roots x := by
  induction roots with
  | nil => exact dehomAt_scalar 1 x
  | cons a roots ih =>
    have eq : ((a::roots).length : Int) = 1+(roots.length : Int) := by
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
    rw [eq, leadingForm, dehomAt_mul (spectralLine_pure a) (leadingForm_pure roots),
      dehomAt_line, ih]
    rfl

variable [IsCharP K 0]

theorem pure_eq_of_dehomAt (d : Int) (a b : Poly K) (ha : Pure d a) (hb : Pure d b)
    (eq : ∀ x, dehomAt d a x = dehomAt d b x) : a = b := by
  by_cases hn : d < 0
  · rw [pure_negative hn ha, pure_negative hn hb]
  · have index : (d.toNat : Int) = d := by omega
    have first : layer (d.toNat : Int) a = a := index ▸ ha
    have second : layer (d.toNat : Int) b = b := index ▸ hb
    apply homogeneous_eq_of_dehom d.toNat a b first second
    intro x
    simpa only [dehomAt_nonnegative _ _ _ (by omega : 0 ≤ d)] using eq x

/-- The syzygy of the actual homogeneous factors of the two equations,
transported from their literal coefficient lists at `t=1`. -/
theorem leadingForm_koszul (p q : List K)
    (qDistinct : q.Nodup) (disjoint : ∀ a ∈ q, a ∉ p)
    (d : Int) (a b : Poly K)
    (aPure : Pure (d-p.length) a) (bPure : Pure (d-q.length) b)
    (vanish : a*leadingForm p + b*leadingForm q = 0) :
    ∃ c : Poly K, Pure (d-p.length-q.length) c ∧
      a = c*leadingForm q ∧ b = -(c*leadingForm p) := by
  let f := coefficientsAt (d-p.length) a
  let g := coefficientsAt (d-q.length) (-b)
  have last : ∀ x, characteristic p x * SpectralCoefficients.evaluate x f =
      characteristic q x * SpectralCoefficients.evaluate x g := by
    intro x
    have eq := congrArg (fun z => dehomAt d z x) vanish
    rw [dehomAt_add, dehomAt_zero] at eq
    have i : d-(p.length : Int)+(p.length : Int) = d := by omega
    have j : d-(q.length : Int)+(q.length : Int) = d := by omega
    have eqA := dehomAt_mul aPure (leadingForm_pure p) x
    have eqB := dehomAt_mul bPure (leadingForm_pure q) x
    rw [i, dehomAt_leadingForm] at eqA
    rw [j, dehomAt_leadingForm] at eqB
    rw [eqA, eqB] at eq
    change characteristic p x * dehomAt (d-p.length) a x =
      characteristic q x * dehomAt (d-q.length) (-b) x
    rw [dehomAt_neg]
    grind only
  obtain ⟨h,hLength,aEq,bEq⟩ :=
    SpectralLeadingSyzygy.leading_cancellation_common_multiplier q p f g qDistinct disjoint last
  have bound : h.length ≤ (d-(p.length : Int)-q.length+1).toNat := by
    dsimp [f] at hLength
    rw [coefficientsAt_length] at hLength
    omega
  let c := liftAt (d-p.length-q.length) h
  have cPure := liftAt_pure (d-p.length-q.length) h
  change Pure (d-p.length-q.length) c at cPure
  have eqA : a = c*leadingForm q := by
    have i : d-(p.length : Int)-q.length+q.length = d-p.length := by omega
    have prod := pure_mul cPure (leadingForm_pure q)
    rw [i] at prod
    apply pure_eq_of_dehomAt _ _ _ aPure prod
    intro x
    have eq := dehomAt_mul cPure (leadingForm_pure q) x
    rw [i, dehomAt_leadingForm] at eq
    change _ = _ at eq
    rw [eq]
    have hValue := dehomAt_liftAt _ h bound x
    change dehomAt (d-p.length-q.length) c x = _ at hValue
    rw [hValue]
    exact (aEq x).trans (CommSemiring.mul_comm _ _)
  have eqB : -b = c*leadingForm p := by
    have i : d-(p.length : Int)-q.length+p.length = d-q.length := by omega
    have prod := pure_mul cPure (leadingForm_pure p)
    rw [i] at prod
    apply pure_eq_of_dehomAt _ _ _ (pure_neg bPure) prod
    intro x
    have eq := dehomAt_mul cPure (leadingForm_pure p) x
    rw [i, dehomAt_leadingForm] at eq
    rw [eq]
    have hValue := dehomAt_liftAt _ h bound x
    change dehomAt (d-p.length-q.length) c x = _ at hValue
    rw [hValue]
    exact (bEq x).trans (CommSemiring.mul_comm _ _)
  exact ⟨c,cPure,eqA,by grind only⟩

/-- Inhomogeneous spectral equations with these prescribed leading forms. -/
structure Data (K : Type) [Field K] where
  leftSlopes : List K
  rightSlopes : List K
  rightDistinct : rightSlopes.Nodup
  disjoint : ∀ a ∈ rightSlopes, a ∉ leftSlopes
  p : Poly K
  q : Poly K
  pBound : Low leftSlopes.length p
  qBound : Low rightSlopes.length q
  pLeading : layer leftSlopes.length p = leadingForm leftSlopes
  qLeading : layer rightSlopes.length q = leadingForm rightSlopes

namespace Data
variable (D : Data K)

noncomputable def equations : TwoEquations (filtration (R := K)) where
  p := D.p
  q := D.q
  dp := D.leftSlopes.length
  dq := D.rightSlopes.length
  bp := D.pBound
  bq := D.qBound
  koszul := by
    intro d a b _ _ vanish
    change layer (d-D.leftSlopes.length) a * layer D.leftSlopes.length D.p +
      layer (d-D.rightSlopes.length) b * layer D.rightSlopes.length D.q = 0 at vanish
    rw [D.pLeading, D.qLeading] at vanish
    obtain ⟨c,cPure,ha,hb⟩ := leadingForm_koszul D.leftSlopes D.rightSlopes D.rightDistinct
      D.disjoint d _ _ (layer_idempotent _ _) (layer_idempotent _ _) vanish
    refine ⟨c,pure_bound cPure,?_,?_⟩
    · change _ = layer (d-D.leftSlopes.length-D.rightSlopes.length) c *
        layer D.rightSlopes.length D.q
      rw [cPure,D.qLeading]
      exact ha
    · change _ = -(layer (d-D.leftSlopes.length-D.rightSlopes.length) c *
        layer D.leftSlopes.length D.p)
      rw [cPure,D.pLeading]
      exact hb

noncomputable abbrev SpectralFactor := D.equations.SpectralFactor

theorem bounded_relations (d : Nat) (f : Poly K) (hf : Low d f)
    (h : D.equations.project f = 0) :
    ∃ a b : Poly K, Low ((d : Int)-D.leftSlopes.length) a ∧
      Low ((d : Int)-D.rightSlopes.length) b ∧ f = a*D.p+b*D.q :=
  D.equations.bounded_ideal_presentation d f hf h

theorem exact_initial_ideal (d : Nat) (z : Poly K) :
    (∃ f : Poly K, Low d f ∧ D.equations.project f = 0 ∧ layer d f = z) ↔
      ∃ a b : Poly K, Low ((d : Int)-D.leftSlopes.length) a ∧
        Low ((d : Int)-D.rightSlopes.length) b ∧
        z = layer ((d : Int)-D.leftSlopes.length) a * leadingForm D.leftSlopes +
          layer ((d : Int)-D.rightSlopes.length) b * leadingForm D.rightSlopes := by
  have eq := D.equations.initial_ideal d z
  change _ ↔ ∃ a b : Poly K, Low _ a ∧ Low _ b ∧
    z = layer _ a * layer D.leftSlopes.length D.p +
      layer _ b * layer D.rightSlopes.length D.q at eq
  rwa [D.pLeading,D.qLeading] at eq

end Data
end ConcreteSpectralIdeal

#print axioms ConcreteSpectralIdeal.leadingForm_koszul
#print axioms ConcreteSpectralIdeal.Data.exact_initial_ideal
