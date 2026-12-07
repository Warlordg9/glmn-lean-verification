import SpectralScalarCoefficients

/-! The leading syzygy and actual initial ideal over an arbitrary
commutative scalar algebra of the field of spectral parameters. -/
namespace SpectralAlgebraIdeal

open Lean.Grind
open BivariateTotalDegree
open BivariateDehomogenization
open SpectralFilteredLifting (TwoEquations)
open RectangleCoordinateAlgebra (CoefficientMap)
open SpectralScalarCoefficients (characteristicOver)
open SuperMonomials (readCoefficient superPolynomial_ext scalarPolynomial
  scalar_polynomial_coefficient zeroPowers)

variable {R : Type} [CommRing R]

abbrev Poly (R : Type) [CommRing R] := Polynomial R

def Pure (d : Int) (a : Poly R) : Prop := layer d a = a

theorem pure_zero (d : Int) : Pure d (0 : Poly R) := by
  apply superPolynomial_ext
  intro p
  simp only [layer_coefficient, zero_coefficient, ite_self]

theorem pure_neg {d : Int} {a : Poly R} (h : Pure d a) : Pure d (-a) := by
  change layer d (-a) = -a
  rw [layer_neg, h]

theorem pure_add {d : Int} {a b : Poly R} (ha : Pure d a) (hb : Pure d b) :
    Pure d (a+b) := by
  change layer d (a+b) = a+b
  rw [layer_add, ha, hb]

theorem pure_bound {d : Int} {a : Poly R} (h : Pure d a) : Low d a := by
  rw [← h]
  exact layer_bound _ _

theorem pure_mul {d e : Int} {a b : Poly R} (ha : Pure d a) (hb : Pure e b) :
    Pure (d+e) (a*b) := by
  change layer (d+e) (a*b) = a*b
  rw [layer_mul (pure_bound ha) (pure_bound hb), ha, hb]

theorem pure_negative {d : Int} {a : Poly R} (hn : d < 0) (h : Pure d a) : a = 0 := by
  exact filtration.negative hn (pure_bound h)

noncomputable def coefficientsAt (d : Int) (a : Poly R) : List R :=
  if d < 0 then [] else coefficientList d.toNat a

noncomputable def dehomAt (d : Int) (a : Poly R) (x : R) : R :=
  evaluate x (coefficientsAt d a)

theorem coefficientsAt_length (d : Int) (a : Poly R) :
    (coefficientsAt d a).length = (d+1).toNat := by
  by_cases h : d < 0
  · rw [coefficientsAt, ite_eq_left h]
    simp only [List.length_nil]
    omega
  · rw [coefficientsAt, ite_eq_right h, coefficientList_length]
    omega

theorem dehomAt_nonnegative (d : Int) (a : Poly R) (x : R) (hn : 0 ≤ d) :
    dehomAt d a x = dehom d.toNat a x := by
  rw [dehomAt, coefficientsAt, ite_eq_right (by omega : ¬d < 0)]
  rfl

theorem dehomAt_negative (d : Int) (a : Poly R) (x : R) (hn : d < 0) :
    dehomAt d a x = 0 := by
  rw [dehomAt, coefficientsAt, ite_eq_left hn]
  rfl

theorem dehomAt_zero (d : Int) (x : R) : dehomAt d (0 : Poly R) x = 0 := by
  by_cases hn : d < 0
  · exact dehomAt_negative _ _ _ hn
  · rw [dehomAt_nonnegative _ _ _ (by omega), dehom_zero]

theorem dehomAt_add (d : Int) (a b : Poly R) (x : R) :
    dehomAt d (a+b) x = dehomAt d a x+dehomAt d b x := by
  by_cases hn : d < 0
  · simp only [dehomAt_negative _ _ _ hn, AddCommMonoid.zero_add]
  · simp only [dehomAt_nonnegative _ _ _ (by omega : 0 ≤ d), dehom_add]

theorem dehomAt_neg (d : Int) (a : Poly R) (x : R) :
    dehomAt d (-a) x = -dehomAt d a x := by
  by_cases hn : d < 0
  · simp only [dehomAt_negative _ _ _ hn, AddCommGroup.neg_zero]
  · simp only [dehomAt_nonnegative _ _ _ (by omega : 0 ≤ d), dehom_neg]

theorem dehomAt_mul {d e : Int} {a b : Poly R} (ha : Pure d a) (hb : Pure e b) (x : R) :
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

noncomputable def liftAt (d : Int) (f : List R) : Poly R :=
  if d < 0 then 0 else homogenize d.toNat f

theorem liftAt_pure (d : Int) (f : List R) : Pure d (liftAt d f) := by
  unfold liftAt
  by_cases h : d < 0
  · rw [ite_eq_left h]
    exact pure_zero d
  · rw [ite_eq_right h]
    have eq : (d.toNat : Int) = d := by omega
    have hPure := homogenize_pure d.toNat f
    rw [eq] at hPure
    exact hPure

theorem dehomAt_liftAt (d : Int) (f : List R) (hf : f.length ≤ (d+1).toNat) (x : R) :
    dehomAt d (liftAt d f) x = evaluate x f := by
  by_cases hd : d < 0
  · have empty : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [dehomAt_negative _ _ _ hd, empty]
    rfl
  · rw [liftAt, ite_eq_right hd, dehomAt_nonnegative _ _ _ (by omega),
      dehom_homogenize _ _ (by omega)]

noncomputable def scalar (a : R) : Poly R := scalarPolynomial a

theorem scalar_pure (a : R) : Pure 0 (scalar a) := by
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

theorem dehomAt_scalar (a x : R) : dehomAt 0 (scalar a) x = a := by
  rw [dehomAt_nonnegative _ _ _ (by omega)]
  have eq : powers 0 0 = zeroPowers 2 := by
    funext i
    simp [powers,zeroPowers]
  change readCoefficient (scalarPolynomial a) (powers 0 0) + x*0 = a
  simp only [eq, scalar_polynomial_coefficient, ite_true, Semiring.mul_zero, AddCommMonoid.add_zero]

noncomputable def spectralLine (a : R) : Poly R := homogenize 1 [-a,1]

theorem spectralLine_pure (a : R) : Pure 1 (spectralLine a) := homogenize_pure _ _

theorem dehomAt_line (a x : R) : dehomAt 1 (spectralLine a) x = x-a := by
  rw [dehomAt_nonnegative _ _ _ (by omega)]
  have eq := dehom_homogenize 1 [-a,1] (by simp) x
  change dehom 1 (homogenize 1 [-a,1]) x = _
  rw [eq]
  simp only [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero, Semiring.mul_one]
  grind only

variable {K : Type} [Field K] (f : CoefficientMap K R)

noncomputable def leadingForm : List K → Poly R
  | [] => scalar 1
  | a :: roots => spectralLine (f.run a) * leadingForm roots

theorem leadingForm_pure (roots : List K) : Pure roots.length (leadingForm f roots) := by
  induction roots with
  | nil => exact scalar_pure _
  | cons a roots ih =>
    have eq : ((a::roots).length : Int) = 1+(roots.length : Int) := by
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
    rw [eq, leadingForm]
    exact pure_mul (spectralLine_pure (f.run a)) ih

theorem dehomAt_leadingForm (roots : List K) (x : R) :
    dehomAt roots.length (leadingForm f roots) x = characteristicOver f roots x := by
  induction roots with
  | nil => exact dehomAt_scalar 1 x
  | cons a roots ih =>
    have eq : ((a::roots).length : Int) = 1+(roots.length : Int) := by
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
    rw [eq, leadingForm, dehomAt_mul (spectralLine_pure (f.run a)) (leadingForm_pure f roots),
      dehomAt_line, ih]
    rfl

variable [IsCharP K 0]
attribute [local instance] Semiring.natCast

theorem homogeneous_zero_of_dehom (φ : CoefficientMap K R) (d : Nat) (a : Poly R) (pure : layer d a=a)
    (zero : ∀ x : R, dehom d a x=0) : a=0 := by
  let nodes := (List.range (d+1)).map (Nat.cast : Nat → K)
  have distinct : nodes.Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun ne eq => ne (SpectralScalarCoefficients.nat_cast_inj eq))
  have bound : (coefficientList d a).length ≤ nodes.length := by
    simp [nodes,coefficientList]
  have coeff := SpectralScalarCoefficients.coefficients_vanish φ nodes (coefficientList d a)
    distinct bound (fun x _ => zero (φ.run x))
  apply superPolynomial_ext
  intro p
  rw [zero_coefficient,← pure,layer_coefficient]
  by_cases hp : degree p=d
  · rw [ite_eq_left hp]
    obtain ⟨hl,shape⟩ := powers_degree p d hp
    apply coeff
    unfold coefficientList
    exact List.mem_map.mpr ⟨p 0,List.mem_range.mpr (by omega),congrArg (readCoefficient a) shape⟩
  · rw [ite_eq_right hp]

theorem pure_eq_of_dehomAt (φ : CoefficientMap K R) (d : Int) (a b : Poly R) (ha : Pure d a) (hb : Pure d b)
    (eq : ∀ x : R, dehomAt d a x=dehomAt d b x) : a=b := by
  by_cases hn : d<0
  · rw [pure_negative hn ha,pure_negative hn hb]
  · have index : (d.toNat : Int)=d := by omega
    have hPure := pure_add ha (pure_neg hb)
    rw [← Ring.sub_eq_add_neg, ← index] at hPure
    have zeros (x : R) : dehom d.toNat (a-b) x=0 := by
      have h := eq x
      simp only [dehomAt_nonnegative _ _ _ (by omega : 0≤d)] at h
      rw [dehom_sub,h,AddCommGroup.sub_self]
    have h := homogeneous_zero_of_dehom φ d.toNat (a-b) hPure zeros
    grind only

/-- The syzygy of the actual homogeneous factors of the two equations,
transported from their literal coefficient lists at `t=1`. -/
theorem leadingForm_koszul (p q : List K)
    (qDistinct : q.Nodup) (disjoint : ∀ a ∈ q, a ∉ p)
    (d : Int) (a b : Poly R)
    (aPure : Pure (d-p.length) a) (bPure : Pure (d-q.length) b)
    (vanish : a*leadingForm f p + b*leadingForm f q = 0) :
    ∃ c : Poly R, Pure (d-p.length-q.length) c ∧
      a = c*leadingForm f q ∧ b = -(c*leadingForm f p) := by
  let aCoeffs := coefficientsAt (d-p.length) a
  let bCoeffs := coefficientsAt (d-q.length) (-b)
  have last : ∀ x, characteristicOver f p x * evaluate x aCoeffs =
      characteristicOver f q x * evaluate x bCoeffs := by
    intro x
    have eq := congrArg (fun z => dehomAt d z x) vanish
    rw [dehomAt_add, dehomAt_zero] at eq
    have i : d-(p.length : Int)+(p.length : Int) = d := by omega
    have j : d-(q.length : Int)+(q.length : Int) = d := by omega
    have eqA := dehomAt_mul aPure (leadingForm_pure f p) x
    have eqB := dehomAt_mul bPure (leadingForm_pure f q) x
    rw [i, dehomAt_leadingForm] at eqA
    rw [j, dehomAt_leadingForm] at eqB
    rw [eqA, eqB] at eq
    change characteristicOver f p x * dehomAt (d-p.length) a x =
      characteristicOver f q x * dehomAt (d-q.length) (-b) x
    rw [dehomAt_neg]
    grind only
  obtain ⟨h,hLength,aEq,bEq⟩ :=
    SpectralScalarCoefficients.common_multiplier f q p aCoeffs bCoeffs qDistinct disjoint last
  have bound : h.length ≤ (d-(p.length : Int)-q.length+1).toNat := by
    dsimp [aCoeffs] at hLength
    rw [coefficientsAt_length] at hLength
    omega
  let c := liftAt (d-p.length-q.length) h
  have cPure := liftAt_pure (d-p.length-q.length) h
  change Pure (d-p.length-q.length) c at cPure
  have eqA : a = c*leadingForm f q := by
    have i : d-(p.length : Int)-q.length+q.length = d-p.length := by omega
    have prod := pure_mul cPure (leadingForm_pure f q)
    rw [i] at prod
    apply pure_eq_of_dehomAt f _ _ _ aPure prod
    intro x
    have eq := dehomAt_mul cPure (leadingForm_pure f q) x
    rw [i, dehomAt_leadingForm] at eq
    change _ = _ at eq
    rw [eq]
    have hValue := dehomAt_liftAt _ h bound x
    change dehomAt (d-p.length-q.length) c x = _ at hValue
    rw [hValue]
    exact (aEq x).trans (CommSemiring.mul_comm _ _)
  have eqB : -b = c*leadingForm f p := by
    have i : d-(p.length : Int)-q.length+p.length = d-q.length := by omega
    have prod := pure_mul cPure (leadingForm_pure f p)
    rw [i] at prod
    apply pure_eq_of_dehomAt f _ _ _ (pure_neg bPure) prod
    intro x
    have eq := dehomAt_mul cPure (leadingForm_pure f p) x
    rw [i, dehomAt_leadingForm] at eq
    rw [eq]
    have hValue := dehomAt_liftAt _ h bound x
    change dehomAt (d-p.length-q.length) c x = _ at hValue
    rw [hValue]
    exact (bEq x).trans (CommSemiring.mul_comm _ _)
  exact ⟨c,cPure,eqA,by grind only⟩

/-- Inhomogeneous spectral equations with these prescribed leading forms. -/
structure Data (K R : Type) [Field K] [CommRing R] where
  scalarMap : CoefficientMap K R
  leftSlopes : List K
  rightSlopes : List K
  rightDistinct : rightSlopes.Nodup
  disjoint : ∀ a ∈ rightSlopes, a ∉ leftSlopes
  p : Poly R
  q : Poly R
  pBound : Low leftSlopes.length p
  qBound : Low rightSlopes.length q
  pLeading : layer leftSlopes.length p = leadingForm scalarMap leftSlopes
  qLeading : layer rightSlopes.length q = leadingForm scalarMap rightSlopes

namespace Data
variable (D : Data K R)

noncomputable def equations : TwoEquations (filtration (R := R)) where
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
    obtain ⟨c,cPure,ha,hb⟩ := leadingForm_koszul D.scalarMap D.leftSlopes D.rightSlopes D.rightDistinct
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

theorem bounded_relations (d : Nat) (f : Poly R) (hf : Low d f)
    (h : D.equations.project f = 0) :
    ∃ a b : Poly R, Low ((d : Int)-D.leftSlopes.length) a ∧
      Low ((d : Int)-D.rightSlopes.length) b ∧ f = a*D.p+b*D.q :=
  D.equations.bounded_ideal_presentation d f hf h

theorem exact_initial_ideal (d : Nat) (z : Poly R) :
    (∃ f : Poly R, Low d f ∧ D.equations.project f = 0 ∧ layer d f = z) ↔
      ∃ a b : Poly R, Low ((d : Int)-D.leftSlopes.length) a ∧
        Low ((d : Int)-D.rightSlopes.length) b ∧
        z = layer ((d : Int)-D.leftSlopes.length) a * leadingForm D.scalarMap D.leftSlopes +
          layer ((d : Int)-D.rightSlopes.length) b * leadingForm D.scalarMap D.rightSlopes := by
  have eq := D.equations.initial_ideal d z
  change _ ↔ ∃ a b : Poly R, Low _ a ∧ Low _ b ∧
    z = layer _ a * layer D.leftSlopes.length D.p +
      layer _ b * layer D.rightSlopes.length D.q at eq
  rwa [D.pLeading,D.qLeading] at eq

end Data

end SpectralAlgebraIdeal

#print axioms SpectralAlgebraIdeal.leadingForm_koszul
#print axioms SpectralAlgebraIdeal.Data.exact_initial_ideal
