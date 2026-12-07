import AffineManinRelations

/-! The critical mode-one action on the affine Manin matrix.
The supertrace-correction part of the central cocycle is retained
also at equal rank. -/
namespace ModeOneCurrent

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open AffineTranslation (Extended mode tau currentMatrix)
open AffineManinRelations (Index entryParity coordinateParity mode_bracket_expanded)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒱" => Extended K m n
local notation "sg" => PBWSupercommutator.signed
local notation "ε" => entryParity
local notation "π" => coordinateParity

theorem signed_zero {R : Type} [Ring R] (q : Bool) : sg q (0 : R)=0 := by
  cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_zero]

theorem signed_add {R : Type} [Ring R] (q : Bool) (x y : R) : sg q (x+y)=sg q x+sg q y := by
  cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_add]

theorem signed_sub {R : Type} [Ring R] (q : Bool) (x y : R) : sg q (x-y)=sg q x-sg q y := by
  cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]

theorem signed_mul_left {R : Type} [Ring R] (q : Bool) (x y : R) : sg q x*y=sg q (x*y) := by
  cases q <;> simp [PBWSupercommutator.signed, Ring.neg_mul]

theorem signed_mul_right {R : Type} [Ring R] (q : Bool) (x y : R) : x*sg q y=sg q (x*y) := by
  cases q <;> simp [PBWSupercommutator.signed, Ring.mul_neg]

theorem signed_signed {R : Type} [Ring R] (a b : Bool) (x : R) : sg a (sg b x)=sg (xor a b) x := by
  cases a <;> cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]

theorem signed_if {R : Type} [Ring R] (q : Bool) (P : Prop) [Decidable P] (x : R) :
    sg q (if P then x else 0) = if P then sg q x else 0 := by
  by_cases h : P <;> simp [h, signed_zero]

theorem signed_coeff (q : Bool) (c : K) :
    sg q (coeff (S := AffineTranslation.relations K m n) c) = coeff (sg q c) := by
  cases q
  · rfl
  · exact (coeff_neg _ _).symm

theorem signed_as_scalar (q : Bool) (x : 𝒱) :
    sg q x = coeff (sg q (1 : K))*x := by
  cases q <;> simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul]

theorem bracket_signed_right {R : Type} [Ring R] (a b q : Bool) (x y : R) :
    bracket a b x (sg q y) = sg q (bracket a b x y) := by
  cases q
  · rfl
  · exact PBWSupercommutator.bracket_neg_right _ _ _ _

private theorem current_one_tau (u v : Index m n) :
    bracket (ε u v) false (mode (K := K) (u,v) 1) tau = mode (u,v) 0 := by
  have h := AffineTranslation.tau_commutator (K := K) (u,v) 1
  rw [Ring.intCast_neg, Ring.intCast_one, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul,
    show (1 : Int)-1=0 by decide] at h
  have e : mode (K := K) (u,v) 1*tau - tau*mode (u,v) 1 = mode (u,v) 0 := by
    rw [h]
    grind
  unfold bracket
  rw [Bool.and_false]
  exact e

def superdimension (K : Type) [CommRing K] (m n : Nat) : K := Nat.cast m-Nat.cast n
def negativeSuperdimension (K : Type) [CommRing K] (m n : Nat) : K := Nat.cast n-Nat.cast m

theorem superdimension_cancel : superdimension K m n + negativeSuperdimension K m n = 0 := by
  unfold superdimension negativeSuperdimension
  grind

/-- Scalar coefficient of the twisted modes paired in the affine
cocycle at (+1,-1). -/
theorem one_cocycle (u v j l : Index m n) :
    sg (π l) (coeff (S := AffineTranslation.relations K m n)
      (CriticalAffineVacuum.cocycle K ((u,v),1) ((j,l),-1))) =
      (if j=v ∧ l=u then coeff (negativeSuperdimension K m n) else 0) +
        (if u=v ∧ j=l then coeff (sg (π u) (1 : K)) else 0) := by
  rw [signed_coeff]
  have hc : CriticalAffineVacuum.cocycle K (((u,v),1) : CriticalAffineVacuum.Mode m n) ((j,l),-1) =
      CriticalAffineVacuum.criticalPairing K (u,v) (j,l) := by
    unfold CriticalAffineVacuum.cocycle
    rw [ite_eq_left (show (1 : Int)+(-1)=0 by decide), Ring.intCast_one, Semiring.one_mul]
  rw [hc, CriticalAffineVacuum.criticalPairing, signed_add, coeff_add]
  congr 1
  · unfold CriticalAffineVacuum.traceOfProduct
    by_cases h : j=v ∧ l=u
    · obtain ⟨hj,hl⟩ := h
      subst j
      subst l
      simp only [eq_self, and_self, ite_true]
      change coeff (sg (π u) ((negativeSuperdimension K m n)*sg (π u) (1 : K))) = coeff (negativeSuperdimension K m n)
      rw [signed_mul_right, signed_signed, Bool.xor_self, Semiring.mul_one]
      rfl
    · have h' : ¬ (v=j ∧ u=l) := fun h' => h ⟨h'.1.symm,h'.2.symm⟩
      simp [h, h', Semiring.mul_zero, signed_zero]
  · unfold CriticalAffineVacuum.traceOfUnit
    by_cases h : u=v <;> by_cases he : j=l
    · subst v
      subst l
      simp only [eq_self, and_self, ite_true]
      change coeff (sg (π j) (sg (π u) (1 : K)*sg (π j) 1)) = coeff (sg (π u) 1)
      rw [signed_mul_right, signed_signed, Bool.xor_self, Semiring.mul_one]
      rfl
    · simp [h, he, Semiring.mul_zero, signed_zero]
    · simp [h, he, Semiring.zero_mul, signed_zero]
    · simp [h, he, Semiring.zero_mul, signed_zero]

def tauTerm (u v j l : Index m n) : 𝒱 :=
  if j=l then mode (u,v) 0 else 0

def firstZeroTerm (u v j l : Index m n) : 𝒱 :=
  if j=v then sg (π l) (mode (u,l) 0) else 0

def secondZeroTerm (u v j l : Index m n) : 𝒱 :=
  if l=u then sg (xor (π u) (ε u v && ε j u)) (mode (j,v) 0) else 0

def firstScalarTerm (u v j l : Index m n) : 𝒱 :=
  if j=v ∧ l=u then coeff (negativeSuperdimension K m n) else 0

def secondScalarTerm (u v j l : Index m n) : 𝒱 :=
  if u=v ∧ j=l then coeff (sg (π u) (1 : K)) else 0

/-- The order-one current bracket with the Manin matrix, split into
its three zero-mode and two scalar pieces. -/
theorem modeOne_currentMatrix (u v j l : Index m n) :
    bracket (ε u v) (ε j l) (mode (K := K) (u,v) 1) (currentMatrix j l) =
      ((tauTerm u v j l + firstZeroTerm u v j l) - secondZeroTerm u v j l) +
        (firstScalarTerm u v j l + secondScalarTerm u v j l) := by
  unfold currentMatrix MatrixSuperalgebra.mAdd BerezinianReduction.diagonal AffineTranslation.modeMatrix
  rw [PBWSupercommutator.bracket_add_right, bracket_signed_right, mode_bracket_expanded]
  have first : bracket (ε u v) (ε j l) (mode (K := K) (u,v) 1) (if j=l then tau else 0) =
      tauTerm u v j l := by
    unfold tauTerm
    by_cases h : j=l
    · subst l
      simp only [eq_self, ite_true, show ε j j=false from Bool.xor_self _, current_one_tau]
    · simp [h, PBWSupercommutator.bracket_zero_right]
  rw [first, signed_add, signed_sub, signed_if, signed_signed, signed_if, one_cocycle]
  unfold firstZeroTerm secondZeroTerm firstScalarTerm secondScalarTerm
  have hi : ((1 : Int)+(-1))=0 := by decide
  rw [hi]
  have same₁ : (if j=v then sg (π l) (mode (K := K) (u,l) 0) else 0) =
      (if j=v then sg (π l) (mode (u,l) 0) else 0) := rfl
  have same₂ : (if l=u then sg (xor (π l) (ε u v && ε j l)) (mode (K := K) (j,v) 0) else 0) =
      (if l=u then sg (xor (π u) (ε u v && ε j u)) (mode (j,v) 0) else 0) := by
    by_cases h : l=u <;> simp [h]
  rw [same₂]
  grind

end ModeOneCurrent

#print axioms ModeOneCurrent.one_cocycle
#print axioms ModeOneCurrent.modeOne_currentMatrix
