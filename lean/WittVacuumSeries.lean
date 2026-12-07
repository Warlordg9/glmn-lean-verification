import AffineRaisingMode
import CurrentSeriesOperators

/-! A concrete action of translation, energy and raising on series
with coefficients in the critical affine algebra. The series variable
records the power of translation at the right of a normally ordered word. -/
namespace WittVacuumSeries

open Lean.Grind TensorPresentation CriticalAffineVacuum
open CurrentSeriesOperators (Operator Series monomial constant)
open AffineRaisingMode (loopDerivation loop_witt loop_current loop_mul loop_add loop_neg
  loop_zero loop_sub loop_coeff loop_preserves_vacuum_ideal)

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSimpArgs false

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒱" => Affine K m n
local notation "𝒫" => CriticalAffineVacuum.relations K m n
local notation "𝒪" => Operator 𝒫
local notation "𝒮" => Series 𝒫

private def derivation (d : Int) : 𝒪 where
  apply f q := loopDerivation d (f q)
  zero _ := loop_zero _
  add f g q := loop_add _ _ _
  scale c f q := by
    change loopDerivation d (coeff c*f q)=coeff c*loopDerivation d (f q)
    rw [loop_mul,loop_coeff,Semiring.zero_mul,AddCommMonoid.zero_add]

private def weightedIndex (weight : Nat → K) (index : Nat → Nat) : 𝒪 where
  apply f q := coeff (weight q)*f (index q)
  zero q := Semiring.mul_zero _
  add f g q := Semiring.left_distrib _ _ _
  scale c f q := by
    change coeff (weight q)*(coeff c*f (index q))=coeff c*(coeff (weight q)*f (index q))
    rw [← Semiring.mul_assoc,coeff_central _ (weight q),Semiring.mul_assoc]

private def rightPower : 𝒪 := monomial 1 1
private def indexEnergy : 𝒪 := weightedIndex (fun q => Nat.cast q) id
private def indexRaising : 𝒪 :=
  weightedIndex (fun q => Nat.cast q*Nat.cast (q+1)) (fun q => q+1)

/-- Translation on series is the affine derivation plus multiplication
by the variable recording its right power. -/
def tauAction : 𝒪 := rightPower-derivation (-1)
def energyAction : 𝒪 := derivation 0-indexEnergy
def raiseAction : 𝒪 := derivation 1-indexRaising

theorem tauAction_apply (f : 𝒮) (q : Nat) :
    tauAction.apply f q=(if 1≤q then f (q-1) else 0)-loopDerivation (-1) (f q) := by
  change (if 1≤q then (1:𝒱)*f (q-1) else 0)-loopDerivation (-1) (f q)=_
  simp only [Semiring.one_mul]

theorem energyAction_apply (f : 𝒮) (q : Nat) :
    energyAction.apply f q=loopDerivation 0 (f q)-coeff (Nat.cast (R := K) q)*f q := rfl

theorem raiseAction_apply (f : 𝒮) (q : Nat) :
    raiseAction.apply f q=loopDerivation 1 (f q)-
      coeff (Nat.cast (R := K) q*Nat.cast (R := K) (q+1))*f (q+1) := rfl

private theorem witt_constant (d : Int) (a : 𝒱) :
    derivation d*constant a-constant a*derivation d=constant (loopDerivation d a) := by
  ext f q
  change loopDerivation d (a*f q)-a*loopDerivation d (f q)=loopDerivation d a*f q
  rw [loop_mul,AddCommGroup.add_sub_cancel]

private theorem weighted_constant (weight : Nat → K) (index : Nat → Nat) (a : 𝒱) :
    weightedIndex weight index*constant a=constant a*weightedIndex weight index := by
  ext f q
  change coeff (weight q)*(a*f (index q))=a*(coeff (weight q)*f (index q))
  rw [← Semiring.mul_assoc,coeff_central _ (weight q),Semiring.mul_assoc]

private theorem power_constant (a : 𝒱) : rightPower*constant a=constant a*rightPower := by
  unfold rightPower
  rw [CurrentSeriesOperators.monomial_mul,CurrentSeriesOperators.monomial_mul]
  simp only [Nat.zero_add,Nat.add_zero,Semiring.one_mul,Semiring.mul_one]

private theorem sub_comm {R : Type} [Ring R] (a b x : R) :
    (a-b)*x-x*(a-b)=(a*x-x*a)-(b*x-x*b) := by
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg]
  grind

theorem tau_constant (a : 𝒱) :
    tauAction*constant a-constant a*tauAction=constant (-loopDerivation (-1) a) := by
  rw [tauAction,sub_comm,power_constant,AddCommGroup.sub_self,witt_constant]
  have z : (0 : 𝒪)-constant (loopDerivation (-1) a)= -constant (loopDerivation (-1) a) := by grind
  rw [z]
  exact (CurrentSeriesOperators.monomial_neg 0 _).symm

theorem energy_constant (a : 𝒱) :
    energyAction*constant a-constant a*energyAction=constant (loopDerivation 0 a) := by
  rw [energyAction,sub_comm,witt_constant,indexEnergy,weighted_constant,AddCommGroup.sub_self]
  grind

theorem raise_constant (a : 𝒱) :
    raiseAction*constant a-constant a*raiseAction=constant (loopDerivation 1 a) := by
  rw [raiseAction,sub_comm,witt_constant,indexRaising,weighted_constant,AddCommGroup.sub_self]
  grind

private theorem loop_coeff_product (d : Int) (c : K) (x : 𝒱) :
    loopDerivation d (coeff c*x)=coeff c*loopDerivation d x := by
  rw [loop_mul,loop_coeff,Semiring.zero_mul,AddCommMonoid.zero_add]

/-- The concrete Witt relation ([L_1,\tau]=2L_0) on the coefficient series. -/
theorem raise_tau :
    raiseAction (K := K) (m := m) (n := n)*tauAction-tauAction*raiseAction=
      constant (coeff (2:K))*energyAction := by
  ext f q
  simp only [CurrentSeriesOperators.apply_sub,CurrentSeriesOperators.apply_mul,
    raiseAction_apply,tauAction_apply,energyAction_apply,CurrentSeriesOperators.apply_constant]
  have hw :
      loopDerivation (-1) (loopDerivation 1 (f q))-loopDerivation 1 (loopDerivation (-1) (f q))=
        coeff (S := 𝒫) (2:K)*loopDerivation 0 (f q) := by
    have eq := loop_witt (-1) 1 (f q)
    change loopDerivation (-1) (loopDerivation 1 (f q))-loopDerivation 1 (loopDerivation (-1) (f q))=
      coeff (Int.cast (R := K) 2)*loopDerivation 0 (f q) at eq
    have htwo : Int.cast (R := K) (2 : Int)=(2:K) := Ring.intCast_ofNat 2
    rw [htwo] at eq
    exact eq
  by_cases qzero : q=0
  · subst q
    have hz : ¬ (1≤(0:Nat)) := by decide
    simp only [hz,ite_false,Semiring.natCast_zero,Semiring.zero_mul,coeff_zero,loop_sub]
    have z : loopDerivation 1 (0 : 𝒱)=0 := loop_zero 1
    have zm : loopDerivation (-1) (0 : 𝒱)=0 := loop_zero (-1)
    rw [z,zm]
    simp only [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,
      AddCommMonoid.zero_add,Semiring.add_zero,AddCommGroup.neg_neg] at hw ⊢
    grind
  · have qpositive : 1≤q := by omega
    have qnext : 1≤q+1 := by omega
    have qback : q+1-1=q := by omega
    have qsucc : (q-1)+1=q := by omega
    simp only [qpositive,qnext,ite_true,qback,qsucc,loop_sub,loop_coeff_product]
    have index : Nat.cast (R := K) q*Nat.cast (R := K) (q+1) -
        Nat.cast (R := K) (q-1)*Nat.cast (R := K) q=2*Nat.cast (R := K) q := by
      have h : Nat.cast (R := K) (q-1)+1=Nat.cast (R := K) q := by
        rw [← Semiring.natCast_succ]
        exact congrArg (Nat.cast (R := K)) qsucc
      rw [Semiring.natCast_succ]
      grind
    have linear : coeff (S := 𝒫) (Nat.cast (R := K) q*Nat.cast (R := K) (q+1)) -
        coeff (Nat.cast (R := K) (q-1)*Nat.cast (R := K) q)=
        coeff (S := 𝒫) (2:K)*coeff (Nat.cast (R := K) q) := by
      have e := congrArg (coeff (S := 𝒫)) index
      simpa only [AddCommGroup.sub_eq_add_neg,coeff_add,coeff_neg,coeff_mul] using e
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
      Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc] at hw linear ⊢
    have applied := congrArg (· * f q) linear
    simp only [Semiring.right_distrib,Ring.neg_mul,Semiring.mul_assoc] at applied
    grind

/-- Energy registers the degree of the translation operator. -/
theorem energy_tau :
    energyAction (K := K) (m := m) (n := n)*tauAction-tauAction*energyAction= -tauAction := by
  ext f q
  simp only [CurrentSeriesOperators.apply_sub,CurrentSeriesOperators.apply_mul,
    CurrentSeriesOperators.apply_neg,energyAction_apply,tauAction_apply]
  have hw :
      loopDerivation (-1) (loopDerivation 0 (f q))-loopDerivation 0 (loopDerivation (-1) (f q))=
        loopDerivation (-1) (f q) := by
    have eq := loop_witt (-1) 0 (f q)
    change loopDerivation (-1) (loopDerivation 0 (f q))-loopDerivation 0 (loopDerivation (-1) (f q))=
      coeff (Int.cast (R := K) 1)*loopDerivation (-1) (f q) at eq
    rw [Ring.intCast_one,coeff_one,Semiring.one_mul] at eq
    exact eq
  by_cases qzero : q=0
  · subst q
    have hn : ¬ (1≤(0:Nat)) := by decide
    simp only [hn,ite_false,loop_sub,Semiring.natCast_zero,coeff_zero,Semiring.zero_mul]
    have z : loopDerivation 0 (0 : 𝒱)=0 := loop_zero 0
    have zm : loopDerivation (-1) (0 : 𝒱)=0 := loop_zero (-1)
    rw [z,zm]
    simp only [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,
      AddCommMonoid.zero_add,Semiring.add_zero,AddCommGroup.neg_neg] at hw ⊢
    grind
  · have qp : 1≤q := by omega
    simp only [qp,ite_true,loop_sub,loop_coeff_product]
    have hcast : Nat.cast (R := K) (q-1)+1=Nat.cast (R := K) q := by
      rw [← Semiring.natCast_succ]
      exact congrArg (Nat.cast (R := K)) (show (q-1)+1=q by omega)
    have hcoeff : coeff (S := 𝒫) (Nat.cast (R := K) (q-1))+1=coeff (Nat.cast (R := K) q) := by
      have eq := congrArg (coeff (S := 𝒫)) hcast
      simpa only [coeff_add,coeff_one] using eq
    have applied := congrArg (· * f (q-1)) hcoeff
    simp only [Semiring.one_mul,Semiring.right_distrib] at applied
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
      Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc] at hw ⊢
    grind

theorem energy_current (a : Root m n) (r : Int) :
    energyAction*constant (current (K := K) a r)-constant (current a r)*energyAction=
      constant (coeff (Int.cast (R := K) r))*constant (current a r) := by
  rw [energy_constant,loop_current]
  change constant (coeff (Int.cast (R := K) r)*current a (r+0))=
    monomial 0 (coeff (Int.cast (R := K) r))*monomial 0 (current a r)
  rw [Int.add_zero,CurrentSeriesOperators.monomial_mul]

theorem raise_current (a : Root m n) (r : Int) :
    raiseAction*constant (current (K := K) a r)-constant (current a r)*raiseAction=
      constant (coeff (Int.cast (R := K) r))*constant (current a (r+1)) := by
  rw [raise_constant,loop_current]
  change constant (coeff (Int.cast (R := K) r)*current a (r+1))=
    monomial 0 (coeff (Int.cast (R := K) r))*monomial 0 (current a (r+1))
  rw [CurrentSeriesOperators.monomial_mul]

theorem energy_vacuum (q : Nat) :
    (energyAction (K := K) (m := m) (n := n)).apply CurrentSeriesOperators.vacuum q=0 := by
  rw [energyAction_apply]
  by_cases h : q=0
  · subst q
    change loopDerivation 0 (1:𝒱)-coeff (Nat.cast (R := K) 0)*1=0
    have h : loopDerivation 0 (1:𝒱)=0 := loop_coeff 0 (1:K)
    rw [h,Semiring.natCast_zero,coeff_zero,Semiring.zero_mul,AddCommGroup.sub_self]
  · have v : (CurrentSeriesOperators.vacuum (P := 𝒫)) q=0 := ite_eq_right h
    rw [v,loop_zero,Semiring.mul_zero,AddCommGroup.sub_self]

theorem raise_vacuum (q : Nat) :
    (raiseAction (K := K) (m := m) (n := n)).apply CurrentSeriesOperators.vacuum q=0 := by
  rw [raiseAction_apply]
  have v : (CurrentSeriesOperators.vacuum (P := 𝒫)) (q+1)=0 := ite_eq_right (by omega)
  rw [v,Semiring.mul_zero]
  have z {R : Type} [Ring R] (x : R) : x-0=x := by grind
  rw [z]
  by_cases h : q=0
  · subst q
    change loopDerivation 1 (1:𝒱)=0
    exact loop_coeff 1 (1:K)
  · have v : (CurrentSeriesOperators.vacuum (P := 𝒫)) q=0 := ite_eq_right h
    rw [v,loop_zero]

theorem tau_preserves_ideal (f : 𝒮) (h : ∀ q, VacuumIdeal (f q)) (q : Nat) :
    VacuumIdeal (tauAction.apply f q) := by
  rw [tauAction_apply,AddCommGroup.sub_eq_add_neg]
  apply VacuumIdeal.add
  · by_cases hp : 1≤q
    · simpa only [hp,ite_true] using h (q-1)
    · simp only [hp,ite_false]
      exact .zero
  · exact .neg (loop_preserves_vacuum_ideal (-1) (by decide) (h q))

theorem loop_preserves_singular {x : 𝒱} (d : Int) (hd : -1≤d)
    (hx : ∀ (a : Root m n) (r : Int), 0≤r → VacuumIdeal (current a r*x)) :
    ∀ (a : Root m n) (r : Int), 0≤r → VacuumIdeal (current a r*loopDerivation d x) := by
  intro a r hr
  have act := loop_preserves_vacuum_ideal d hd (hx a r hr)
  rw [loop_mul,loop_current] at act
  have shifted : VacuumIdeal ((coeff (Int.cast (R := K) r)*current a (r+d))*x) := by
    by_cases hz : r=0
    · simp only [hz,Ring.intCast_zero,coeff_zero,Semiring.zero_mul]
      exact .zero
    · rw [Semiring.mul_assoc]
      exact .leftMul _ (hx a (r+d) (by omega))
  have sub := VacuumIdeal.add (.neg shifted) act
  have eq {R : Type} [Ring R] (a b : R) : -a+(a+b)=b := by grind
  rwa [eq] at sub

end WittVacuumSeries

#print axioms WittVacuumSeries.raise_tau
#print axioms WittVacuumSeries.energy_tau
#print axioms WittVacuumSeries.tau_preserves_ideal
#print axioms WittVacuumSeries.loop_preserves_singular
