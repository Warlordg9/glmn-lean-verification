import SugawaraRaisingTrace

/-! In every rank, the exact raising computation reduces singularity
of the normal supertrace coefficients to the zero and degree-one modes.
The descending inner induction accounts for the translation power. -/
namespace SugawaraAllModeReduction

open Lean.Grind TensorPresentation
open CriticalAffineVacuum (Affine current Singular vacuumClass)
open SugawaraModeReduction (Kills)
open SingularVacuumClosure (SingularRep)
open SugawaraRaisingTrace (Realization traceOp PreservesSingular)
open CurrentSeriesOperators (vacuum)

attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒱" => Affine K m n
local notation "𝒫" => CriticalAffineVacuum.relations K m n
local notation "C" => SugawaraNormalEnergy.vacuumCoefficient (K := K) (m := m) (n := n)

private theorem descending (k : Nat) (P : Nat → Prop)
    (step : ∀ q ≤ k, (q+1 ≤ k → P (q+1)) → P q) : ∀ q ≤ k, P q := by
  have dist : ∀ d q, q+d=k → P q := by
    intro d
    induction d with
    | zero =>
      intro q h
      apply step q (by omega)
      omega
    | succ d ih =>
      intro q h
      apply step q (by omega)
      intro _
      exact ih (q+1) (by omega)
  intro q hq
  exact dist (k-q) q (by omega)

/-- There is no exceptional equal-rank case in passing from modes 0
and 1 to singularity of the normal coefficients. -/
theorem coefficients_singular (M : Realization (K := K) (m := m) (n := n))
    (extract : ∀ k q, (traceOp M k).apply vacuum q=if q≤k then C k q else 0)
    (modeZero : ∀ k q, q≤k → ∀ a : Root m n, Kills (current a 0) (C k q))
    (modeOne : ∀ k q, q≤k → ∀ a : Root m n, Kills (current a 1) (C k q))
    (k q : Nat) (hq : q≤k) : SingularRep (C k q) := by
  have outer (k : Nat) : ∀ q ≤ k, SingularRep (C k q) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have lower (l : Nat) (hl : l<k) : PreservesSingular (traceOp M l) :=
        SugawaraRaisingTrace.evaluation_preservesSingular M l (ih l hl)
      have raised := SugawaraRaisingTrace.raised_trace_singular M k lower
      apply descending k
      intro q hq hprev
      apply SingularVacuumClosure.singular_of_raising_singular (C k q)
        (modeZero k q hq) (modeOne k q hq)
      have hr := raised q
      rw [CurrentSeriesOperators.apply_mul,WittVacuumSeries.raiseAction_apply] at hr
      rw [extract,ite_eq_left hq] at hr
      let x : 𝒱 := (traceOp M k).apply vacuum (q+1)
      have hx : SingularRep x := by
        unfold x
        rw [extract]
        by_cases hp : q+1≤k
        · rw [ite_eq_left hp]
          exact hprev hp
        · rw [ite_eq_right hp]
          exact SingularVacuumClosure.coeff_singular 0
      let c : K := Nat.cast (R := K) q*Nat.cast (R := K) (q+1)
      change SingularRep (AffineRaisingMode.raiseMode (C k q)-coeff c*x) at hr
      have sum := SingularVacuumClosure.add_singular hr
        (SingularVacuumClosure.mul_singular (SingularVacuumClosure.coeff_singular c) hx)
      rw [AddCommGroup.sub_add_cancel] at sum
      exact sum
  exact outer k q hq

theorem vacuum_coefficients_singular (M : Realization (K := K) (m := m) (n := n))
    (extract : ∀ k q, (traceOp M k).apply vacuum q=if q≤k then C k q else 0)
    (modeZero : ∀ k q, q≤k → ∀ a : Root m n, Kills (current a 0) (C k q))
    (modeOne : ∀ k q, q≤k → ∀ a : Root m n, Kills (current a 1) (C k q))
    (k q : Nat) (hq : q≤k) : Singular (vacuumClass (C k q)) :=
  (SingularVacuumClosure.singular_iff _).2 (coefficients_singular M extract modeZero modeOne k q hq)

end SugawaraAllModeReduction

#print axioms SugawaraAllModeReduction.vacuum_coefficients_singular
