import SugawaraAllModeReduction
import ExtendedVacuumCoefficients
import SugawaraModeOne

/-! All normal coefficients of the affine supertrace powers are singular
in the concrete critical vacuum. The argument includes equal ranks. -/
namespace SugawaraAllModeSingularity

open Lean.Grind TensorPresentation
open CriticalAffineVacuum (Affine current Singular vacuumClass)
open SugawaraNormalEnergy (vacuumCoefficient)
open SugawaraRaisingTrace (Realization traceOp)
open AffineTranslation (Extended currentSupertrace mode)
open SugawaraModeReduction (Kills)
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒱" => Affine K m n
local notation "𝒳" => Extended K m n
local notation "𝒫" => CriticalAffineVacuum.relations K m n

def realization : Realization (K := K) (m := m) (n := n) where
  model := ⟨ExtendedVacuumCoefficients.evaluate,ExtendedVacuumCoefficients.evaluate_addition,
    ExtendedVacuumCoefficients.evaluate_multiplication,by rfl⟩
  scalar := ExtendedVacuumCoefficients.evaluate_coeff
  tau := ExtendedVacuumCoefficients.evaluate_tau
  current := ExtendedVacuumCoefficients.evaluate_mode

private theorem trace_zero_scalar :
    currentSupertrace (K := K) (m := m) (n := n) 0=
      coeff (Nat.cast (R := K) m-Nat.cast (R := K) n) := by
  let ls := List.finRange (m+n)
  let s := CriticalAffineVacuum.scalarSign K (m := m) (n := n)
  have scalar (i : Fin (m+n)) :
      PBWSupercommutator.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (1 : 𝒳)=coeff (s i) := by
    change PBWSupercommutator.signed _ (1:𝒳)=coeff (PBWSupercommutator.signed
      (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (1:K))
    cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
    · rfl
    · exact (coeff_neg _ _).symm
  have coeffs (l : List (Fin (m+n))) :
      (l.map (fun i => coeff (S := AffineTranslation.relations K m n) (s i))).sum=
        coeff (l.map s).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,coeff_add]
  change ((ls.map fun i => PBWSupercommutator.signed
    (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i)
      (if i=i then (1:𝒳) else 0))).sum = _
  simp only [eq_self,ite_true,scalar]
  rw [coeffs,CriticalAffineVacuum.scalarSign_sum]

variable [IsCharP K 0]

private theorem trace_one_mode_ideal (a : Root m n) (k : Nat) :
    ExtendedAffineVacuum.VacuumIdeal (mode (K := K) a 1*currentSupertrace k) := by
  cases k with
  | zero =>
    rw [trace_zero_scalar,← coeff_central]
    exact .leftMul _ (.generator _ _ (by decide))
  | succ k =>
    rcases a with ⟨u,v⟩
    exact SugawaraModeOne.firstMode_trace_in_ideal u v k

omit [IsCharP K 0] in
private theorem normalized (k q : Nat) :
    (traceOp (realization (K := K) (m := m) (n := n)) k).apply CurrentSeriesOperators.vacuum q =
      if q≤k then vacuumCoefficient (K := K) (m := m) (n := n) k q else 0 :=
  ExtendedVacuumCoefficients.extract_coefficients k q

/-- Every coefficient of every trace power is a Segal–Sugawara vector in
the actual critical affine vacuum, including the case of equal ranks. -/
theorem generalized_sugawara_singular (k q : Nat) (hq : q≤k) :
    Singular (vacuumClass (vacuumCoefficient (K := K) (m := m) (n := n) k q)) := by
  apply SugawaraAllModeReduction.vacuum_coefficients_singular realization normalized _ _ k q hq
  · intro j d hd a
    rcases a with ⟨u,v⟩
    exact ExtendedVacuumCoefficients.mode_annihilates_coefficient (u,v) 0 j d hd
      (ExtendedVacuumCoefficients.trace_zero_mode_ideal (u,v) j)
  · intro j d hd a
    rcases a with ⟨u,v⟩
    exact ExtendedVacuumCoefficients.mode_annihilates_coefficient (u,v) 1 j d hd
      (trace_one_mode_ideal (u,v) j)

end SugawaraAllModeSingularity

#print axioms SugawaraAllModeSingularity.generalized_sugawara_singular
