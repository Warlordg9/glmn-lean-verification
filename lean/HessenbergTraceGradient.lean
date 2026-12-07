import HessenbergBlockPoint
import TraceTangentCoefficients

/-! Numerical gradient of the actual shifted trace coefficients at the
block Hessenberg point, before applying the frozen Poisson bracket. -/
namespace HessenbergTraceGradient
open Lean.Grind TensorPresentation HamiltonianPBWComparison
open MatrixTraceAtPoint (point point_add point_mul point_coeff)
open SymmetricCoordinateDetection (derivative derivative_add derivative_mul derivative_coeff)
open TraceTangentAtPoint (derivative_shift point_shift)
open SugawaraLeadingSymbol (classicalTraceCoefficient)
open HessenbergBlockPoint (hessenbergPoint extend matrix_power_entry)
open HessenbergScalarPower (entry_profile entry_below)
open HessenbergPowerProfiles (profile)
open SymmetricTranslation (diagonalOffset shift)
open TraceTangentCoefficients (descending evaluate_desc_injective evaluate_desc_monomial evaluate_desc_zero)

attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

noncomputable def gradientCoeff (mu : I → K) (a : Root m n) (k d : Nat) : K :=
  point hessenbergPoint (derivative a (classicalTraceCoefficient mu k d))

omit [IsCharP K 0] in
private theorem scalar_push_horner (a : Root m n) (t : K) (ls : List (S K m n)) :
    point hessenbergPoint (derivative a (PoissonShiftCoefficients.eval t ls)) =
      SpectralCoefficients.evaluate t (ls.map (fun x => point hessenbergPoint (derivative a x))) := by
  induction ls with
  | nil =>
    change point hessenbergPoint (derivative a (coeff (0 : K))) = 0
    rw [derivative_coeff]
    exact point_coeff _ (0 : K)
  | cons h tail ih =>
    rw [PoissonShiftCoefficients.eval,derivative_add,derivative_mul,derivative_coeff,
      Semiring.zero_mul,AddCommMonoid.zero_add,point_add,point_mul,point_coeff,
      ih,List.map_cons,SpectralCoefficients.evaluate]

omit [IsCharP K 0] in
private theorem scalar_descending (a : Root m n) (f : Nat → S K m n) (k : Nat) :
    (TraceCoefficientEvaluation.descending f k).map (fun x => point hessenbergPoint (derivative a x)) =
      descending (fun d => point hessenbergPoint (derivative a (f d))) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [TraceCoefficientEvaluation.descending,List.map_cons,descending,ih]

omit [IsCharP K 0] in
private theorem gradient_evaluate (mu : I → K) (a : Root m n) (t : K) (k : Nat) :
    SpectralCoefficients.evaluate t (descending (gradientCoeff mu a k) k) =
      point hessenbergPoint (derivative a
        (TraceTangentAtPoint.shiftedTrace mu t k)) := by
  have eq := scalar_push_horner a t (TraceCoefficientEvaluation.descending
    (classicalTraceCoefficient mu k) k)
  rw [scalar_descending,TraceCoefficientEvaluation.classical_shift_trace] at eq
  exact eq.symm

omit [IsCharP K 0] in
private theorem shifted_gradient_entry (mu : I → K) (a : Root m n) (even : rootParity a = false)
    (t : K) (k : Nat) :
    point hessenbergPoint (derivative a (TraceTangentAtPoint.shiftedTrace mu t (k+1))) =
      ((k+1 : Nat) : K) * HessenbergScalarPower.entry (extend mu) t k a.2.val a.1.val := by
  unfold TraceTangentAtPoint.shiftedTrace
  rw [derivative_shift,point_shift,MatrixTraceAtPoint.coordinate_derivative_casimir_at _ a even k]
  have same : MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.2 =
      MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.1 := by
    change xor (MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.1)
      (MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.2) = false at even
    cases h₁ : MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.1 <;>
      cases h₂ : MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.2 <;> simp_all
  rw [matrix_power_entry mu t k a.2 a.1 same]

/-- The factor indexed by `d` is supported on the `(d-1)`-st lower
band. Its value is the exact consecutive-window spectral profile. -/
theorem gradient_coefficient_profile (mu : I → K) (a : Root m n) (even : rootParity a=false)
    (k d : Nat) (hd : d≤k+1) :
    let r := a.1.val-a.2.val
    gradientCoeff mu a (k+1) d =
      if a.2.val≤a.1.val ∧ r≤k ∧ d=r+1 then
        ((k+1 : Nat) : K)*profile (extend mu) a.2.val r (k-r) else 0 := by
  let r := a.1.val-a.2.val
  change gradientCoeff mu a (k+1) d =
    if a.2.val≤a.1.val ∧ r≤k ∧ d=r+1 then
      ((k+1 : Nat) : K)*profile (extend mu) a.2.val r (k-r) else 0
  by_cases lower : a.2.val≤a.1.val
  · have eq : a.1.val=a.2.val+r := by dsimp [r]; omega
    by_cases band : r≤k
    · let c := ((k+1 : Nat) : K)*profile (extend mu) a.2.val r (k-r)
      simp only [lower,band,true_and]
      change gradientCoeff mu a (k+1) d = if d=r+1 then c else 0
      apply evaluate_desc_injective (gradientCoeff mu a (k+1)) (fun d => if d=r+1 then c else 0) _ _ _ hd
      intro t
      rw [gradient_evaluate,shifted_gradient_entry mu a even t k,
        evaluate_desc_monomial t c (k+1) (r+1) (by omega)]
      have indexed : HessenbergScalarPower.entry (extend mu) t k a.2.val a.1.val =
          t^(k-r)*profile (extend mu) a.2.val r (k-r) := by
        rw [eq,entry_profile,ite_eq_left band]
      rw [indexed]
      have exp : k+1-(r+1)=k-r := by omega
      rw [exp]
      unfold c
      grind only
    · rw [ite_eq_right (fun v => band v.2.1)]
      apply evaluate_desc_injective (gradientCoeff mu a (k+1)) (fun _ => 0) _ _ _ hd
      intro t
      rw [gradient_evaluate,shifted_gradient_entry mu a even t k,evaluate_desc_zero]
      have indexed : HessenbergScalarPower.entry (extend mu) t k a.2.val a.1.val = 0 := by
        rw [eq,entry_profile,ite_eq_right band]
      rw [indexed,Semiring.mul_zero]
  · rw [ite_eq_right (fun v => lower v.1)]
    apply evaluate_desc_injective (gradientCoeff mu a (k+1)) (fun _ => 0) _ _ _ hd
    intro t
    rw [gradient_evaluate,shifted_gradient_entry mu a even t k,evaluate_desc_zero,
      entry_below (extend mu) t k a.2.val a.1.val (by omega),Semiring.mul_zero]

end HessenbergTraceGradient

#print axioms HessenbergTraceGradient.gradient_coefficient_profile
