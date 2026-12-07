import TraceTangentAtPoint
import SpectralCoefficients

/-! Extracting the scalar values of the genuine Hamiltonian trace
coefficients from their numerical shift polynomial. -/
namespace TraceTangentCoefficients

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open MatrixTraceAtPoint TraceTangentAtPoint
open SymmetricPoissonPencil
open SymmetricTranslation (Offset)
open SugawaraLeadingSymbol (classicalTraceCoefficient)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)

def descending (f : Nat → K) : Nat → List K
  | 0 => [f 0]
  | k+1 => f (k+1)::descending f k

omit [Field K] in
private theorem length_descending (f : Nat → K) (k : Nat) : (descending f k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [descending,List.length_cons,ih]

omit [Field K] in
private theorem member_descending (f : Nat → K) (k d : Nat) (hd : d≤k) : f d ∈ descending f k := by
  induction k with
  | zero =>
    have e : d=0 := by omega
    simp [e,descending]
  | succ k ih =>
    by_cases h : d=k+1
    · simp [h,descending]
    · exact List.mem_cons.mpr (.inr (ih (by omega)))

private theorem evaluate_desc_diff (f g : Nat → K) (t : K) (k : Nat) :
    SpectralCoefficients.evaluate t (descending (fun d => f d-g d) k) =
      SpectralCoefficients.evaluate t (descending f k)-SpectralCoefficients.evaluate t (descending g k) := by
  induction k with
  | zero => simp [SpectralCoefficients.evaluate,descending,Semiring.mul_zero,AddCommMonoid.add_zero]
  | succ k ih =>
    simp only [descending,SpectralCoefficients.evaluate,ih]
    grind

theorem evaluate_desc_zero (t : K) (k : Nat) :
    SpectralCoefficients.evaluate t (descending (fun _ => (0 : K)) k)=0 := by
  induction k with
  | zero => simp [descending,SpectralCoefficients.evaluate,Semiring.mul_zero,AddCommMonoid.add_zero]
  | succ k ih => simp only [descending,SpectralCoefficients.evaluate,ih,Semiring.mul_zero,AddCommMonoid.add_zero]

omit [Field K] in
private theorem desc_local (f g : Nat → K) (k : Nat) (h : ∀ d, d≤k → f d=g d) :
    descending f k=descending g k := by
  induction k with
  | zero =>
    simp only [descending,h 0 (Nat.le_refl _)]
  | succ k ih =>
    simp only [descending,h (k+1) (Nat.le_refl _),ih (fun d hd => h d (by omega))]

theorem evaluate_desc_monomial (t c : K) (k e : Nat) (valid : e≤k) :
    SpectralCoefficients.evaluate t (descending (fun d => if d=e then c else 0) k) = t^(k-e)*c := by
  induction k with
  | zero =>
    have eq : e=0 := by omega
    simp [eq,descending,SpectralCoefficients.evaluate,Semiring.mul_zero,AddCommMonoid.add_zero,
      Semiring.pow_zero,Semiring.one_mul]
  | succ k ih =>
    by_cases he : e=k+1
    · subst e
      rw [descending,SpectralCoefficients.evaluate,ite_eq_left rfl]
      have h := desc_local (fun d => if d=k+1 then c else 0) (fun _ => 0) k (by
        intro d hd
        exact ite_eq_right (by omega))
      rw [h,evaluate_desc_zero,Semiring.mul_zero,AddCommMonoid.add_zero,
        Nat.sub_self,Semiring.pow_zero,Semiring.one_mul]
    · have h : e≤k := by omega
      rw [descending,SpectralCoefficients.evaluate,ite_eq_right (Ne.symm he),ih h,AddCommMonoid.zero_add]
      have eq : k+1-e=(k-e)+1 := by omega
      rw [eq,Semiring.pow_succ,← Semiring.mul_assoc,CommSemiring.mul_comm t]

variable [IsCharP K 0]

theorem evaluate_desc_injective (f g : Nat → K) (k : Nat)
    (h : ∀ t : K, SpectralCoefficients.evaluate t (descending f k)=SpectralCoefficients.evaluate t (descending g k))
    (d : Nat) (hd : d≤k) : f d=g d := by
  let nodes := (List.range (k+1)).map (fun i : Nat => (Nat.cast i : K))
  let dif := descending (fun d => f d-g d) k
  have nodup : nodes.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro i j ne e
    have e := (IsCharP.natCast_ext_iff (α := K) (p := 0)).mp e
    exact ne (by simpa only [Nat.mod_zero] using e)
  have length : dif.length≤nodes.length := by simp [dif,length_descending,nodes]
  have zero : ∀ t ∈ nodes, SpectralCoefficients.evaluate t dif=0 := by
    intro t _
    unfold dif
    rw [evaluate_desc_diff,h t,AddCommGroup.sub_self]
  exact AddCommGroup.sub_eq_zero_iff.mp
    (SpectralCoefficients.coefficients_vanish_of_distinct_roots nodes dif nodup length zero _
      (member_descending _ k d hd))

private theorem scalar_push_horner (c : Offset K m n) (b : Root m n) (t : K) (ls : List (S K m n)) :
    point c (poisson (PoissonShiftCoefficients.eval t ls) (sGen b)) =
      SpectralCoefficients.evaluate t (ls.map (fun x => point c (poisson x (sGen b)))) := by
  induction ls with
  | nil =>
    change point c (poisson (coeff (0 : K)) (sGen b))=0
    rw [poisson_coeff_left]
    exact point_coeff _ (0 : K)
  | cons a xs ih =>
    rw [PoissonShiftCoefficients.eval,poisson_add_left,poisson_scale_left,point_add,point_mul,
      point_coeff,ih,List.map_cons,SpectralCoefficients.evaluate]

private theorem scalar_descending (c : Offset K m n) (b : Root m n) (f : Nat → S K m n) (k : Nat) :
    (TraceCoefficientEvaluation.descending f k).map (fun x => point c (poisson x (sGen b))) =
      descending (fun d => point c (poisson (f d) (sGen b))) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [TraceCoefficientEvaluation.descending,List.map_cons,descending,ih]

noncomputable def tangentCoeff (mu : I → K) (c : Offset K m n) (b : Root m n) (k d : Nat) : K :=
  point c (poisson (classicalTraceCoefficient mu k d) (sGen b))

/-- The numerically evaluated Hamiltonian and the descending coefficient
family used in the actual trace algebra are the same polynomial. -/
theorem tangent_evaluate (mu : I → K) (c : Offset K m n) (b : Root m n) (t : K) (k : Nat) :
    SpectralCoefficients.evaluate t (descending (tangentCoeff mu c b k) k) =
      point c (poisson (shiftedTrace mu t k) (sGen b)) := by
  have eq := scalar_push_horner c b t (TraceCoefficientEvaluation.descending
    (classicalTraceCoefficient mu k) k)
  rw [scalar_descending,TraceCoefficientEvaluation.classical_shift_trace] at eq
  exact eq.symm

/-- A numerical monomial expression for the value of the shifted trace
Hamiltonian determines every actual trace-coefficient tangent. -/
theorem tangent_coeff_of_monomial (mu : I → K) (c : Offset K m n) (b : Root m n)
    (k e : Nat) (he : e≤k) (v : K)
    (values : ∀ t, point c (poisson (shiftedTrace mu t k) (sGen b)) = t^(k-e)*v)
    (d : Nat) (hd : d≤k) :
    tangentCoeff mu c b k d = if d=e then v else 0 := by
  apply evaluate_desc_injective (tangentCoeff mu c b k) (fun d => if d=e then v else 0) k _ d hd
  intro t
  rw [tangent_evaluate,values,evaluate_desc_monomial t v k e he]

theorem tangent_coeff_of_zero (mu : I → K) (c : Offset K m n) (b : Root m n) (k : Nat)
    (values : ∀ t, point c (poisson (shiftedTrace mu t k) (sGen b)) = 0)
    (d : Nat) (hd : d≤k) : tangentCoeff mu c b k d = 0 := by
  apply evaluate_desc_injective (tangentCoeff mu c b k) (fun _ => 0) k _ d hd
  intro t
  rw [tangent_evaluate,values,evaluate_desc_zero]

end TraceTangentCoefficients

#print axioms TraceTangentCoefficients.tangent_evaluate
#print axioms TraceTangentCoefficients.tangent_coeff_of_monomial
