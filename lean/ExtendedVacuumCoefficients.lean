import ExtendedAffineVacuum
import SugawaraNormalGrouping
import WittVacuumSeries

/-! Extracting the right-normal coefficients of the extended vacuum by
letting translation act on affine algebra coefficient series. -/
namespace ExtendedVacuumCoefficients

open Lean.Grind TensorPresentation
open CurrentSeriesOperators (Operator Series constant monomial apply_add apply_mul
  apply_neg apply_constant monomial_zero monomial_add monomial_neg monomial_mul)
open CriticalAffineVacuum (Affine current)
open AffineTranslation (Extended mode tau includeAffine)
open WittVacuumSeries (tauAction tauAction_apply tau_constant tau_preserves_ideal)
open AffineRaisingMode (loopDerivation loop_current loop_zero loop_coeff)
open ExtendedAffineVacuum (VacuumIdeal)

attribute [local instance] Semiring.natCast Ring.intCast
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒱" => Affine K m n
local notation "𝒜" => Extended K m n
local notation "𝒫" => CriticalAffineVacuum.relations K m n
local notation "𝒪" => Operator 𝒫
local notation "𝒮" => Series 𝒫

private def actions : AffineTranslation.Mode m n → 𝒪
  | none => tauAction
  | some (a,r) => constant (current a r)

private theorem constant_zero : constant (0 : 𝒱)=0 := monomial_zero 0
private theorem constant_add (a b : 𝒱) : constant (a+b)=constant a+constant b :=
  monomial_add 0 a b
private theorem constant_neg (a : 𝒱) : constant (-a)= -constant a := monomial_neg 0 a

private theorem constant_mul (a b : 𝒱) : constant (a*b)=constant a*constant b :=
  (monomial_mul 0 0 a b).symm

private theorem constant_base_expr (e : Expr K (CriticalAffineVacuum.Mode m n)) :
    TensorPresentation.evaluate (fun c => constant (coeff c)) (fun i => actions (some i)) e =
      constant (mk (S := 𝒫) e) := by
  induction e with
  | scalar _ => rfl
  | generator a => cases a; rfl
  | add _ _ h₁ h₂ => rw [TensorPresentation.evaluate,h₁,h₂,mk_add,constant_add]
  | mul _ _ h₁ h₂ => rw [TensorPresentation.evaluate,h₁,h₂,mk_mul,constant_mul]
  | neg _ h => rw [TensorPresentation.evaluate,h,mk_neg,constant_neg]

private theorem mixed_comm (a : Root m n) (r : Int) :
    tauAction * constant (current (K := K) a r) -
      constant (current a r)*tauAction = constant (coeff (Int.cast (-r))*current a (r-1)) := by
  rw [tau_constant,loop_current]
  change constant (-(coeff (Int.cast (R := K) r)*current a (r+(-1))))=_
  rw [← Ring.neg_mul,← coeff_neg,← Ring.intCast_neg]
  have e : r+(-1)=r-1 := by omega
  rw [e]

private def operatorModel : Model (AffineTranslation.relations K m n) 𝒪 where
  c := fun a => constant (coeff a)
  g := actions
  map_zero := by rw [coeff_zero,constant_zero]
  map_one := rfl
  map_add a b := by rw [coeff_add,constant_add]
  map_neg a := by rw [coeff_neg,constant_neg]
  map_mul a b := by rw [coeff_mul,constant_mul]
  central := CurrentSeriesOperators.scalar_central
  equations a b := by
    cases a with
    | none =>
      cases b with
      | none =>
        change tauAction*tauAction=tauAction*tauAction+(constant (coeff (0:K)) : 𝒪)
        rw [coeff_zero,constant_zero,Semiring.add_zero]
      | some b =>
        obtain ⟨a,r⟩ := b
        change tauAction*constant (current (K := K) a r) =
          constant (current a r)*tauAction+constant (coeff (Int.cast (-r))) * constant (current a (r-1))
        rw [← constant_mul]
        have e := mixed_comm (K := K) a r
        grind
    | some a =>
      cases b with
      | none =>
        obtain ⟨a,r⟩ := a
        simp only [AffineTranslation.relations, AffineTranslation.parity, Bool.and_false,
          Bool.false_eq_true, ite_false]
        change constant (current (K := K) a r)*tauAction =
          tauAction*constant (current a r) + -(constant (coeff (Int.cast (-r))) * constant (current a (r-1)))
        rw [← constant_mul]
        have e := mixed_comm (K := K) a r
        grind
      | some b =>
        have h := congrArg (fun x : 𝒱 => constant x) (defining_relation 𝒫 a b)
        change constant (current a.1 a.2 * current b.1 b.2) =
          constant ((if rootParity a.1 && rootParity b.1 then -(current b.1 b.2*current a.1 a.2)
            else current b.1 b.2*current a.1 a.2) + mk ((𝒫).bracket a b)) at h
        change constant (current a.1 a.2)*constant (current b.1 b.2) =
          (if rootParity a.1 && rootParity b.1 then -(constant (current b.1 b.2)*constant (current a.1 a.2))
            else constant (current b.1 b.2)*constant (current a.1 a.2)) +
          TensorPresentation.evaluate (fun c => constant (coeff c)) actions
            (AffineTranslation.modeBracket (some a) (some b))
        rw [AffineTranslation.evaluate_base_bracket,constant_base_expr]
        by_cases parity : (rootParity a.1 && rootParity b.1)=true
        · simpa only [parity,ite_true,constant_add,constant_neg,constant_mul] using h
        · simpa only [parity,Bool.false_eq_true,ite_false,constant_add,constant_mul] using h

def evaluate (x : 𝒜) : 𝒪 := realize _ operatorModel x

theorem evaluate_multiplication (x y : 𝒜) : evaluate (x*y)=evaluate x*evaluate y :=
  realize_mul _ _ x y

theorem evaluate_addition (x y : 𝒜) : evaluate (x+y)=evaluate x+evaluate y :=
  realize_add _ _ x y

theorem evaluate_negation (x : 𝒜) : evaluate (-x)= -evaluate x := realize_neg _ _ x

theorem evaluate_tau : evaluate (tau : 𝒜)=tauAction := rfl

theorem evaluate_mode (a : Root m n) (r : Int) :
    evaluate (mode (K := K) a r)=constant (current a r) := rfl

theorem evaluate_coeff (c : K) :
    evaluate (coeff (S := AffineTranslation.relations K m n) c) = constant (coeff c) := rfl

theorem evaluate_includeAffine (x : 𝒱) : evaluate (includeAffine x)=constant x := by
  refine Quot.inductionOn x ?_
  intro e
  change evaluate (includeAffine (mk (S := 𝒫) e))=constant (mk e)
  induction e with
  | scalar _ => rfl
  | generator a => cases a; rfl
  | add _ _ h₁ h₂ =>
    rw [mk_add,AffineTranslation.includeAffine_add,evaluate_addition,h₁,h₂,constant_add]
  | mul _ _ h₁ h₂ =>
    rw [mk_mul,AffineTranslation.includeAffine_mul,evaluate_multiplication,h₁,h₂,constant_mul]
  | neg _ h =>
    rw [mk_neg,AffineTranslation.includeAffine_neg,evaluate_negation,h,constant_neg]


private theorem evaluate_zero : evaluate (0 : 𝒜)=0 := (evaluate_coeff 0).trans (constant_zero)
theorem evaluate_one : evaluate (1 : 𝒜)=1 := rfl

private theorem preserves_ideal (x : 𝒜) (f : 𝒮)
    (hf : ∀ q, CriticalAffineVacuum.VacuumIdeal (f q)) (q : Nat) :
    CriticalAffineVacuum.VacuumIdeal ((evaluate x).apply f q) := by
  refine Quot.inductionOn (motive := fun x => ∀ (f : 𝒮),
    (∀ q, CriticalAffineVacuum.VacuumIdeal (f q)) → ∀ q,
    CriticalAffineVacuum.VacuumIdeal ((evaluate x).apply f q)) x ?_ f hf q
  intro e
  change ∀ (f : 𝒮), (∀ q, CriticalAffineVacuum.VacuumIdeal (f q)) → ∀ q,
    CriticalAffineVacuum.VacuumIdeal ((evaluate (mk e)).apply f q)
  induction e with
  | scalar a =>
    intro f hf q
    change CriticalAffineVacuum.VacuumIdeal (coeff a * f q)
    exact .leftMul _ (hf q)
  | generator a =>
    intro f hf q
    cases a with
    | none => exact tau_preserves_ideal _ hf _
    | some a =>
      obtain ⟨a,r⟩ := a
      change CriticalAffineVacuum.VacuumIdeal (current a r * f q)
      exact .leftMul _ (hf q)
  | add a b ih₁ ih₂ =>
    intro f hf q
    rw [mk_add,evaluate_addition,apply_add]
    exact .add (ih₁ _ hf _) (ih₂ _ hf _)
  | mul a b ih₁ ih₂ =>
    intro f hf q
    rw [mk_mul,evaluate_multiplication,apply_mul]
    exact ih₁ _ (ih₂ _ hf) _
  | neg a ih =>
    intro f hf q
    rw [mk_neg,evaluate_negation,apply_neg]
    exact .neg (ih _ hf _)

private def purePower (j : Nat) : 𝒮 := fun q => if q=j then 1 else 0
def vacuum : 𝒮 := purePower 0

theorem ideal_on_vacuum {x : 𝒜} (hx : VacuumIdeal x) (q : Nat) :
    CriticalAffineVacuum.VacuumIdeal ((evaluate x).apply vacuum q) := by
  induction hx generalizing q with
  | zero =>
    rw [evaluate_zero]
    change CriticalAffineVacuum.VacuumIdeal ((0 : 𝒱) * vacuum q)
    rw [Semiring.zero_mul]
    exact .zero
  | generator a r hr =>
    rw [evaluate_mode,apply_constant]
    by_cases h : q=0
    · simp only [vacuum,purePower,h,ite_true,Semiring.mul_one]
      exact .generator a r hr
    · simp only [vacuum,purePower,h,ite_false,Semiring.mul_zero]
      exact .zero
  | add ax ay ix iy =>
    rw [evaluate_addition,apply_add]
    exact .add (ix q) (iy q)
  | neg ax ix =>
    rw [evaluate_negation,apply_neg]
    exact .neg (ix q)
  | leftMul c hx ih =>
    rw [evaluate_multiplication,apply_mul]
    exact preserves_ideal _ _ ih _

private theorem tau_purePower (j : Nat) : tauAction.apply (purePower (K := K) (m := m) (n := n) j) =
    purePower (j+1) := by
  funext q
  rw [tauAction_apply]
  have z : loopDerivation (-1) (purePower (K := K) (m := m) (n := n) j q)=0 := by
    unfold purePower
    split
    · exact loop_coeff (-1) 1
    · exact loop_zero (-1)
  rw [z]
  have sub (x : 𝒱) : x-0=x := by grind
  rw [sub]
  unfold purePower
  by_cases a : 1≤q
  · have e : q-1=j ↔ q=j+1 := by omega
    simp [a,e]
  · have e : q≠j+1 := by omega
    simp [a,e]

private theorem evaluate_tau_power (j : Nat) :
    (evaluate ((tau : 𝒜)^j)).apply (vacuum (K := K) (m := m) (n := n))=purePower j := by
  induction j with
  | zero =>
    rw [Semiring.pow_zero,evaluate_one]
    funext q
    exact Semiring.one_mul _
  | succ j ih =>
    have commute (q : Nat) : (tau : 𝒜)^q*tau=tau*(tau : 𝒜)^q := by
      induction q with
      | zero => rw [Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one]
      | succ q eq =>
        rw [Semiring.pow_succ,← Semiring.mul_assoc tau,← eq]
    rw [Semiring.pow_succ,commute,evaluate_multiplication,evaluate_tau]
    funext q
    rw [apply_mul,ih]
    exact congrFun (tau_purePower j) q


theorem extract_coefficients (k d : Nat) :
    (evaluate (AffineTranslation.currentSupertrace (K := K) (m := m) (n := n) k)).apply vacuum d =
      if d≤k then SugawaraNormalEnergy.vacuumCoefficient (K := K) (m := m) (n := n) k d else 0 := by
  rw [SugawaraNormalGrouping.affine_trace_grouped]
  have distribute (js : List Nat) :
      (evaluate ((js.map fun j =>
        includeAffine (SugawaraNormalEnergy.vacuumCoefficient k j) * (tau : 𝒜)^j).sum)).apply vacuum d =
        (js.map fun j =>
          if d=j then SugawaraNormalEnergy.vacuumCoefficient (K := K) (m := m) (n := n) k j else 0).sum := by
    induction js with
    | nil =>
      change (evaluate (0 : 𝒜)).apply vacuum d = 0
      rw [evaluate_zero]
      exact Semiring.zero_mul _
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,evaluate_addition,apply_add,ih]
      rw [evaluate_multiplication,apply_mul,evaluate_includeAffine,evaluate_tau_power,apply_constant]
      unfold purePower
      by_cases e : d=j <;> simp only [e,ite_true,ite_false,Semiring.mul_one,Semiring.mul_zero]
  rw [distribute]
  let a := fun j => SugawaraNormalEnergy.vacuumCoefficient (K := K) (m := m) (n := n) k j
  have move : (fun j => if d=j then a j else 0) = fun j => if j=d then a d else 0 := by
    funext j
    by_cases h : d=j
    · subst j
      simp
    · simp [h,Ne.symm h]
  change ((List.range (k+1)).map (fun j => if d=j then a j else 0)).sum = _
  rw [move]
  by_cases hd : d≤k
  · rw [ite_eq_left hd]
    exact MatrixSuperalgebra.sumPoint _ d (a d) List.nodup_range (List.mem_range.2 (by omega))
  · rw [ite_eq_right hd]
    rw [List.map_congr_left (g := fun _ => 0) (fun j hj => ite_eq_right (by
      intro e
      subst j
      exact hd (by have HH := List.mem_range.1 hj; omega)))]
    exact MatrixSuperalgebra.sumZeros _

theorem mode_annihilates_coefficient (u : Root m n) (r : Int) (k d : Nat) (hd : d≤k)
    (h : VacuumIdeal (mode (K := K) u r * AffineTranslation.currentSupertrace k)) :
    CriticalAffineVacuum.VacuumIdeal (current (K := K) u r *
      SugawaraNormalEnergy.vacuumCoefficient k d) := by
  have e := ideal_on_vacuum h d
  rwa [evaluate_multiplication,apply_mul,evaluate_mode,apply_constant,
    extract_coefficients,ite_eq_left hd] at e


theorem trace_zero_mode_ideal (u : Root m n) (k : Nat) :
    VacuumIdeal (mode (K := K) u 0 * AffineTranslation.currentSupertrace k) := by
  rcases u with ⟨i,j⟩
  let z : 𝒜 := AffineTranslation.currentSupertrace k
  have h := AffineTranslation.currentSupertrace_zero_mode (K := K) i j k
  simp only [PBWSupercommutator.bracket, Bool.and_false, PBWSupercommutator.signed,
    Bool.false_eq_true, ite_false] at h
  have e : mode (i,j) 0*z=z*mode (i,j) 0 := by
    change mode (i,j) 0*z-z*mode (i,j) 0=0 at h
    grind
  rw [show mode (i,j) 0*AffineTranslation.currentSupertrace k=z*mode (i,j) 0 from e]
  exact .leftMul z (.generator (i,j) 0 (by decide))

end ExtendedVacuumCoefficients

#print axioms ExtendedVacuumCoefficients.evaluate_includeAffine
#print axioms ExtendedVacuumCoefficients.ideal_on_vacuum
#print axioms ExtendedVacuumCoefficients.extract_coefficients
#print axioms ExtendedVacuumCoefficients.mode_annihilates_coefficient
#print axioms ExtendedVacuumCoefficients.trace_zero_mode_ideal
