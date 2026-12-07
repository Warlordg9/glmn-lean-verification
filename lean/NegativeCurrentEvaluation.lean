import CurrentSeriesOperators
import PBWSupercommutator

/-! The negative current enveloping algebra with the even translation
operator. The evaluated coefficient `w = z⁻¹` acts by shifting series.
The affine cocycle vanishes between two strictly negative modes. -/
namespace NegativeCurrentEvaluation

open Lean.Grind TensorPresentation CurrentSeriesOperators
open PBWSupercommutator (bracket)
attribute [local instance] Semiring.natCast

abbrev Current (m n : Nat) := Root m n × Nat
abbrev Mode (m n : Nat) := Option (Current m n)

variable {K : Type} [Field K] {m n : Nat}

local notation "𝒰" => envelopingRelations (K := K) m n

abbrev Index (m n : Nat) := Fin (m+n)
abbrev Target (K : Type) [Field K] (m n : Nat) := Operator (envelopingRelations (K := K) m n)

def parity : Mode m n → Bool
  | none => false
  | some (a,_) => rootParity a

private def state (a : Root m n) (r : Nat) : Expr K (Mode m n) :=
  .generator (some (a,r))

def modeBracket : Mode m n → Mode m n → Expr K (Mode m n)
  | some (a,r), some (b,s) =>
    .add
      (if a.2 = b.1 then state (a.1,b.2) (r+s+1) else .scalar 0)
      (TensorPresentation.signed (!(rootParity a && rootParity b))
        (if b.2 = a.1 then state (b.1,a.2) (r+s+1) else .scalar 0))
  | none, some (a,r) => .mul (.scalar (Nat.cast (r+1))) (state a (r+1))
  | some (a,r), none => .neg (.mul (.scalar (Nat.cast (r+1))) (state a (r+1)))
  | none, none => .scalar 0

def relations (K : Type) [Field K] (m n : Nat) : Presentation K (Mode m n) :=
  ⟨parity, modeBracket⟩

abbrev Source (K : Type) [Field K] (m n : Nat) := Algebra (relations K m n)

local notation "𝑠" => PBWSupercommutator.signed

private def scalarOp (c : K) : Target K m n := constant (coeff c)

private theorem scalarOp_zero : scalarOp (m := m) (n := n) (0 : K) = 0 := rfl
private theorem scalarOp_one : scalarOp (m := m) (n := n) (1 : K) = 1 := rfl

private theorem scalarOp_add (a b : K) :
    scalarOp (m := m) (n := n) (a+b) = scalarOp a + scalarOp b := by
  unfold scalarOp
  rw [coeff_add]
  exact monomial_add 0 _ _

private theorem scalarOp_neg (a : K) :
    scalarOp (m := m) (n := n) (-a) = -scalarOp a := by
  unfold scalarOp
  rw [coeff_neg]
  exact monomial_neg 0 _

private theorem scalarOp_mul (a b : K) :
    scalarOp (m := m) (n := n) (a*b) = scalarOp a * scalarOp b := by
  change monomial 0 (coeff (S := 𝒰) (a*b)) = monomial 0 (coeff a) * monomial 0 (coeff b)
  rw [monomial_mul, coeff_mul]

private theorem scalarOp_central (a : K) (x : Target K m n) : scalarOp a * x = x * scalarOp a :=
  scalar_central _ _

def shiftConstant (mu : Index m n → K) (a : Root m n) (r : Nat) : K :=
  if r = 0 ∧ a.1 = a.2 then 𝑠 (MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.1) (mu a.1)
  else 0

private theorem no_odd_shift (mu : Index m n → K) (a : Root m n) (r : Nat)
    (h : rootParity a = true) : shiftConstant mu a r = 0 := by
  have off : a.1 ≠ a.2 := by
    intro same
    have even : rootParity a = false := by simp [rootParity, same]
    rw [even] at h
    contradiction
  simp [shiftConstant, off]

def evaluateMode (mu : Index m n → K) : Mode m n → Target K m n
  | none => translation
  | some (a,r) => monomial (r+1) (gen (S := 𝒰) a) + scalarOp (shiftConstant mu a r)

private theorem positive_mode (mu : Index m n → K) (a : Root m n) (r : Nat) :
    evaluateMode mu (some (a,r+1)) = monomial (r+2) (gen (S := 𝒰) a) := by
  simp [evaluateMode, shiftConstant, scalarOp_zero, Semiring.add_zero]

private theorem monomial_signed (p : Bool) (r : Nat) (x : Enveloping K m n) :
    monomial r (𝑠 p x) = 𝑠 p (monomial r x) := by
  cases p
  · rfl
  · exact monomial_neg r x

private theorem evaluate_signed (mu : Index m n → K) (p : Bool) (x : Expr K (Mode m n)) :
    evaluate scalarOp (evaluateMode mu) (TensorPresentation.signed p x) =
      𝑠 p (evaluate scalarOp (evaluateMode mu) x) := by
  cases p <;> rfl

private theorem mk_signed (p : Bool) (x : Expr K (Root m n)) :
    mk (S := 𝒰) (TensorPresentation.signed p x) = 𝑠 p (mk (S := 𝒰) x) := by
  cases p <;> rfl

private theorem bracket_monomial (a b : Root m n) (r s : Nat) :
    bracket (rootParity a) (rootParity b) (monomial r (gen (S := 𝒰) a))
        (monomial s (gen (S := 𝒰) b)) =
      monomial (r+s) (mk (S := 𝒰) (bracketOfUnits m n a b)) := by
  have h := PBWSupercommutator.generator_bracket (K := K) a b
  change bracket (rootParity a) (rootParity b) (gen (S := 𝒰) a) (gen (S := 𝒰) b) = _ at h
  rw [← h]
  unfold bracket
  rw [monomial_mul, monomial_mul, Nat.add_comm s r]
  simp only [AddCommGroup.sub_eq_add_neg, monomial_add, monomial_neg, monomial_signed]

private theorem bracket_without_offsets (mu : Index m n → K) (a b : Root m n) (r s : Nat) :
    bracket (rootParity a) (rootParity b)
        (evaluateMode mu (some (a,r))) (evaluateMode mu (some (b,s))) =
      bracket (rootParity a) (rootParity b)
        (monomial (r+1) (gen (S := 𝒰) a)) (monomial (s+1) (gen (S := 𝒰) b)) := by
  have cancel (c : K) (x : Target K m n) (p q : Bool) (h : (p && q) = false) :
      bracket p q (scalarOp c) x = 0 := by
    unfold bracket
    rw [h]
    change scalarOp c * x - x * scalarOp c = 0
    rw [scalarOp_central, AddCommGroup.sub_self]
  have cancel' (c : K) (x : Target K m n) (p q : Bool) (h : (p && q) = false) :
      bracket p q x (scalarOp c) = 0 := by
    unfold bracket
    rw [h]
    change x * scalarOp c - scalarOp c * x = 0
    rw [scalarOp_central, AddCommGroup.sub_self]
  by_cases hh : (rootParity a && rootParity b) = true
  · have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hh
    simp [evaluateMode, no_odd_shift mu a r ha, no_odd_shift mu b s hb,
      scalarOp_zero, Semiring.add_zero]
  · have hh' : (rootParity a && rootParity b) = false := Bool.eq_false_iff.2 hh
    simp only [evaluateMode, PBWSupercommutator.bracket_add_left,
      PBWSupercommutator.bracket_add_right, cancel _ _ _ _ hh', cancel' _ _ _ _ hh',
      Semiring.add_zero]

private theorem evaluate_current_current (mu : Index m n → K) (a b : Root m n) (r s : Nat) :
    evaluate scalarOp (evaluateMode mu) (modeBracket (some (a,r)) (some (b,s))) =
      monomial (r+1+(s+1)) (mk (S := 𝒰) (bracketOfUnits m n a b)) := by
  have hsum : r+1+(s+1) = (r+s)+2 := by omega
  rw [hsum]
  unfold modeBracket bracketOfUnits
  rw [mk_add, mk_signed, monomial_add, monomial_signed]
  simp only [evaluate, evaluate_signed]
  by_cases hl : a.2 = b.1 <;> by_cases hr : b.2 = a.1 <;>
    simp [hl, hr, state, evaluate, positive_mode, mk_scalar, coeff_zero, scalarOp_zero, monomial_zero, gen]

private theorem evaluate_tau_current (mu : Index m n → K) (a : Root m n) (r : Nat) :
    bracket false (rootParity a) translation (evaluateMode mu (some (a,r))) =
      scalarOp (Nat.cast (r+1)) * evaluateMode mu (some (a,r+1)) := by
  rw [positive_mode, evaluateMode, PBWSupercommutator.bracket_add_right]
  have hzero : bracket false (rootParity a) (translation (P := 𝒰)) (scalarOp (shiftConstant mu a r)) = 0 := by
    change translation * scalarOp (shiftConstant mu a r) -
      scalarOp (shiftConstant mu a r) * translation = 0
    rw [scalarOp_central, AddCommGroup.sub_self]
  rw [hzero, Semiring.add_zero]
  change translation * monomial (r+1) (gen (S := 𝒰) a) -
    monomial (r+1) (gen (S := 𝒰) a) * translation =
    monomial 0 (coeff (Nat.cast (R := K) (r+1))) * monomial (r+2) (gen (S := 𝒰) a)
  rw [translation_monomial, monomial_mul, Nat.zero_add]
  grind

/-- The diagonal-shift evaluation preserves all signed current and
translation relations, with no division by the superdimension. -/
theorem evaluation_bracket (mu : Index m n → K) (x y : Mode m n) :
    bracket (parity x) (parity y) (evaluateMode mu x) (evaluateMode mu y) =
      evaluate scalarOp (evaluateMode mu) (modeBracket x y) := by
  cases x with
  | none =>
    cases y with
    | none => exact AddCommGroup.sub_self _
    | some b =>
      obtain ⟨b,s⟩ := b
      exact evaluate_tau_current mu b s
  | some a =>
    obtain ⟨a,r⟩ := a
    cases y with
    | none =>
      change bracket (rootParity a) false (evaluateMode mu (some (a,r))) translation =
        -(scalarOp (Nat.cast (r+1)) * evaluateMode mu (some (a,r+1)))
      rw [PBWSupercommutator.bracket_superantisymm, evaluate_tau_current]
      cases rootParity a <;> rfl
    | some b =>
      obtain ⟨b,s⟩ := b
      change bracket (rootParity a) (rootParity b)
          (evaluateMode mu (some (a,r))) (evaluateMode mu (some (b,s))) =
        evaluate scalarOp (evaluateMode mu) (modeBracket (some (a,r)) (some (b,s)))
      rw [bracket_without_offsets, bracket_monomial, evaluate_current_current]

def model (mu : Index m n → K) : Model (relations K m n) (Target K m n) where
  c := scalarOp
  g := evaluateMode mu
  map_zero := scalarOp_zero
  map_one := scalarOp_one
  map_add := scalarOp_add
  map_neg := scalarOp_neg
  map_mul := scalarOp_mul
  central := scalarOp_central
  equations x y := by
    have h := evaluation_bracket mu x y
    unfold bracket at h
    have he := congrArg (fun w : Target K m n =>
      w + 𝑠 (parity x && parity y) (evaluateMode mu y * evaluateMode mu x)) h
    rw [AddCommGroup.sub_add_cancel, AddCommMonoid.add_comm] at he
    exact he

def evaluateCurrent (mu : Index m n → K) (x : Source K m n) : Target K m n :=
  realize _ (model mu) x

theorem evaluateCurrent_add (mu : Index m n → K) (x y : Source K m n) :
    evaluateCurrent mu (x+y) = evaluateCurrent mu x + evaluateCurrent mu y :=
  realize_add _ _ x y

theorem evaluateCurrent_neg (mu : Index m n → K) (x : Source K m n) :
    evaluateCurrent mu (-x) = -evaluateCurrent mu x :=
  realize_neg _ _ x

theorem evaluateCurrent_zero (mu : Index m n → K) :
    evaluateCurrent mu (0 : Source K m n) = 0 := rfl

theorem evaluateCurrent_one (mu : Index m n → K) :
    evaluateCurrent mu (1 : Source K m n) = 1 := rfl

theorem evaluateCurrent_mul (mu : Index m n → K) (x y : Source K m n) :
    evaluateCurrent mu (x*y) = evaluateCurrent mu x * evaluateCurrent mu y :=
  realize_mul _ _ x y

theorem evaluateCurrent_tau (mu : Index m n → K) :
    evaluateCurrent mu (gen (S := relations K m n) none) = translation := rfl

theorem evaluateCurrent_mode (mu : Index m n → K) (a : Root m n) (r : Nat) :
    evaluateCurrent mu (gen (S := relations K m n) (some (a,r))) =
      monomial (r+1) (gen (S := 𝒰) a) + constant (coeff (shiftConstant mu a r)) := rfl

end NegativeCurrentEvaluation

#print axioms NegativeCurrentEvaluation.evaluation_bracket
#print axioms NegativeCurrentEvaluation.model
#print axioms NegativeCurrentEvaluation.evaluateCurrent_mul
