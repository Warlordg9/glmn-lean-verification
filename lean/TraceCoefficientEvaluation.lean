import SupertraceTaylor
import ConcretePoissonShiftCoefficients

/-! Horner evaluation and Poisson commutation for the literal coefficients
used by both the finite quasiderivative and evaluated-current constructions. -/
namespace TraceCoefficientEvaluation

open Lean.Grind TensorPresentation
open SymmetricTranslation
open SugawaraLeadingSymbol (Index classicalCoefficient classicalTraceCoefficient matrixPower)
open MatrixSuperalgebra (mMul coordinateParity)

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => Symmetric K m n
local notation "E" => FiniteSupertraceCenter.classicalMatrix (F := K) (m := m) (n := n)
private abbrev C (mu : Index m n → K) (k d : Nat) (i j : Index m n) : 𝒮 :=
  classicalCoefficient mu k d i j
private abbrev signed := @PBWSupercommutator.signed
private abbrev p (i : Index m n) := coordinateParity (m := m) (n := n) i

set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

def descending (f : Nat → 𝒮) : Nat → List 𝒮
  | 0 => [f 0]
  | k+1 => f (k+1) :: descending f k

private def horner (t : K) (f : Nat → 𝒮) (k : Nat) : 𝒮 :=
  PoissonShiftCoefficients.eval t (descending f k)

private theorem horner_zero (t : K) (f : Nat → 𝒮) : horner t f 0 = f 0 :=
  ConcretePoissonShiftCoefficients.eval_singleton t _

private theorem horner_succ (t : K) (f : Nat → 𝒮) (k : Nat) :
    horner t f (k+1) = f (k+1) + (coeff t : 𝒮)*horner t f k := rfl

private theorem horner_add (t : K) (f g : Nat → 𝒮) (k : Nat) :
    horner t (fun d => f d+g d) k = horner t f k + horner t g k := by
  induction k with
  | zero => simp only [horner_zero]
  | succ k ih =>
    simp only [horner_succ, ih, Semiring.left_distrib]
    grind

private theorem horner_left (t : K) (a : 𝒮) (f : Nat → 𝒮) (k : Nat) :
    horner t (fun d => a*f d) k = a*horner t f k := by
  induction k with
  | zero => simp only [horner_zero]
  | succ k ih =>
    simp only [horner_succ, ih, Semiring.left_distrib]
    rw [← Semiring.mul_assoc, ← Semiring.mul_assoc a, TensorPresentation.coeff_central]

private theorem horner_zero_family (t : K) (k : Nat) :
    horner t (fun _ => (0 : 𝒮)) k = 0 := by
  induction k with
  | zero => exact horner_zero _ _
  | succ k ih => simp only [horner_succ, ih, Semiring.mul_zero, AddCommMonoid.zero_add]

private theorem horner_sum {I : Type} (t : K) (ls : List I) (f : I → Nat → 𝒮) (k : Nat) :
    horner t (fun d => SuperTensorTrace.summation ls (fun i => f i d)) k =
      SuperTensorTrace.summation ls (fun i => horner t (f i) k) := by
  induction ls with
  | nil => exact horner_zero_family _ _
  | cons i ls ih =>
    change horner t (fun d => f i d+SuperTensorTrace.summation ls (fun j => f j d)) k =
      horner t (f i) k + SuperTensorTrace.summation ls (fun j => horner t (f j) k)
    rw [horner_add, ih]

private def insertZero (f : Nat → 𝒮) : Nat → 𝒮
  | 0 => 0
  | d+1 => f d

private theorem horner_insert (t : K) (f : Nat → 𝒮) (k : Nat) :
    horner t (insertZero f) (k+1) = horner t f k := by
  induction k with
  | zero => simp only [horner_succ, horner_zero, insertZero, Semiring.mul_zero, AddCommMonoid.add_zero]
  | succ k ih => rw [horner_succ, ih]; rfl

private theorem sum_zero {I : Type} (ls : List I) :
    SuperTensorTrace.summation ls (fun _ => (0 : 𝒮)) = 0 := by
  induction ls with
  | nil => rfl
  | cons i ls ih => exact congrArg (0 + ·) ih |>.trans (AddCommMonoid.zero_add _)

private theorem coefficient_recursion (mu : Index m n → K) (k d : Nat) (i j : Index m n) :
    C mu (k+1) d i j = (coeff (mu i) : 𝒮)*C mu k d i j +
      SuperTensorTrace.summation (List.finRange (m+n))
        (fun b => E i b * insertZero (fun l => C mu k l b j) d) := by
  cases d with
  | zero =>
    have h : C mu (k+1) 0 i j = (coeff (mu i) : 𝒮)*C mu k 0 i j :=
      SupertraceTaylor.coefficient_zero_order mu k i j
    rw [h]
    simp only [insertZero, Semiring.mul_zero, sum_zero, AddCommMonoid.add_zero]
  | succ d =>
    have h := SupertraceTaylor.coefficient_succ_order mu k d i j
    exact h

private theorem horner_recursion (t : K) (mu : Index m n → K) (k : Nat) (i j : Index m n) :
    horner t (fun d => C mu (k+1) d i j) (k+1) =
      (coeff (t*mu i) : 𝒮)*horner t (fun d => C mu k d i j) k +
      SuperTensorTrace.summation (List.finRange (m+n))
        (fun b => E i b * horner t (fun d => C mu k d b j) k) := by
  have eq := funext (fun d => coefficient_recursion mu k d i j)
  rw [eq, horner_add, horner_left, horner_sum]
  have sumEq (b : Index m n) :
      horner t (fun d => E i b * insertZero (fun l => C mu k l b j) d) (k+1) =
        E i b * horner t (fun l => C mu k l b j) k := by
    rw [horner_left, horner_insert]
  simp only [sumEq]
  have hz : C mu k (k+1) i j = 0 := SupertraceTaylor.coefficient_above mu k (k+1) i j (by omega)
  rw [horner_succ, hz,
    AddCommMonoid.zero_add, ← Semiring.mul_assoc, ← coeff_mul, CommRing.mul_comm (mu i)]

private theorem shift_signed (c : Offset K m n) (bit : Bool) (x : 𝒮) :
    shift c (signed bit x) = signed bit (shift c x) := by
  cases bit
  · rfl
  · exact shift_neg _ _

private theorem shift_E (t : K) (mu : Index m n → K) (i j : Index m n) :
    shift (fun a => t*diagonalOffset mu a) (E i j) =
      (BerezinianReduction.diagonal (fun a => coeff (t*mu a)) i j : 𝒮) + E i j := by
  change shift (fun a => t*diagonalOffset mu a) (signed (p j) (gen (i,j))) = _
  rw [shift_signed, shift_gen]
  have evenScaled : evenOffset (fun a => t*diagonalOffset mu a) (i,j) =
      t*diagonalOffset mu (i,j) := by
    by_cases h : i=j
    · subst j
      simp only [evenOffset, rootParity, Bool.xor_self, Bool.false_eq_true, ite_false]
    · cases e : rootParity (i,j) <;> simp [evenOffset, e, diagonalOffset, h, Semiring.mul_zero]
  rw [evenScaled, diagonalOffset]
  unfold BerezinianReduction.diagonal
  change signed (p j) (gen (i,j) + coeff (t *
    (if i=j then PBWSpanning.signed (p i) (mu i) else 0))) =
      (if i=j then coeff (t*mu i) else 0) + QuantumDefect.signed (p j) (gen (i,j))
  by_cases same : i=j
  · subst j
    cases bit : p i
    · simp only [eq_self, ite_true, PBWSpanning.signed, PBWSupercommutator.signed,
        QuantumDefect.signed, Bool.false_eq_true, ite_false]
      exact AddCommMonoid.add_comm _ _
    · simp only [eq_self, ite_true, PBWSpanning.signed, PBWSupercommutator.signed,
        QuantumDefect.signed, Ring.mul_neg, coeff_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]
      exact AddCommMonoid.add_comm _ _
  · simp only [same, ite_false, Semiring.mul_zero, coeff_zero, AddCommMonoid.zero_add,
      AddCommMonoid.add_zero]
    cases p j <;> rfl

private theorem shift_sum {I : Type} (c : Offset K m n) (ls : List I) (f : I → 𝒮) :
    shift c (SuperTensorTrace.summation ls f) =
      SuperTensorTrace.summation ls (fun i => shift c (f i)) := by
  induction ls with
  | nil => exact shift_coeff _ 0
  | cons i ls ih =>
    change shift c (f i + SuperTensorTrace.summation ls f) =
      shift c (f i) + SuperTensorTrace.summation ls (fun i => shift c (f i))
    rw [shift_add, ih]

theorem matrix_horner (t : K) (mu : Index m n → K) (k : Nat) (i j : Index m n) :
    horner t (fun d => C mu k d i j) k =
      shift (fun a => t*diagonalOffset mu a) (matrixPower E k i j) := by
  induction k generalizing i j with
  | zero =>
    rw [horner_zero]
    change SugawaraLeadingSymbol.matrixCoefficient (P := symmetricRelations m n) mu 0 0 0 i j = _
    rw [SugawaraLeadingSymbol.matrixCoefficient_zero]
    change (if i=j ∧ 0=0 then 1 else 0) = shift _ (if i=j then 1 else 0)
    by_cases e : i=j <;> simp [e] <;> rfl
  | succ k ih =>
    rw [horner_recursion, matrixPower]
    simp only [ih]
    let c : Offset K m n := fun a => t*diagonalOffset mu a
    change (coeff (t*mu i) : 𝒮) * shift c (matrixPower E k i j) +
      SuperTensorTrace.summation (List.finRange (m+n))
        (fun b => E i b * shift c (matrixPower E k b j)) =
      shift c (SuperTensorTrace.summation (List.finRange (m+n))
        (fun b => E i b * matrixPower E k b j))
    rw [shift_sum]
    simp only [shift_mul]
    change _ = SuperTensorTrace.summation (List.finRange (m+n))
      (fun b => shift (fun a => t*diagonalOffset mu a) (E i b) * shift c (matrixPower E k b j))
    simp only [shift_E, Semiring.right_distrib]
    have split (f g : Index m n → 𝒮) :
        SuperTensorTrace.summation (List.finRange (m+n)) (fun b => f b+g b) =
          SuperTensorTrace.summation (List.finRange (m+n)) f +
          SuperTensorTrace.summation (List.finRange (m+n)) g := by
      generalize List.finRange (m+n) = ids
      induction ids with
      | nil => exact (AddCommMonoid.zero_add _).symm
      | cons i ls ih =>
        change (f i+g i)+SuperTensorTrace.summation ls (fun b => f b+g b) =
          (f i+SuperTensorTrace.summation ls f)+(g i+SuperTensorTrace.summation ls g)
        rw [ih]
        grind
    rw [split]
    congr 1
    let V := fun i j => shift (fun a => t*diagonalOffset mu a) (matrixPower E k i j)
    exact (BerezinianReduction.diagonal_mul_entry (fun a => coeff (t*mu a)) V i j).symm

private theorem horner_signed (t : K) (bit : Bool) (f : Nat → 𝒮) (k : Nat) :
    horner t (fun d => signed bit (f d)) k = signed bit (horner t f k) := by
  cases bit
  · rfl
  · change horner t (fun d => -(f d)) k = -(horner t f k)
    have h (x : 𝒮) : -(1 : 𝒮) * x = -x := by rw [Ring.neg_mul, Semiring.one_mul]
    have eq : (fun d => -(f d)) = fun d => -(1 : 𝒮) * f d := funext (fun d => (h _).symm)
    rw [eq, horner_left, h]

private theorem classical_shift_trace (t : K) (mu : Index m n → K) (k : Nat) :
    PoissonShiftCoefficients.eval t (descending (classicalTraceCoefficient mu k) k) =
      shift (fun a => t*diagonalOffset mu a) (FiniteSupertraceCenter.classicalCasimir k) := by
  change horner t (fun d => SuperTensorTrace.summation (List.finRange (m+n))
    (fun i => signed (p i) (C mu k d i i))) k =
      shift _ (SuperTensorTrace.weightedTrace (fun _ => 1) (matrixPower E k))
  simp only [horner_sum, horner_signed, matrix_horner, SuperTensorTrace.weightedTrace,
    Semiring.one_mul, shift_sum]
  apply congrArg (SuperTensorTrace.summation _)
  funext i
  let c : Offset K m n := fun a => t*diagonalOffset mu a
  change signed (p i) (shift c _) = shift c (QuantumDefect.signed (p i) _)
  cases p i
  · rfl
  · exact (shift_neg _ _).symm

private theorem member_descending (f : Nat → 𝒮) {d k : Nat} (h : d≤k) :
    f d ∈ descending f k := by
  induction k with
  | zero =>
    have eq : d=0 := by omega
    simp [eq, descending]
  | succ k ih =>
    by_cases e : d=k+1
    · simp [e, descending]
    · exact List.mem_cons.mpr (.inr (ih (by omega)))

variable [IsCharP K 0]

theorem coefficients_commute (mu : Index m n → K) (k l d e : Nat) (hd : d≤k) (he : e≤l) :
    let a := classicalTraceCoefficient mu k d
    let b := classicalTraceCoefficient mu l e
    SymmetricPoissonPencil.poisson a b = 0 ∧
      SymmetricPoissonPencil.frozen (diagonalOffset mu) a b = 0 := by
  exact PoissonShiftCoefficients.shifted_invariant_coefficients_commute (diagonalOffset mu)
    false false (PoissonShiftCommutation.classical_supertrace_homogeneous k)
    (PoissonShiftCommutation.classical_supertrace_homogeneous l)
    (fun root => FiniteSupertraceCenter.classical_hamiltonian_casimir root k)
    (fun root => FiniteSupertraceCenter.classical_hamiltonian_casimir root l)
    _ _ (fun t => classical_shift_trace t mu k) (fun t => classical_shift_trace t mu l)
    _ (member_descending _ hd) _ (member_descending _ he)

end TraceCoefficientEvaluation

#print axioms TraceCoefficientEvaluation.matrix_horner
#print axioms TraceCoefficientEvaluation.coefficients_commute
