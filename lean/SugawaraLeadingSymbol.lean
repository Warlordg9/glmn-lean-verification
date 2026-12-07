import CurrentSeriesOperators
import NegativeCurrentEvaluation
import BerezinianReduction
import MatrixPBWTheorem

/-! The leading PBW terms of the one-point evaluated trace powers.
The derivative-free coefficient is read by acting on the constant
series. The matrix recurrence records exactly where the Ore
correction loses one PBW degree. -/
namespace SugawaraLeadingSymbol

open Lean.Grind TensorPresentation CurrentSeriesOperators
open MatrixSuperalgebra (Matrix mAdd mMul add_mMul)
open BerezinianReduction (diagonal diagonal_mul_entry identity)
open MatrixPBWSpanning (MatAlgebra unit word_spans)
open PBWFiltration
open PBWGradedMultiplication (Matched matched_zero matched_add matched_scale)
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}

abbrev Index (m n : Nat) := Fin (m+n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev signed := @PBWSupercommutator.signed

def signedUnit {P : Presentation K (Root m n)} (i j : Index m n) : Algebra P :=
  signed (p j) (gen (i,j))

/-- The order convention for `E` is the manuscript's column sign. -/
def operatorMatrix {P : Presentation K (Root m n)} (mu : Index m n → K)
    (tau : Operator P) : Matrix m n (Operator P) :=
  mAdd (diagonal fun i => constant (coeff (mu i)) + tau)
    (fun i j => monomial 1 (signedUnit i j))

def matrixPower {R : Type} [Ring R] (L : Matrix m n R) : Nat → Matrix m n R
  | 0 => identity
  | k+1 => mMul L (matrixPower L k)

def matrixCoefficient {P : Presentation K (Root m n)} (mu : Index m n → K) (tau : Operator P)
    (k d : Nat) (i j : Index m n) : Algebra P :=
  noDerivative (matrixPower (operatorMatrix mu tau) k i j) d

theorem apply_zero {P : Presentation K (Root m n)} (f : Series P) (d : Nat) :
    (0 : Operator P).apply f d = 0 := by
  change (0 : Algebra P) * f d = 0
  exact Semiring.zero_mul _

private theorem apply_one {P : Presentation K (Root m n)} (f : Series P) (d : Nat) :
    (1 : Operator P).apply f d = f d := by
  change (1 : Algebra P) * f d = f d
  exact Semiring.one_mul _

private theorem noDerivative_sum {P : Presentation K (Root m n)} {A : Type}
    (xs : List A) (f : A → Operator P) (d : Nat) :
    noDerivative (xs.map f).sum d = (xs.map (fun x => noDerivative (f x) d)).sum := by
  induction xs with
  | nil => exact apply_zero vacuum d
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, noDerivative, apply_add] at ih ⊢
    rw [ih]

theorem matrixCoefficient_zero {P : Presentation K (Root m n)} (mu : Index m n → K)
    (tau : Operator P) (d : Nat) (i j : Index m n) :
    matrixCoefficient mu tau 0 d i j = if i=j ∧ d=0 then 1 else 0 := by
  unfold matrixCoefficient matrixPower identity diagonal noDerivative
  by_cases h : i = j <;> simp [h, apply_one, apply_zero, vacuum]

theorem matrixCoefficient_succ {P : Presentation K (Root m n)} (mu : Index m n → K)
    (tau : Operator P) (k d : Nat) (i j : Index m n) :
    matrixCoefficient mu tau (k+1) d i j =
      (coeff (mu i) * matrixCoefficient mu tau k d i j +
        tau.apply (fun r => matrixCoefficient mu tau k r i j) d) +
        ((List.finRange (m+n)).map (fun c =>
          if 1 ≤ d then signedUnit i c * matrixCoefficient mu tau k (d-1) c j else 0)).sum := by
  let X := matrixPower (operatorMatrix mu tau) k
  change noDerivative (mMul (operatorMatrix mu tau) X i j) d = _
  rw [operatorMatrix, add_mMul]
  change noDerivative
    (mMul (diagonal (fun c : Index m n => constant (P := P) (coeff (mu c)) + tau)) X i j +
      mMul (fun i j => monomial 1 (signedUnit i j)) X i j) d = _
  rw [diagonal_mul_entry]
  change (coeff (mu i) * noDerivative (X i j) d +
    tau.apply (noDerivative (X i j)) d) + noDerivative (mMul _ X i j) d = _
  rw [mMul, noDerivative_sum]
  rfl

/-- The coefficient of `z⁻ᵈ ∂_z⁰` in the evaluated power, before
taking the trace. -/
def quantumCoefficient (mu : Index m n → K) (k d : Nat) (i j : Index m n) :
    MatAlgebra K m n true :=
  matrixCoefficient (P := envelopingRelations m n) mu translation k d i j

/-- The coefficient of `wᵈ` in `(μ+wE)^k` in the symmetric
presentation, obtained from the same recurrence with translation zero. -/
def classicalCoefficient (mu : Index m n → K) (k d : Nat) (i j : Index m n) :
    MatAlgebra K m n false :=
  matrixCoefficient (P := symmetricRelations m n) mu 0 k d i j

private theorem combination_span (q : Bool) (d : Nat) (xs : List (K × RootWord m n))
    (hxs : ∀ t ∈ xs, t.2.val.length = d) : Span q d (combination q xs) :=
  (span_iff_combination q d _).2 ⟨xs, fun t ht => Nat.le_of_eq (hxs t ht), rfl⟩

private theorem matched_span {d : Nat} {u : MatAlgebra K m n true} {v : MatAlgebra K m n false}
    (h : Matched d u v) : Span true d u := by
  obtain ⟨xs, lengths, _, hBelow⟩ := h
  obtain ⟨ys, lengths', hys⟩ := (below_iff_combination true d _).1 hBelow
  apply (span_iff_combination true d _).2
  refine ⟨ys ++ xs, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact Nat.le_of_lt (lengths' t ht)
    · exact Nat.le_of_eq (lengths t ht)
  · rw [combination_append, hys]
    exact AddCommGroup.sub_add_cancel

private theorem matched_add_lower {d : Nat} {u r : MatAlgebra K m n true}
    {v : MatAlgebra K m n false} (h : Matched d u v) (hr : Below true d r) :
    Matched d (u+r) v := by
  obtain ⟨xs, lengths, hx, hu⟩ := h
  refine ⟨xs, lengths, hx, ?_⟩
  have eq : u+r-combination true xs = (u-combination true xs)+r := by grind
  rw [eq]
  exact below_add true d hu hr

private theorem difference_sum {R : Type} [Ring R] (a b c d : R) :
    (a-b)+(b-c)+(c-d) = a-d := by grind

variable [IsCharP K 0] in
private theorem matched_mul {d e : Nat} {u x : MatAlgebra K m n true}
    {v y : MatAlgebra K m n false} (h : Matched d u v) (h' : Matched e x y) :
    Matched (d+e) (u*x) (v*y) := by
  have hxspan := matched_span h'
  obtain ⟨xs, hxs, hv, hu⟩ := h
  obtain ⟨ys, hys, hy, hx⟩ := h'
  obtain ⟨zs, hzs, hz, hz'⟩ :=
    PBWGradedMultiplication.combination_mul_straightens_at_top d e xs ys hxs hys
  refine ⟨zs, hzs, by rw [hz, hv, hy], ?_⟩
  have lower₁ := below_mul_span true hu hxspan
  have lower₂ := span_mul_below true (combination_span true d xs hxs) hx
  have lower := below_add true (d+e) (below_add true (d+e) lower₁ lower₂) hz'
  have eq : (u-combination true xs)*x + combination true xs*(x-combination true ys) +
      (combination true xs*combination true ys-combination true zs) = u*x-combination true zs := by
    have right : (u-combination true xs)*x = u*x-combination true xs*x := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
    have left : combination true xs*(x-combination true ys) =
        combination true xs*x-combination true xs*combination true ys := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
    rw [right, left]
    exact difference_sum _ _ _ _
  rw [eq] at lower
  exact lower

private theorem matched_scalar (c : K) :
    Matched 0 (coeff c : MatAlgebra K m n true) (coeff c : MatAlgebra K m n false) := by
  let w : RootWord m n := ⟨[], List.Pairwise.nil⟩
  refine ⟨[(c,w)], by simp [w], ?_, ?_⟩
  · simp [combination, w, wordValue, PBWSpanning.wordValue, Semiring.mul_one, Semiring.add_zero]
  · have h : combination true [(c,w)] = coeff c := by
      simp [combination, w, wordValue, PBWSpanning.wordValue, Semiring.mul_one, Semiring.add_zero]
    rw [h, AddCommGroup.sub_self]
    rfl

variable [IsCharP K 0] in
private theorem matched_signed_unit (i j : Index m n) :
    Matched 1 (signedUnit (P := envelopingRelations (K := K) m n) i j)
      (signedUnit (P := symmetricRelations m n) i j) := by
  have h : Matched 1 (unit (K := K) true (i,j)) (unit false (i,j)) := by
    simpa only [Matched, List.length_cons, List.length_nil, wordValue, PBWSpanning.wordValue,
      Semiring.mul_one] using
      (PBWGradedMultiplication.word_straightens_at_top (K := K) [(i,j)])
  unfold signedUnit
  change Matched 1 (signed (p j) (unit true (i,j))) (signed (p j) (unit false (i,j)))
  cases p j with
  | false => exact h
  | true =>
    change Matched 1 (-(unit (K := K) true (i,j))) (-(unit false (i,j)))
    have h' := matched_scale (-1 : K) h
    simpa only [coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] using h'

private theorem matched_sum {A : Type} (ls : List A) (d : Nat)
    (u : A → MatAlgebra K m n true) (v : A → MatAlgebra K m n false)
    (h : ∀ a ∈ ls, Matched d (u a) (v a)) :
    Matched d (ls.map u).sum (ls.map v).sum := by
  induction ls with
  | nil => exact matched_zero d
  | cons a rest ih =>
    exact matched_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

variable [IsCharP K 0] in
/-- Each translation term has pole order one greater than its PBW
degree, so it disappears from the symbol at the indicated pole. -/
theorem matrixCoefficient_matched (mu : Index m n → K) (k d : Nat) (i j : Index m n) :
    Matched d (quantumCoefficient mu k d i j) (classicalCoefficient mu k d i j) := by
  induction k generalizing d i j with
  | zero =>
    unfold quantumCoefficient classicalCoefficient
    rw [matrixCoefficient_zero, matrixCoefficient_zero]
    by_cases h : i=j ∧ d=0
    · rw [ite_eq_left h, ite_eq_left h, h.2]
      exact matched_scalar 1
    · rw [ite_eq_right h, ite_eq_right h]
      exact matched_zero d
  | succ k ih =>
    unfold quantumCoefficient classicalCoefficient
    rw [matrixCoefficient_succ, matrixCoefficient_succ]
    simp only [apply_zero, AddCommMonoid.add_zero]
    apply matched_add
    · apply matched_add_lower
      · exact matched_scale (mu i) (ih d i j)
      · rw [apply_translation]
        cases d with
        | zero =>
          simp only [Nat.zero_sub, Semiring.natCast_zero, coeff_zero, Semiring.zero_mul]
          exact below_zero true _
        | succ d =>
          exact below_scale true (d+1) (Nat.cast d) (matched_span (ih d i j))
    · apply matched_sum
      intro c _
      by_cases h : 1 ≤ d
      · simp only [h, ite_true]
        have e : d = 1+(d-1) := by omega
        rw [e]
        change Matched (1+(d-1))
          (signedUnit (P := envelopingRelations m n) i c *
            matrixCoefficient (P := envelopingRelations m n) mu translation k (1+(d-1)-1) c j)
          (signedUnit (P := symmetricRelations m n) i c *
            matrixCoefficient (P := symmetricRelations m n) mu 0 k (1+(d-1)-1) c j)
        have eq : 1+(d-1)-1 = d-1 := by omega
        rw [eq]
        exact matched_mul (matched_signed_unit i c) (ih (d-1) c j)
      · simp only [h, ite_false]
        exact matched_zero d

/-- The supertrace coefficient after the one-point evaluation and
right normalization of the differential operator. -/
def quantumTraceCoefficient (mu : Index m n → K) (k d : Nat) : Enveloping K m n :=
  ((List.finRange (m+n)).map (fun i => signed (p i) (quantumCoefficient mu k d i i))).sum

/-- The classical coefficient of the trace of `(μ+wE)^k`. -/
def classicalTraceCoefficient (mu : Index m n → K) (k d : Nat) : Symmetric K m n :=
  ((List.finRange (m+n)).map (fun i => signed (p i) (classicalCoefficient mu k d i i))).sum

variable [IsCharP K 0] in
theorem traceCoefficient_matched (mu : Index m n → K) (k d : Nat) :
    Matched d (quantumTraceCoefficient mu k d) (classicalTraceCoefficient mu k d) := by
  apply matched_sum
  intro i _
  have h := matrixCoefficient_matched mu k d i i
  cases p i with
  | false => exact h
  | true =>
    change Matched d (-(quantumCoefficient mu k d i i)) (-(classicalCoefficient mu k d i i))
    simpa only [coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] using
      (matched_scale (-1 : K) h)

variable [IsCharP K 0] in
theorem quantumTraceCoefficient_span (mu : Index m n → K) (k d : Nat) :
    Span true d (quantumTraceCoefficient mu k d) :=
  matched_span (traceCoefficient_matched mu k d)

variable [IsCharP K 0] in
/-- The PBW symbol in `Sᵈ(g)` is the homogeneous coefficient of
`str(μ+wE)^k` of degree `d` in `w`. -/
theorem quantumTraceCoefficient_symbol (mu : Index m n → K) (k d : Nat) :
    MatrixPBWTheorem.gradedSymbol d
      (PBWGradedPieces.symbol true d
        ⟨quantumTraceCoefficient mu k d, quantumTraceCoefficient_span mu k d⟩) =
      classicalTraceCoefficient mu k d := by
  obtain ⟨xs, lengths, hs, hu⟩ := traceCoefficient_matched mu k d
  let xu : PBWGradedPieces.Bounded (K := K) (m := m) (n := n) true d :=
    ⟨quantumTraceCoefficient mu k d, quantumTraceCoefficient_span mu k d⟩
  let yu : PBWGradedPieces.Bounded (K := K) (m := m) (n := n) true d :=
    ⟨combination true xs, combination_span true d xs lengths⟩
  have eq := (PBWGradedPieces.symbol_eq_iff true d xu yu).2 hu
  change MatrixPBWTheorem.gradedSymbol d (PBWGradedPieces.symbol true d xu) = _
  rw [eq]
  have h := MatrixPBWTheorem.gradedSymbol_top d xs lengths
  change MatrixPBWTheorem.gradedSymbol d (PBWGradedPieces.symbol true d yu) = _ at h
  exact h.trans hs

namespace Source

open NegativeCurrentEvaluation (Target relations evaluateCurrent evaluateCurrent_tau evaluateCurrent_mode
  evaluateCurrent_add evaluateCurrent_neg evaluateCurrent_zero evaluateCurrent_one evaluateCurrent_mul)

private abbrev A (K : Type) [Field K] (m n : Nat) := NegativeCurrentEvaluation.Source K m n

/-- The source matrix `τ+E[-1]`, before the one-point evaluation. -/
def currentMatrix : Matrix m n (A K m n) :=
  mAdd (diagonal fun _ => gen (S := relations K m n) none)
    (fun i j => signed (p j) (gen (some ((i,j),0))))

theorem evaluate_current_matrix (mu : Index m n → K) (i j : Index m n) :
    evaluateCurrent mu (currentMatrix i j) = operatorMatrix mu translation i j := by
  unfold currentMatrix operatorMatrix mAdd diagonal
  rw [evaluateCurrent_add]
  by_cases h : i = j
  · subst j
    simp only [ite_true, evaluateCurrent_tau]
    cases hi : p i
    · simp [signedUnit, PBWSupercommutator.signed, hi, evaluateCurrent_mode,
        NegativeCurrentEvaluation.shiftConstant]
      grind
    · simp [signedUnit, PBWSupercommutator.signed, hi, evaluateCurrent_neg, evaluateCurrent_mode,
        NegativeCurrentEvaluation.shiftConstant, AddCommGroup.neg_add, coeff_neg, monomial_neg,
        AddCommGroup.neg_neg]
      grind
  · simp only [h, ite_false, evaluateCurrent_zero, AddCommMonoid.zero_add]
    cases hj : p j
    · simp [signedUnit, PBWSupercommutator.signed, hj, h, evaluateCurrent_mode,
        NegativeCurrentEvaluation.shiftConstant, Semiring.add_zero, coeff_zero, monomial_zero]
    · simp [signedUnit, PBWSupercommutator.signed, hj, h, evaluateCurrent_neg, evaluateCurrent_mode,
        NegativeCurrentEvaluation.shiftConstant, Semiring.add_zero, coeff_zero, monomial_zero, monomial_neg]

private theorem evaluate_current_sum {X : Type} (ls : List X) (mu : Index m n → K) (f : X → A K m n) :
    evaluateCurrent mu (ls.map f).sum = (ls.map (fun x => evaluateCurrent mu (f x))).sum := by
  induction ls with
  | nil => exact evaluateCurrent_zero mu
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, evaluateCurrent_add, ih]

theorem evaluate_current_matrix_power (mu : Index m n → K) (k : Nat) (i j : Index m n) :
    evaluateCurrent mu (matrixPower currentMatrix k i j) =
      matrixPower (operatorMatrix mu translation) k i j := by
  induction k generalizing i j with
  | zero =>
    simp only [matrixPower, identity, diagonal]
    split <;> first | exact evaluateCurrent_one mu | exact evaluateCurrent_zero mu
  | succ k ih =>
    simp only [matrixPower, mMul, evaluate_current_sum, evaluateCurrent_mul,
      evaluate_current_matrix, ih]

/-- The algebra element whose right-normal coefficients are the
Segal–Sugawara candidates, written in the column-sign convention. -/
def currentSupertrace (k : Nat) : A K m n :=
  ((List.finRange (m+n)).map (fun i => signed (p i) (matrixPower currentMatrix k i i))).sum

theorem quantumTraceCoefficient_evaluation (mu : Index m n → K) (k d : Nat) :
    noDerivative (evaluateCurrent mu (currentSupertrace k)) d = quantumTraceCoefficient mu k d := by
  unfold currentSupertrace quantumTraceCoefficient
  rw [evaluate_current_sum, noDerivative_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases p i <;>
    simp [PBWSupercommutator.signed, evaluateCurrent_neg, evaluate_current_matrix_power,
      noDerivative, quantumCoefficient, matrixCoefficient] <;> rfl

end Source

end SugawaraLeadingSymbol

#print axioms SugawaraLeadingSymbol.matrixCoefficient_succ

#print axioms SugawaraLeadingSymbol.matrixCoefficient_matched

#print axioms SugawaraLeadingSymbol.quantumTraceCoefficient_symbol
#print axioms SugawaraLeadingSymbol.Source.quantumTraceCoefficient_evaluation
