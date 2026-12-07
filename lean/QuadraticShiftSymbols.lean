import EnvelopingDifferentials
import MatrixPBWTheorem

/-! Concrete diagonal direction and quadratic shift Hamiltonians in the
 two matrix presentations, using the product order of the manuscript. -/
namespace QuadraticShiftSymbols

open Lean.Grind TensorPresentation MatrixPBWSpanning
open EnvelopingDifferentials (coordinate coordinate_degree_lower Stage delta append_correction)
open SuperTensorTrace (summation)

variable {K : Type} [Field K] {m n : Nat}

abbrev Index (m n : Nat) := Fin (m+n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev s (i : Index m n) : K := QuantumDefect.signed (p i) 1

/-- The diagonal direction from the weighted partial supertrace. -/
def directional (mu : Index m n → K) (x : Enveloping K m n) : Enveloping K m n :=
  summation (List.finRange (m+n)) (fun i =>
    coeff (QuantumDefect.signed (p i) (mu i)) * coordinate (i,i) x)

private theorem rootSign_diag (i : Index m n) : EnvelopingDifferentials.rootSign (i,i) = false := by
  change (p i && !p i) = false
  cases p i <;> rfl

/-- Because the dual sign is trivial on a diagonal coordinate, this formula
is exactly the manuscript's `str₀(μ₀ Δ)` without a basis convention change. -/
theorem directional_eq_trace (mu : Index m n → K) (x : Enveloping K m n) :
    directional mu x = SuperTensorTrace.weightedTrace (fun i => coeff (mu i)) (delta x) := by
  unfold directional SuperTensorTrace.weightedTrace summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold coordinate
  rw [rootSign_diag]
  change coeff (QuantumDefect.signed (p i) (mu i)) * delta x i i =
    QuantumDefect.signed (p i) (coeff (mu i) * delta x i i)
  cases p i <;>
    simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte, coeff_neg, Ring.neg_mul]

private theorem stage_sum (q : Bool) (d : Nat) (js : List (Index m n)) (c : Index m n → K)
    (f : Index m n → MatAlgebra K m n q)
    (h : ∀ j ∈ js, PBWFiltration.Span q d (f j)) :
    PBWFiltration.Span q d (summation js (fun j => coeff (c j) * f j)) := by
  induction js with
  | nil => exact .zero
  | cons j js ih =>
    exact .add (.smul ⟨_,rfl⟩ (h j (by simp))) (ih fun k hk => h k (by simp [hk]))

variable [IsCharP K 0] in
/-- The actual directional quasiderivative lowers the enveloping filtration. -/
theorem directional_degree_lower (mu : Index m n → K) {d : Nat}
    {x : Enveloping K m n} (hx : Stage K m n d x) : Stage K m n (d-1) (directional mu x) := by
  exact stage_sum true (d-1) _ _ _ (fun j _ => coordinate_degree_lower (j,j) hx)

/-- Indices in the quadratic shift sums, excluding the fixed diagonal index. -/
def offDiagonal (i : Index m n) : List (Index m n) :=
  (List.finRange (m+n)).filter (fun j => decide (j ≠ i))

private def qCoeff (mu : Index m n → K) (i j : Index m n) : K := (s i * s j) / (mu i - mu j)
private def cCoeff (mu : Index m n → K) (i j : Index m n) : K := s j / (mu i - mu j)

private def pairTerm (q : Bool) (i j : Index m n) : MatAlgebra K m n q :=
  unit q (i,j) * unit q (j,i)

private def weightedPairs (q : Bool) (data : Index m n → K) (i : Index m n) (js : List (Index m n)) :
    MatAlgebra K m n q := summation js (fun j => coeff (data j) * pairTerm q i j)

/-- The ordered quadratic operator `Tᵢ`, with the two parity signs. -/
def T (mu : Index m n → K) (i : Index m n) : Enveloping K m n :=
  weightedPairs true (qCoeff mu i) i (offDiagonal i)

/-- The classical quadratic `Gᵢ`, with the sign on the column index. -/
def G (mu : Index m n → K) (i : Index m n) : Symmetric K m n :=
  weightedPairs false (cCoeff mu i) i (offDiagonal i)

variable [IsCharP K 0] in
private theorem pairs_stage (q : Bool) (data : Index m n → K) (i : Index m n) (js : List (Index m n)) :
    PBWFiltration.Span q 2 (weightedPairs q data i js) := by
  apply stage_sum
  intro j _
  have h := MatrixPBWSpanning.word_spans (K := K) q [(i,j),(j,i)] 2 (Nat.le_refl _)
  simpa only [PBWSpanning.wordValue, Semiring.mul_one, pairTerm] using h

variable [IsCharP K 0] in
theorem T_degree (mu : Index m n → K) (i : Index m n) : Stage K m n 2 (T mu i) :=
  pairs_stage true _ _ _

variable [IsCharP K 0] in
theorem G_degree (mu : Index m n → K) (i : Index m n) : PBWFiltration.Span false 2 (G mu i) :=
  pairs_stage false _ _ _

private theorem same_degree_add {u u' : MatAlgebra K m n true} {v v' : MatAlgebra K m n false}
    (h : PBWGradedMultiplication.Matched 2 u v) (h' : PBWGradedMultiplication.Matched 2 u' v') :
    PBWGradedMultiplication.Matched 2 (u+u') (v+v') := by
  obtain ⟨xs, lengths, hx, hu⟩ := h
  obtain ⟨ys, lengths', hy, hu'⟩ := h'
  refine ⟨xs++ys, fun t ht => (List.mem_append.1 ht).elim (lengths t) (lengths' t), ?_, ?_⟩
  · rw [PBWFiltration.combination_append, hx, hy]
  · rw [PBWFiltration.combination_append]
    have eq : u+u' - (PBWFiltration.combination true xs + PBWFiltration.combination true ys) =
        (u - PBWFiltration.combination true xs) + (u' - PBWFiltration.combination true ys) := by grind
    rw [eq]
    exact PBWFiltration.below_add true 2 hu hu'

private theorem same_degree_scalar (c : K) {u : MatAlgebra K m n true} {v : MatAlgebra K m n false}
    (h : PBWGradedMultiplication.Matched 2 u v) :
    PBWGradedMultiplication.Matched 2 (coeff c * u) (coeff c * v) := by
  obtain ⟨xs, lengths, hv, hu⟩ := h
  refine ⟨xs.map (fun x => (c*x.1,x.2)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hit, rfl⟩ := List.mem_map.1 ht
    exact lengths x hit
  · rw [PBWFiltration.combination_scale, hv]
  · rw [PBWFiltration.combination_scale]
    have eq : coeff c*u - coeff c*PBWFiltration.combination true xs =
        coeff c*(u - PBWFiltration.combination true xs) := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
    rw [eq]
    exact PBWFiltration.below_scale true 2 c hu

variable [IsCharP K 0] in
private theorem matched_weightedPairs (c : Index m n → K) (i : Index m n)
    (js : List (Index m n)) :
    PBWGradedMultiplication.Matched 2 (weightedPairs true c i js) (weightedPairs false c i js) := by
  induction js with
  | nil =>
    refine ⟨[], by simp, rfl, ?_⟩
    change PBWFiltration.Below true 2 ((0 : MatAlgebra K m n true) - 0)
    rw [AddCommGroup.sub_self]
    exact PBWFiltration.below_zero true 2
  | cons j js ih =>
    have hw := PBWGradedMultiplication.word_straightens_at_top (K := K) [(i,j),(j,i)]
    have h : PBWGradedMultiplication.Matched 2 (pairTerm (K := K) true i j) (pairTerm false i j) := by
      simpa only [PBWGradedMultiplication.Matched, PBWFiltration.wordValue, List.length_cons,
        List.length_nil, PBWSpanning.wordValue, Semiring.mul_one, pairTerm] using hw
    exact same_degree_add (same_degree_scalar (c j) h) ih

private theorem weightedPairs_scale (q : Bool) (a : K) (c : Index m n → K) (i : Index m n)
    (js : List (Index m n)) :
    weightedPairs q (fun j => a*c j) i js = coeff a * weightedPairs q c i js := by
  induction js with
  | nil => exact (Semiring.mul_zero _).symm
  | cons j js ih =>
    change coeff (a*c j)*pairTerm q i j + weightedPairs q (fun j => a*c j) i js =
      coeff a * (coeff (c j)*pairTerm q i j + weightedPairs q c i js)
    rw [ih, coeff_mul, Semiring.left_distrib, Semiring.mul_assoc]

private theorem qCoeff_eq_scale (mu : Index m n → K) (i j : Index m n) :
    qCoeff mu i j = s i * cCoeff mu i j := by
  simp only [qCoeff, cCoeff, Field.div_eq_mul_inv, Semiring.mul_assoc]

variable [IsCharP K 0] in
/-- The order-two expression of `Tᵢ` matches `sᵢ Gᵢ` via the actual
straightening map, with a possible enveloping correction in stage one. -/
theorem T_symbol_matches (mu : Index m n → K) (i : Index m n) :
    PBWGradedMultiplication.Matched 2 (T mu i) (coeff (s i) * G mu i) := by
  have h := matched_weightedPairs (qCoeff mu i) i (offDiagonal i)
  change PBWGradedMultiplication.Matched 2 (T mu i) (weightedPairs false (qCoeff mu i) i (offDiagonal i)) at h
  have coefficientEq : qCoeff mu i = fun j => s i * cCoeff mu i j := funext (qCoeff_eq_scale mu i)
  rw [coefficientEq, weightedPairs_scale] at h
  exact h

variable [IsCharP K 0] in
private theorem signed_G_degree (mu : Index m n → K) (i : Index m n) :
    PBWFiltration.Span false 2 (coeff (s i) * G mu i) := .smul ⟨_,rfl⟩ (G_degree mu i)

variable [IsCharP K 0] in
/-- Equality of the concrete degree-two quotient classes under the common
ordered-word presentation of quantum and classical homogeneous symbols. -/
theorem T_symbol_paired (mu : Index m n → K) (i : Index m n) :
    PBWGradedComparison.Paired 2
      (PBWGradedPieces.symbol true 2 ⟨T mu i, T_degree mu i⟩)
      (PBWGradedPieces.symbol false 2 ⟨coeff (s i) * G mu i, signed_G_degree mu i⟩) := by
  obtain ⟨xs, len, classicalValue, lower⟩ := T_symbol_matches mu i
  refine ⟨xs, len, ?_, ?_⟩
  · symm
    apply (PBWGradedPieces.symbol_eq_iff _ _ _ _).2
    exact lower
  · apply congrArg (PBWGradedPieces.symbol false 2)
    exact Subtype.ext classicalValue

variable [IsCharP K 0] in
/-- The actual, unconditional PBW map sends `σ₂(Tᵢ)` to `sᵢ Gᵢ`. -/
theorem T_gradedSymbol (mu : Index m n → K) (i : Index m n) :
    MatrixPBWTheorem.gradedSymbol 2
      (PBWGradedPieces.symbol true 2 ⟨T mu i, T_degree mu i⟩) = coeff (s i) * G mu i := by
  obtain ⟨xs, len, classicalValue, lower⟩ := T_symbol_matches mu i
  have h : PBWGradedPieces.symbol true 2 ⟨T mu i, T_degree mu i⟩ =
      PBWGradedComparison.top true 2 xs len := (PBWGradedPieces.symbol_eq_iff _ _ _ _).2 lower
  rw [h, MatrixPBWTheorem.gradedSymbol_top]
  exact classicalValue

private theorem scalarSigned (q : Bool) (x : K) :
    coeff (S := envelopingRelations (K := K) m n) (QuantumDefect.signed q x) =
      QuantumDefect.signed q (coeff x) := by
  cases q <;> simp only [QuantumDefect.signed, Bool.false_eq_true, ↓reduceIte, coeff_neg]

private theorem signs_product {R : Type} [Ring R] (p q : Bool) (x y : R) :
    QuantumDefect.signed p x * QuantumDefect.signed q y = QuantumDefect.signed (xor p q) (x*y) := by
  rw [← SuperTensorTrace.sign_product, SuperTensorTrace.sign_composition]

/-- The diagonal entry of the derivative of an ordered opposite-root
product is purely scalar, supported on the second diagonal index. -/
theorem diagonal_coordinate_pair (a i j : Index m n) (off : i ≠ j) :
    coordinate (a,a) (EnvelopingDifferentials.E (i,j) * EnvelopingDifferentials.E (j,i) : Enveloping K m n) =
      if a=j then coeff (-(s i * s j)) else 0 := by
  rw [EnvelopingDifferentials.coordinate_mul_gen, EnvelopingDifferentials.coordinate_E,
    EnvelopingDifferentials.correction_eq_coordinate]
  have neq₁ : (a,a) ≠ (i,j) := fun h => off ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
  have neq₂ : (a,a) ≠ (j,i) := fun h => off ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h))
  have hzero (x : Enveloping K m n) : (0 : Enveloping K m n)-x = -x := by grind
  simp only [neq₁, neq₂, ite_false, Semiring.zero_mul, AddCommMonoid.zero_add, hzero]
  by_cases hit : a = j
  · subst a
    simp only [eq_self, EnvelopingDifferentials.coordinate_E, rootSign_diag]
    change -QuantumDefect.signed (EnvelopingDifferentials.rootSign (j,i))
      (QuantumDefect.signed (EnvelopingDifferentials.rootSign (i,j))
        (EnvelopingParity.parityPower (rootParity (j,i)) (1 : Enveloping K m n))) = _
    have power_one (t : Bool) : EnvelopingParity.parityPower t (1 : Enveloping K m n) = 1 := by cases t <;> rfl
    rw [power_one, SuperTensorTrace.sign_composition]
    change -QuantumDefect.signed (xor (QuantumDefect.dualParity (p j) (p i))
      (QuantumDefect.dualParity (p i) (p j))) (1 : Enveloping K m n) = _
    rw [QuantumDefect.dualParity_xor, Bool.xor_comm (p j) (p i), coeff_neg,
      signs_product, Semiring.mul_one, scalarSigned, coeff_one]
    simp only [ite_true]
  · simp only [hit, ite_false, AddCommGroup.neg_zero]

private theorem summation_add {I : Type} {R : Type} [Ring R] (xs : List I) (f g : I → R) :
    summation xs (fun x => f x + g x) = summation xs f + summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    change (f x + g x) + summation xs (fun v => f v + g v) =
      (f x + summation xs f)+(g x+summation xs g)
    rw [ih]
    grind

private theorem summation_mul {I : Type} {R : Type} [Ring R] (xs : List I) (c : R) (f : I → R) :
    summation xs (fun x => c * f x) = c * summation xs f := by
  induction xs with
  | nil => exact (Semiring.mul_zero _).symm
  | cons x xs ih =>
    change c*f x + summation xs (fun v => c*f v) = c*(f x+summation xs f)
    rw [ih, Semiring.left_distrib]

theorem directional_add (mu : Index m n → K) (x y : Enveloping K m n) :
    directional mu (x+y) = directional mu x + directional mu y := by
  simp only [directional, EnvelopingDifferentials.coordinate_add, Semiring.left_distrib, summation_add]

theorem directional_coeff_mul (mu : Index m n → K) (c : K) (x : Enveloping K m n) :
    directional mu (coeff c * x) = coeff c * directional mu x := by
  unfold directional
  rw [← summation_mul]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [EnvelopingDifferentials.coordinate_coeff_mul, ← Semiring.mul_assoc,
    coeff_central _ (QuantumDefect.signed (p i) (mu i)), Semiring.mul_assoc]

private theorem scalarSum (js : List (Index m n)) (f : Index m n → Enveloping K m n)
    (hf : ∀ i ∈ js, ∃ c : K, f i = coeff c) : ∃ c : K, summation js f = coeff c := by
  induction js with
  | nil => exact ⟨0,rfl⟩
  | cons j js ih =>
    obtain ⟨a, ha⟩ := hf j (by simp)
    obtain ⟨b, hb⟩ := ih (fun i hi => hf i (by simp [hi]))
    refine ⟨a+b, ?_⟩
    change f j + summation js f = coeff (a+b)
    rw [ha, hb, coeff_add]

private theorem directional_opp_scalar (mu : Index m n → K) (i j : Index m n) (h : i ≠ j) :
    ∃ c : K, directional mu (pairTerm true i j) = coeff c := by
  apply scalarSum
  intro a _
  change ∃ c : K, coeff (QuantumDefect.signed (p a) (mu a)) *
    coordinate (a,a) (EnvelopingDifferentials.E (i,j) * EnvelopingDifferentials.E (j,i)) = coeff c
  rw [diagonal_coordinate_pair _ _ _ h]
  split
  · exact ⟨_, (coeff_mul _ _ _).symm⟩
  · exact ⟨0, Semiring.mul_zero _⟩

private theorem directional_weighted_opp_scalar (mu data : Index m n → K) (i : Index m n)
    (js : List (Index m n)) (h : ∀ j ∈ js, i ≠ j) :
    ∃ c : K, directional mu (weightedPairs true data i js) = coeff c := by
  induction js with
  | nil =>
    refine ⟨0, ?_⟩
    change directional mu (coeff 0) = coeff 0
    unfold directional summation
    simp only [EnvelopingDifferentials.coordinate_coeff, Semiring.mul_zero]
    generalize List.finRange (m+n) = l
    induction l with
    | nil => rfl
    | cons j l ih => simpa only [List.map_cons, List.sum_cons, AddCommMonoid.zero_add] using ih
  | cons j js ih =>
    have h₀ := directional_opp_scalar mu i j (h j (by simp))
    obtain ⟨a, ha⟩ := h₀
    obtain ⟨b, hb⟩ := ih (fun k hk => h k (by simp [hk]))
    refine ⟨data j*a+b, ?_⟩
    let term : Enveloping K m n := pairTerm true i j
    let rest : Enveloping K m n := weightedPairs true data i js
    change directional mu (coeff (S := envelopingRelations (K := K) m n) (data j) * term + rest) = _
    rw [directional_add, directional_coeff_mul]
    change directional mu term = coeff a at ha
    change directional mu rest = coeff b at hb
    rw [ha, hb, coeff_add, coeff_mul]

/-- The first directional derivative of a quadratic shift Hamiltonian is scalar. -/
theorem directional_T_scalar (mu : Index m n → K) (i : Index m n) :
    ∃ c : K, directional mu (T mu i) = coeff c := by
  apply directional_weighted_opp_scalar
  intro j hj opposite
  have h := (List.mem_filter.mp hj).2
  exact (_root_.of_decide_eq_true h) opposite.symm

end QuadraticShiftSymbols

#print axioms QuadraticShiftSymbols.directional_eq_trace
#print axioms QuadraticShiftSymbols.directional_degree_lower
#print axioms QuadraticShiftSymbols.T_degree
#print axioms QuadraticShiftSymbols.G_degree
#print axioms QuadraticShiftSymbols.T_symbol_matches
#print axioms QuadraticShiftSymbols.T_symbol_paired
#print axioms QuadraticShiftSymbols.T_gradedSymbol
#print axioms QuadraticShiftSymbols.diagonal_coordinate_pair
#print axioms QuadraticShiftSymbols.directional_T_scalar
