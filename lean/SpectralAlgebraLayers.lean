import SpectralAlgebraIdeal
import SpectralLeadingSyzygy

/-! Prefix-product spanning and independence over a commutative
scalar algebra. Only images of nonzero scalar differences are inverted. -/
namespace SpectralAlgebraLayers

open Lean.Grind
open RectangleCoordinateAlgebra (CoefficientMap)
open BivariateDehomogenization (evaluate)
open SpectralCoefficients (characteristic)
open SpectralScalarCoefficients
open SpectralLeadingSyzygy (PrefixTerm)

variable {K R : Type} [Field K] [CommRing R] (φ : CoefficientMap K R)

def evaluateTerm (p q : List K) (x : R) (b : PrefixTerm R) : R :=
  b.coefficient * characteristicOver φ (p.take b.leftCount) x *
    characteristicOver φ (q.take b.rightCount) x

def evaluatePrefixSum (p q : List K) (x : R) (terms : List (PrefixTerm R)) : R :=
  (terms.map (evaluateTerm φ p q x)).sum

private theorem prefix_sum_shift (a : K) (p q : List K) (x : R)
    (terms : List (PrefixTerm R)) :
    evaluatePrefixSum φ (a :: p) q x
      (terms.map fun b => {b with leftCount := b.leftCount+1}) =
      (x-φ.run a) * evaluatePrefixSum φ p q x terms := by
  induction terms with
  | nil => simp [evaluatePrefixSum, Semiring.mul_zero]
  | cons b terms ih =>
    have head : evaluateTerm φ (a :: p) q x {b with leftCount := b.leftCount+1} =
        (x-φ.run a) * evaluateTerm φ p q x b := by
      unfold evaluateTerm
      change b.coefficient * ((x-φ.run a) * characteristicOver φ (p.take b.leftCount) x) *
          characteristicOver φ (q.take b.rightCount) x =
        (x-φ.run a) * (b.coefficient * characteristicOver φ (p.take b.leftCount) x *
          characteristicOver φ (q.take b.rightCount) x)
      grind only
    change evaluateTerm φ (a :: p) q x {b with leftCount := b.leftCount+1} +
      evaluatePrefixSum φ (a :: p) q x
        (terms.map fun u => {u with leftCount := u.leftCount+1}) =
      (x-φ.run a) * (evaluateTerm φ p q x b + evaluatePrefixSum φ p q x terms)
    rw [head, ih, Semiring.left_distrib]

private theorem add_coefficients_length (f g : List R) :
    (addCoefficients f g).length ≤ max f.length g.length := by
  induction f generalizing g with
  | nil => simp [addCoefficients]
  | cons a f ih =>
    cases g with
    | nil => simp [addCoefficients]
    | cons b g =>
      simp only [addCoefficients, List.length_cons]
      have h := ih g
      omega

private theorem linear_product_length (a : R) (f : List R) :
    (multiplyLinear a f).length ≤ f.length+1 := by
  have eq := add_coefficients_length (0 :: f) (f.map (-a * ·))
  simp only [List.length_cons, List.length_map] at eq
  unfold multiplyLinear
  omega

private theorem characteristic_product_length (roots : List K) (f : List R) :
    (multiplyCharacteristic φ roots f).length ≤ roots.length + f.length := by
  induction roots with
  | nil => simp [multiplyCharacteristic]
  | cons a roots ih =>
    simp only [multiplyCharacteristic, List.length_cons]
    have bound := linear_product_length (φ.run a) (multiplyCharacteristic φ roots f)
    omega

private def linearProductNonempty (a : R) (f : List R) : List R :=
  match f with
  | [] => []
  | b :: g => multiplyLinear a (b :: g)

private theorem evaluate_linear_nonempty (a x : R) (f : List R) :
    evaluate x (linearProductNonempty a f) = (x-a) * evaluate x f := by
  cases f <;> simp [linearProductNonempty, evaluate, evaluate_multiply_linear, Semiring.mul_zero]

omit [Field K] in
private theorem linear_nonempty_bounded (a : R) {f : List R} {q : List K} {d : Nat}
    (h : f.length ≤ d+1-q.length) :
    (linearProductNonempty a f).length ≤ d+2-q.length := by
  cases f with
  | nil => exact Nat.zero_le _
  | cons b f =>
    have bound := linear_product_length a (b :: f)
    simp only [linearProductNonempty, List.length_cons] at h bound ⊢
    omega

/-- At each homogeneous degree, the two ordered lists of slopes give
the prefix-product spanning family for the homogeneous intersection.
The multipliers of the two equations satisfy the actual homogeneous
degree bounds, including the cases in which either multiplier must
vanish. -/
theorem homogeneous_prefix_span (p q : List K)
    (disjoint : ∀ a ∈ p, a ∉ q) (degree : Nat) (f : List R)
    (bound : f.length ≤ degree+1) :
    ∃ (terms : List (PrefixTerm R)) (pMultiplier qMultiplier : List R),
      pMultiplier.length ≤ degree+1-p.length ∧ qMultiplier.length ≤ degree+1-q.length ∧
      (∀ b ∈ terms, b.leftCount < p.length ∧ b.rightCount < q.length ∧
        b.leftCount+b.rightCount=degree) ∧
      ∀ x, evaluate x f = evaluatePrefixSum φ p q x terms +
        characteristicOver φ p x * evaluate x pMultiplier +
        characteristicOver φ q x * evaluate x qMultiplier := by
  induction p generalizing degree f with
  | nil =>
    refine ⟨[], f, [], ?_, Nat.zero_le _, by simp, ?_⟩
    · simpa only [List.length_nil, Nat.sub_zero] using bound
    · intro x
      simp [evaluatePrefixSum, evaluate, characteristicOver, Semiring.mul_zero, Semiring.one_mul,
        AddCommMonoid.zero_add, AddCommMonoid.add_zero]
  | cons a p ih =>
    by_cases qEmpty : q = []
    · subst q
      refine ⟨[], [], f, Nat.zero_le _, ?_, by simp, ?_⟩
      · simpa only [List.length_nil, Nat.sub_zero] using bound
      · intro x
        simp [evaluatePrefixSum, evaluate, characteristicOver, Semiring.mul_zero, Semiring.one_mul,
          AddCommMonoid.zero_add]
    have qPositive : 0 < q.length := by
      cases q <;> simp_all
    have aOutside : a ∉ q := disjoint a (by simp)
    have disjointTail : ∀ b ∈ p, b ∉ q := fun b hb => disjoint b (List.mem_cons_of_mem _ hb)
    cases degree with
    | zero =>
      have constEval (x : R) : evaluate x f = evaluate (φ.run a) f := by
        cases f with
        | nil => rfl
        | cons h t =>
          have len : t.length = 0 := by
            simp only [List.length_cons, Nat.zero_add] at bound
            omega
          have empty : t = [] := List.eq_nil_of_length_eq_zero len
          subst t
          simp [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero]
      refine ⟨[⟨0, 0, evaluate (φ.run a) f⟩], [], [], Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
      · intro t ht
        have eq : t = ⟨0, 0, evaluate (φ.run a) f⟩ := List.mem_singleton.mp ht
        subst t
        exact ⟨by simp, qPositive, rfl⟩
      · intro x
        rw [constEval]
        simp [evaluatePrefixSum, evaluateTerm, evaluate, characteristicOver, Semiring.mul_zero,
          Semiring.mul_one, AddCommMonoid.add_zero]
    | succ d =>
      let j := min (d+1) q.length
      let qPrefix := q.take j
      have jBound : j ≤ q.length := Nat.min_le_right _ _
      have jDegree : j ≤ d+1 := Nat.min_le_left _ _
      have prefixLength : qPrefix.length = j := by
        simp [qPrefix, Nat.min_eq_left jBound]
      have prefixOutside : a ∉ qPrefix := fun h =>
        aOutside (List.mem_of_mem_take h)
      have nonzero : characteristic qPrefix a ≠ 0 := fun h =>
        prefixOutside ((characteristic_root_iff qPrefix a).mp h)
      let c := evaluate (φ.run a) f * φ.run ((characteristic qPrefix a)⁻¹)
      let adjustment := multiplyCharacteristic φ qPrefix [c]
      let residual := addCoefficients f (adjustment.map ((-1 : R) * ·))
      let quotient := divideLinear (φ.run a) residual
      have adjustmentEval (x : R) :
          evaluate x adjustment = c * characteristicOver φ qPrefix x := by
        unfold adjustment
        rw [evaluate_multiply_characteristic]
        simp only [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero]
        exact CommSemiring.mul_comm _ _
      have residualEval (x : R) :
          evaluate x residual = evaluate x f - c * characteristicOver φ qPrefix x := by
        unfold residual
        rw [evaluate_add, evaluate_scale, adjustmentEval]
        grind only
      have remainder : evaluate (φ.run a) residual = 0 := by
        rw [residualEval, characteristic_at_scalar]
        have inv : φ.run ((characteristic qPrefix a)⁻¹)*φ.run (characteristic qPrefix a)=1 := by
          rw [← φ.mul,CommSemiring.mul_comm,Field.mul_inv_cancel nonzero,φ.one]
        unfold c
        rw [Semiring.mul_assoc,inv,Semiring.mul_one,AddCommGroup.sub_self]
      have quotientBound : quotient.length ≤ d+1 := by
        have h₁ := characteristic_product_length φ qPrefix [c]
        have h₂ := add_coefficients_length f (adjustment.map ((-1 : R) * ·))
        simp only [List.length_cons, List.length_nil] at h₁
        simp only [List.length_map] at h₂
        change adjustment.length ≤ _ at h₁
        change residual.length ≤ _ at h₂
        change (divideLinear (φ.run a) residual).length ≤ _
        rw [divide_length]
        omega
      obtain ⟨terms, pM, qM, pBound, qBound, termBound, eq⟩ :=
        ih disjointTail d quotient quotientBound
      let shifted := terms.map (fun b => {b with leftCount := b.leftCount+1})
      let qNext := linearProductNonempty (φ.run a) qM
      have qNextBound : qNext.length ≤ d+2-q.length :=
        linear_nonempty_bounded (φ.run a) qBound
      have pNextBound : pM.length ≤ (d+1)+1-(a::p).length := by
        simp only [List.length_cons]
        omega
      have shiftedBound (b : PrefixTerm R) (hb : b ∈ shifted) :
          b.leftCount < (a::p).length ∧ b.rightCount < q.length ∧
            b.leftCount+b.rightCount=d+1 := by
        change b ∈ terms.map (fun t => {t with leftCount := t.leftCount+1}) at hb
        obtain ⟨t, ht, eq⟩ := List.mem_map.mp hb
        subst b
        obtain ⟨l, r, sum⟩ := termBound t ht
        simp only [List.length_cons]
        exact ⟨by omega, r, by omega⟩
      have assembled (x : R) :
          evaluate x f = c * characteristicOver φ qPrefix x +
            evaluatePrefixSum φ (a::p) q x shifted +
            characteristicOver φ (a::p) x * evaluate x pM +
            characteristicOver φ q x * evaluate x qNext := by
        have rEq := evaluate_divideLinear residual x (φ.run a)
        rw [residualEval, remainder, AddCommMonoid.zero_add] at rEq
        change evaluate x f - c * characteristicOver φ qPrefix x = (x-φ.run a) * evaluate x quotient at rEq
        rw [eq x] at rEq
        rw [prefix_sum_shift, evaluate_linear_nonempty]
        change evaluate x f = c * characteristicOver φ qPrefix x +
          (x-φ.run a) * evaluatePrefixSum φ p q x terms +
          ((x-φ.run a) * characteristicOver φ p x) * evaluate x pM +
          characteristicOver φ q x * ((x-φ.run a) * evaluate x qM)
        grind only
      by_cases small : d+1 < q.length
      · have jEq : j = d+1 := Nat.min_eq_left (by omega)
        let first : PrefixTerm R := ⟨0, j, c⟩
        refine ⟨first :: shifted, pM, qNext, pNextBound, qNextBound, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨by simp [first], by simpa [first, jEq] using small,
              by simp [first, jEq]⟩
          · exact shiftedBound b hb
        · intro x
          have head : evaluateTerm φ (a::p) q x first = c * characteristicOver φ qPrefix x := by
            simp [evaluateTerm, first, qPrefix, characteristicOver, Semiring.mul_one]
          change evaluate x f =
            (evaluateTerm φ (a::p) q x first + evaluatePrefixSum φ (a::p) q x shifted) +
              characteristicOver φ (a::p) x * evaluate x pM + characteristicOver φ q x * evaluate x qNext
          rw [head]
          exact assembled x
      · have full : qPrefix = q := by
          unfold qPrefix
          have jEq : j = q.length := Nat.min_eq_right (by omega)
          simp [jEq]
        let qFinal := addCoefficients [c] qNext
        have qFinalBound : qFinal.length ≤ d+2-q.length := by
          have len := add_coefficients_length [c] qNext
          change qFinal.length ≤ _ at len
          simp only [List.length_cons, List.length_nil] at len
          omega
        refine ⟨shifted, pM, qFinal, pNextBound, qFinalBound, shiftedBound, ?_⟩
        intro x
        have eq := assembled x
        rw [full] at eq
        unfold qFinal
        rw [evaluate_add]
        simp only [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero]
        grind only


private theorem positive_prefix_sum_vanishes (a : K) (p q : List K)
    (terms : List (PrefixTerm R))
    (positive : ∀ b ∈ terms, 0 < b.leftCount) :
    evaluatePrefixSum φ (a::p) q (φ.run a) terms = 0 := by
  induction terms with
  | nil => rfl
  | cons b terms ih =>
    have head : evaluateTerm φ (a::p) q (φ.run a) b = 0 := by
      have h := positive b List.mem_cons_self
      have hc : characteristicOver φ ((a::p).take b.leftCount) (φ.run a) = 0 := by
        rw [characteristic_at_scalar]
        have root : a ∈ (a::p).take b.leftCount := by
          cases k : b.leftCount with
          | zero => omega
          | succ k => simp
        rw [(characteristic_root_iff _ _).mpr root,φ.zero]
      simp only [evaluateTerm, hc, Semiring.mul_zero, Semiring.zero_mul]
    change evaluateTerm φ (a::p) q (φ.run a) b + evaluatePrefixSum φ (a::p) q (φ.run a) terms = 0
    rw [head, ih (fun b hb => positive b (List.mem_cons_of_mem _ hb)),
      AddCommMonoid.zero_add]

private def prefixPolynomial (p q : List K) : List (PrefixTerm R) → List R
  | [] => []
  | b :: terms =>
    addCoefficients (multiplyCharacteristic φ (p.take b.leftCount)
      (multiplyCharacteristic φ (q.take b.rightCount) [b.coefficient]))
      (prefixPolynomial p q terms)

private theorem evaluate_prefixPolynomial (p q : List K) (x : R)
    (terms : List (PrefixTerm R)) :
    evaluate x (prefixPolynomial φ p q terms) = evaluatePrefixSum φ p q x terms := by
  induction terms with
  | nil => rfl
  | cons b terms ih =>
    rw [prefixPolynomial, evaluate_add, evaluate_multiply_characteristic,
      evaluate_multiply_characteristic, ih]
    change characteristicOver φ (p.take b.leftCount) x *
      (characteristicOver φ (q.take b.rightCount) x * evaluate x [b.coefficient]) +
        evaluatePrefixSum φ p q x terms = evaluateTerm φ p q x b + evaluatePrefixSum φ p q x terms
    simp only [evaluate, evaluateTerm, Semiring.mul_zero, AddCommMonoid.add_zero]
    grind only

private theorem prefix_sum_drop_vanishing (p q : List K) (x : R)
    (terms : List (PrefixTerm R))
    (zero : ∀ b ∈ terms, b.leftCount = 0 → b.coefficient = 0) :
    evaluatePrefixSum φ p q x terms =
      evaluatePrefixSum φ p q x (terms.filter fun b => decide (0 < b.leftCount)) := by
  induction terms with
  | nil => rfl
  | cons b terms ih =>
    have tail := ih (fun b hb => zero b (List.mem_cons_of_mem _ hb))
    by_cases h : 0 < b.leftCount
    · simp [h, evaluatePrefixSum] at tail ⊢
      rw [tail]
    · have bzero := zero b List.mem_cons_self (by omega)
      simp [h, evaluatePrefixSum, evaluateTerm, bzero, Semiring.zero_mul,
        AddCommMonoid.zero_add] at tail ⊢
      exact tail

variable [IsCharP K 0]

/-- Independence of the homogeneous prefix products modulo the
homogeneous ideal. The terms are indexed without repetition, in
increasing order of their first exponent. -/
theorem homogeneous_prefix_independent (p q : List K)
    (disjoint : ∀ a ∈ p, a ∉ q) (degree : Nat) (terms : List (PrefixTerm R))
    (ordered : terms.Pairwise (fun a b => a.leftCount < b.leftCount))
    (termBound : ∀ b ∈ terms, b.leftCount < p.length ∧ b.rightCount < q.length ∧
      b.leftCount+b.rightCount=degree)
    (pM qM : List R) (pBound : pM.length ≤ degree+1-p.length)
    (qBound : qM.length ≤ degree+1-q.length)
    (relation : ∀ x, evaluatePrefixSum φ p q x terms =
      characteristicOver φ p x * evaluate x pM + characteristicOver φ q x * evaluate x qM) :
    ∀ b ∈ terms, b.coefficient = 0 := by
  induction p generalizing degree terms pM qM with
  | nil =>
    intro b hb
    have := (termBound b hb).1
    simp at this
  | cons a p ih =>
    have pAtA : characteristicOver φ (a::p) (φ.run a) = 0 := by
      rw [characteristic_at_scalar,(characteristic_root_iff _ _).mpr List.mem_cons_self,φ.zero]
    have qAtA : characteristic q a ≠ 0 :=
      fun h => disjoint a List.mem_cons_self ((characteristic_root_iff _ _).mp h)
    have zeroLeft : ∀ b ∈ terms, b.leftCount = 0 → b.coefficient = 0 := by
      intro b hb hzero
      cases terms with
      | nil => simp at hb
      | cons first tail =>
        have ord := (List.pairwise_cons.mp ordered).1
        have firstEq : b = first := by
          rcases List.mem_cons.mp hb with eq | inside
          · exact eq
          · have := ord b inside
            omega
        subst first
        have rightBound : degree < q.length := by
          obtain ⟨_, r, sum⟩ := termBound b hb
          omega
        have qEmpty : qM = [] := List.eq_nil_of_length_eq_zero (by omega)
        have tailZero := positive_prefix_sum_vanishes φ a p q tail (fun r hr => by
          have lt := ord r hr
          omega)
        have eq := relation (φ.run a)
        change evaluateTerm φ (a::p) q (φ.run a) b +
          evaluatePrefixSum φ (a::p) q (φ.run a) tail = _ at eq
        rw [pAtA, qEmpty, evaluate, Semiring.zero_mul, Semiring.mul_zero,
          AddCommMonoid.zero_add, tailZero, AddCommMonoid.add_zero] at eq
        have nonzero : characteristic (q.take b.rightCount) a ≠ 0 := by
          intro h
          exact disjoint a List.mem_cons_self
            (List.mem_of_mem_take ((characteristic_root_iff _ _).mp h))
        simp only [evaluateTerm,hzero,List.take_zero,characteristicOver,List.map_nil,
          List.prod_nil,Semiring.mul_one] at eq
        have v := characteristic_at_scalar φ (q.take b.rightCount) a
        unfold characteristicOver at v
        rw [v,CommSemiring.mul_comm] at eq
        exact cancel_scalar φ nonzero eq
    let pos := terms.filter (fun b => decide (0 < b.leftCount))
    have pos_mem {b : PrefixTerm R} : b ∈ pos ↔ b ∈ terms ∧ 0 < b.leftCount := by
      simp [pos]
    have newRelation (x : R) : evaluatePrefixSum φ (a::p) q x pos =
        characteristicOver φ (a::p) x * evaluate x pM + characteristicOver φ q x * evaluate x qM := by
      rw [← prefix_sum_drop_vanishing φ (a::p) q x terms zeroLeft, relation]
    have qVanishing : evaluate (φ.run a) qM = 0 := by
      have eq := newRelation (φ.run a)
      rw [positive_prefix_sum_vanishes φ a p q pos (fun _ hb => (pos_mem.mp hb).2), pAtA,
        Semiring.zero_mul, AddCommMonoid.zero_add,characteristic_at_scalar] at eq
      exact cancel_scalar φ qAtA eq.symm
    intro b hb
    by_cases hzero : b.leftCount = 0
    · exact zeroLeft b hb hzero
    have positive : 0 < b.leftCount := by omega
    have hp : b ∈ pos := pos_mem.mpr ⟨hb, positive⟩
    cases degree with
    | zero =>
      have eq := (termBound b hb).2.2
      omega
    | succ d =>
      let shrink (c : PrefixTerm R) : PrefixTerm R := {c with leftCount := c.leftCount-1}
      let reduced := pos.map shrink
      have pushBack : reduced.map (fun c => {c with leftCount := c.leftCount+1}) = pos := by
        unfold reduced
        rw [List.map_map]
        calc
          _ = pos.map id := by
            apply List.map_congr_left
            intro c hc
            have leftPos := (pos_mem.mp hc).2
            cases c with
            | mk l r coeff =>
              change 0 < l at leftPos
              have eq : l-1+1 = l := by omega
              simp only [Function.comp_def, shrink, id_def, eq]
          _ = pos := List.map_id pos
      have reOrdered : reduced.Pairwise (fun a b => a.leftCount < b.leftCount) := by
        apply List.pairwise_map.mpr
        exact (ordered.filter _).imp_of_mem (by
          intro q r hq _ hr
          have gt := (pos_mem.mp hq).2
          change q.leftCount-1 < r.leftCount-1
          omega)
      have reBound : ∀ t ∈ reduced, t.leftCount < p.length ∧ t.rightCount < q.length ∧
          t.leftCount + t.rightCount = d := by
        intro t ht
        change t ∈ pos.map shrink at ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hc, hcPositive⟩ := pos_mem.mp hc
        obtain ⟨cl, cr, cd⟩ := termBound c hc
        simp only [shrink, List.length_cons] at cl cr cd ⊢
        exact ⟨by omega, cr, by omega⟩
      let qDiv := divideLinear (φ.run a) qM
      have qD (x : R) : evaluate x qM = (x-φ.run a) * evaluate x qDiv := by
        rw [evaluate_divideLinear qM x (φ.run a), qVanishing, AddCommMonoid.zero_add]
      let r := addCoefficients (prefixPolynomial φ p q reduced)
        ((addCoefficients (multiplyCharacteristic φ p pM) (multiplyCharacteristic φ q qDiv)).map
          ((-1 : R) * ·))
      have rEval (x : R) : evaluate x r = evaluatePrefixSum φ p q x reduced -
          (characteristicOver φ p x * evaluate x pM + characteristicOver φ q x * evaluate x qDiv) := by
        change evaluate x
          (addCoefficients (prefixPolynomial φ p q reduced)
            ((addCoefficients (multiplyCharacteristic φ p pM) (multiplyCharacteristic φ q qDiv)).map
              ((-1 : R) * ·))) = _
        rw [evaluate_add, evaluate_prefixPolynomial, evaluate_scale,
          evaluate_add, evaluate_multiply_characteristic,
          evaluate_multiply_characteristic]
        grind only
      have rZero : ∀ x, (x-φ.run a) * evaluate x r = 0 := by
        intro x
        have eq := newRelation x
        rw [← pushBack, prefix_sum_shift, qD] at eq
        change (x-φ.run a) * evaluatePrefixSum φ p q x reduced =
          ((x-φ.run a) * characteristicOver φ p x) * evaluate x pM +
            characteristicOver φ q x * ((x-φ.run a) * evaluate x qDiv) at eq
        rw [rEval]
        grind only
      have reRelation (x : R) : evaluatePrefixSum φ p q x reduced =
          characteristicOver φ p x * evaluate x pM + characteristicOver φ q x * evaluate x qDiv := by
        have eq := linear_cancel_zero φ r a rZero x
        rw [rEval] at eq
        grind only
      have pSmall : pM.length ≤ d+1-p.length := by
        simp only [List.length_cons] at pBound
        omega
      have qSmall : qDiv.length ≤ d+1-q.length := by
        change (divideLinear (φ.run a) qM).length ≤ _
        rw [divide_length]
        omega
      have solved := ih (fun z hz => disjoint z (List.mem_cons_of_mem _ hz)) d reduced
        reOrdered reBound pM qDiv pSmall qSmall reRelation
      have mem : shrink b ∈ reduced := List.mem_map_of_mem hp
      exact solved (shrink b) mem


end SpectralAlgebraLayers

#print axioms SpectralAlgebraLayers.homogeneous_prefix_span
#print axioms SpectralAlgebraLayers.homogeneous_prefix_independent
