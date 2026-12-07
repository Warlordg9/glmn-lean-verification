import SpectralCoefficients

/-!
# Leading cancellation for the spectral complete intersection

After setting the homogeneous coordinate `t` to one, a cancellation
between the two leading polynomials forces both multipliers to contain
the opposite characteristic factor. Synthetic division constructs their
one common multiplier and tracks its degree.
-/
namespace SpectralLeadingSyzygy

open Lean.Grind
open SpectralCoefficients (evaluate divideLinear characteristic
  evaluate_divideLinear coefficients_vanish_of_distinct_roots)

variable {K : Type} [Field K]

private theorem linear_length (a : K) (f : List K) :
    (divideLinear a f).length = f.length - 1 := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    cases f with
    | nil => rfl
    | cons b f =>
      simp only [divideLinear, List.length_cons] at ih ⊢
      omega

def divideAll (f : List K) : List K → List K
  | [] => f
  | a :: roots => divideAll (divideLinear a f) roots

theorem divide_all_length (f roots : List K) :
    (divideAll f roots).length = f.length - roots.length := by
  induction roots generalizing f with
  | nil => rfl
  | cons a roots ih =>
    simp only [divideAll, List.length_cons, ih, linear_length]
    omega

private theorem characteristic_root_iff (roots : List K) (x : K) :
    characteristic roots x = 0 ↔ x ∈ roots := by
  induction roots with
  | nil =>
    simp only [characteristic, List.map_nil, List.prod_nil, List.not_mem_nil,
      iff_false]
    exact Ne.symm Field.zero_ne_one
  | cons a roots ih =>
    change (x-a) * characteristic roots x = 0 ↔ x ∈ a :: roots
    constructor
    · intro product
      rcases Field.of_mul_eq_zero product with h | h
      · exact List.mem_cons.mpr (.inl (by grind only))
      · exact List.mem_cons_of_mem _ (ih.mp h)
    · intro hx
      rcases List.mem_cons.mp hx with same | tail
      · subst x
        have zero : a-a = 0 := by grind only
        rw [zero, Semiring.zero_mul]
      · rw [ih.mpr tail, Semiring.mul_zero]

/-- Every distinct root removes exactly one factor through synthetic
division, including when the coefficient list is already zero. -/
theorem factor_at_distinct_roots (f roots : List K) (distinct : roots.Nodup)
    (zero : ∀ a ∈ roots, evaluate a f = 0) :
    ∀ x, evaluate x f = characteristic roots x * evaluate x (divideAll f roots) := by
  induction roots generalizing f with
  | nil =>
    intro x
    simp [characteristic, divideAll, Semiring.one_mul]
  | cons a roots ih =>
    obtain ⟨outside, unique⟩ := List.nodup_cons.mp distinct
    have remainder := zero a (by simp)
    have tailRoots : ∀ b ∈ roots, evaluate b (divideLinear a f) = 0 := by
      intro b hb
      have difference : b-a ≠ 0 := by
        intro h
        have same : b = a := by grind only
        exact outside (same ▸ hb)
      have eq := evaluate_divideLinear f b a
      rw [zero b (List.mem_cons_of_mem _ hb), remainder, AddCommMonoid.zero_add] at eq
      exact (Field.of_mul_eq_zero eq.symm).resolve_left difference
    intro x
    rw [evaluate_divideLinear f x a, remainder, AddCommMonoid.zero_add,
      ih _ unique tailRoots x]
    change (x-a) * (characteristic roots x * evaluate x (divideAll (divideLinear a f) roots)) =
      ((x-a) * characteristic roots x) * evaluate x (divideAll (divideLinear a f) roots)
    exact (Semiring.mul_assoc _ _ _).symm

private def addCoefficients : List K → List K → List K
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a+b) :: addCoefficients f g

private theorem evaluate_addCoefficients (f g : List K) (x : K) :
    evaluate x (addCoefficients f g) = evaluate x f + evaluate x g := by
  induction f generalizing g with
  | nil => simp [addCoefficients, evaluate, AddCommMonoid.zero_add]
  | cons a f ih =>
    cases g with
    | nil => simp [addCoefficients, evaluate, AddCommMonoid.add_zero]
    | cons b g =>
      simp only [addCoefficients, evaluate, ih]
      grind only

private theorem evaluate_scale (c x : K) (f : List K) :
    evaluate x (f.map (c * ·)) = c * evaluate x f := by
  induction f with
  | nil => simp [evaluate, Semiring.mul_zero]
  | cons a f ih =>
    simp only [List.map_cons, evaluate, ih]
    grind only

private def multiplyLinear (a : K) (f : List K) : List K :=
  addCoefficients (0 :: f) (f.map (-a * ·))

private theorem evaluate_multiply_linear (a x : K) (f : List K) :
    evaluate x (multiplyLinear a f) = (x-a) * evaluate x f := by
  rw [multiplyLinear, evaluate_addCoefficients, evaluate_scale, evaluate]
  grind only

def multiplyCharacteristic : List K → List K → List K
  | [], f => f
  | a :: roots, f => multiplyLinear a (multiplyCharacteristic roots f)

theorem evaluate_multiply_characteristic (roots f : List K) (x : K) :
    evaluate x (multiplyCharacteristic roots f) = characteristic roots x * evaluate x f := by
  induction roots with
  | nil => simp [multiplyCharacteristic, characteristic, Semiring.one_mul]
  | cons a roots ih =>
    rw [multiplyCharacteristic, evaluate_multiply_linear, ih]
    exact (Semiring.mul_assoc _ _ _).symm

section CharacteristicZero
variable [IsCharP K 0]
attribute [local instance] Semiring.natCast

private theorem nat_cast_injective : Function.Injective (Nat.cast : Nat → K) := by
  intro a b h
  have eq := (IsCharP.natCast_ext_iff (α := K) 0).mp h
  simpa only [Nat.mod_zero] using eq

private theorem linear_cancel_zero (f : List K) (a : K)
    (zero : ∀ x, (x-a) * evaluate x f = 0) : ∀ x, evaluate x f = 0 := by
  let node (i : Nat) := a + (Nat.cast (i+1) : K)
  have nodesUnique : Function.Injective node := by
    intro i j eq
    have eqCast : (Nat.cast (i+1) : K) = Nat.cast (j+1) := by
      unfold node at eq
      grind only
    have eqNat := nat_cast_injective eqCast
    omega
  have nodeOutside (i : Nat) : node i ≠ a := by
    intro eq
    have eqCast : (Nat.cast (i+1) : K) = Nat.cast 0 := by
      change a + (Nat.cast (i+1) : K) = a at eq
      rw [Semiring.natCast_zero]
      grind only
    have eqNat := nat_cast_injective eqCast
    omega
  let nodes := (List.range f.length).map node
  have distinct : nodes.Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun ne eq => ne (nodesUnique eq))
  have bound : f.length ≤ nodes.length := by simp [nodes]
  have zeros : ∀ x ∈ nodes, evaluate x f = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have diff : node i-a ≠ 0 := by
      intro h
      exact nodeOutside i (by grind only)
    exact (Field.of_mul_eq_zero (zero (node i))).resolve_left diff
  have coeffs := coefficients_vanish_of_distinct_roots nodes f distinct bound zeros
  have fromCoefficients (xs : List K) (zeros : ∀ c ∈ xs, c = 0) (x : K) :
      evaluate x xs = 0 := by
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      rw [evaluate, zeros c (by simp),
        ih (fun c' h => zeros c' (List.mem_cons_of_mem _ h)), Semiring.mul_zero,
        AddCommMonoid.zero_add]
  exact fromCoefficients f coeffs

private theorem characteristic_cancel_zero (roots f : List K)
    (zero : ∀ x, characteristic roots x * evaluate x f = 0) : ∀ x, evaluate x f = 0 := by
  induction roots with
  | nil =>
    intro x
    simpa [characteristic, Semiring.one_mul] using zero x
  | cons a roots ih =>
    apply ih
    intro x
    rw [← evaluate_multiply_characteristic]
    apply linear_cancel_zero (multiplyCharacteristic roots f) a
    intro z
    rw [evaluate_multiply_characteristic, ← Semiring.mul_assoc]
    exact zero z

/-- The syzygy of the two monic leading spectral polynomials is
generated by their Koszul relation. The polynomial (h) is constructed
by dividing one multiplier by the corresponding spectral product. -/
theorem leading_cancellation_common_multiplier (p q f g : List K)
    (pDistinct : p.Nodup) (disjoint : ∀ a ∈ p, a ∉ q)
    (cancel : ∀ x, characteristic q x * evaluate x f =
      characteristic p x * evaluate x g) :
    ∃ h : List K, h.length = f.length - p.length ∧
      (∀ x, evaluate x f = characteristic p x * evaluate x h) ∧
      (∀ x, evaluate x g = characteristic q x * evaluate x h) := by
  let h := divideAll f p
  have rootZero : ∀ a ∈ p, evaluate a f = 0 := by
    intro a ha
    have nz : characteristic q a ≠ 0 := fun z => disjoint a ha
      ((characteristic_root_iff q a).mp z)
    have eq := cancel a
    rw [(characteristic_root_iff p a).mpr ha, Semiring.zero_mul] at eq
    exact (Field.of_mul_eq_zero eq).resolve_left nz
  have factors : ∀ x, evaluate x f = characteristic p x * evaluate x h :=
    factor_at_distinct_roots f p pDistinct rootZero
  refine ⟨h, divide_all_length _ _, factors, ?_⟩
  let diff := addCoefficients g ((multiplyCharacteristic q h).map ((-1 : K) * ·))
  have evalDiff (x : K) : evaluate x diff = evaluate x g - characteristic q x * evaluate x h := by
    change evaluate x (addCoefficients g ((multiplyCharacteristic q h).map ((-1 : K) * ·))) = _
    rw [evaluate_addCoefficients, evaluate_scale, evaluate_multiply_characteristic]
    grind only
  have cancelDiff : ∀ x, characteristic p x * evaluate x diff = 0 := by
    intro x
    rw [evalDiff]
    have eq := cancel x
    rw [factors x] at eq
    grind only
  intro x
  have eq := characteristic_cancel_zero p diff cancelDiff x
  rw [evalDiff] at eq
  grind only

end CharacteristicZero

section HomogeneousSpanning

structure PrefixTerm (K : Type) where
  leftCount : Nat
  rightCount : Nat
  coefficient : K

def evaluateTerm (p q : List K) (x : K) (b : PrefixTerm K) : K :=
  b.coefficient * characteristic (p.take b.leftCount) x *
    characteristic (q.take b.rightCount) x

def evaluatePrefixSum (p q : List K) (x : K) (terms : List (PrefixTerm K)) : K :=
  (terms.map (evaluateTerm p q x)).sum

private theorem prefix_sum_shift (a : K) (p q : List K) (x : K)
    (terms : List (PrefixTerm K)) :
    evaluatePrefixSum (a :: p) q x
      (terms.map fun b => {b with leftCount := b.leftCount+1}) =
      (x-a) * evaluatePrefixSum p q x terms := by
  induction terms with
  | nil => simp [evaluatePrefixSum, Semiring.mul_zero]
  | cons b terms ih =>
    have head : evaluateTerm (a :: p) q x {b with leftCount := b.leftCount+1} =
        (x-a) * evaluateTerm p q x b := by
      unfold evaluateTerm
      change b.coefficient * ((x-a) * characteristic (p.take b.leftCount) x) *
          characteristic (q.take b.rightCount) x =
        (x-a) * (b.coefficient * characteristic (p.take b.leftCount) x *
          characteristic (q.take b.rightCount) x)
      grind only
    change evaluateTerm (a :: p) q x {b with leftCount := b.leftCount+1} +
      evaluatePrefixSum (a :: p) q x
        (terms.map fun u => {u with leftCount := u.leftCount+1}) =
      (x-a) * (evaluateTerm p q x b + evaluatePrefixSum p q x terms)
    rw [head, ih, Semiring.left_distrib]

private theorem add_coefficients_length (f g : List K) :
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

private theorem linear_product_length (a : K) (f : List K) :
    (multiplyLinear a f).length ≤ f.length+1 := by
  have eq := add_coefficients_length (0 :: f) (f.map (-a * ·))
  simp only [List.length_cons, List.length_map] at eq
  unfold multiplyLinear
  omega

private theorem characteristic_product_length (roots f : List K) :
    (multiplyCharacteristic roots f).length ≤ roots.length + f.length := by
  induction roots with
  | nil => simp [multiplyCharacteristic]
  | cons a roots ih =>
    simp only [multiplyCharacteristic, List.length_cons]
    have bound := linear_product_length a (multiplyCharacteristic roots f)
    omega

private def linearProductNonempty (a : K) (f : List K) : List K :=
  match f with
  | [] => []
  | b :: g => multiplyLinear a (b :: g)

private theorem evaluate_linear_nonempty (a x : K) (f : List K) :
    evaluate x (linearProductNonempty a f) = (x-a) * evaluate x f := by
  cases f <;> simp [linearProductNonempty, evaluate, evaluate_multiply_linear, Semiring.mul_zero]

private theorem linear_nonempty_bounded (a : K) {f q : List K} {d : Nat}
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
    (disjoint : ∀ a ∈ p, a ∉ q) (degree : Nat) (f : List K)
    (bound : f.length ≤ degree+1) :
    ∃ (terms : List (PrefixTerm K)) (pMultiplier qMultiplier : List K),
      pMultiplier.length ≤ degree+1-p.length ∧ qMultiplier.length ≤ degree+1-q.length ∧
      (∀ b ∈ terms, b.leftCount < p.length ∧ b.rightCount < q.length ∧
        b.leftCount+b.rightCount=degree) ∧
      ∀ x, evaluate x f = evaluatePrefixSum p q x terms +
        characteristic p x * evaluate x pMultiplier +
        characteristic q x * evaluate x qMultiplier := by
  induction p generalizing degree f with
  | nil =>
    refine ⟨[], f, [], ?_, Nat.zero_le _, by simp, ?_⟩
    · simpa only [List.length_nil, Nat.sub_zero] using bound
    · intro x
      simp [evaluatePrefixSum, evaluate, characteristic, Semiring.mul_zero, Semiring.one_mul,
        AddCommMonoid.zero_add, AddCommMonoid.add_zero]
  | cons a p ih =>
    by_cases qEmpty : q = []
    · subst q
      refine ⟨[], [], f, Nat.zero_le _, ?_, by simp, ?_⟩
      · simpa only [List.length_nil, Nat.sub_zero] using bound
      · intro x
        simp [evaluatePrefixSum, evaluate, characteristic, Semiring.mul_zero, Semiring.one_mul,
          AddCommMonoid.zero_add]
    have qPositive : 0 < q.length := by
      cases q <;> simp_all
    have aOutside : a ∉ q := disjoint a (by simp)
    have disjointTail : ∀ b ∈ p, b ∉ q := fun b hb => disjoint b (List.mem_cons_of_mem _ hb)
    cases degree with
    | zero =>
      have constEval (x : K) : evaluate x f = evaluate a f := by
        cases f with
        | nil => rfl
        | cons h t =>
          have len : t.length = 0 := by
            simp only [List.length_cons, Nat.zero_add] at bound
            omega
          have empty : t = [] := List.eq_nil_of_length_eq_zero len
          subst t
          simp [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero]
      refine ⟨[⟨0, 0, evaluate a f⟩], [], [], Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
      · intro t ht
        have eq : t = ⟨0, 0, evaluate a f⟩ := List.mem_singleton.mp ht
        subst t
        exact ⟨by simp, qPositive, rfl⟩
      · intro x
        rw [constEval]
        simp [evaluatePrefixSum, evaluateTerm, evaluate, characteristic, Semiring.mul_zero,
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
      let c := evaluate a f / characteristic qPrefix a
      let adjustment := multiplyCharacteristic qPrefix [c]
      let residual := addCoefficients f (adjustment.map ((-1 : K) * ·))
      let quotient := divideLinear a residual
      have adjustmentEval (x : K) :
          evaluate x adjustment = c * characteristic qPrefix x := by
        unfold adjustment
        rw [evaluate_multiply_characteristic]
        simp only [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero]
        exact CommSemiring.mul_comm _ _
      have residualEval (x : K) :
          evaluate x residual = evaluate x f - c * characteristic qPrefix x := by
        unfold residual
        rw [evaluate_addCoefficients, evaluate_scale, adjustmentEval]
        grind only
      have remainder : evaluate a residual = 0 := by
        rw [residualEval]
        change evaluate a f - (evaluate a f / characteristic qPrefix a) *
          characteristic qPrefix a = 0
        rw [Field.div_mul_cancel nonzero]
        grind only
      have quotientBound : quotient.length ≤ d+1 := by
        have h₁ := characteristic_product_length qPrefix [c]
        have h₂ := add_coefficients_length f (adjustment.map ((-1 : K) * ·))
        simp only [List.length_cons, List.length_nil] at h₁
        simp only [List.length_map] at h₂
        change adjustment.length ≤ _ at h₁
        change residual.length ≤ _ at h₂
        change (divideLinear a residual).length ≤ _
        rw [linear_length]
        omega
      obtain ⟨terms, pM, qM, pBound, qBound, termBound, eq⟩ :=
        ih disjointTail d quotient quotientBound
      let shifted := terms.map (fun b => {b with leftCount := b.leftCount+1})
      let qNext := linearProductNonempty a qM
      have qNextBound : qNext.length ≤ d+2-q.length :=
        linear_nonempty_bounded a qBound
      have pNextBound : pM.length ≤ (d+1)+1-(a::p).length := by
        simp only [List.length_cons]
        omega
      have shiftedBound (b : PrefixTerm K) (hb : b ∈ shifted) :
          b.leftCount < (a::p).length ∧ b.rightCount < q.length ∧
            b.leftCount+b.rightCount=d+1 := by
        change b ∈ terms.map (fun t => {t with leftCount := t.leftCount+1}) at hb
        obtain ⟨t, ht, eq⟩ := List.mem_map.mp hb
        subst b
        obtain ⟨l, r, sum⟩ := termBound t ht
        simp only [List.length_cons]
        exact ⟨by omega, r, by omega⟩
      have assembled (x : K) :
          evaluate x f = c * characteristic qPrefix x +
            evaluatePrefixSum (a::p) q x shifted +
            characteristic (a::p) x * evaluate x pM +
            characteristic q x * evaluate x qNext := by
        have rEq := evaluate_divideLinear residual x a
        rw [residualEval, remainder, AddCommMonoid.zero_add] at rEq
        change evaluate x f - c * characteristic qPrefix x = (x-a) * evaluate x quotient at rEq
        rw [eq x] at rEq
        rw [prefix_sum_shift, evaluate_linear_nonempty]
        change evaluate x f = c * characteristic qPrefix x +
          (x-a) * evaluatePrefixSum p q x terms +
          ((x-a) * characteristic p x) * evaluate x pM +
          characteristic q x * ((x-a) * evaluate x qM)
        grind only
      by_cases small : d+1 < q.length
      · have jEq : j = d+1 := Nat.min_eq_left (by omega)
        let first : PrefixTerm K := ⟨0, j, c⟩
        refine ⟨first :: shifted, pM, qNext, pNextBound, qNextBound, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨by simp [first], by simpa [first, jEq] using small,
              by simp [first, jEq]⟩
          · exact shiftedBound b hb
        · intro x
          have head : evaluateTerm (a::p) q x first = c * characteristic qPrefix x := by
            simp [evaluateTerm, first, qPrefix, characteristic, Semiring.mul_one]
          change evaluate x f =
            (evaluateTerm (a::p) q x first + evaluatePrefixSum (a::p) q x shifted) +
              characteristic (a::p) x * evaluate x pM + characteristic q x * evaluate x qNext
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
        rw [evaluate_addCoefficients]
        simp only [evaluate, Semiring.mul_zero, AddCommMonoid.add_zero]
        grind only

end HomogeneousSpanning

section HomogeneousIndependence

private theorem positive_prefix_sum_vanishes (a : K) (p q : List K)
    (terms : List (PrefixTerm K))
    (positive : ∀ b ∈ terms, 0 < b.leftCount) :
    evaluatePrefixSum (a::p) q a terms = 0 := by
  induction terms with
  | nil => rfl
  | cons b terms ih =>
    have head : evaluateTerm (a::p) q a b = 0 := by
      have h := positive b List.mem_cons_self
      have hc : characteristic ((a::p).take b.leftCount) a = 0 := by
        apply (characteristic_root_iff _ _).mpr
        cases k : b.leftCount with
        | zero => omega
        | succ k => simp
      simp only [evaluateTerm, hc, Semiring.mul_zero, Semiring.zero_mul]
    change evaluateTerm (a::p) q a b + evaluatePrefixSum (a::p) q a terms = 0
    rw [head, ih (fun b hb => positive b (List.mem_cons_of_mem _ hb)),
      AddCommMonoid.zero_add]

private def prefixPolynomial (p q : List K) : List (PrefixTerm K) → List K
  | [] => []
  | b :: terms =>
    addCoefficients (multiplyCharacteristic (p.take b.leftCount)
      (multiplyCharacteristic (q.take b.rightCount) [b.coefficient]))
      (prefixPolynomial p q terms)

private theorem evaluate_prefixPolynomial (p q : List K) (x : K)
    (terms : List (PrefixTerm K)) :
    evaluate x (prefixPolynomial p q terms) = evaluatePrefixSum p q x terms := by
  induction terms with
  | nil => rfl
  | cons b terms ih =>
    rw [prefixPolynomial, evaluate_addCoefficients, evaluate_multiply_characteristic,
      evaluate_multiply_characteristic, ih]
    change characteristic (p.take b.leftCount) x *
      (characteristic (q.take b.rightCount) x * evaluate x [b.coefficient]) +
        evaluatePrefixSum p q x terms = evaluateTerm p q x b + evaluatePrefixSum p q x terms
    simp only [evaluate, evaluateTerm, Semiring.mul_zero, AddCommMonoid.add_zero]
    grind only

private theorem prefix_sum_drop_vanishing (p q : List K) (x : K)
    (terms : List (PrefixTerm K))
    (zero : ∀ b ∈ terms, b.leftCount = 0 → b.coefficient = 0) :
    evaluatePrefixSum p q x terms =
      evaluatePrefixSum p q x (terms.filter fun b => decide (0 < b.leftCount)) := by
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
    (disjoint : ∀ a ∈ p, a ∉ q) (degree : Nat) (terms : List (PrefixTerm K))
    (ordered : terms.Pairwise (fun a b => a.leftCount < b.leftCount))
    (termBound : ∀ b ∈ terms, b.leftCount < p.length ∧ b.rightCount < q.length ∧
      b.leftCount+b.rightCount=degree)
    (pM qM : List K) (pBound : pM.length ≤ degree+1-p.length)
    (qBound : qM.length ≤ degree+1-q.length)
    (relation : ∀ x, evaluatePrefixSum p q x terms =
      characteristic p x * evaluate x pM + characteristic q x * evaluate x qM) :
    ∀ b ∈ terms, b.coefficient = 0 := by
  induction p generalizing degree terms pM qM with
  | nil =>
    intro b hb
    have := (termBound b hb).1
    simp at this
  | cons a p ih =>
    have pAtA : characteristic (a::p) a = 0 :=
      (characteristic_root_iff _ _).mpr List.mem_cons_self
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
        have tailZero := positive_prefix_sum_vanishes a p q tail (fun r hr => by
          have lt := ord r hr
          omega)
        have eq := relation a
        change evaluateTerm (a::p) q a b + evaluatePrefixSum (a::p) q a tail = _ at eq
        rw [pAtA, qEmpty, evaluate, Semiring.zero_mul, Semiring.mul_zero,
          AddCommMonoid.zero_add, tailZero, AddCommMonoid.add_zero] at eq
        have factor : characteristic (q.take b.rightCount) a ≠ 0 := by
          intro h
          exact disjoint a List.mem_cons_self
            (List.mem_of_mem_take ((characteristic_root_iff _ _).mp h))
        simp only [evaluateTerm, hzero, List.take_zero, characteristic, List.map_nil,
          List.prod_nil, Semiring.mul_one] at eq
        have nz : ((q.take b.rightCount).map fun root => a-root).prod ≠ 0 := factor
        exact (Field.of_mul_eq_zero eq).resolve_right nz
    let pos := terms.filter (fun b => decide (0 < b.leftCount))
    have pos_mem {b : PrefixTerm K} : b ∈ pos ↔ b ∈ terms ∧ 0 < b.leftCount := by
      simp [pos]
    have newRelation (x : K) : evaluatePrefixSum (a::p) q x pos =
        characteristic (a::p) x * evaluate x pM + characteristic q x * evaluate x qM := by
      rw [← prefix_sum_drop_vanishing (a::p) q x terms zeroLeft, relation]
    have qVanishing : evaluate a qM = 0 := by
      have eq := newRelation a
      rw [positive_prefix_sum_vanishes a p q pos (fun _ hb => (pos_mem.mp hb).2), pAtA,
        Semiring.zero_mul, AddCommMonoid.zero_add] at eq
      exact (Field.of_mul_eq_zero eq.symm).resolve_left qAtA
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
      let shrink (c : PrefixTerm K) : PrefixTerm K := {c with leftCount := c.leftCount-1}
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
      let qDiv := divideLinear a qM
      have qD (x : K) : evaluate x qM = (x-a) * evaluate x qDiv := by
        rw [evaluate_divideLinear qM x a, qVanishing, AddCommMonoid.zero_add]
      let r := addCoefficients (prefixPolynomial p q reduced)
        ((addCoefficients (multiplyCharacteristic p pM) (multiplyCharacteristic q qDiv)).map
          ((-1 : K) * ·))
      have rEval (x : K) : evaluate x r = evaluatePrefixSum p q x reduced -
          (characteristic p x * evaluate x pM + characteristic q x * evaluate x qDiv) := by
        change evaluate x
          (addCoefficients (prefixPolynomial p q reduced)
            ((addCoefficients (multiplyCharacteristic p pM) (multiplyCharacteristic q qDiv)).map
              ((-1 : K) * ·))) = _
        rw [evaluate_addCoefficients, evaluate_prefixPolynomial, evaluate_scale,
          evaluate_addCoefficients, evaluate_multiply_characteristic,
          evaluate_multiply_characteristic]
        grind only
      have rZero : ∀ x, (x-a) * evaluate x r = 0 := by
        intro x
        have eq := newRelation x
        rw [← pushBack, prefix_sum_shift, qD] at eq
        change (x-a) * evaluatePrefixSum p q x reduced =
          ((x-a) * characteristic p x) * evaluate x pM +
            characteristic q x * ((x-a) * evaluate x qDiv) at eq
        rw [rEval]
        grind only
      have reRelation (x : K) : evaluatePrefixSum p q x reduced =
          characteristic p x * evaluate x pM + characteristic q x * evaluate x qDiv := by
        have eq := linear_cancel_zero r a rZero x
        rw [rEval] at eq
        grind only
      have pSmall : pM.length ≤ d+1-p.length := by
        simp only [List.length_cons] at pBound
        omega
      have qSmall : qDiv.length ≤ d+1-q.length := by
        change (divideLinear a qM).length ≤ _
        rw [linear_length]
        omega
      have solved := ih (fun z hz => disjoint z (List.mem_cons_of_mem _ hz)) d reduced
        reOrdered reBound pM qDiv pSmall qSmall reRelation
      have mem : shrink b ∈ reduced := List.mem_map_of_mem hp
      exact solved (shrink b) mem

end HomogeneousIndependence
end SpectralLeadingSyzygy

#print axioms SpectralLeadingSyzygy.factor_at_distinct_roots
#print axioms SpectralLeadingSyzygy.leading_cancellation_common_multiplier
#print axioms SpectralLeadingSyzygy.homogeneous_prefix_span
#print axioms SpectralLeadingSyzygy.homogeneous_prefix_independent
