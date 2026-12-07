import GeneralRank

/-!
The matrix-unit calculation in §1.1 of the manuscript. All signs are
verified on arbitrary indices, with no bound on either parity block.
-/
namespace ClassicalCentralizer

open Lean.Grind

section MatrixUnits

variable {I : Type} [DecidableEq I]

/-- Row and column indices for a matrix unit. -/
abbrev UnitIndex (I : Type) := I × I

def sign (p : Bool) : Int := if p then -1 else 1

def unitParity (p : I → Bool) (x : UnitIndex I) : Bool :=
  xor (p x.1) (p x.2)

def superSign (p : I → Bool) (x y : UnitIndex I) : Int :=
  sign (unitParity p x && unitParity p y)

def transposeSign (p : I → Bool) (x : UnitIndex I) : Int :=
  sign (p x.1 && unitParity p x)

def swap (x : UnitIndex I) : UnitIndex I := (x.2, x.1)

def delta (i j : I) : Int := if i = j then 1 else 0

def matrixUnit (x y : UnitIndex I) : Int := delta x.1 y.1 * delta x.2 y.2

/-- Coefficient of (E_{uv}) in the bracket of (E_{ij}) and (E_{kl}). -/
def bracketCoeff (p : I → Bool) (x y z : UnitIndex I) : Int :=
  delta x.2 y.1 * matrixUnit (x.1, y.2) z -
    superSign p x y * delta y.2 x.1 * matrixUnit (y.1, x.2) z

/-- For the exact matrix-unit bracket the supertranspose is a Lie
anti-automorphism. This verifies the generator identity used when the
transpose is extended multiplicatively to the symmetric superalgebra. -/
theorem supertranspose_bracketCoeff (p : I → Bool) (x y z : UnitIndex I) :
    transposeSign p (swap z) * bracketCoeff p x y (swap z) =
      - (transposeSign p x * transposeSign p y * bracketCoeff p (swap x) (swap y) z) := by
  rcases x with ⟨i, j⟩
  rcases y with ⟨k, l⟩
  rcases z with ⟨u, v⟩
  simp only [bracketCoeff, matrixUnit, transposeSign, superSign, unitParity, swap]
  by_cases hjk : j = k
  · subst k
    by_cases hli : l = i
    · subst l
      by_cases hiv : i = v <;> by_cases hiu : i = u <;>
        by_cases hjv : j = v <;> by_cases hju : j = u <;>
        simp_all [delta] <;> try grind
      all_goals
        generalize p i = a at *
        generalize p j = b at *
        generalize p v = c at *
        cases a <;> cases b <;> cases c <;> decide
    · by_cases hiv : i = v
      · subst v
        by_cases hlu : l = u
        · subst u
          simp [delta, hli, Ne.symm hli]
          generalize p i = a at *
          generalize p j = b at *
          generalize p l = c at *
          cases a <;> cases b <;> cases c <;> decide
        · simp [delta, hli, hlu, Ne.symm hli]
      · simp [delta, hli, hiv, Ne.symm hli]
  · by_cases hli : l = i
    · subst l
      by_cases hkv : k = v
      · subst v
        by_cases hju : j = u
        · subst u
          simp [delta, hjk, Ne.symm hjk]
          generalize p i = a at *
          generalize p j = b at *
          generalize p k = c at *
          cases a <;> cases b <;> cases c <;> decide
        · simp [delta, hjk, hju, Ne.symm hjk]
      · simp [delta, hjk, hkv, Ne.symm hjk]
    · simp [delta, hjk, hli, Ne.symm hjk, Ne.symm hli]

/-- The diagonal projection of the bracket of two matrix units vanishes
unless the units have opposite orientations. -/
theorem diagonal_bracketCoeff (p : I → Bool) (x y : UnitIndex I) (d : I) :
    bracketCoeff p x y (d,d) =
      (if y = swap x then delta x.1 d -
        sign (unitParity p x) * delta x.2 d else 0) := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨u,v⟩
  by_cases hju : j = u
  · subst u
    by_cases hiv : i = v
    · subst v
      have hpar : xor (p j) (p i) = xor (p i) (p j) := by
        cases p i <;> cases p j <;> decide
      by_cases hid : i = d <;> by_cases hjd : j = d <;>
        simp_all [bracketCoeff, matrixUnit, delta, swap, superSign, unitParity]
    · have hvi := Ne.symm hiv
      by_cases hid : i = d <;> by_cases hvd : v = d <;>
        simp_all [bracketCoeff, matrixUnit, delta, swap, superSign, unitParity]
  · have huj := Ne.symm hju
    by_cases hjd : j = d <;> by_cases hud : u = d <;>
      simp_all [bracketCoeff, matrixUnit, delta, swap, superSign, unitParity]

def indexIndicator (x y : UnitIndex I) : Int := if x = y then 1 else 0

def signedDiagonalDifference (p : I → Bool) (i j d : I) : Int :=
  sign (p i) * delta i d - sign (p j) * delta j d

/-- Diagonal coefficients in the Leibniz expansion of the bracket of
`(-1)^(p j) Eᵢⱼ Eⱼᵢ` with a generator `x`. These are the parts
that retain the off-diagonal degree when `i ≠ j`. -/
def diagonalPairLeibnizCoeff (p : I → Bool) (i j : I) (x : UnitIndex I) (d : I) : Int :=
  sign (p j) *
    (bracketCoeff p (j,i) x (d,d) +
      superSign p (j,i) x * bracketCoeff p (i,j) x (d,d))

theorem diagonal_pair_leibniz_eq (p : I → Bool) (i j : I) (hij : i ≠ j)
    (x : UnitIndex I) (d : I) :
    diagonalPairLeibnizCoeff p i j x d =
      (indexIndicator x (j,i) - indexIndicator x (i,j)) *
        signedDiagonalDifference p i j d := by
  unfold diagonalPairLeibnizCoeff
  rw [diagonal_bracketCoeff, diagonal_bracketCoeff]
  by_cases h : x = (i,j)
  · subst x
    simp [swap, superSign, unitParity, indexIndicator, signedDiagonalDifference, hij]
    generalize p i = a at *
    generalize p j = b at *
    cases a <;> cases b <;> simp [sign] <;> grind
  · by_cases h' : x = (j,i)
    · subst x
      simp [swap, superSign, unitParity, indexIndicator, signedDiagonalDifference, Ne.symm hij]
      generalize p i = a at *
      generalize p j = b at *
      cases a <;> cases b <;> simp [sign] <;> grind
    · simp [swap, indexIndicator, h, h']

/-- Each slot of a word contributes independently to the diagonal
Leibniz term. The first bracket argument is even, so there is no
parity factor when the Leibniz rule is expanded along the word. -/
def wordDiagonalCoeff (p : I → Bool) (i j : I) (w : List (UnitIndex I)) (d : I) : Int :=
  (w.map fun x => diagonalPairLeibnizCoeff p i j x d).sum

def occurrences (w : List (UnitIndex I)) (x : UnitIndex I) : Nat := w.count x

theorem word_diagonal_coeff_eq_occurrences (p : I → Bool) (i j : I) (hij : i ≠ j)
    (w : List (UnitIndex I)) (d : I) :
    wordDiagonalCoeff p i j w d =
      ((occurrences w (j,i) : Int) - (occurrences w (i,j) : Int)) *
        signedDiagonalDifference p i j d := by
  induction w with
  | nil => simp [wordDiagonalCoeff, occurrences]
  | cons x w ih =>
    simp only [wordDiagonalCoeff, List.map_cons, List.sum_cons] at ih ⊢
    rw [diagonal_pair_leibniz_eq p i j hij, ih]
    by_cases h : x = (i,j)
    · subst x
      simp [indexIndicator, occurrences, hij]
      grind
    · by_cases h' : x = (j,i)
      · subst x
        simp [indexIndicator, occurrences, Ne.symm hij]
        grind
      · simp [indexIndicator, occurrences, h, h']


/-- The diagonal basis in the manuscript is x_ii = (-1)^(p i) E_ii. -/
def rescaledWordDiagonalCoeff (p : I → Bool) (i j : I)
    (w : List (UnitIndex I)) (d : I) : Int :=
  if i = j then 0 else sign (p d) * wordDiagonalCoeff p i j w d

theorem rescaled_word_diagonal_coeff (p : I → Bool) (i j : I)
    (w : List (UnitIndex I)) (d : I) :
    rescaledWordDiagonalCoeff p i j w d =
      ((occurrences w (j,i) : Int) - (occurrences w (i,j) : Int)) *
        (delta i d - delta j d) := by
  by_cases hij : i = j
  · subst j
    simp [rescaledWordDiagonalCoeff]
  · have basisChange :
        sign (p d) * signedDiagonalDifference p i j d = delta i d - delta j d := by
      by_cases hid : i = d <;> by_cases hjd : j = d
      all_goals
        try subst i
        try subst j
        cases hpd : p d <;> simp_all [signedDiagonalDifference, delta, sign]
    simp only [rescaledWordDiagonalCoeff, ite_eq_right hij, word_diagonal_coeff_eq_occurrences p i j hij]
    grind

def offDiagonalDegree (x : UnitIndex I) : Nat := if x.1 = x.2 then 0 else 1

def wordDegree (w : List (UnitIndex I)) : Nat := (w.map offDiagonalDegree).sum

private theorem wordDegree_append (u v : List (UnitIndex I)) :
    wordDegree (u ++ v) = wordDegree u + wordDegree v := by
  simp [wordDegree, List.sum_append]

/-- A nonzero slot term retains the degree exactly when the bracket
is diagonal and its inputs are opposite units. All other terms raise
the number of off-diagonal factors. -/
theorem degree_of_nonzero_replacement (p : I → Bool) (i j : I) (hij : i ≠ j)
    (x z : UnitIndex I) (pre post : List (UnitIndex I))
    (nonzero : bracketCoeff p (i,j) x z ≠ 0) :
    let before := wordDegree (pre ++ [x] ++ post)
    let after := wordDegree (pre ++ [(j,i), z] ++ post)
    before ≤ after ∧ (before = after ↔ z.1 = z.2 ∧ x = (j,i)) := by
  rcases z with ⟨r,s⟩
  have countJi : offDiagonalDegree (j,i) = 1 := by
    simp [offDiagonalDegree, Ne.symm hij]
  dsimp only
  simp only [wordDegree_append]
  change wordDegree pre + (offDiagonalDegree x + 0) + wordDegree post ≤
      wordDegree pre + (offDiagonalDegree (j,i) + (offDiagonalDegree (r,s) + 0)) +
        wordDegree post ∧ _
  have bound : offDiagonalDegree x ≤ 1 := by
    unfold offDiagonalDegree
    split <;> omega
  refine ⟨by omega, ?_⟩
  change (wordDegree pre + (offDiagonalDegree x + 0) + wordDegree post =
      wordDegree pre + (offDiagonalDegree (j,i) + (offDiagonalDegree (r,s) + 0)) +
        wordDegree post) ↔ _
  constructor
  · intro equality
    have hrs : r = s := by
      by_cases h : r = s
      · exact h
      · have count : offDiagonalDegree (r,s) = 1 := by simp [offDiagonalDegree, h]
        omega
    subst s
    have rev : x = (j,i) := by
      by_cases h : x = (j,i)
      · exact h
      · exfalso
        apply nonzero
        rw [diagonal_bracketCoeff]
        simp [swap, h]
    exact ⟨rfl, rev⟩
  · rintro ⟨rfl,rfl⟩
    simp [offDiagonalDegree, Ne.symm hij]

attribute [local instance] Ring.intCast

/-- Coefficient at the diagonal basis vector x_dd of the degree-preserving
Hamiltonian of a word. The i-th row is the quadratic with weights
`(mu i - mu j)⁻¹`. -/
def leadingHamiltonianCoefficient {K : Type} [Field K]
    (p : I → Bool) (indices : List I) (mu : I → K)
    (w : List (UnitIndex I)) (i d : I) : K :=
  (indices.map fun j =>
    IntCast.intCast (R := K) (rescaledWordDiagonalCoeff p i j w d) / (mu i - mu j)).sum

private theorem cast_delta {K : Type} [Field K] (i d : I) :
    IntCast.intCast (R := K) (delta i d) = GeneralRank.diagonalIndicator d i := by
  by_cases h : i = d
  · simpa [delta, GeneralRank.diagonalIndicator, h] using
      (Ring.intCast_ofNat (α := K) 1)
  · simpa [delta, GeneralRank.diagonalIndicator, h] using
      (Ring.intCast_zero (α := K))

theorem leading_hamiltonian_eq_weight {K : Type} [Field K]
    (p : I → Bool) (indices : List I) (mu : I → K)
    (w : List (UnitIndex I)) (i d : I) :
    leadingHamiltonianCoefficient p indices mu w i d =
      GeneralRank.weight indices mu (GeneralRank.diagonalIndicator d)
        (fun i j => occurrences w (i,j)) i := by
  unfold leadingHamiltonianCoefficient GeneralRank.weight
  congr 1
  apply List.map_congr_left
  intro j _
  rw [rescaled_word_diagonal_coeff]
  change ((Int.cast
    (((occurrences w (j,i) : Int) - (occurrences w (i,j) : Int)) *
      (delta i d - delta j d)) : K) / (mu i - mu j)) = _
  rw [Ring.intCast_mul, Ring.intCast_sub (delta i d) (delta j d)]
  have hi : (Int.cast (delta i d) : K) = GeneralRank.diagonalIndicator d i := cast_delta i d
  have hj : (Int.cast (delta j d) : K) = GeneralRank.diagonalIndicator d j := cast_delta j d
  rw [hi, hj]
  simp only [GeneralRank.difference, Field.div_eq_mul_inv, Semiring.mul_assoc]

/-- If every degree-preserving coefficient of the concrete quadratic
Hamiltonians vanishes, a word has the same number of factors in both
directions of each pair. The spectrum is simple in arbitrary rank. -/
theorem leading_hamiltonians_eq_zero_implies_paired {K : Type} [Field K] [IsCharP K 0]
    (p : I → Bool) (indices : List I) (nodup : indices.Nodup)
    (cover : ∀ i, i ∈ indices) (mu : I → K) (simple : Function.Injective mu)
    (w : List (UnitIndex I))
    (zero : ∀ i d, leadingHamiltonianCoefficient p indices mu w i d = 0) :
    ∀ i j, occurrences w (i,j) = occurrences w (j,i) := by
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · have eq0 := zero i j
    rw [leading_hamiltonian_eq_weight,
      GeneralRank.indicator_weight indices nodup mu _ i j h (cover j)] at eq0
    have delta_nonzero : mu i - mu j ≠ 0 := by
      intro hd
      exact h (simple (by grind))
    have inv := Field.mul_inv_cancel delta_nonzero
    have diff : IntCast.intCast (R := K)
        (GeneralRank.difference (fun i j => occurrences w (i,j)) i j) = 0 := by
      rw [Field.div_eq_mul_inv] at eq0
      grind
    have eq := (IsCharP.intCast_eq_zero_iff (α := K) (p := 0)
      (GeneralRank.difference (fun i j => occurrences w (i,j)) i j)).1 diff
    simp only [GeneralRank.difference] at eq
    omega


/-- Actual adjoint action of a diagonal generator on a matrix unit. -/
theorem cartan_bracket_coeff (p : I → Bool) (d : I) (x z : UnitIndex I) :
    bracketCoeff p (d,d) x z =
      (delta d x.1 - delta d x.2) * matrixUnit x z := by
  rcases x with ⟨i,j⟩
  by_cases hi : d = i <;> by_cases hj : d = j
  all_goals
    simp_all [bracketCoeff, delta, matrixUnit, unitParity, superSign, sign, eq_comm] <;> grind

omit [DecidableEq I] in
private theorem swap_swap (x : UnitIndex I) : swap (swap x) = x := by
  cases x
  rfl

private theorem occurrences_map_swap (w : List (UnitIndex I)) (x : UnitIndex I) :
    occurrences (w.map swap) x = occurrences w (swap x) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    simp only [List.map_cons, occurrences, List.count_cons] at ih ⊢
    rw [ih]
    have h : (swap y == x) = (y == swap x) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        simpa [swap_swap] using congrArg swap h
      · intro h
        simpa [swap_swap] using congrArg swap h
    rw [h]

private theorem perm_swap_of_paired (w : List (UnitIndex I))
    (paired : ∀ i j, occurrences w (i,j) = occurrences w (j,i)) :
    w.Perm (w.map swap) := by
  apply List.perm_iff_count.2
  rintro ⟨i,j⟩
  change occurrences w (i,j) = occurrences (List.map swap w) (i,j)
  rw [occurrences_map_swap]
  exact paired i j

/-- The diagonal adjoint weight of a word is its source count minus
its target count at the chosen vertex. -/
def cartanWeight (w : List (UnitIndex I)) (d : I) : Int :=
  ((w.countP fun x => x.1 == d) : Int) - (w.countP fun x => x.2 == d)

theorem cartan_weight_eq_zero_of_paired (w : List (UnitIndex I))
    (paired : ∀ i j, occurrences w (i,j) = occurrences w (j,i)) (d : I) :
    cartanWeight w d = 0 := by
  have perm := perm_swap_of_paired w paired
  have counts := perm.countP_eq (fun x => x.1 == d)
  rw [List.countP_map] at counts
  change (List.countP (fun x => x.1 == d) w) = (List.countP (fun x => x.2 == d) w) at counts
  simp [cartanWeight, counts]

def parityUp (p : I → Bool) (x : UnitIndex I) : Bool := !p x.1 && p x.2

def parityDown (p : I → Bool) (x : UnitIndex I) : Bool := p x.1 && !p x.2

omit [DecidableEq I] in
private theorem oddCount_eq_sum (p : I → Bool) (w : List (UnitIndex I)) :
    w.countP (unitParity p) = w.countP (parityUp p) + w.countP (parityDown p) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.countP_cons, ih]
    cases h₁ : p x.1 <;> cases h₂ : p x.2 <;>
      simp [parityUp, parityDown, unitParity, h₁, h₂] <;> omega

/-- Swapping orientations interchanges odd factors from the two
odd blocks. Thus a pair-balanced word contains an even number of
odd generators. -/
theorem even_odd_count_of_paired (p : I → Bool) (w : List (UnitIndex I))
    (paired : ∀ i j, occurrences w (i,j) = occurrences w (j,i)) :
    ∃ k : Nat, w.countP (unitParity p) = 2*k := by
  have perm := perm_swap_of_paired w paired
  have counts := perm.countP_eq (parityUp p)
  rw [List.countP_map] at counts
  have comp : ((parityUp p) ∘ swap) = parityDown p := by
    funext x
    simp [parityUp, parityDown, swap, Bool.and_comm]
  rw [comp] at counts
  refine ⟨w.countP (parityDown p), ?_⟩
  rw [oddCount_eq_sum, counts]
  omega


/-- The diagonal leading equations for the given word force zero
Cartan weight and even parity in arbitrary rank. -/
theorem leading_hamiltonians_eq_zero_cartan_and_parity {K : Type} [Field K] [IsCharP K 0]
    (p : I → Bool) (indices : List I) (nodup : indices.Nodup)
    (cover : ∀ i, i ∈ indices) (mu : I → K) (simple : Function.Injective mu)
    (w : List (UnitIndex I))
    (zero : ∀ i d, leadingHamiltonianCoefficient p indices mu w i d = 0) :
    (∀ d, cartanWeight w d = 0) ∧ (∃ k : Nat, w.countP (unitParity p) = 2*k) := by
  have paired := leading_hamiltonians_eq_zero_implies_paired p indices nodup cover mu simple w zero
  exact ⟨cartan_weight_eq_zero_of_paired w paired, even_odd_count_of_paired p w paired⟩


end MatrixUnits

end ClassicalCentralizer

#print axioms ClassicalCentralizer.supertranspose_bracketCoeff
#print axioms ClassicalCentralizer.diagonal_bracketCoeff
#print axioms ClassicalCentralizer.diagonal_pair_leibniz_eq
#print axioms ClassicalCentralizer.word_diagonal_coeff_eq_occurrences

#print axioms ClassicalCentralizer.degree_of_nonzero_replacement
#print axioms ClassicalCentralizer.leading_hamiltonian_eq_weight
#print axioms ClassicalCentralizer.leading_hamiltonians_eq_zero_implies_paired

#print axioms ClassicalCentralizer.cartan_bracket_coeff
#print axioms ClassicalCentralizer.cartan_weight_eq_zero_of_paired
#print axioms ClassicalCentralizer.even_odd_count_of_paired
#print axioms ClassicalCentralizer.leading_hamiltonians_eq_zero_cartan_and_parity
