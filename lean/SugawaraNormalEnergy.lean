import AffineNegativeEnergy
import AffineTranslation

/-! A finite right-normal ordering algorithm for the one-point affine
trace powers. Every term in degree `τ^q` has negative-current
energy `k-q`, and the corresponding high-mode tests in the critical
vacuum therefore vanish uniformly. -/
namespace SugawaraNormalEnergy

open Lean.Grind TensorPresentation
open MatrixSuperalgebra (mMul mAdd leftSum rightSum)
open BerezinianReduction (diagonal diagonal_mul_entry identity)
open AffineNegativeEnergy (energy Letter)
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}

abbrev Index (m n : Nat) := Fin (m+n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
local notation "sg" => PBWSupercommutator.signed
local notation "𝒱" => NegativeCurrentEvaluation.Source K m n
local notation "𝓛" => List.finRange (m+n)
local notation "𝒜" => NegativeCurrentEvaluation.relations K m n

private def tau : 𝒱 := gen none

private def current (a : Letter m n) : 𝒱 := gen (some a)

private def word (xs : List (Letter m n)) : 𝒱 :=
  PBWSpanning.wordValue current xs

private def next (a : Letter m n) : Letter m n := (a.1,a.2+1)

private theorem tau_current (a : Letter m n) :
    tau * current (K := K) a = current a * tau + coeff (Nat.cast (R := K) (a.2+1)) * current (next a) := by
  rcases a with ⟨a,r⟩
  have h := defining_relation 𝒜 none (some (a,r))
  change tau * current (a,r) = current (a,r) * tau +
    mk (S := 𝒜) (.mul (.scalar (Nat.cast (R := K) (r+1))) (.generator (some (a,r+1)))) at h
  rw [mk_mul, mk_scalar] at h
  exact h

private def derivativeTerms : List (Letter m n) → List (Nat × List (Letter m n))
  | [] => []
  | a :: xs => (a.2+1,next a :: xs) ::
    ((derivativeTerms xs).map fun t => (t.1,a :: t.2))

private theorem derivativeTerms_energy (xs : List (Letter m n)) :
    ∀ t ∈ derivativeTerms xs, energy t.2 = energy xs+1 := by
  induction xs with
  | nil => simp [derivativeTerms]
  | cons a xs ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [next, energy]
      omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
      simp only [energy, ih w hw]
      omega

private def derivativeValue (xs : List (Letter m n)) : 𝒱 :=
  ((derivativeTerms xs).map (fun t => coeff (Nat.cast (R := K) t.1) * word t.2)).sum

private theorem derivativeValue_cons (a : Letter m n) (xs : List (Letter m n)) :
    derivativeValue (K := K) (a :: xs) =
      coeff (Nat.cast (R := K) (a.2+1)) * (current (next a)*word xs) +
        current a * derivativeValue xs := by
  unfold derivativeValue
  simp only [derivativeTerms, List.map_cons, List.sum_cons, List.map_map]
  change _ + ((derivativeTerms xs).map (fun t =>
    coeff (Nat.cast (R := K) t.1)*(current a*word t.2))).sum = _
  congr 1
  rw [← leftSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [← Semiring.mul_assoc, coeff_central 𝒜 _ (current a), Semiring.mul_assoc]

private theorem tau_word (xs : List (Letter m n)) :
    tau * word (K := K) xs = word xs * tau + derivativeValue xs := by
  induction xs with
  | nil =>
    change tau * 1 = 1 * tau + 0
    rw [Semiring.mul_one, Semiring.one_mul, Semiring.add_zero]
  | cons a xs ih =>
    change tau*(current a*word xs) = (current a*word xs)*tau + derivativeValue (a::xs)
    rw [← Semiring.mul_assoc, tau_current, Semiring.right_distrib, Semiring.mul_assoc,
      ih, Semiring.left_distrib, derivativeValue_cons, Semiring.mul_assoc, Semiring.mul_assoc]
    grind

structure NormalTerm (K : Type) (m n : Nat) where
  scalar : K
  letters : List (Letter m n)
  power : Nat

def NormalTerm.degree (t : NormalTerm K m n) : Nat := energy t.letters + t.power

def termValue (t : NormalTerm K m n) : 𝒱 :=
  coeff t.scalar * (word t.letters * tau ^ t.power)

def normalValue (terms : List (NormalTerm K m n)) : 𝒱 := (terms.map termValue).sum

private theorem sum_append {R : Type} [Ring R] (xs ys : List R) :
    (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, List.sum_cons, ih, AddCommMonoid.add_assoc]

private theorem normalValue_append (xs ys : List (NormalTerm K m n)) :
    normalValue (xs++ys) = normalValue xs+normalValue ys := by
  simp only [normalValue, List.map_append, sum_append]

private theorem normalValue_flatMap {A : Type} (ls : List A) (f : A → List (NormalTerm K m n)) :
    normalValue (ls.flatMap f) = (ls.map (fun x => normalValue (f x))).sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [List.flatMap_cons, normalValue_append, List.map_cons, List.sum_cons, ih]

private def scaleTerm (c : K) (t : NormalTerm K m n) : NormalTerm K m n :=
  ⟨c*t.scalar,t.letters,t.power⟩

private theorem scaleTerm_value (c : K) (t : NormalTerm K m n) :
    termValue (scaleTerm c t) = coeff c * termValue t := by
  unfold scaleTerm termValue
  rw [coeff_mul, Semiring.mul_assoc]

private theorem scaleTerm_sum (c : K) (ts : List (NormalTerm K m n)) :
    normalValue (ts.map (scaleTerm c)) = coeff c * normalValue ts := by
  unfold normalValue
  simp only [List.map_map, Function.comp_def, scaleTerm_value, leftSum]

private def prepend (a : Letter m n) (t : NormalTerm K m n) : NormalTerm K m n :=
  ⟨t.scalar,a :: t.letters,t.power⟩

private theorem prepend_value (a : Letter m n) (t : NormalTerm K m n) :
    termValue (prepend a t) = current a * termValue t := by
  change coeff t.scalar * ((current a * word t.letters)*tau ^ t.power) =
    current a * (coeff t.scalar*(word t.letters * tau ^ t.power))
  rw [← Semiring.mul_assoc (current a), ← coeff_central 𝒜 t.scalar (current a),
    Semiring.mul_assoc, Semiring.mul_assoc]

private theorem prepend_sum (a : Letter m n) (ts : List (NormalTerm K m n)) :
    normalValue (ts.map (prepend a)) = current a * normalValue ts := by
  unfold normalValue
  simp only [List.map_map, Function.comp_def, prepend_value, leftSum]

private def prependTau (t : NormalTerm K m n) : List (NormalTerm K m n) :=
  ⟨t.scalar,t.letters,t.power+1⟩ ::
    ((derivativeTerms t.letters).map (fun x => ⟨t.scalar * Nat.cast x.1,x.2,t.power⟩))

private theorem prependTau_degree (t : NormalTerm K m n) :
    ∀ s ∈ prependTau t, s.degree = t.degree+1 := by
  intro s hs
  rcases List.mem_cons.1 hs with rfl | hs
  · simp [NormalTerm.degree, Nat.add_assoc]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    simp only [NormalTerm.degree, derivativeTerms_energy _ x hx]
    omega

private theorem prependTau_value (t : NormalTerm K m n) :
    normalValue (prependTau t) = tau * termValue t := by
  unfold normalValue prependTau
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  change coeff t.scalar * (word t.letters * tau ^ (t.power+1)) +
    ((derivativeTerms t.letters).map (fun x => coeff (t.scalar * Nat.cast x.1) *
      (word x.2 * tau ^ t.power))).sum =
      tau * (coeff t.scalar * (word t.letters * tau ^ t.power))
  rw [← Semiring.mul_assoc tau, ← coeff_central 𝒜 t.scalar tau, Semiring.mul_assoc,
    ← Semiring.mul_assoc tau, tau_word, Semiring.right_distrib, Semiring.left_distrib,
    Semiring.pow_succ, ← Semiring.mul_assoc (word t.letters) (tau ^ t.power)]
  have powComm (j : Nat) : (tau : 𝒱) ^ j * tau = tau * tau ^ j := by
    induction j with
    | zero => rw [Semiring.pow_zero, Semiring.one_mul, Semiring.mul_one]
    | succ j ih =>
      rw [Semiring.pow_succ, ih, Semiring.mul_assoc, ih]
  rw [Semiring.mul_assoc (word t.letters), powComm, ← Semiring.mul_assoc (word t.letters)]
  congr 1
  unfold derivativeValue
  rw [← rightSum, ← leftSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [coeff_mul, Semiring.mul_assoc, Semiring.mul_assoc]

private theorem prependTau_sum (ts : List (NormalTerm K m n)) :
    normalValue (ts.flatMap prependTau) = tau * normalValue ts := by
  rw [normalValue_flatMap]
  rw [List.map_congr_left (fun t _ => prependTau_value t), leftSum]
  rfl

private def unitSign (i : Index m n) : K := sg (p i) 1

private theorem current_sign (i : Index m n) (x : 𝒱) :
    coeff (unitSign i) * x = sg (p i) x := by
  unfold unitSign
  cases p i <;>
    simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul]

private def prefixEntry (i j : Index m n) (ts : List (NormalTerm K m n)) :
    List (NormalTerm K m n) :=
  (ts.map (prepend ((i,j),0))).map (scaleTerm (unitSign j))

private theorem prefixEntry_degree (i j : Index m n) (ts : List (NormalTerm K m n)) (k : Nat)
    (h : ∀ t ∈ ts, t.degree = k) :
    ∀ a ∈ prefixEntry i j ts, a.degree = k+1 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
  change energy (((i,j),0)::u.letters) + u.power = k+1
  simp only [energy]
  have he := h u hu
  unfold NormalTerm.degree at he
  omega

private theorem prefixEntry_value (i j : Index m n) (ts : List (NormalTerm K m n)) :
    normalValue (prefixEntry i j ts) = sg (p j) (current ((i,j),0)) * normalValue ts := by
  rw [prefixEntry, scaleTerm_sum, prepend_sum, ← Semiring.mul_assoc, current_sign]

/-- Right-normal entries of the power of the negative current matrix.
Every step either raises the translation power or prepends a generator
or differentiates an existing letter. -/
def normalMatrix : Nat → Index m n → Index m n → List (NormalTerm K m n)
  | 0, i, j => if i=j then [⟨1,[],0⟩] else []
  | k+1, i, j =>
    (normalMatrix k i j).flatMap prependTau ++
      (𝓛).flatMap (fun c => prefixEntry i c (normalMatrix k c j))

theorem normalMatrix_degree (k : Nat) (i j : Index m n) :
    ∀ t ∈ normalMatrix (K := K) k i j, t.degree = k := by
  induction k generalizing i j with
  | zero =>
    by_cases h : i=j <;> simp [normalMatrix, h, NormalTerm.degree, energy]
  | succ k ih =>
    intro t ht
    rcases List.mem_append.1 ht with hl | hr
    · obtain ⟨a, ha, hit⟩ := List.mem_flatMap.1 hl
      rw [prependTau_degree a t hit, ih i j a ha]
    · obtain ⟨c, _, hit⟩ := List.mem_flatMap.1 hr
      exact prefixEntry_degree i c _ k (ih c j) t hit

theorem normalMatrix_value (k : Nat) (i j : Index m n) :
    normalValue (normalMatrix (K := K) k i j) =
      SugawaraLeadingSymbol.matrixPower SugawaraLeadingSymbol.Source.currentMatrix k i j := by
  induction k generalizing i j with
  | zero =>
    have hn : normalValue ([⟨1,[],0⟩] : List (NormalTerm K m n)) = 1 := by
      change coeff (S := 𝒜) (1 : K)*(1*tau^0)+0 = 1
      rw [Semiring.pow_zero, coeff_one, Semiring.mul_one, Semiring.mul_one, Semiring.add_zero]
    by_cases h : i=j <;>
      simp [normalMatrix, h, SugawaraLeadingSymbol.matrixPower, identity, diagonal, hn] <;> rfl
  | succ k ih =>
    rw [normalMatrix, normalValue_append, prependTau_sum, normalValue_flatMap]
    simp only [prefixEntry_value, ih]
    let X : MatrixSuperalgebra.Matrix m n 𝒱 := SugawaraLeadingSymbol.matrixPower
      (SugawaraLeadingSymbol.Source.currentMatrix (K := K)) k
    change tau*X i j + ((𝓛).map (fun c => sg (p c) (current ((i,c),0))*X c j)).sum =
      mMul SugawaraLeadingSymbol.Source.currentMatrix X i j
    rw [SugawaraLeadingSymbol.Source.currentMatrix, MatrixSuperalgebra.add_mMul]
    change _ = mMul (diagonal fun _ => tau) X i j +
      mMul (fun i j => sg (p j) (current ((i,j),0))) X i j
    rw [diagonal_mul_entry]
    rfl

def traceNormalForm (k : Nat) : List (NormalTerm K m n) :=
  (𝓛).flatMap (fun i => (normalMatrix k i i).map (scaleTerm (unitSign i)))

theorem traceNormalForm_degree (k : Nat) :
    ∀ t ∈ traceNormalForm (K := K) (m := m) (n := n) k, t.degree = k := by
  intro t ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
  exact normalMatrix_degree k i i a ha

theorem traceNormalForm_value (k : Nat) :
    normalValue (traceNormalForm (K := K) (m := m) (n := n) k) =
      SugawaraLeadingSymbol.Source.currentSupertrace k := by
  unfold traceNormalForm SugawaraLeadingSymbol.Source.currentSupertrace
  rw [normalValue_flatMap]
  simp only [scaleTerm_sum, normalMatrix_value, current_sign]

/-- The coefficient of `τ^q` furnished by the explicit right-normal
algorithm, evaluated as a negative current word in the affine algebra. -/
def vacuumCoefficient (k q : Nat) : CriticalAffineVacuum.Affine K m n :=
  ((traceNormalForm k).filter (fun t => decide (t.power=q)) |>.map
    (fun t => coeff t.scalar * AffineNegativeEnergy.word t.letters)).sum

theorem vacuumCoefficient_energy (k q : Nat) :
    AffineNegativeEnergy.Bounded (k-q) (vacuumCoefficient (K := K) (m := m) (n := n) k q) := by
  let ts := (traceNormalForm (K := K) (m := m) (n := n) k).filter (fun t => decide (t.power=q))
  refine ⟨ts.map (fun t => (t.scalar,t.letters)), ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h, parity⟩ := List.mem_filter.1 ht
    have d := traceNormalForm_degree k t h
    have eq : t.power=q := of_decide_eq_true parity
    unfold NormalTerm.degree at d
    change energy t.letters ≤ k-q
    omega
  · unfold vacuumCoefficient
    simp only [ts, List.map_map, Function.comp_def]

/-- Positive modes strictly above `k-q` annihilate the coefficient
at translation degree `q` in order `k`. -/
theorem vacuumCoefficient_high_mode_annihilates (a : Root m n) (r : Int) (k q : Nat)
    (h : ((k-q : Nat) : Int) < r) :
    CriticalAffineVacuum.act (CriticalAffineVacuum.current a r)
      (CriticalAffineVacuum.vacuumClass (vacuumCoefficient (K := K) (m := m) (n := n) k q)) =
        CriticalAffineVacuum.vacuumClass 0 :=
  AffineNegativeEnergy.bounded_high_mode_annihilates _ _ _ _ (vacuumCoefficient_energy k q) h

end SugawaraNormalEnergy

#print axioms SugawaraNormalEnergy.prependTau_sum

#print axioms SugawaraNormalEnergy.traceNormalForm_value
#print axioms SugawaraNormalEnergy.vacuumCoefficient_energy
#print axioms SugawaraNormalEnergy.vacuumCoefficient_high_mode_annihilates
