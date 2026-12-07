import Lean

/-!
The coefficient argument for the quadratic centralizer at a simple
diagonal shift. It is independent of the number and parity of indices.
-/

namespace GeneralRank

open Lean.Grind

attribute [local instance] Ring.intCast

section Weights

variable {I K : Type} [Field K]

def difference (a : I → I → Nat) (i j : I) : Int :=
  (a j i : Int) - (a i j : Int)

def EquallyPaired (a : I → I → Nat) : Prop :=
  ∀ i j, a i j = a j i

def diagonalIndicator [DecidableEq I] (j : I) (i : I) : K :=
  if i = j then 1 else 0

def weight (indices : List I) (mu lambda : I → K)
    (a : I → I → Nat) (i : I) : K :=
  (indices.map (fun j => IntCast.intCast (R := K) (difference a i j) *
    ((lambda i - lambda j) / (mu i - mu j)))).sum

private theorem sum_map_zero (l : List I) (f : I → K)
    (h : ∀ j ∈ l, f j = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hhead := h j (by simp)
    have htail : ∀ k ∈ l, f k = 0 := by
      intro k hk
      exact h k (by simp [hk])
    simp only [List.map_cons, List.sum_cons, hhead, ih htail]
    exact AddCommMonoid.add_zero _

private theorem sum_map_indicator (l : List I) (j : I) (f : I → K)
    (nodup : l.Nodup) (mem : j ∈ l)
    (hzero : ∀ k, k ≠ j → f k = 0) : (l.map f).sum = f j := by
  induction l with
  | nil => simp at mem
  | cons k l ih =>
    rw [List.nodup_cons] at nodup
    by_cases h : k = j
    · subst k
      have tail : ∀ k ∈ l, f k = 0 := by
        intro k hk
        apply hzero
        intro heq
        subst k
        exact nodup.1 hk
      simp only [List.map_cons, List.sum_cons, sum_map_zero l f tail]
      exact AddCommMonoid.add_zero _
    · have htail : j ∈ l := by
        simpa [List.mem_cons, Ne.symm h] using mem
      simp only [List.map_cons, List.sum_cons, hzero k h, ih nodup.2 htail]
      exact AddCommMonoid.zero_add _

/-- Substituting diagonal coordinates equal to the j-th indicator extracts
the coefficient of the individual pair (i,j). -/
theorem indicator_weight [DecidableEq I] (indices : List I) (nodup : indices.Nodup)
    (mu : I → K) (a : I → I → Nat) (i j : I) (hij : i ≠ j) (mem : j ∈ indices) :
    weight indices mu (diagonalIndicator j) a i =
      IntCast.intCast (R := K) (difference a i j) * ((-1 : K) / (mu i - mu j)) := by
  unfold weight
  rw [sum_map_indicator _ j _ nodup mem]
  · simp [diagonalIndicator, hij, AddCommGroup.sub_eq_add_neg, AddCommMonoid.zero_add]
  · intro k hk
    simp [diagonalIndicator, hij, hk, Field.div_eq_mul_inv, AddCommGroup.sub_self,
      Semiring.zero_mul, Semiring.mul_zero]

/-- The simultaneous resonance equations have exactly the pair-balanced
solutions. The spectral hypothesis is pairwise distinctness. -/
theorem all_weights_zero_iff_paired [DecidableEq I] [IsCharP K 0]
    (indices : List I) (nodup : indices.Nodup)
    (cover : ∀ i, i ∈ indices) (mu : I → K)
    (simple : Function.Injective mu) (a : I → I → Nat) :
    (∀ i lambda, weight indices mu lambda a i = 0) ↔ EquallyPaired a := by
  constructor
  · intro vanish i j
    by_cases h : i = j
    · subst j
      rfl
    have eq0 := vanish i (diagonalIndicator j)
    rw [indicator_weight indices nodup mu a i j h (cover j)] at eq0
    have delta : mu i - mu j ≠ 0 := by
      intro zero
      apply h
      apply simple
      grind
    have inv := Field.mul_inv_cancel delta
    have diff : IntCast.intCast (R := K) (difference a i j) = 0 := by
      rw [Field.div_eq_mul_inv] at eq0
      grind
    have erased := (IsCharP.intCast_eq_zero_iff (α := K) (p := 0)
      (difference a i j)).1 diff
    simp only [difference] at erased
    omega
  · intro paired i lambda
    unfold weight
    apply sum_map_zero
    intro j _
    rw [show difference a i j = 0 by simp [difference, paired i j]]
    rw [show IntCast.intCast (R := K) (0 : Int) = 0 from
      (IsCharP.intCast_eq_zero_iff (α := K) (p := 0) 0).2 (by decide)]
    exact Semiring.zero_mul _

end Weights

section Signs

/-- The sign from transpose, using the order in which the two orientations
of each root pair are adjacent in a PBW monomial. -/
def pairTransposeSign (p q : Bool) (a b : Nat) : Int :=
  (if p && (p != q) then -1 else 1)^a *
  (if q && (p != q) then -1 else 1)^b *
  (if p != q then -1 else 1)^(a*b)

theorem pair_transpose_sign_eq_one (p q : Bool) (a : Nat)
    (exterior : p ≠ q → a < 2) : pairTransposeSign p q a a = 1 := by
  by_cases same : p = q
  · subst q
    cases p <;> simp [pairTransposeSign, Int.one_pow]
  · have casesA : a = 0 ∨ a = 1 := by
      have := exterior same
      omega
    rcases casesA with h | h <;> subst a <;>
      cases p <;> cases q <;> decide

structure PairData where
  p : Bool
  q : Bool
  forward : Nat
  backward : Nat

def totalTransposeSign (pairs : List PairData) : Int :=
  (pairs.map (fun e => pairTransposeSign e.p e.q e.forward e.backward)).prod

theorem balanced_sign_eq_one (pairs : List PairData)
    (balanced : ∀ e ∈ pairs, e.forward = e.backward)
    (exterior : ∀ e ∈ pairs, e.p ≠ e.q → e.forward < 2) :
    totalTransposeSign pairs = 1 := by
  induction pairs with
  | nil => rfl
  | cons e rest ih =>
    have ee : e.forward = e.backward := balanced e (by simp)
    have he := pair_transpose_sign_eq_one e.p e.q e.forward (exterior e (by simp))
    have hrest := ih (fun e h => balanced e (by simp [h]))
      (fun e h => exterior e (by simp [h]))
    unfold totalTransposeSign at hrest ⊢
    simp only [List.map_cons, List.prod_cons, ← ee, he, hrest]
    decide

end Signs

section LeadingCoefficient

variable {I K : Type} [DecidableEq I] [Field K] [IsCharP K 0]

def pairData (parity : I → Bool) (a : I → I → Nat) (i j : I) : PairData :=
  ⟨parity i, parity j, a i j, a j i⟩

def reverseExponents (a : I → I → Nat) (i j : I) : Nat := a j i

def monomialSign (parity : I → Bool) (pairs : List (I × I))
    (a : I → I → Nat) : Int :=
  totalTransposeSign (pairs.map fun (i, j) => pairData parity a i j)

/-- A nonzero leading coefficient of a common invariant cannot be sent
to its negative by supertranspose. The hypotheses give its leading
weight equations, the exterior bound, and the coefficient action. -/
theorem leading_coefficient_excludes_minus
    (indices : List I) (nodup : indices.Nodup) (cover : ∀ i, i ∈ indices)
    (mu : I → K) (simple : Function.Injective mu)
    (parity : I → Bool) (pairs : List (I × I))
    (a : I → I → Nat) (coefficient : (I → I → Nat) → K)
    (nonzero : coefficient a ≠ 0)
    (exterior : ∀ i j, parity i ≠ parity j → a i j < 2)
    (weightEquation : ∀ i lambda,
      coefficient a * weight indices mu lambda a i = 0)
    (antiEquation : IntCast.intCast (R := K) (monomialSign parity pairs a) *
      coefficient (reverseExponents a) = -coefficient a) : False := by
  have vanish : ∀ i lambda, weight indices mu lambda a i = 0 := by
    intro i lambda
    have h := weightEquation i lambda
    have hi := Field.mul_inv_cancel nonzero
    grind
  have balanced := (all_weights_zero_iff_paired indices nodup cover mu simple a).1 vanish
  have reversed : reverseExponents a = a := by
    funext i j
    exact balanced j i
  have sign : monomialSign parity pairs a = 1 := by
    unfold monomialSign
    apply balanced_sign_eq_one
    · intro e he
      obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 he
      exact balanced i j
    · intro e he
      obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 he
      exact exterior i j
  rw [sign, reversed] at antiEquation
  have castOne : IntCast.intCast (R := K) (1 : Int) = 1 := Ring.intCast_ofNat 1
  rw [castOne, Semiring.one_mul] at antiEquation
  have twoNonzero : (2 : K) ≠ 0 := by
    intro h
    have hmod := (IsCharP.ofNat_eq_zero_iff (α := K) 0 (x := 2)).1 h
    contradiction
  grind

end LeadingCoefficient

section Filtration

variable {R : Type} [Ring R]

/-- If the associated graded of a stable subspace has only the plus
eigenspace, then the involution acts trivially on the subspace. This
works for the least transverse degree or the top PBW degree. -/
theorem fixed_by_filtered_involution
    (C : R → Prop) (theta : R → R)
    (sub_closed : ∀ x y, C x → C y → C (x - y))
    (stable : ∀ x, C x → C (theta x))
    (map_sub : ∀ x y, theta (x-y) = theta x - theta y)
    (involutive : ∀ x, C x → theta (theta x) = x)
    (leading_excludes_minus : ∀ x, C x → theta x = -x → x = 0) :
    ∀ x, C x → theta x = x := by
  intro x hx
  have hd := sub_closed x (theta x) hx (stable x hx)
  have hminus : theta (x-theta x) = -(x-theta x) := by
    rw [map_sub, involutive x hx]
    grind
  have hz := leading_excludes_minus (x-theta x) hd hminus
  grind

/-- A subspace stable under the bracket is commutative if an
anti-automorphism fixes it pointwise and 2 is cancellable. -/
theorem commutative_of_fixed
    (C : R → Prop) (theta : R → R) (bracket : R → R → R)
    (bracket_closed : ∀ x y, C x → C y → C (bracket x y))
    (anti : ∀ x y, theta (bracket x y) = -bracket (theta x) (theta y))
    (fixed : ∀ x, C x → theta x = x)
    (noTwoTorsion : ∀ z : R, z = -z → z = 0) :
    ∀ x y, C x → C y → bracket x y = 0 := by
  intro x y hx hy
  apply noTwoTorsion
  have h := anti x y
  rw [fixed x hx, fixed y hy, fixed _ (bracket_closed x y hx hy)] at h
  exact h

end Filtration

section Completion

variable {R : Type} [Ring R]

/-- Successively lifting the least nonzero filtration piece gives an
approximant to every prescribed order. No bounded-degree assertion is
made about the approximants. -/
theorem approximation_at_every_order
    (A C : R → Prop) (F : Nat → R → Prop)
    (zero : A 0) (add : ∀ a b, A a → A b → A (a+b))
    (contained : ∀ a, A a → C a)
    (sub : ∀ a b, C a → C b → C (a-b))
    (atZero : ∀ f, F 0 f)
    (lift : ∀ k f, C f → F k f → ∃ p, A p ∧ F (k+1) (f-p))
    (f : R) (hf : C f) : ∀ k, ∃ p, A p ∧ C (f-p) ∧ F k (f-p) := by
  intro k
  induction k with
  | zero => exact ⟨0, zero, sub f 0 hf (contained 0 zero), atZero _⟩
  | succ k ih =>
    obtain ⟨p, hp, hcp, hfp⟩ := ih
    obtain ⟨q, hq, hfq⟩ := lift k (f-p) hcp hfp
    have same : f-(p+q) = f-p-q := by grind
    exact ⟨p+q, add p q hp hq, sub f _ hf (contained _ (add p q hp hq)),
      same ▸ hfq⟩

end Completion

section CoefficientRecursion

variable {R : Type} [Ring R]

/-- In the coefficient recursion of an invertible linear series equation,
the solution coefficients stay inside the prescribed additive subgroup
when the rows and the inverse of the constant row preserve it. Here `R`
may be a space of matrix or column coefficients with pointwise operations. -/
theorem coefficients_of_linear_recursion
    (In : R → Prop) (q b : Nat → R) (row : Nat → R → R) (inv : R → R)
    (zero : In 0) (add : ∀ a c, In a → In c → In (a+c))
    (sub : ∀ a c, In a → In c → In (a-c))
    (source : ∀ n, In (b n)) (rowPreserves : ∀ k a, In a → In (row k a))
    (invPreserves : ∀ a, In a → In (inv a))
    (leftInverse : ∀ a, inv (row 0 a) = a)
    (equation : ∀ n,
      row 0 (q n) = b n - ((List.range n).map fun i => row (n-i) (q i)).sum) :
    ∀ n, In (q n) := by
  have sumMem : ∀ l : List R, (∀ a ∈ l, In a) → In l.sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a t ih =>
      intro h
      exact add a t.sum (h a (by simp)) (ih fun c hc => h c (by simp [hc]))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hs : In (((List.range n).map fun i => row (n-i) (q i)).sum) := by
      apply sumMem
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact rowPreserves _ _ (ih i (List.mem_range.1 hi))
    rw [← leftInverse (q n), equation n]
    exact invPreserves _ (sub _ _ (source n) hs)

end CoefficientRecursion

section DegreeTwo

variable {I K : Type} [Field K]

def edge (mu : I → K) (c : I → I → K) (i j : I) : K :=
  (mu i - mu j) * c i j

/-- Exactness of the triangle condition on the complete graph. It gives
the off-diagonal part of the centralizer in total degree two. -/
theorem triangle_is_gradient (mu : I → K) (c : I → I → K)
    (b : I) (symmetric : ∀ i j, c i j = c j i)
    (triangle : ∀ i j k, edge mu c i j + edge mu c j k + edge mu c k i = 0) :
    ∀ i j, edge mu c i j = edge mu c i b - edge mu c j b := by
  intro i j
  have h := triangle i j b
  unfold edge at h ⊢
  rw [symmetric b i] at h
  grind

end DegreeTwo

section DegreeThree

variable {I K : Type} [Field K] [DecidableEq I]

def triangleForm (mu lambda : I → K) (i j k : I) : K :=
  (mu k - mu j) * lambda i + (mu i - mu k) * lambda j + (mu j - mu i) * lambda k

/-- Extract the coefficient of the i-th diagonal variable in the
tetrahedron relation for the cubic cycle coefficients. -/
theorem tetrahedron_slice (mu : I → K) (a : I → I → I → K)
    (i j k b : I) (hij : i ≠ j) (hik : i ≠ k) (hib : i ≠ b)
    (tetrahedron : ∀ lambda,
      a j k b * triangleForm mu lambda j k b - a i k b * triangleForm mu lambda i k b +
        a i j b * triangleForm mu lambda i j b - a i j k * triangleForm mu lambda i j k = 0) :
    (mu j - mu k) * a i j k =
      (mu j - mu b) * a i j b - (mu k - mu b) * a i k b := by
  have h := tetrahedron (diagonalIndicator i)
  simp [triangleForm, diagonalIndicator, Ne.symm hij, Ne.symm hik, Ne.symm hib,
    Semiring.mul_zero, Semiring.mul_one, AddCommMonoid.add_zero] at h
  grind

private theorem row_zero (mu : I → K) (simple : Function.Injective mu)
    (a : I → I → I → K) (swapLast : ∀ i j k, a i j k = a i k j)
    (slice : ∀ i j k b, i ≠ j → i ≠ k → i ≠ b → j ≠ k → j ≠ b → k ≠ b →
      (mu j - mu k) * a i j k = (mu j - mu b) * a i j b - (mu k - mu b) * a i k b)
    (i b : I) (hib : i ≠ b) (anchor : ∀ j, j ≠ i → j ≠ b → a i b j = 0) :
    ∀ j k, i ≠ j → i ≠ k → j ≠ k → a i j k = 0 := by
  intro j k hij hik hjk
  by_cases hjb : j = b
  · subst j
    exact anchor k (Ne.symm hik) (Ne.symm hjk)
  by_cases hkb : k = b
  · subst k
    rw [swapLast]
    exact anchor j (Ne.symm hij) hjk
  have h := slice i j k b hij hik hib hjk hjb hkb
  have hj : a i j b = 0 := (swapLast i j b).trans (anchor j (Ne.symm hij) hjb)
  have hk : a i k b = 0 := (swapLast i k b).trans (anchor k (Ne.symm hik) hkb)
  rw [hj, hk] at h
  have diff : mu j - mu k ≠ 0 := by
    intro zero
    apply hjk
    apply simple
    grind
  have hi := Field.mul_inv_cancel diff
  grind

/-- If the symmetric cubic coefficient array vanishes on triples
containing a fixed pair, it vanishes on every triple. Apply this to a
difference of two arrays to obtain uniqueness from the fixed pair. -/
theorem cubic_coefficients_determined_by_pair (mu : I → K) (simple : Function.Injective mu)
    (a : I → I → I → K) (swapFirst : ∀ i j k, a i j k = a j i k)
    (swapLast : ∀ i j k, a i j k = a i k j)
    (slice : ∀ i j k b, i ≠ j → i ≠ k → i ≠ b → j ≠ k → j ≠ b → k ≠ b →
      (mu j - mu k) * a i j k = (mu j - mu b) * a i j b - (mu k - mu b) * a i k b)
    (u v : I) (huv : u ≠ v)
    (anchor : ∀ k, k ≠ u → k ≠ v → a u v k = 0) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i j k = 0 := by
  have hu := row_zero mu simple a swapLast slice u v huv anchor
  intro i j k hij hik hjk
  by_cases hiu : i = u
  · subst i
    exact hu j k hij hik hjk
  apply row_zero mu simple a swapLast slice i u hiu _ j k hij hik hjk
  intro l hli hlu
  rw [swapFirst]
  exact hu i l (Ne.symm hiu) (Ne.symm hlu) (Ne.symm hli)

end DegreeThree

end GeneralRank

#print axioms GeneralRank.all_weights_zero_iff_paired
#print axioms GeneralRank.balanced_sign_eq_one
#print axioms GeneralRank.leading_coefficient_excludes_minus
#print axioms GeneralRank.fixed_by_filtered_involution
#print axioms GeneralRank.commutative_of_fixed
#print axioms GeneralRank.approximation_at_every_order
#print axioms GeneralRank.coefficients_of_linear_recursion
#print axioms GeneralRank.triangle_is_gradient
#print axioms GeneralRank.tetrahedron_slice
#print axioms GeneralRank.cubic_coefficients_determined_by_pair
