import SymmetricPoissonLaws

/-! The parity of the ordered-word expansion agrees with the parity
automorphism of the concrete symmetric superalgebra. -/
namespace SymmetricPoissonParity

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonLaws SymmetricHamiltonian
open PBWSupercommutator (wordParity)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

omit [IsCharP K 0] in
theorem twist_word (p : Bool) (w : List (Root m n)) :
    twist p (sWord (K := K) w) = Signed (p && wordParity w) (sWord w) := by
  induction w with
  | nil =>
    cases p <;> exact twist_coeff (m := m) (n := n) _ (1 : K)
  | cons a w ih =>
    let X : S K m n := sGen a
    let Y : S K m n := sWord w
    have eigX : twist p X = Signed (p && rootParity a) X := twist_gen p a
    have eigY : twist p Y = Signed (p && wordParity w) Y := ih
    change twist p (X*Y) = Signed (p && xor (rootParity a) (wordParity w)) (X*Y)
    rw [twist_mul, eigX, eigY]
    cases p <;> cases rootParity a <;> cases wordParity w <;>
      simp [Signed, PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

omit [IsCharP K 0] in
theorem twist_homogeneous (s p : Bool) {x : S K m n} (hx : Homogeneous p x) :
    twist s x = Signed (s && p) x := by
  obtain ⟨xs, rfl, parity⟩ := hx
  induction xs with
  | nil =>
    change twist s (coeff (0 : K) : S K m n) = Signed (s && p) (coeff (0 : K))
    rw [twist_coeff, coeff_zero]
    cases s <;> cases p <;> simp [Signed, PBWSupercommutator.signed, AddCommGroup.neg_zero]
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    have hW : twist s W = Signed (s && p) W := by
      have h := twist_word (K := K) s a.2.val
      rwa [parity a (by simp)] at h
    have hV : twist s V = Signed (s && p) V := ih (fun t ht => parity t (by simp [ht]))
    change twist s ((coeff a.1 : S K m n)*W+V) = Signed (s && p) ((coeff a.1 : S K m n)*W+V)
    rw [twist_add, twist_mul, twist_coeff, hW, hV]
    cases s <;> cases p <;>
      simp [Signed, PBWSupercommutator.signed, Ring.mul_neg, AddCommGroup.neg_add]

abbrev parityWords (p : Bool) (xs : List (K × RootWord m n)) :=
  xs.filter fun t => wordParity t.2.val == p

omit [IsCharP K 0] in
private theorem parityWords_homogeneous (p : Bool) (xs : List (K × RootWord m n)) :
    Homogeneous p (combination false (parityWords p xs)) :=
  ⟨_, rfl, fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩

omit [IsCharP K 0] in
theorem split_parity (xs : List (K × RootWord m n)) :
    combination false xs =
      combination false (parityWords false xs) + combination false (parityWords true xs) := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a xs ih =>
    have ft : (false == true) = false := rfl
    have tf : (true == false) = false := rfl
    cases h : wordParity a.2.val <;>
      simp only [parityWords, List.filter_cons, h, ft, tf,
        beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, combination, List.map_cons,
        List.sum_cons] at ih ⊢
    · rw [ih, AddCommMonoid.add_assoc]
    · rw [ih]
      grind

private theorem eq_zero_of_double (x : S K m n) (h : x+x=0) : x=0 := by
  let two : K := (1 : K)+1
  have hn : two ≠ 0 := by
    have nonzero := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at nonzero
    intro impossible
    exact (by decide : ¬ (2 % 0 = 0)) (nonzero.1 impossible)
  have ht : (coeff two : S K m n) * x = 0 := by
    have he : (coeff two : S K m n) = coeff (1 : K) + coeff (1 : K) := coeff_add _ _ _
    rw [he, Semiring.right_distrib, coeff_one, Semiring.one_mul, h]
  have hti := congrArg (fun y : S K m n => (coeff two⁻¹ : S K m n) * y) ht
  change (coeff two⁻¹ : S K m n)*((coeff two : S K m n)*x) = (coeff two⁻¹ : S K m n)*0 at hti
  rw [← Semiring.mul_assoc, ← coeff_mul, CommSemiring.mul_comm two⁻¹ two,
    Field.mul_inv_cancel hn, coeff_one, Semiring.one_mul, Semiring.mul_zero] at hti
  exact hti

theorem homogeneous_of_twist (p : Bool) {x : S K m n}
    (hx : twist true x = Signed p x) : Homogeneous p x := by
  obtain ⟨xs, _, eval⟩ := PBWBasisCoordinates.finite_combination false x
  let A : S K m n := combination false (parityWords false xs)
  let B : S K m n := combination false (parityWords true xs)
  have value : x = A+B := eval.symm.trans (split_parity xs)
  have tA : twist true A = A := twist_homogeneous true false (parityWords_homogeneous false xs)
  have tB : twist true B = -B := twist_homogeneous true true (parityWords_homogeneous true xs)
  rw [value, twist_add, tA, tB] at hx
  cases p with
  | false =>
    change A + -B = A + B at hx
    have cancel : -B = B := by grind
    have zero : B = 0 := eq_zero_of_double _ (by grind)
    rw [zero, AddCommMonoid.add_zero] at value
    rw [value]
    exact parityWords_homogeneous false xs
  | true =>
    change A + -B = -(A + B) at hx
    have cancel : A = -A := by rw [AddCommGroup.neg_add] at hx; grind
    have zero : A = 0 := eq_zero_of_double _ (by grind)
    rw [zero, AddCommMonoid.zero_add] at value
    rw [value]
    exact parityWords_homogeneous true xs

theorem homogeneous_iff_twist (p : Bool) (x : S K m n) :
    Homogeneous p x ↔ twist true x = Signed p x :=
  ⟨twist_homogeneous true p, homogeneous_of_twist p⟩

theorem homogeneous_product (p q : Bool) {x y : S K m n}
    (hx : Homogeneous p x) (hy : Homogeneous q y) : Homogeneous (xor p q) (x*y) := by
  apply homogeneous_of_twist
  rw [twist_mul, twist_homogeneous true p hx, twist_homogeneous true q hy]
  cases p <;> cases q <;>
    simp [Signed, PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

theorem homogeneous_shift (c : SymmetricTranslation.Offset K m n) (p : Bool) {x : S K m n}
    (hx : Homogeneous p x) : Homogeneous p (SymmetricTranslation.shift c x) := by
  apply homogeneous_of_twist
  rw [← SymmetricTranslation.shift_twist, twist_homogeneous true p hx]
  cases p <;> simp [Signed, PBWSupercommutator.signed, SymmetricTranslation.shift_neg]

theorem homogeneous_word (w : List (Root m n)) :
    Homogeneous (wordParity w) (sWord (K := K) w) :=
  homogeneous_of_twist _ (twist_word true w)

omit [IsCharP K 0] in
theorem homogeneous_generator (a : Root m n) : Homogeneous (rootParity a) (sGen (K := K) a) := by
  refine ⟨[((1 : K), singletonWord a)], ?_, ?_⟩
  · have eq : combination false [((1 : K), singletonWord a)] = sWord [a] := by
      simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, coeff_one,
        Semiring.one_mul, AddCommMonoid.add_zero]
      rfl
    exact eq.trans (Semiring.mul_one _)
  · intro t h
    simp at h
    subst t
    change xor (rootParity a) false = rootParity a
    cases rootParity a <;> rfl

end SymmetricPoissonParity

#print axioms SymmetricPoissonParity.homogeneous_iff_twist
#print axioms SymmetricPoissonParity.homogeneous_product
#print axioms SymmetricPoissonParity.homogeneous_shift
