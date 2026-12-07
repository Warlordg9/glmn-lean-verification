import AffineTranslation

/-! The matrix `τ+E[-1]` in the concrete extended critical affine
algebra satisfies the right Manin relation. The proof checks the
component signs in the manuscript's column-sign convention. -/
namespace AffineManinRelations

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open AffineTranslation (Extended mode tau includeAffine currentMatrix)
open CriticalAffineVacuum (current)
attribute [local instance] Ring.intCast

variable {K : Type} [CommRing K] {m n : Nat}

abbrev Index (m n : Nat) := Fin (m+n)
abbrev coordinateParity (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
abbrev entryParity (i j : Index m n) := rootParity ((i,j) : Root m n)
local notation "p" => coordinateParity
local notation "ε" => entryParity
local notation "𝒱" => Extended K m n
local notation "sg" => PBWSupercommutator.signed

def maninSign (i j k : Index m n) : Bool :=
  xor (p i && p j) (xor (p i && p k) (p j && p k))

private theorem sign_zero (q : Bool) : sg q (0 : 𝒱) = 0 := by
  cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_zero]

private theorem sign_add (q : Bool) (x y : 𝒱) : sg q (x+y) = sg q x+sg q y := by
  cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_add]

private theorem sign_sub (q : Bool) (x y : 𝒱) : sg q (x-y) = sg q x-sg q y := by
  cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]

private theorem sign_sign (a b : Bool) (x : 𝒱) : sg a (sg b x) = sg (xor a b) x := by
  cases a <;> cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]

private theorem sign_if (q : Bool) (P : Prop) [Decidable P] (x : 𝒱) :
    sg q (if P then x else 0) = if P then sg q x else 0 := by
  by_cases h : P <;> simp [h, sign_zero]

private theorem bracket_sign_left (a b s : Bool) (x y : 𝒱) :
    bracket a b (sg s x) y = sg s (bracket a b x y) := by
  cases s
  · rfl
  · exact PBWSupercommutator.bracket_neg_left _ _ _ _

private theorem bracket_sign_right (a b s : Bool) (x y : 𝒱) :
    bracket a b x (sg s y) = sg s (bracket a b x y) := by
  cases s
  · rfl
  · exact PBWSupercommutator.bracket_neg_right _ _ _ _

private theorem includeAffine_sign (q : Bool) (x : CriticalAffineVacuum.Affine K m n) :
    includeAffine (sg q x) = sg q (includeAffine x) := by
  cases q
  · rfl
  · exact AffineTranslation.includeAffine_neg x

private theorem includeAffine_sub (x y : CriticalAffineVacuum.Affine K m n) :
    includeAffine (x-y) = includeAffine x-includeAffine y := by
  simp only [AddCommGroup.sub_eq_add_neg, AffineTranslation.includeAffine_add,
    AffineTranslation.includeAffine_neg]

private theorem includeAffine_bracket (a b : Bool) (x y : CriticalAffineVacuum.Affine K m n) :
    includeAffine (bracket a b x y) = bracket a b (includeAffine x) (includeAffine y) := by
  simp only [bracket, includeAffine_sub, includeAffine_sign, AffineTranslation.includeAffine_mul]

/-- Matrix-unit bracket in the extension with translation. -/
theorem mode_bracket_expanded (i j k l : Index m n) (r s : Int) :
    bracket (ε i j) (ε k l) (mode (K := K) (i,j) r) (mode (k,l) s) =
      (if k=j then mode (i,l) (r+s) else 0) -
        sg (ε i j && ε k l) (if l=i then mode (k,j) (r+s) else 0) +
        coeff (CriticalAffineVacuum.cocycle K ((i,j),r) ((k,l),s)) := by
  have h := CriticalAffineVacuum.bracket_current_expanded (K := K) i j k l r s
  have hh := congrArg includeAffine h
  by_cases hk : k=j <;> by_cases hl : l=i <;>
    simpa only [includeAffine_bracket, includeAffine_sub, AffineTranslation.includeAffine_mode,
      AffineTranslation.includeAffine_coeff, AffineTranslation.includeAffine_zero,
      AffineTranslation.includeAffine_add, includeAffine_sign, hk, hl, ite_true, ite_false] using hh

private theorem tau_minus_one (i j : Index m n) :
    bracket false (ε i j) tau (mode (K := K) (i,j) (-1)) = mode (i,j) (-2) := by
  have h := AffineTranslation.tau_commutator (K := K) (i,j) (-1)
  rw [Int.neg_neg, Ring.intCast_one, coeff_one, Semiring.one_mul, show (-1 : Int)-1 = -2 by decide] at h
  unfold bracket
  change tau*mode (K := K) (i,j) (-1)-mode (i,j) (-1)*tau = _
  rw [h, AddCommMonoid.add_comm (mode (i,j) (-1)*tau), AddCommGroup.add_sub_cancel]

private theorem minus_one_tau (i j : Index m n) :
    bracket (ε i j) false (mode (K := K) (i,j) (-1)) tau = -mode (i,j) (-2) := by
  rw [PBWSupercommutator.bracket_superantisymm, tau_minus_one, Bool.and_false]
  rfl

private def A (i j k l : Index m n) : 𝒱 :=
  if i=j then sg (p l) (mode (k,l) (-2)) else 0
private def B (i j k l : Index m n) : 𝒱 :=
  if k=l then sg (p j) (mode (i,j) (-2)) else 0
private def C (i j k l : Index m n) : 𝒱 :=
  if k=j then sg (xor (p j) (p l)) (mode (i,l) (-2)) else 0
private def D (i j k l : Index m n) : 𝒱 :=
  if l=i then sg (xor (xor (p j) (p l)) (ε i j && ε k l)) (mode (k,j) (-2)) else 0

private theorem current_entry_bracket (i j k l : Index m n) :
    bracket (ε i j) (ε k l) (currentMatrix (K := K) i j) (currentMatrix k l) =
      A i j k l - B i j k l + (C i j k l - D i j k l) := by
  unfold currentMatrix MatrixSuperalgebra.mAdd BerezinianReduction.diagonal AffineTranslation.modeMatrix
  simp only [PBWSupercommutator.bracket_add_left, PBWSupercommutator.bracket_add_right,
    bracket_sign_left, bracket_sign_right]
  have DD : bracket (ε i j) (ε k l) (if i=j then (tau : 𝒱) else 0)
      (if k=l then tau else 0) = 0 := by
    by_cases h : i=j <;> by_cases h' : k=l <;>
      simp only [h, h', ite_true, ite_false, PBWSupercommutator.bracket_zero_left,
        PBWSupercommutator.bracket_zero_right]
    subst j
    subst l
    change bracket (xor (p i) (p i)) (xor (p k) (p k)) tau tau = 0
    simp [bracket, PBWSupercommutator.signed, AddCommGroup.sub_self]
  have DE : sg (p l) (bracket (ε i j) (ε k l)
      (if i=j then (tau : 𝒱) else 0) (mode (k,l) (-1))) = A i j k l := by
    unfold A
    by_cases h : i=j
    · subst j
      simp only [eq_self, ite_true, show ε i i = false from Bool.xor_self _, tau_minus_one]
    · simp [h, PBWSupercommutator.bracket_zero_left, sign_zero]
  have ED : sg (p j) (bracket (ε i j) (ε k l)
      (mode (i,j) (-1)) (if k=l then (tau : 𝒱) else 0)) = -B i j k l := by
    unfold B
    by_cases h : k=l
    · subst l
      simp only [eq_self, ite_true, show ε k k = false from Bool.xor_self _, minus_one_tau]
      cases p j <;> rfl
    · simp [h, PBWSupercommutator.bracket_zero_right, sign_zero, AddCommGroup.neg_zero]
  have EE : sg (p l) (sg (p j) (bracket (ε i j) (ε k l)
      (mode (K := K) (i,j) (-1)) (mode (k,l) (-1)))) = C i j k l - D i j k l := by
    rw [mode_bracket_expanded, CriticalAffineVacuum.negative_cocycle_zero (K := K)]
    · simp only [coeff_zero, Semiring.add_zero, sign_sign, sign_sub, sign_if]
      rw [Bool.xor_comm (p l) (p j), ← Bool.xor_assoc, Bool.xor_comm (p l) (p j)]
      rfl
    · decide
    · decide
  rw [DD, DE, ED, EE, AddCommMonoid.zero_add]
  grind

private theorem sign_A (i j k l : Index m n) :
    sg (maninSign i j k) (C (K := K) k j i l) = A i j k l := by
  unfold C A
  rw [sign_if]
  by_cases h : i=j
  · subst j
    simp only [ite_true, eq_self, sign_sign]
    change sg (xor (xor (p i && p i) (xor (p i && p k) (p i && p k))) (xor (p i) (p l)))
      (mode (k,l) (-2)) = _
    cases p i <;> cases p k <;> cases p l <;> rfl
  · simp [h]

private theorem sign_B (i j k l : Index m n) :
    sg (maninSign i j k) (D (K := K) k j i l) = B i j k l := by
  unfold D B
  rw [sign_if]
  by_cases h : k=l
  · subst l
    simp only [ite_true, eq_self, sign_sign]
    change sg (xor (maninSign i j k) (xor (xor (p j) (p k))
      ((xor (p k) (p j)) && (xor (p i) (p k))))) (mode (i,j) (-2)) = _
    unfold maninSign
    cases p i <;> cases p j <;> cases p k <;> rfl
  · simp [h, Ne.symm h]

private theorem sign_C (i j k l : Index m n) :
    sg (maninSign i j k) (A (K := K) k j i l) = C i j k l := by
  unfold A C
  rw [sign_if]
  by_cases h : k=j
  · subst j
    simp only [ite_true, eq_self, sign_sign, maninSign]
    cases p i <;> cases p k <;> cases p l <;> rfl
  · simp [h]

private theorem sign_D (i j k l : Index m n) :
    sg (maninSign i j k) (B (K := K) k j i l) = D i j k l := by
  unfold B D
  rw [sign_if]
  by_cases h : l=i
  · subst l
    simp only [ite_true, eq_self, sign_sign]
    change sg (xor (maninSign i j k) (p j)) (mode (k,j) (-2)) =
      sg (xor (xor (p j) (p i)) (xor (p i) (p j) && xor (p k) (p i))) (mode (k,j) (-2))
    unfold maninSign
    cases p i <;> cases p j <;> cases p k <;> rfl
  · simp [h, Ne.symm h]

/-- The order-two right Manin relation, with the sign from exchanging
the two row labels in the graded tensor product. -/
theorem currentMatrix_manin (i j k l : Index m n) :
    bracket (ε i j) (ε k l) (currentMatrix (K := K) i j) (currentMatrix k l) =
      sg (maninSign i j k)
        (bracket (ε k j) (ε i l) (currentMatrix k j) (currentMatrix i l)) := by
  rw [current_entry_bracket, current_entry_bracket, sign_add, sign_sub, sign_sub,
    sign_A, sign_B, sign_C, sign_D, AddCommMonoid.add_comm]

end AffineManinRelations

#print axioms AffineManinRelations.mode_bracket_expanded
#print axioms AffineManinRelations.currentMatrix_manin
