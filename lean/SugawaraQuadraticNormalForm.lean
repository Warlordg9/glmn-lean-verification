import AffineTranslation

/-! The exact right-normal expansion of the second affine trace
power. Its constant coefficient is the singular quadratic vector
in the critical vacuum. -/
namespace SugawaraQuadraticNormalForm

open Lean.Grind TensorPresentation
open MatrixSuperalgebra (Matrix mAdd mMul add_mMul sumAdd leftSum rightSum)
open BerezinianReduction (diagonal diagonal_mul_entry mul_diagonal_entry)
open AffineTranslation (Extended mode tau includeAffine currentMatrix modeMatrix currentSupertrace)
open CriticalAffineVacuum (Affine current identityCurrent scalarSign)
open SugawaraZeroMode (supertrace signed_sum)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {m n : Nat}

private abbrev Index := Fin (m+n)
private abbrev p (i : Index (m := m) (n := n)) :=
  MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev s (i : Index (m := m) (n := n)) := scalarSign K i
local notation "sg" => PBWSupercommutator.signed
local notation "𝒱" => Extended K m n
local notation "𝓛" => List.finRange (m+n)

private theorem add_right (A B C : Matrix m n 𝒱) :
    mMul A (mAdd B C) = mAdd (mMul A B) (mMul A C) := by
  funext i j
  simp only [mMul, mAdd, Semiring.left_distrib, sumAdd]

private theorem supertrace_add (A B : Matrix m n 𝒱) :
    supertrace (mAdd A B) = supertrace A + supertrace B := by
  unfold supertrace mAdd
  have hadd (b : Bool) (x y : 𝒱) : sg b (x+y) = sg b x + sg b y := by
    cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_add]
  simp only [hadd, sumAdd]

private theorem sign_as_scalar (b : Bool) (x : 𝒱) : sg b x = coeff (sg b (1 : K)) * x := by
  cases b <;> simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul]

private theorem sign_outside_left (b : Bool) (x y : 𝒱) : sg b (x * sg b y) = x*y := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.mul_neg, AddCommGroup.neg_neg]

private theorem sign_outside_right (b : Bool) (x y : 𝒱) : sg b (sg b x * y) = x*y := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.neg_mul, AddCommGroup.neg_neg]

private theorem sign_pair (a b : Bool) (x y : 𝒱) : sg a (sg b x * sg a y) = sg b (x*y) := by
  cases a <;> cases b <;>
    simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

private theorem includeAffine_sum {A : Type} (ls : List A) (f : A → Affine K m n) :
    includeAffine (ls.map f).sum = (ls.map (fun x => includeAffine (f x))).sum := by
  induction ls with
  | nil => exact AffineTranslation.includeAffine_zero
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, AffineTranslation.includeAffine_add, ih]

private theorem coeff_sum {A : Type} (ls : List A) (f : A → K) :
    coeff (S := AffineTranslation.relations K m n) (ls.map f).sum =
      (ls.map (fun x => coeff (f x))).sum := by
  induction ls with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, coeff_add, ih]

private theorem include_identity_mode (r : Int) :
    includeAffine (identityCurrent (K := K) (m := m) (n := n) r) =
      ((𝓛).map (fun i => mode (i,i) r)).sum := by
  unfold identityCurrent
  rw [includeAffine_sum]
  rfl

private def D : Matrix m n 𝒱 := diagonal fun _ => tau
private def E : Matrix m n 𝒱 := modeMatrix (-1)

private theorem trace_DD :
    supertrace (mMul (D (K := K) (m := m) (n := n)) D) =
      coeff (Nat.cast (R := K) m - Nat.cast (R := K) n) * (tau*tau) := by
  unfold supertrace D
  simp only [diagonal_mul_entry, diagonal, eq_self, ite_true]
  simp only [sign_as_scalar, rightSum, ← coeff_sum]
  change coeff (((𝓛).map (scalarSign K)).sum) * (tau*tau) = _
  rw [CriticalAffineVacuum.scalarSign_sum]

private theorem trace_DE :
    supertrace (mMul (D (K := K) (m := m) (n := n)) E) =
      includeAffine (identityCurrent (-1))*tau + includeAffine (identityCurrent (-2)) := by
  unfold supertrace D E
  simp only [diagonal_mul_entry, modeMatrix, sign_outside_left]
  have commute (i : Index (m := m) (n := n)) :
      tau * mode (K := K) (i,i) (-1) =
        mode (i,i) (-1) * tau + mode (i,i) (-2) := by
    have h := AffineTranslation.tau_commutator (K := K) (i,i) (-1)
    rw [Int.neg_neg, Ring.intCast_one, coeff_one, Semiring.one_mul, show (-1 : Int)-1 = -2 by decide] at h
    exact h
  simp only [commute, sumAdd, rightSum, include_identity_mode]

private theorem trace_ED :
    supertrace (mMul (E (K := K) (m := m) (n := n)) D) =
      includeAffine (identityCurrent (-1))*tau := by
  unfold supertrace D E
  simp only [mul_diagonal_entry, modeMatrix, sign_outside_right, rightSum, include_identity_mode]

private theorem trace_EE :
    supertrace (mMul (E (K := K) (m := m) (n := n)) E) =
      includeAffine (AffineQuadraticSugawara.quadraticElement (K := K) (m := m) (n := n)) := by
  unfold supertrace E mMul modeMatrix AffineQuadraticSugawara.quadraticElement
  rw [includeAffine_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← signed_sum, includeAffine_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  change sg (p i) (sg (p j) (mode (K := K) (i,j) (-1)) * sg (p i) (mode (j,i) (-1))) = _
  rw [sign_pair, sign_as_scalar]
  simp only [AffineTranslation.includeAffine_mul, AffineTranslation.includeAffine_mode,
    AffineTranslation.includeAffine_coeff]
  rfl

/-- After moving all translations to the right, the coefficient
at `τ⁰` is the concrete singular quadratic Sugawara vector. -/
theorem quadratic_normal_order :
    currentSupertrace (K := K) (m := m) (n := n) 2 =
      includeAffine (AffineQuadraticSugawara.quadraticSugawara) +
        (includeAffine (identityCurrent (-1)) + includeAffine (identityCurrent (-1)))*tau +
        coeff (Nat.cast (R := K) m - Nat.cast (R := K) n)*(tau*tau) := by
  let L : Matrix m n 𝒱 := currentMatrix
  have right_identity : mMul L BerezinianReduction.identity = L := by
    funext i j
    rw [BerezinianReduction.identity, mul_diagonal_entry, Semiring.mul_one]
  change supertrace (mMul L (mMul L BerezinianReduction.identity)) = _
  rw [right_identity]
  change supertrace (mMul (mAdd D E) (mAdd D E)) = _
  rw [add_mMul, add_right, add_right, supertrace_add, supertrace_add, supertrace_add,
    trace_DD, trace_DE, trace_ED, trace_EE]
  rw [AffineQuadraticSugawara.quadraticSugawara, AffineTranslation.includeAffine_add,
    Semiring.right_distrib]
  grind

end SugawaraQuadraticNormalForm

#print axioms SugawaraQuadraticNormalForm.quadratic_normal_order
