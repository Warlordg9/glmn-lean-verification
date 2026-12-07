import TensorPresentation
import MatrixPBWSpanning

/-!
Derivations on the symmetric presentation defined by diagonal weights
on its generators. The equations are checked against the actual
presentation, so the derivation acts on the quotient.
-/
namespace SymmetricCartan

open Lean.Grind TensorPresentation
open TensorPresentation.Expr

variable {K : Type} [CommRing K] {m n : Nat}

local notation "𝒮" => symmetricRelations (K := K) m n

def weightedExpr (weight : Root m n → K) : Expr K (Root m n) → Symmetric K m n
  | .scalar _ => 0
  | .generator a => coeff (weight a) * gen a
  | .add a b => weightedExpr weight a + weightedExpr weight b
  | .neg a => -weightedExpr weight a
  | .mul a b => weightedExpr weight a * mk b + mk a * weightedExpr weight b

private theorem weighted_pair (weight : Root m n → K) (a b : Root m n) :
    weightedExpr weight (.mul (.generator a) (.generator b)) =
      coeff (weight a + weight b) * (gen (S := 𝒮) a * gen b) := by
  simp only [weightedExpr, coeff_add, Semiring.right_distrib]
  change (coeff (weight a) * gen (S := 𝒮) a) * gen b +
      gen a * (coeff (weight b) * gen b) = _
  rw [← Semiring.mul_assoc (gen (S := 𝒮) a) (coeff (weight b)),
    ← coeff_central 𝒮 (weight b) (gen a)]
  simp only [Semiring.mul_assoc]

theorem weightedExpr_respects (weight : Root m n → K)
    {a b : Expr K (Root m n)} (h : Rel 𝒮 a b) :
    weightedExpr weight a = weightedExpr weight b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | addCongr _ _ ha hb => simp only [weightedExpr, ha, hb]
  | negCongr _ ih => exact congrArg Neg.neg ih
  | @mulCongr a b c d h₁ h₂ ha hb =>
    have h₁' : mk (S := 𝒮) a = mk b := Quot.sound h₁
    have h₂' : mk (S := 𝒮) c = mk d := Quot.sound h₂
    simp only [weightedExpr, ha, hb, h₁', h₂']
  | addZero => simp only [weightedExpr, Semiring.add_zero]
  | addComm => exact Semiring.add_comm _ _
  | addAssoc => exact Semiring.add_assoc _ _ _
  | negAdd => exact Ring.neg_add_cancel _
  | mulAssoc =>
    simp [weightedExpr, mk_mul, Semiring.right_distrib, Semiring.left_distrib, Semiring.mul_assoc]
    grind
  | negMul =>
    simp [weightedExpr, mk_neg, Ring.neg_mul]
    grind
  | mulOne =>
    simp [weightedExpr, mk_scalar, coeff_one, Semiring.mul_one, Semiring.mul_zero,
      AddCommMonoid.add_zero]
  | oneMul =>
    simp [weightedExpr, mk_scalar, coeff_one, Semiring.one_mul, Semiring.zero_mul,
      AddCommMonoid.zero_add]
  | mulZero =>
    simp [weightedExpr, mk_scalar, coeff_zero, Semiring.mul_zero, AddCommMonoid.add_zero]
  | zeroMul =>
    simp [weightedExpr, mk_scalar, coeff_zero, Semiring.zero_mul, AddCommMonoid.add_zero]
  | leftDistrib =>
    simp [weightedExpr, mk_add, Semiring.left_distrib]
    grind
  | rightDistrib =>
    simp [weightedExpr, mk_add, Semiring.right_distrib]
    grind
  | scalarAdd => simp [weightedExpr, Semiring.add_zero]
  | scalarNeg => simp [weightedExpr, AddCommGroup.neg_zero]
  | scalarMul => simp [weightedExpr, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero]
  | scalarCentral c a =>
    simp [weightedExpr, mk_scalar, Semiring.zero_mul, Semiring.mul_zero,
      AddCommMonoid.add_zero, AddCommMonoid.zero_add, coeff_central]
  | defining a b =>
    have rel := defining_relation 𝒮 a b
    change gen (S := 𝒮) a * gen b =
      (if rootParity a && rootParity b then -(gen b * gen a) else gen b * gen a) + 0 at rel
    rw [Semiring.add_zero] at rel
    rw [weighted_pair]
    change coeff (weight a + weight b) * (gen (S := 𝒮) a * gen b) =
      weightedExpr weight (signed (rootParity a && rootParity b) (.mul (.generator b) (.generator a))) + 0
    rw [Semiring.add_zero, rel]
    by_cases h : rootParity a && rootParity b
    · simp only [signed, h, ↓reduceIte, Ring.mul_neg]
      change -(coeff (weight a + weight b) * (gen (S := 𝒮) b * gen a)) =
        -weightedExpr weight (.mul (.generator b) (.generator a))
      rw [weighted_pair, Semiring.add_comm (weight a) (weight b)]
    · simp only [signed, h, Bool.false_eq_true, ite_false]
      rw [weighted_pair, Semiring.add_comm (weight a) (weight b)]

def weightedDerivation (weight : Root m n → K) : Symmetric K m n → Symmetric K m n :=
  Quot.lift (weightedExpr weight) (fun _ _ h => weightedExpr_respects weight h)

theorem weighted_leibniz (weight : Root m n → K) (a b : Symmetric K m n) :
    weightedDerivation weight (a*b) =
      weightedDerivation weight a * b + a * weightedDerivation weight b := by
  exact Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => rfl))

theorem weighted_add (weight : Root m n → K) (a b : Symmetric K m n) :
    weightedDerivation weight (a+b) = weightedDerivation weight a + weightedDerivation weight b := by
  exact Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => rfl))

theorem weighted_scalar (weight : Root m n → K) (c : K) :
    weightedDerivation weight (coeff c) = 0 := rfl

theorem weighted_generator (weight : Root m n → K) (a : Root m n) :
    weightedDerivation weight (gen a) = coeff (weight a) * gen a := rfl

def diagonalWeight (i : Fin (m+n)) (a : Root m n) : K :=
  (if i = a.1 then 1 else 0) - (if i = a.2 then 1 else 0)

/-- Hamiltonian action of the diagonal matrix unit on the symmetric
presentation. The two delta terms are the matrix-unit Cartan weights. -/
def cartan (i : Fin (m+n)) : Symmetric K m n → Symmetric K m n :=
  weightedDerivation (diagonalWeight i)

theorem weighted_word (weight : Root m n → K) (w : List (Root m n)) :
    let E := PBWSpanning.wordValue (gen (S := 𝒮)) w
    weightedDerivation weight E = coeff ((w.map weight).sum) * E := by
  induction w with
  | nil =>
    change weightedDerivation weight (coeff 1) = coeff 0 * 1
    rw [weighted_scalar, coeff_zero, Semiring.zero_mul]
  | cons a xs ih =>
    simp only [PBWSpanning.wordValue, List.map_cons, List.sum_cons,
      weighted_leibniz, weighted_generator, ih, coeff_add, Semiring.right_distrib]
    rw [← Semiring.mul_assoc (gen (S := 𝒮) a) (coeff ((xs.map weight).sum)),
      ← coeff_central 𝒮 ((xs.map weight).sum) (gen a)]
    simp only [Semiring.mul_assoc]

def pairedProduct (a b : Fin (m+n)) : Symmetric K m n :=
  gen (S := 𝒮) (a,b) * gen (b,a)

theorem cartan_paired_product_zero (d a b : Fin (m+n)) :
    cartan (K := K) d (pairedProduct a b) = 0 := by
  have delta : diagonalWeight (K := K) d (a,b) + diagonalWeight d (b,a) = 0 := by
    unfold diagonalWeight
    grind
  have calcWord := weighted_word (diagonalWeight (K := K) d) [(a,b), (b,a)]
  simp only [PBWSpanning.wordValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Semiring.mul_one, Semiring.add_zero, delta, coeff_zero, Semiring.zero_mul] at calcWord
  exact calcWord

/-- An arbitrary weighted sum of the paired quadratic generators,
including the shifted Hamiltonians at a simple spectrum. -/
def weightedQuadratics (weights : Fin (m+n) → K) (i : Fin (m+n)) :
    Symmetric K m n :=
  (((List.finRange (m+n)).filter fun j => j ≠ i).map
    fun j => coeff (weights j) * pairedProduct i j).sum

theorem cartan_weighted_quadratics_zero (weights : Fin (m+n) → K)
    (d i : Fin (m+n)) : cartan d (weightedQuadratics weights i) = 0 := by
  unfold weightedQuadratics
  generalize ((List.finRange (m+n)).filter fun j => j ≠ i) = indices
  induction indices with
  | nil => exact weighted_scalar _ 0
  | cons j rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have single : cartan d (coeff (weights j) * pairedProduct i j) = 0 := by
      unfold cartan
      rw [weighted_leibniz, weighted_scalar]
      change 0 * pairedProduct i j + coeff (weights j) * cartan d (pairedProduct i j) = 0
      rw [cartan_paired_product_zero, Semiring.zero_mul, Semiring.mul_zero,
        AddCommMonoid.add_zero]
    unfold cartan at ih ⊢
    rw [weighted_add, ih, Semiring.add_zero]
    exact single


end SymmetricCartan

#print axioms SymmetricCartan.weightedExpr_respects
#print axioms SymmetricCartan.weighted_leibniz
#print axioms SymmetricCartan.weighted_word

#print axioms SymmetricCartan.cartan_paired_product_zero
#print axioms SymmetricCartan.cartan_weighted_quadratics_zero
