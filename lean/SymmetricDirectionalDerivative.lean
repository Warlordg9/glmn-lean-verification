import SymmetricTranslation
import PBWFiltration
import EnvelopingPBWBasis

/-! Classical differentiation along an even linear direction, on the
same symmetric quotient used for PBW symbols. -/
namespace SymmetricDirectionalDerivative

open Lean.Grind TensorPresentation SymmetricTranslation

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n

def onExpr (c : Offset K m n) : Expr K (Root m n) → Symmetric K m n
  | .scalar _ => 0
  | .generator a => coeff (evenOffset c a)
  | .add a b => onExpr c a + onExpr c b
  | .neg a => -onExpr c a
  | .mul a b => onExpr c a * mk b + mk a * onExpr c b

private theorem onExpr_sign (c : Offset K m n) (p : Bool) (x : Expr K (Root m n)) :
    onExpr c (TensorPresentation.signed p x) = PBWSpanning.signed p (onExpr c x) := by
  cases p <;> rfl

private theorem onExpr_pair (c : Offset K m n) (a b : Root m n) :
    onExpr c (.mul (.generator a) (.generator b)) =
    PBWSpanning.signed (rootParity a && rootParity b)
      (onExpr c (.mul (.generator b) (.generator a))) := by
  change coeff (evenOffset c a) * gen (S := 𝒮) b + gen a * coeff (evenOffset c b) =
    PBWSpanning.signed (rootParity a && rootParity b)
      (coeff (evenOffset c b) * gen a + gen b * coeff (evenOffset c a))
  cases ha : rootParity a <;> cases hb : rootParity b <;>
    simp [ha, hb, evenOffset, PBWSpanning.signed, Semiring.zero_mul, Semiring.mul_zero,
      AddCommMonoid.zero_add, AddCommMonoid.add_zero, AddCommGroup.neg_zero,
      coeff_central, AddCommMonoid.add_comm]

private theorem onExpr_respects (c : Offset K m n) {x y : Expr K (Root m n)}
    (h : Rel 𝒮 x y) : onExpr c x = onExpr c y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | addCongr _ _ ha hb => simp only [onExpr, ha, hb]
  | negCongr _ ih => exact congrArg Neg.neg ih
  | @mulCongr x y u v h₁ h₂ hx hu =>
    have h₁' : mk (S := 𝒮) x = mk y := Quot.sound h₁
    have h₂' : mk (S := 𝒮) u = mk v := Quot.sound h₂
    simp only [onExpr, hx, hu, h₁', h₂']
  | addZero => simp only [onExpr, Semiring.add_zero]
  | addComm => exact Semiring.add_comm _ _
  | addAssoc => exact Semiring.add_assoc _ _ _
  | negAdd => exact Ring.neg_add_cancel _
  | mulAssoc =>
    simp [onExpr, mk_mul, Semiring.right_distrib, Semiring.left_distrib, Semiring.mul_assoc]
    grind
  | negMul =>
    simp [onExpr, mk_neg, Ring.neg_mul]
    grind
  | mulOne =>
    simp [onExpr, mk_scalar, coeff_one, Semiring.mul_one, Semiring.mul_zero,
      AddCommMonoid.add_zero]
  | oneMul =>
    simp [onExpr, mk_scalar, coeff_one, Semiring.one_mul, Semiring.zero_mul,
      AddCommMonoid.zero_add]
  | mulZero =>
    simp [onExpr, mk_scalar, coeff_zero, Semiring.mul_zero, AddCommMonoid.add_zero]
  | zeroMul =>
    simp [onExpr, mk_scalar, coeff_zero, Semiring.zero_mul, AddCommMonoid.add_zero]
  | leftDistrib =>
    simp [onExpr, mk_add, Semiring.left_distrib]
    grind
  | rightDistrib =>
    simp [onExpr, mk_add, Semiring.right_distrib]
    grind
  | scalarAdd => simp [onExpr, Semiring.add_zero]
  | scalarNeg => simp [onExpr, AddCommGroup.neg_zero]
  | scalarMul => simp [onExpr, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero]
  | scalarCentral c x =>
    simp [onExpr, mk_scalar, Semiring.zero_mul, Semiring.mul_zero,
      AddCommMonoid.add_zero, AddCommMonoid.zero_add, coeff_central]
  | defining a b =>
    change _ = onExpr c
      (TensorPresentation.signed (rootParity a && rootParity b) (.mul (.generator b) (.generator a))) + 0
    rw [AddCommMonoid.add_zero, onExpr_sign]
    exact onExpr_pair c a b

def differentiate (c : Offset K m n) (x : Symmetric K m n) : Symmetric K m n :=
  Quot.lift (onExpr c) (fun _ _ h => onExpr_respects c h) x

theorem differentiate_add (c : Offset K m n) (x y : Symmetric K m n) :
    differentiate c (x+y) = differentiate c x + differentiate c y :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

theorem differentiate_mul (c : Offset K m n) (x y : Symmetric K m n) :
    differentiate c (x*y) = differentiate c x * y + x * differentiate c y :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

theorem differentiate_coeff (c : Offset K m n) (k : K) :
    differentiate c (coeff (S := 𝒮) k) = 0 := rfl

theorem differentiate_gen (c : Offset K m n) (a : Root m n) :
    differentiate c (gen (S := 𝒮) a) = coeff (evenOffset c a) := rfl

end SymmetricDirectionalDerivative

#print axioms SymmetricDirectionalDerivative.differentiate_mul
#print axioms SymmetricDirectionalDerivative.differentiate_gen
