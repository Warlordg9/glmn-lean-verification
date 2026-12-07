import PBWSupercommutator

/-! Even derivations given on the generators of a tensor presentation.
The compatibility criterion is the derivation identity on each defining
supercommutator relation. -/
namespace PresentationDerivation

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)

variable {K I : Type} [CommRing K] (P : Presentation K I)

def onExpr (D : I → Algebra P) : Expr K I → Algebra P
  | .scalar _ => 0
  | .generator i => D i
  | .add a b => onExpr D a + onExpr D b
  | .neg a => -onExpr D a
  | .mul a b => onExpr D a * mk b + mk a * onExpr D b

abbrev Compatible (D : I → Algebra P) : Prop :=
  ∀ i j, bracket (P.parity i) (P.parity j) (D i) (gen j) +
      bracket (P.parity i) (P.parity j) (gen i) (D j) = onExpr P D (P.bracket i j)

private theorem onExpr_signed (D : I → Algebra P) (q : Bool) (x : Expr K I) :
    onExpr P D (TensorPresentation.signed q x) =
      PBWSupercommutator.signed q (onExpr P D x) := by cases q <;> rfl

theorem onExpr_respects (D : I → Algebra P) (compatible : Compatible P D)
    {a b : Expr K I} (h : Rel P a b) :
    onExpr P D a = onExpr P D b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | addCongr _ _ ha hb => simp only [onExpr,ha,hb]
  | negCongr _ ih => exact congrArg Neg.neg ih
  | @mulCongr a b c d h₁ h₂ ha hb =>
    have h₁' : mk (S := P) a = mk b := Quot.sound h₁
    have h₂' : mk (S := P) c = mk d := Quot.sound h₂
    simp only [onExpr,ha,hb,h₁',h₂']
  | addZero => simp only [onExpr,Semiring.add_zero]
  | addComm => exact Semiring.add_comm _ _
  | addAssoc => exact Semiring.add_assoc _ _ _
  | negAdd => exact Ring.neg_add_cancel _
  | mulAssoc =>
    simp [onExpr,mk_mul,Semiring.right_distrib,Semiring.left_distrib,Semiring.mul_assoc]
    grind
  | negMul =>
    simp [onExpr,mk_neg,Ring.neg_mul]
    grind
  | mulOne =>
    simp [onExpr,mk_scalar,coeff_one,Semiring.mul_one,Semiring.mul_zero,
      AddCommMonoid.add_zero]
  | oneMul =>
    simp [onExpr,mk_scalar,coeff_one,Semiring.one_mul,Semiring.zero_mul,
      AddCommMonoid.zero_add]
  | mulZero =>
    simp [onExpr,mk_scalar,coeff_zero,Semiring.mul_zero,AddCommMonoid.add_zero]
  | zeroMul =>
    simp [onExpr,mk_scalar,coeff_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
  | leftDistrib =>
    simp [onExpr,mk_add,Semiring.left_distrib]
    grind
  | rightDistrib =>
    simp [onExpr,mk_add,Semiring.right_distrib]
    grind
  | scalarAdd => simp [onExpr,Semiring.add_zero]
  | scalarNeg => simp [onExpr,AddCommGroup.neg_zero]
  | scalarMul => simp [onExpr,Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero]
  | scalarCentral c a =>
    simp [onExpr,mk_scalar,Semiring.zero_mul,Semiring.mul_zero,
      AddCommMonoid.add_zero,AddCommMonoid.zero_add,coeff_central]
  | defining i j =>
    have e := compatible i j
    simp only [onExpr,onExpr_signed]
    change D i*gen j+gen i*D j =
      PBWSupercommutator.signed (P.parity i && P.parity j) (D j*gen i+gen j*D i) +
        onExpr P D (P.bracket i j)
    unfold bracket at e
    by_cases h : P.parity i && P.parity j <;>
      simp only [h,PBWSupercommutator.signed,↓reduceIte,Bool.false_eq_true] at e ⊢ <;> grind

def apply (D : I → Algebra P) (compatible : Compatible P D) : Algebra P → Algebra P :=
  Quot.lift (onExpr P D) (fun _ _ h => onExpr_respects P D compatible h)

theorem map_mul (D : I → Algebra P) (h : Compatible P D) (x y : Algebra P) :
    apply P D h (x*y)=apply P D h x*y+x*apply P D h y :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

theorem map_add (D : I → Algebra P) (h : Compatible P D) (x y : Algebra P) :
    apply P D h (x+y)=apply P D h x+apply P D h y :=
  Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))

theorem map_neg (D : I → Algebra P) (h : Compatible P D) (x : Algebra P) :
    apply P D h (-x)= -apply P D h x := Quot.inductionOn x (fun _ => rfl)

theorem map_coeff (D : I → Algebra P) (h : Compatible P D) (a : K) :
    apply P D h (coeff a)=0 := rfl

theorem map_gen (D : I → Algebra P) (h : Compatible P D) (i : I) :
    apply P D h (gen i)=D i := rfl

end PresentationDerivation
