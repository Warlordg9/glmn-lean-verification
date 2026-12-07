import SymmetricSupertranspose

/-! Ordinary transposition reverses associative multiplication in the
symmetric and enveloping presentations of matrix units. -/
namespace EnvelopingTranspose

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration HamiltonianPBWComparison
open TensorPresentation.Expr
open SymmetricSupertranspose (transpose transpose_transpose transpose_parity)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
private abbrev matrixRelations {K : Type} [Field K] {m n : Nat} (q : Bool) :
    Presentation K (Root m n) := ⟨rootParity, fun a b => if q then bracketOfUnits m n a b else .scalar 0⟩

private def flipExpr : Expr K (Root m n) → Expr K (Root m n)
  | scalar c => scalar c
  | generator a => generator (transpose a)
  | add x y => add (flipExpr x) (flipExpr y)
  | neg x => neg (flipExpr x)
  | mul x y => mul (flipExpr y) (flipExpr x)

omit [Field K] in
private theorem flip_signed (p : Bool) (x : Expr K (Root m n)) :
    flipExpr (TensorPresentation.signed p x) = TensorPresentation.signed p (flipExpr x) := by
  cases p <;> rfl

private theorem flip_bracket (q : Bool) (a b : Root m n) :
    flipExpr ((matrixRelations (K := K) (m := m) (n := n) q).bracket a b) =
      (matrixRelations q).bracket (transpose b) (transpose a) := by
  cases q with
  | false => rfl
  | true =>
    rcases a with ⟨i,j⟩
    rcases b with ⟨k,l⟩
    change flipExpr (bracketOfUnits m n (i,j) (k,l)) = bracketOfUnits m n (l,k) (j,i)
    have signs : (rootParity ((l,k) : Root m n) && rootParity (j,i)) =
        (rootParity ((i,j) : Root m n) && rootParity (k,l)) := by
      change (rootParity (transpose ((k,l) : Root m n)) && rootParity (transpose ((i,j) : Root m n))) = _
      rw [transpose_parity,transpose_parity,Bool.and_comm]
    simp only [bracketOfUnits,signs,flipExpr,flip_signed]
    by_cases h : j=k <;> by_cases g : l=i <;>
      simp only [h,g,eq_comm (a := k) (b := j),eq_comm (a := i) (b := l),
        flipExpr,transpose,ite_true,ite_false]

private theorem flip_respects (q : Bool) {x y : Expr K (Root m n)}
    (h : Rel (matrixRelations q) x y) :
    mk (S := matrixRelations (K := K) q) (flipExpr x) = mk (flipExpr y) := by
  let F : Expr K (Root m n) → MatAlgebra K m n q := fun e => mk (flipExpr e)
  change F x = F y
  have addF (a b) : F (.add a b) = F a+F b := rfl
  have negF (a) : F (.neg a) = -F a := rfl
  have mulF (a b) : F (.mul a b) = F b*F a := rfl
  have coeffF (c : K) : F (.scalar c) = coeff c := rfl
  induction h with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | addCongr _ _ h₁ h₂ => simp only [addF,h₁,h₂]
  | negCongr _ h => simp only [negF,h]
  | mulCongr _ _ h₁ h₂ => simp only [mulF,h₁,h₂]
  | addZero => simp only [addF,coeffF,coeff_zero,Semiring.add_zero]
  | addComm => simp only [addF,Semiring.add_comm]
  | addAssoc => simp only [addF,Semiring.add_assoc]
  | negAdd => simp only [addF,negF,coeffF,coeff_zero,Ring.neg_add_cancel]
  | mulAssoc => simp only [mulF,Semiring.mul_assoc]
  | negMul => simp only [mulF,negF,Ring.mul_neg]
  | mulOne => simp only [mulF,coeffF,coeff_one,Semiring.one_mul]
  | oneMul => simp only [mulF,coeffF,coeff_one,Semiring.mul_one]
  | mulZero => simp only [mulF,coeffF,coeff_zero,Semiring.zero_mul]
  | zeroMul => simp only [mulF,coeffF,coeff_zero,Semiring.mul_zero]
  | leftDistrib => simp only [mulF,addF,Semiring.right_distrib]
  | rightDistrib => simp only [mulF,addF,Semiring.left_distrib]
  | scalarAdd => simp only [coeffF,addF,coeff_add]
  | scalarNeg => simp only [coeffF,negF,coeff_neg]
  | scalarMul a b =>
    simp only [coeffF,mulF,coeff_mul]
    exact coeff_central _ a (coeff b)
  | scalarCentral c a =>
    simp only [coeffF,mulF]
    exact (coeff_central _ c (F a)).symm
  | defining a b =>
    simp only [F,flipExpr,flip_signed,mk_add,mk_mul]
    rw [flip_bracket (K := K) q]
    have sign : (rootParity (transpose b) && rootParity (transpose a)) =
        (rootParity a && rootParity b) := by
      rw [transpose_parity,transpose_parity,Bool.and_comm]
    have eq := defining_relation (matrixRelations (K := K) (m := m) (n := n) q) (transpose b) (transpose a)
    change gen (S := matrixRelations (K := K) q) (transpose b)*gen (transpose a) =
      (if rootParity (transpose b) && rootParity (transpose a) then
        -(gen (S := matrixRelations (K := K) q) (transpose a)*gen (transpose b))
        else gen (S := matrixRelations (K := K) q) (transpose a)*gen (transpose b))+
      mk ((matrixRelations (K := K) q).bracket (transpose b) (transpose a)) at eq
    rw [sign] at eq
    cases h : rootParity a && rootParity b <;>
      simpa only [h,TensorPresentation.signed,Bool.false_eq_true,ite_false,ite_true,mk_mul,mk_neg,gen] using eq

/-- The order-reversing involution determined by `Eᵢⱼ ↦ Eⱼᵢ`. -/
def transposition (q : Bool) (x : MatAlgebra K m n q) : MatAlgebra K m n q :=
  Quot.lift (fun e => mk (flipExpr e)) (fun _ _ => flip_respects q) x

theorem transpose_coeff (q : Bool) (c : K) :
    transposition q (coeff c : MatAlgebra K m n q) = coeff c := rfl

theorem transpose_unit (q : Bool) (a : Root m n) :
    transposition q (unit (K := K) q a) = unit q (transpose a) := rfl

theorem transpose_add (q : Bool) (x y : MatAlgebra K m n q) :
    transposition q (x+y) = transposition q x+transposition q y :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

theorem transpose_neg (q : Bool) (x : MatAlgebra K m n q) :
    transposition q (-x) = -transposition q x := Quot.inductionOn x fun _ => rfl

theorem transpose_sub (q : Bool) (x y : MatAlgebra K m n q) :
    transposition q (x-y) = transposition q x-transposition q y := by
  simp only [AddCommGroup.sub_eq_add_neg,transpose_add,transpose_neg]

theorem transpose_mul (q : Bool) (x y : MatAlgebra K m n q) :
    transposition q (x*y) = transposition q y*transposition q x :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

theorem transpose_scale (q : Bool) (c : K) (x : MatAlgebra K m n q) :
    transposition q (coeff c*x) = coeff c*transposition q x := by
  rw [transpose_mul,transpose_coeff,coeff_central]

theorem transpose_involution (q : Bool) (x : MatAlgebra K m n q) :
    transposition q (transposition q x) = x := by
  refine Quot.inductionOn x ?_
  intro e
  change mk (S := matrixRelations (K := K) q) (flipExpr (flipExpr e)) = mk e
  congr 1
  induction e with
  | scalar => rfl
  | generator => rw [flipExpr,flipExpr,transpose_transpose]
  | add _ _ h g => simp only [flipExpr,h,g]
  | neg _ h => simp only [flipExpr,h]
  | mul _ _ h g => simp only [flipExpr,h,g]

theorem transpose_word (q : Bool) (w : List (Root m n)) :
    transposition q (PBWFiltration.wordValue (K := K) q w) =
      PBWFiltration.wordValue q (w.reverse.map transpose) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change transposition q (unit q a * PBWFiltration.wordValue q w) = _
    rw [transpose_mul,transpose_unit,ih,List.reverse_cons,List.map_append]
    unfold PBWFiltration.wordValue
    rw [PBWSpanning.wordValue_append]
    change _ = _ * (unit q (transpose a) * 1)
    rw [Semiring.mul_one]

end EnvelopingTranspose

#print axioms EnvelopingTranspose.transpose_involution
#print axioms EnvelopingTranspose.transpose_word
