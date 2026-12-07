import MatrixTraceAtPoint
import HessenbergScalarPower

/-! At the regular nilpotent point in each even block, the signed
matrix is a diagonal spectral matrix plus the upper shift cut at the
block boundary. Its powers on a block are the consecutive scalar
spectral profiles. -/
namespace HessenbergBlockPoint
open Lean.Grind TensorPresentation
open MatrixSuperalgebra (Matrix coordinateParity mAdd mMul add_mMul)
open SymmetricTranslation (Offset evenOffset diagonalOffset)
open MatrixTraceAtPoint (matrixAt)
open BerezinianReduction (diagonal diagonal_mul_entry identity)
open SugawaraLeadingSymbol (matrixPower)

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)
private abbrev parity (i : I) := coordinateParity (m := m) (n := n) i

def hessenbergPoint : Offset K m n := fun a =>
  if a.2.val = a.1.val+1 ∧ parity a.1 = parity a.2 then
    PBWSupercommutator.signed (parity a.2) 1 else 0

def extend (mu : I → K) (j : Nat) : K := if h : j < m+n then mu ⟨j,h⟩ else 0

theorem extend_finite (mu : I → K) (i : I) : extend mu i.val = mu i := by
  simp [extend,i.isLt]

def cutShift : Matrix m n K := fun i j =>
  if j.val = i.val+1 ∧ parity i = parity j then 1 else 0

private theorem root_even {i j : I} (h : parity i = parity j) : rootParity ((i,j) : Root m n) = false := by
  change xor (parity i) (parity j) = false
  rw [h]
  cases parity j <;> rfl

private theorem root_odd {i j : I} (h : parity i ≠ parity j) : rootParity ((i,j) : Root m n) = true := by
  change xor (parity i) (parity j) = true
  cases hi : parity i <;> cases hj : parity j <;> simp_all

/-- The diagonal translation and the upper Hessenberg point have the
stated ordinary matrix entries in the column-sign convention. -/
theorem matrixAt_eq (mu : I → K) (t : K) :
    matrixAt (fun a => hessenbergPoint a+t*diagonalOffset mu a) =
      mAdd (diagonal fun i => t*mu i) cutShift := by
  funext i j
  change PBWSupercommutator.signed (parity j)
    (evenOffset (fun a => hessenbergPoint a+t*diagonalOffset mu a) (i,j)) =
      diagonal (fun i => t*mu i) i j+cutShift i j
  by_cases same : parity i = parity j
  · have even := root_even same
    by_cases diag : i = j
    · subst j
      have noStep : i.val ≠ i.val+1 := by omega
      simp only [evenOffset,even,Bool.false_eq_true,ite_false,hessenbergPoint,diagonalOffset,
        noStep,false_and,eq_self,ite_true,cutShift,diagonal]
      cases hi : parity i <;> simp [hi,PBWSpanning.signed,PBWSupercommutator.signed] <;> grind
    · simp only [evenOffset,even,Bool.false_eq_true,ite_false,hessenbergPoint,diagonalOffset,
        diag,diagonal,cutShift,Semiring.mul_zero]
      by_cases step : j.val = i.val+1
      · simp only [step,same,and_self,ite_true,Semiring.add_zero,AddCommMonoid.zero_add]
        cases parity j <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_neg]
      · simp only [step,false_and,ite_false,Semiring.add_zero]
        cases parity j <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_zero]
  · have odd := root_odd same
    have diag : i ≠ j := fun eq => same (congrArg parity eq)
    simp only [evenOffset,odd,ite_true,diag,diagonal,cutShift,same,and_false,ite_false,
      Semiring.add_zero]
    cases parity j <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_zero]

private theorem cutShift_mul_entry (a : Matrix m n K) (i j : I) :
    mMul (cutShift (K := K)) a i j =
      if h : i.val+1 < m+n then
        if parity ⟨i.val+1,h⟩ = parity i then a ⟨i.val+1,h⟩ j else 0
      else 0 := by
  let cutRow (h k : I) : K := if parity h = parity i then a h k else 0
  have eq : mMul (cutShift (K := K)) a i j =
      mMul (HessenbergTangent.shift (R := K) (m+n)) cutRow i j := by
    change ((List.finRange (m+n)).map (fun h => cutShift i h*a h j)).sum =
      ((List.finRange (m+n)).map (fun h => HessenbergTangent.shift (m+n) i h*cutRow h j)).sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    by_cases hStep : h.val = i.val+1 <;> by_cases he : parity h = parity i <;>
      simp [cutShift,HessenbergTangent.shift,cutRow,hStep,he,eq_comm (a := parity i),
        Semiring.one_mul,Semiring.mul_zero,Semiring.zero_mul]
  rw [eq,HessenbergTangent.shift_mul_entry]

private theorem successor_parity (i j : I) (same : parity i = parity j)
    (next : i.val+1 < m+n) (ije : i.val+1 ≤ j.val) :
    parity ⟨i.val+1,next⟩ = parity i := by
  by_cases hi : m ≤ i.val
  · have hs : m ≤ i.val+1 := by omega
    simp [coordinateParity,hi,hs]
  · have hj : ¬m ≤ j.val := by
      change decide (m ≤ i.val) = decide (m ≤ j.val) at same
      rw [decide_eq_false hi] at same
      exact of_decide_eq_false same.symm
    have hs : ¬m ≤ i.val+1 := by omega
    simp [coordinateParity,hi,hs]

/-- Actual block entries of each matrix power, in the coordinates
used by the classical matrix C at the chosen point. -/
theorem matrix_power_entry (mu : I → K) (t : K) (k : Nat) (i j : I)
    (same : parity i = parity j) :
    matrixPower (matrixAt (fun a => hessenbergPoint a+t*diagonalOffset mu a)) k i j =
      HessenbergScalarPower.entry (extend mu) t k i.val j.val := by
  let L : Matrix m n K := mAdd (diagonal fun i => t*mu i) cutShift
  rw [matrixAt_eq]
  change matrixPower L k i j = _
  induction k generalizing i j with
  | zero =>
    change (if i=j then (1 : K) else 0) = if i.val=j.val then 1 else 0
    by_cases h : i=j
    · subst j; simp
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [h,h']
  | succ k ih =>
    change mMul L (matrixPower L k) i j = _
    unfold L
    rw [add_mMul]
    change mMul (diagonal fun i => t*mu i) (matrixPower L k) i j+
      mMul cutShift (matrixPower L k) i j = _
    rw [diagonal_mul_entry,cutShift_mul_entry,ih i j same,HessenbergScalarPower.entry,
      extend_finite]
    by_cases next : i.val+1 < m+n
    · rw [dite_eq_left next]
      let row : I := ⟨i.val+1,next⟩
      change _*(HessenbergScalarPower.entry (extend mu) t k i.val j.val)+
        (if parity row = parity i then matrixPower L k row j else 0) = _
      by_cases block : parity row = parity i
      · rw [ite_eq_left block,ih row j (block.trans same)]
      · rw [ite_eq_right block,
          HessenbergScalarPower.entry_below (extend mu) t k (i.val+1) j.val]
        by_cases le : i.val+1 ≤ j.val
        · exact False.elim (block (successor_parity i j same next le))
        · omega
    · rw [dite_eq_right next,
        HessenbergScalarPower.entry_below (extend mu) t k (i.val+1) j.val (by have := j.isLt; omega)]

end HessenbergBlockPoint

#print axioms HessenbergBlockPoint.matrixAt_eq
#print axioms HessenbergBlockPoint.matrix_power_entry
