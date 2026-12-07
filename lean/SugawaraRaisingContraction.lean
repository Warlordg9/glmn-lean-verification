import AffineTranslation

/-! Exact contraction of a zero-current matrix past a covariant matrix.
This is the matrix-unit computation needed in the raising action on
the normally ordered trace powers. -/
namespace SugawaraRaisingContraction

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open MatrixSuperalgebra (Matrix mMul sumAdd sumNeg rightSum)
open AffineTranslation (Extended mode modeMatrix currentMatrix)
open SugawaraZeroMode (Covariant supertrace)

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {m n : Nat}
private abbrev I (m n : Nat) := Fin (m+n)
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev ep (i j : I m n) := rootParity ((i,j) : Root m n)
local notation "sg" => PBWSupercommutator.signed
local notation "𝒱" => Extended K m n
local notation "𝒳" => AffineTranslation.relations K m n
local notation "𝓛" => List.finRange (m+n)

/-- The terms with a zero mode already on their right. -/
def rightZeroModes (B : Matrix m n 𝒱) (i j : I m n) : 𝒱 :=
  ((𝓛).map (fun l => sg (p l) (sg (ep i l && ep l j) (B l j * mode (i,l) 0)))).sum

private theorem signed_mul_left (q : Bool) (x y : 𝒱) : sg q x*y=sg q (x*y) := by
  cases q <;> simp [PBWSupercommutator.signed,Ring.neg_mul]
private theorem signed_add (q : Bool) (x y : 𝒱) : sg q (x+y)=sg q x+sg q y := by
  cases q <;> simp [PBWSupercommutator.signed] <;> grind
private theorem signed_sub (q : Bool) (x y : 𝒱) : sg q (x-y)=sg q x-sg q y := by
  cases q <;> simp [PBWSupercommutator.signed] <;> grind
private theorem signed_scalar (l : I m n) (x : 𝒱) :
    sg (p l) x = coeff (CriticalAffineVacuum.scalarSign K l)*x := by
  change sg (p l) x = coeff (sg (p l) (1 : K))*x
  cases p l <;>
    simp [PBWSupercommutator.signed,coeff_one,coeff_neg,Semiring.one_mul,Ring.neg_mul]

theorem contracted_zero_modes (B : Matrix m n 𝒱)
    (action : ∀ i j, Covariant (mode (i,j) 0) i j B) (i j : I m n) :
    mMul (modeMatrix 0) B i j =
      (coeff (Nat.cast (R := K) m-Nat.cast (R := K) n)*B i j -
        (if i=j then supertrace B else 0)) + rightZeroModes B i j := by
  have point (l : I m n) :
      modeMatrix 0 i l*B l j =
        (sg (p l) (B i j) - (if i=j then sg (p l) (B l l) else 0)) +
          sg (p l) (sg (ep i l && ep l j) (B l j*mode (i,l) 0)) := by
    have model := action i l l j
    have flag : ep l l=false := Bool.xor_self _
    simp only [eq_self,ite_true,flag,Bool.and_false] at model
    have rhs : (if j=i then sg false (B l l) else 0) = (if i=j then B l l else 0) := by
      by_cases h : i=j
      · subst j
        simp [PBWSupercommutator.signed]
      · simp [h,Ne.symm h]
    rw [rhs] at model
    unfold bracket at model
    have reorder : mode (K := K) (i,l) 0*B l j =
        (B i j - (if i=j then B l l else 0)) + sg (ep i l && ep l j) (B l j*mode (i,l) 0) := by
      grind
    change sg (p l) (mode (i,l) 0)*B l j=_
    rw [signed_mul_left,reorder,signed_add,signed_sub]
    by_cases h : i=j
    · simp [h]
    · have hzero : sg (p l) (0 : 𝒱)=0 := SuperTensorTrace.signed_zero _
      simp [h,hzero]
  unfold mMul rightZeroModes
  rw [List.map_congr_left (fun l _ => point l)]
  simp only [AddCommGroup.sub_eq_add_neg,sumAdd,sumNeg,SugawaraZeroMode.sum_constIte]
  have sumc : ((𝓛).map (fun l => sg (p l) (B i j))).sum =
      coeff (Nat.cast (R := K) m-Nat.cast (R := K) n)*B i j := by
    have coeffSum (ls : List (I m n)) :
        coeff (S := 𝒳) (ls.map (CriticalAffineVacuum.scalarSign K)).sum=
          (ls.map fun l => coeff (S := 𝒳) (CriticalAffineVacuum.scalarSign K l)).sum := by
      induction ls with
      | nil => rfl
      | cons l ls ih => simp only [List.map_cons,List.sum_cons,coeff_add,ih]
    rw [List.map_congr_left (fun l _ => signed_scalar l (B i j)),rightSum,
      ← coeffSum,CriticalAffineVacuum.scalarSign_sum]
  rw [sumc,AddCommGroup.sub_eq_add_neg (Nat.cast (R := K) m)]
  rfl

/-- The contraction identity holds at every trace power in the actual
critical affine presentation with translation. -/
theorem contracted_zero_modes_power (b : Nat) (i j : I m n) :
    let B := SugawaraLeadingSymbol.matrixPower (currentMatrix (K := K) (m := m) (n := n)) b
    mMul (modeMatrix 0) B i j =
      (coeff (Nat.cast (R := K) m-Nat.cast (R := K) n)*B i j -
        (if i=j then supertrace B else 0)) + rightZeroModes B i j := by
  dsimp only
  apply contracted_zero_modes
  intro u v
  apply SugawaraZeroMode.covariant_power
  exact SugawaraZeroMode.covariant_add _ _ _ _ _
    (SugawaraZeroMode.covariant_scalar_diagonal _ _ _ _ (AffineTranslation.tau_zero_mode_commutes u v))
    (AffineTranslation.covariant_modeMatrix u v (-1))

private theorem trace_sum (X Y : Matrix m n 𝒱) :
    supertrace (fun i j => X i j+Y i j)=supertrace X+supertrace Y := by
  unfold supertrace
  simp only [signed_add,sumAdd]

private theorem trace_difference (X Y : Matrix m n 𝒱) :
    supertrace (fun i j => X i j-Y i j)=supertrace X-supertrace Y := by
  unfold supertrace
  simp only [signed_sub]
  simp only [AddCommGroup.sub_eq_add_neg,sumAdd,sumNeg]

private theorem trace_scale (a : K) (B : Matrix m n 𝒱) :
    supertrace (fun i j => coeff a*B i j)=coeff a*supertrace B := by
  unfold supertrace
  have move (t : I m n) : sg (p t) (coeff a*B t t)=coeff a*sg (p t) (B t t) := by
    cases p t <;> simp [PBWSupercommutator.signed,Ring.mul_neg]
  simp only [move,MatrixSuperalgebra.leftSum]

private theorem trace_right (a : 𝒱) (B : Matrix m n 𝒱) :
    supertrace (fun i j => B i j*a)=supertrace B*a := by
  unfold supertrace
  simp only [← signed_mul_left,MatrixSuperalgebra.rightSum]

private theorem contraction_cell (A B : Matrix m n 𝒱)
    (action : ∀ i j, Covariant (mode (i,j) 0) i j B) (i j : I m n) :
    mMul A (mMul (modeMatrix 0) B) i j =
      (coeff (Nat.cast (R := K) m-Nat.cast (R := K) n)*mMul A B i j -
        A i j*supertrace B) + mMul A (rightZeroModes B) i j := by
  unfold mMul
  let c : K := Nat.cast (R := K) m-Nat.cast (R := K) n
  have point (k : I m n) :
      A i k*mMul (modeMatrix 0) B k j =
        (coeff c*(A i k*B k j)-(if k=j then A i j*supertrace B else 0)) +
          A i k*rightZeroModes B k j := by
    rw [contracted_zero_modes B action k j]
    change A i k*((coeff c*B k j-(if k=j then supertrace B else 0))+
      rightZeroModes B k j)=_
    have move : A i k*(coeff c*B k j)=coeff c*(A i k*B k j) := by
      rw [← Semiring.mul_assoc,← coeff_central,Semiring.mul_assoc]
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,move]
    by_cases h : k=j
    · subst k
      simp
    · simp [h,Semiring.mul_zero]
  change ((𝓛).map (fun k => A i k*mMul (modeMatrix 0) B k j)).sum=_
  rw [List.map_congr_left (fun k _ => point k)]
  simp only [AddCommGroup.sub_eq_add_neg,sumAdd,sumNeg,MatrixSuperalgebra.leftSum]
  rw [MatrixSuperalgebra.sumPoint _ j _ (List.nodup_finRange _) (List.mem_finRange j)]
  simp only [c,AddCommGroup.sub_eq_add_neg]

/-- After taking the outside supertrace, the retained terms are a
single trace and a product of traces, with the same right ideal remainder. -/
theorem contracted_zero_modes_trace (A B : Matrix m n 𝒱)
    (action : ∀ i j, Covariant (mode (i,j) 0) i j B) :
    supertrace (mMul A (mMul (modeMatrix 0) B)) =
      (coeff (Nat.cast (R := K) m-Nat.cast (R := K) n)*supertrace (mMul A B) -
        supertrace A*supertrace B) + supertrace (mMul A (rightZeroModes B)) := by
  have form : mMul A (mMul (modeMatrix 0) B) = fun i j =>
      (coeff (Nat.cast (R := K) m-Nat.cast (R := K) n)*mMul A B i j -
        A i j*supertrace B) + mMul A (rightZeroModes B) i j :=
    funext fun i => funext fun j => contraction_cell A B action i j
  rw [form,trace_sum,trace_difference,trace_scale,trace_right]

end SugawaraRaisingContraction

#print axioms SugawaraRaisingContraction.contracted_zero_modes_power

#print axioms SugawaraRaisingContraction.contracted_zero_modes_trace
