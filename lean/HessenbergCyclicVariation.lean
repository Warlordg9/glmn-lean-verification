import HessenbergAdjugateOperator
import DualNumbers

/-! The first variation of the literal Hessenberg determinant in a
direction preserving the Hessenberg shape. The normalized left and
right cyclic vectors give the contraction without inverting the
determinant, including at the spectral root. -/
namespace HessenbergCyclicVariation

open Lean.Grind
open SpectralBezoutian (hessenberg continuant continuant_succ continuant_zero
  hessenberg_interior_row hessenberg_last_row)
open HessenbergAdjugateOperator
open DualNumbers (Dual)
open MatrixSuperalgebra (sumAdd)

variable {R : Type} [CommRing R]

def perturb (lower direction : Nat → Nat → R) (i j : Nat) : Dual R :=
  ⟨lower i j,direction i j⟩

private theorem perturb_value (lower direction : Nat → Nat → R) (i j : Nat) :
    (hessenberg (perturb lower direction) i j).value = hessenberg lower i j := by
  by_cases p : j ≤ i
  · simp [hessenberg,p,perturb]
  · by_cases s : j=i+1
    · subst j
      simp [hessenberg,p,DualNumbers.value_neg]
    · simp [hessenberg,p,s]

private theorem perturb_tangent (lower direction : Nat → Nat → R) (i j : Nat) :
    (hessenberg (perturb lower direction) i j).tangent = if j ≤ i then direction i j else 0 := by
  by_cases p : j ≤ i
  · simp [hessenberg,p,perturb]
  · by_cases s : j=i+1
    · subst j
      simp [hessenberg,p,DualNumbers.tangent_neg,AddCommGroup.neg_zero]
    · simp [hessenberg,p,s]

private theorem contract_congr {f g : Nat → R} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : contract n f = contract n g := by
  unfold contract
  apply congrArg List.sum
  exact List.map_congr_left (fun i hi => h i (List.mem_range.1 hi))

theorem continuant_value (lower direction : Nat → Nat → R) (i : Nat) :
    (continuant (perturb lower direction) i).value = continuant lower i := by
  induction i using Nat.strongRecOn with
  | ind i smaller =>
    cases i with
    | zero => simp [continuant_zero]
    | succ i =>
      rw [continuant_succ,continuant_succ]
      change ((contract (i+1) (fun j => perturb lower direction i j *
        continuant (perturb lower direction) j)) : Dual R).value =
          contract (i+1) (fun j => lower i j*continuant lower j)
      unfold contract
      rw [DualNumbers.value_list_sum,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      change ((perturb lower direction i j)*continuant (perturb lower direction) j).value =
        lower i j*continuant lower j
      rw [DualNumbers.value_mul,smaller j (List.mem_range.1 hj)]
      rfl

private theorem right_action (lower : Nat → Nat → R) (last i : Nat) (inside : i < last+1) :
    matrixAction lower (last+1) (continuant lower) i =
      continuant lower (last+1)*unitVector last i := by
  by_cases edge : i=last
  · subst i
    have row : matrixAction lower (last+1) (continuant lower) last =
        contract (last+1) (fun j => lower last j*continuant lower j) :=
      hessenberg_last_row lower (continuant lower) last
    have cv : continuant lower (last+1) =
        contract (last+1) (fun j => lower last j*continuant lower j) := continuant_succ lower last
    rw [row,← cv]
    simp [unitVector,Semiring.mul_one]
  · have row : matrixAction lower (last+1) (continuant lower) i =
        contract (i+1) (fun j => lower i j*continuant lower j) - continuant lower (i+1) :=
      hessenberg_interior_row lower (continuant lower) _ _ (by omega)
    have cv : continuant lower (i+1) =
        contract (i+1) (fun j => lower i j*continuant lower j) := continuant_succ lower i
    rw [row,← cv,AddCommGroup.sub_self]
    simp [unitVector,edge,Semiring.mul_zero]

/-- Multiplication of the tangent of the Hessenberg matrix by the
normalized right cyclic vector. -/
def directionRight (lower direction : Nat → Nat → R) (rank i : Nat) : R :=
  contract rank (fun j => (if j ≤ i then direction i j else 0)*continuant lower j)

private theorem tangent_action (lower direction : Nat → Nat → R) (rank i : Nat) :
    (matrixAction (perturb lower direction) rank (continuant (perturb lower direction)) i).tangent =
      matrixAction lower rank (fun j => (continuant (perturb lower direction) j).tangent) i +
        directionRight lower direction rank i := by
  unfold matrixAction directionRight contract
  rw [DualNumbers.tangent_list_sum,List.map_map]
  simp only [Function.comp_def,DualNumbers.tangent_mul,perturb_value,perturb_tangent,
    continuant_value,sumAdd]

private theorem left_congr (lower : Nat → Nat → R) (last : Nat) {f g : Nat → R}
    (same : ∀ i, i < last+1 → f i=g i) :
    leftFunctional lower last f = leftFunctional lower last g := by
  rw [left_functional_coordinates,left_functional_coordinates]
  exact contract_congr (fun i hi => congrArg (· * leftVector lower last i) (same i hi))

/-- The derivative of the actual determinant equals u (dM) v, where
u and v are normalized using the -1 superdiagonal. -/
theorem determinant_tangent_eq_cyclic_contraction (lower direction : Nat → Nat → R) (last : Nat) :
    (HessenbergDeterminant.determinant (perturb lower direction) (last+1)).tangent =
      contract (last+1) (fun i =>
        directionRight lower direction (last+1) i*leftVector lower last i) := by
  rw [HessenbergDeterminant.determinant_eq_continuant,← left_functional_coordinates]
  let L := perturb lower direction
  let d := (continuant L (last+1)).tangent
  let dv := fun i => (continuant L i).tangent
  have point (i : Nat) (hi : i < last+1) :
      matrixAction lower (last+1) dv i+directionRight lower direction (last+1) i =
        d*unitVector last i := by
    rw [← tangent_action lower direction (last+1) i,right_action L last i hi]
    by_cases h : i=last
    · simp [unitVector,h,Semiring.mul_one,d]
    · simp [unitVector,h,Semiring.mul_zero]
  have equal := left_congr lower last point
  have initial : dv 0=0 := by simp [dv,continuant_zero]
  have normalized : leftFunctional lower last (unitVector last) = 1 :=
    left_vector_normalized lower last
  rw [leftFunctional_add,left_functional_on_action,initial,Semiring.zero_mul,
    AddCommMonoid.zero_add,leftFunctional_scale,normalized,Semiring.mul_one] at equal
  exact equal.symm

/-- The derivative in a single lower-triangular entry is the
corresponding product of the normalized cyclic coordinates. -/
theorem determinant_tangent_entry (lower : Nat → Nat → R) (last i j : Nat) (c : R)
    (row : i < last+1) (column : j ≤ i) :
    (HessenbergDeterminant.determinant
      (perturb lower (fun a b => if a=i ∧ b=j then c else 0)) (last+1)).tangent =
      c*continuant lower j*leftVector lower last i := by
  let d : Nat → Nat → R := fun a b => if a=i ∧ b=j then c else 0
  have support (a : Nat) : directionRight lower d (last+1) a =
      if a=i then c*continuant lower j else 0 := by
    by_cases same : a=i
    · subst a
      rw [ite_eq_left rfl]
      have simplify := contract_congr (n := last+1) (f := fun b =>
        (if b ≤ i then d i b else 0)*continuant lower b)
        (g := fun b => if b=j then c*continuant lower j else 0) (by
          intro b _
          by_cases eq : b=j
          · subst b
            simp [column,d]
          · simp [eq,d,Semiring.zero_mul])
      unfold directionRight
      rw [simplify]
      exact MatrixSuperalgebra.sumPoint _ j _ List.nodup_range
        (List.mem_range.2 (by omega))
    · rw [ite_eq_right same]
      unfold directionRight
      have replace := contract_congr (n := last+1) (f := fun b =>
        (if b ≤ a then d a b else 0)*continuant lower b)
        (g := fun _ => 0) (by intro b _; simp [d,same,Semiring.zero_mul])
      rw [replace]
      exact MatrixSuperalgebra.sumZeros _
  change (HessenbergDeterminant.determinant (perturb lower d) (last+1)).tangent = _
  rw [determinant_tangent_eq_cyclic_contraction]
  have replace := contract_congr (n := last+1)
    (f := fun a => directionRight lower d (last+1) a*leftVector lower last a)
    (g := fun a => if a=i then c*continuant lower j*leftVector lower last i else 0) (by
      intro a _
      rw [support]
      by_cases eq : a=i <;> simp [eq,Semiring.zero_mul])
  rw [replace]
  exact MatrixSuperalgebra.sumPoint _ i _ List.nodup_range (List.mem_range.2 row)

end HessenbergCyclicVariation

#print axioms HessenbergCyclicVariation.continuant_value
#print axioms HessenbergCyclicVariation.determinant_tangent_eq_cyclic_contraction
#print axioms HessenbergCyclicVariation.determinant_tangent_entry
