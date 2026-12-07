import HessenbergFrozenBalance

/-! The double frozen contraction is the pairing map in the two
physical coefficient bases. Both signed multiplication matrices
follow from balance in the literal spectral factor. -/
namespace HessenbergMultiplicationBridge

open Lean.Grind
open HessenbergOddCoordinateBasis (Pair)
open HessenbergFrozenBalance (leftNull rightNull frozenOperator)
open SpectralFactorGenerators (coefficientMap lambdaClass timeClass)
open SpectralOddMultiplication (Dual Basis Indices tau expand Balanced
  positiveAction negativeAction)
open FrozenSecantContractions (sumOn frozen pair)

variable {K R : Type} [Field K] [IsCharP K 0] [CommRing R] (H : Pair K R)
variable (rl rr : Bool)

abbrev Physical := Fin (H.leftLast+1) × Fin (H.rightLast+1)

def physicalEntries : List (Physical H) :=
  (List.finRange (H.leftLast+1)).flatMap fun i =>
    (List.finRange (H.rightLast+1)).map fun j => (i,j)

noncomputable def beta (i : (Physical H)) : (H.data rl rr).SpectralFactor :=
  leftNull (H.data rl rr) H.μ H.x H.leftLast i.1 *
    rightNull (H.data rl rr) H.ν H.y H.rightLast i.2

noncomputable def gamma (i : (Physical H)) : (H.data rl rr).SpectralFactor :=
  rightNull (H.data rl rr) H.μ H.x H.leftLast i.1 *
    leftNull (H.data rl rr) H.ν H.y H.rightLast i.2

def difference (i : (Physical H)) : R :=
  H.scalarMap.run (H.ν i.2.val)-H.scalarMap.run (H.μ i.1.val)

private theorem sum_append {A : Type} [CommRing A] (l r : List A) :
    (l++r).sum=l.sum+r.sum := by
  induction l with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a l ih => simp only [List.cons_append,List.sum_cons,ih,AddCommMonoid.add_assoc]

omit [IsCharP K 0] in
private theorem physical_sum {A : Type} [CommRing A] (f : (Physical H) → A) :
    ((physicalEntries H).map f).sum =
      sumOn (List.finRange (H.leftLast+1)) (fun i =>
        sumOn (List.finRange (H.rightLast+1)) (fun j => f (i,j))) := by
  unfold physicalEntries sumOn
  generalize List.finRange (H.leftLast+1)=ls
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,sum_append,
      List.map_cons,List.sum_cons,ih]

variable {E : Indices (Physical H)}
variable (B C : Basis (coefficientMap (H.data rl rr)) E)

theorem tau_is_frozen
    (table : E.entries=(physicalEntries H))
    (bEntries : B.entry=beta H rl rr) (cEntries : C.entry=gamma H rl rr)
    (ℓ : Dual (coefficientMap (H.data rl rr))) :
    tau B C (difference H) ℓ=frozenOperator H rl rr ℓ := by
  unfold tau expand
  rw [table,bEntries,cEntries,physical_sum H]
  unfold frozenOperator frozen
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold beta gamma difference pair
  rw [(coefficientMap (H.data rl rr)).mul]
  grind only

theorem actual_balance
    (table : E.entries=(physicalEntries H))
    (bEntries : B.entry=beta H rl rr) (cEntries : C.entry=gamma H rl rr) :
    Balanced B C (difference H) := by
  let D := H.data rl rr
  have agrees := tau_is_frozen H rl rr B C table bEntries cEntries
  apply SpectralOddMultiplication.balanced_from_two_generators B C (difference H)
    (lambdaClass D) (timeClass D) (SpectralFactorGenerators.spectral_factor_generated D)
  · intro ℓ
    rw [agrees,agrees]
    exact (HessenbergFrozenBalance.frozen_coordinates_balance H rl rr ℓ).1
  · intro ℓ
    rw [agrees,agrees]
    exact (HessenbergFrozenBalance.frozen_coordinates_balance H rl rr ℓ).2

def inverseDifference (i : (Physical H)) : R :=
  H.scalarMap.run ((H.ν i.2.val-H.μ i.1.val)⁻¹)

theorem difference_unit (i : (Physical H)) : (difference H) i*(inverseDifference H) i=1 := by
  have left : H.μ i.1.val ∈ HessenbergSpectralFactor.initialSlopes H.μ (H.leftLast+1) :=
    List.mem_map.mpr ⟨i.1.val,List.mem_range.mpr i.1.isLt,rfl⟩
  have right : H.ν i.2.val ∈ HessenbergSpectralFactor.initialSlopes H.ν (H.rightLast+1) :=
    List.mem_map.mpr ⟨i.2.val,List.mem_range.mpr i.2.isLt,rfl⟩
  have distinct : H.ν i.2.val≠H.μ i.1.val := fun eq => H.disjoint _ right (eq ▸ left)
  have nonzero : H.ν i.2.val-H.μ i.1.val≠0 := by
    intro eq
    exact distinct (by grind only)
  unfold difference inverseDifference
  rw [← SpectralScalarCoefficients.map_sub,← H.scalarMap.mul,Field.mul_inv_cancel nonzero,H.scalarMap.one]

/-- With the two checked cyclic coordinate families indexed by the
physical positions, every prescribed multiplication appears with
its dual on the first odd module and its negative on the second. -/
theorem actual_multiplication_pair
    (table : E.entries=(physicalEntries H))
    (bEntries : B.entry=beta H rl rr) (cEntries : C.entry=gamma H rl rr)
    (a : (H.data rl rr).SpectralFactor) :
    ∃ q : Dual (coefficientMap (H.data rl rr)),
      (∀ ξ, positiveAction B C (difference H) q ξ=ξ.dualMul a) ∧
      (∀ η,tau B C (difference H) (negativeAction B C (difference H) q η)=
        -(a*tau B C (difference H) η)) :=
  SpectralOddMultiplication.every_multiplication_pair B C (difference H) (inverseDifference H)
    (difference_unit H) (actual_balance H rl rr B C table bEntries cEntries) a

end HessenbergMultiplicationBridge

#print axioms HessenbergMultiplicationBridge.tau_is_frozen
#print axioms HessenbergMultiplicationBridge.actual_balance
#print axioms HessenbergMultiplicationBridge.actual_multiplication_pair
