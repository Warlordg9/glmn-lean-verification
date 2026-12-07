import HessenbergSpectralFactor

/-! The normalized left row is computed from the continuant of the
reversed transpose. Its leading forms are the trailing products of
spectral lines, with the normalization fixed by the adjugate action. -/
namespace HessenbergLeftContinuant

open Lean.Grind
open HessenbergAdjugateOperator (contract matrixAction unitVector leftVector
  left_functional_on_action left_functional_coordinates left_vector_normalized)
open SpectralBezoutian (hessenberg continuant continuant_normalized_unique)
open HessenbergSpectralFactor
open MatrixSuperalgebra (sumPoint)

variable {S : Type} [CommRing S]

theorem left_column (lower : Nat → Nat → S) (last j : Nat) (hj : j<last+1) :
    contract (last+1) (fun i => hessenberg lower i j*leftVector lower last i) =
      (if j=0 then continuant lower (last+1) else 0) := by
  have eq := left_functional_on_action lower last (unitVector j)
  rw [left_functional_coordinates] at eq
  have entry (i : Nat) : matrixAction lower (last+1) (unitVector j) i = hessenberg lower i j := by
    unfold matrixAction contract
    rw [List.map_congr_left (g := fun k => if k=j then hessenberg lower i j else 0)]
    · exact sumPoint _ j _ List.nodup_range (List.mem_range.mpr hj)
    · intro k _
      by_cases h : k=j
      · subst k
        simp [unitVector,Semiring.mul_one]
      · simp [unitVector,h,Semiring.mul_zero]
  have rewrite :
      (fun i => matrixAction lower (last+1) (unitVector j) i*leftVector lower last i) =
      (fun i => hessenberg lower i j*leftVector lower last i) :=
    funext (fun i => congrArg (·*leftVector lower last i) (entry i))
  rw [rewrite] at eq
  by_cases h : j=0
  · subst j
    simpa only [unitVector,ite_true,Semiring.one_mul] using eq
  · simpa only [unitVector,h,Ne.symm h,ite_false,Semiring.zero_mul] using eq

def reversedLower (lower : Nat → Nat → S) (last i j : Nat) : S :=
  lower (last-j) (last-i)

theorem reversed_matrix (lower : Nat → Nat → S) (last i j : Nat)
    (hi : i≤last) (hj : j≤last) :
    hessenberg (reversedLower lower last) i j = hessenberg lower (last-j) (last-i) := by
  unfold hessenberg reversedLower
  have l : j≤i ↔ last-i≤last-j := by omega
  have u : j=i+1 ↔ last-i=last-j+1 := by omega
  by_cases h : j≤i
  · simp only [h,l.mp h,ite_true]
  · have h' : ¬last-i≤last-j := fun h₂ => h (l.mpr h₂)
    by_cases next : j=i+1
    · rw [ite_eq_right h,ite_eq_right h',ite_eq_left next,ite_eq_left (u.mp next)]
    · have other : ¬last-i=last-j+1 := fun k => next (u.mpr k)
      simp only [h,h',next,other,ite_false]

private theorem finRange_values (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.range_succ_eq_map,← ih]
    simp only [List.map_cons,List.map_map,Function.comp_def,Fin.val_zero,Fin.val_succ]

private theorem sum_append (a b : List S) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons c a ih =>
    simp only [List.cons_append,List.sum_cons,ih,AddCommMonoid.add_assoc]

private theorem sum_reverse (l : List S) : l.reverse.sum=l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,sum_append,ih]
    simp only [List.sum_cons,List.sum_nil,AddCommMonoid.add_zero,AddCommMonoid.add_comm]

/-- Reindex a finite contraction by reversing the bounded index. -/
theorem contract_reverse (last : Nat) (f : Nat → S) :
    contract (last+1) (fun j => f (last-j)) = contract (last+1) f := by
  unfold contract
  rw [← finRange_values (last+1)]
  simp only [List.map_map,Function.comp_def]
  calc
    _ = ((List.finRange (last+1)).map (fun j => f (Fin.rev j).val)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      have h : (Fin.rev i).val=last-i.val := by rw [Fin.val_rev]; omega
      rw [h]
    _ = ((List.finRange (last+1)).reverse.map (fun j => f j.val)).sum := by
      rw [List.finRange_reverse,List.map_map]
      rfl
    _ = _ := by
      rw [List.map_reverse,sum_reverse]

omit [CommRing S] in
theorem initialSlopes_reversed {K : Type} (slope : Nat → K) (last : Nat) :
    initialSlopes (fun i => slope (last-i)) (last+1) = (initialSlopes slope (last+1)).reverse := by
  unfold initialSlopes
  rw [← finRange_values (last+1),List.map_map,List.map_map,← List.map_reverse,
    List.finRange_reverse,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,Fin.val_rev]
  have eq : last-i.val=last+1-(i.val+1) := by omega
  rw [eq]

theorem left_vector_reversed (lower : Nat → Nat → S) (last j : Nat) (hj : j≤last) :
    leftVector lower last j = continuant (reversedLower lower last) (last-j) := by
  let w (i : Nat) := leftVector lower last (last-i)
  have normalize : w 0=1 := left_vector_normalized lower last
  have rows (i : Nat) (hi : i+1<last+1) :
      contract (last+1) (fun k => hessenberg (reversedLower lower last) i k*w k) = 0 := by
    let entry (k : Nat) := hessenberg lower k (last-i)*leftVector lower last k
    have eq : contract (last+1) (fun k => hessenberg (reversedLower lower last) i k*w k) =
        contract (last+1) (fun k => entry (last-k)) := by
      unfold contract
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      have bound := List.mem_range.mp hk
      rw [reversed_matrix lower last i k (by omega) (by omega)]
    rw [eq,contract_reverse]
    exact (left_column lower last (last-i) (by omega)).trans (ite_eq_right (by omega))
  have eq := continuant_normalized_unique (reversedLower lower last) w (last+1) normalize rows
    (last-j) (by omega)
  change leftVector lower last (last-(last-j)) =
    continuant (reversedLower lower last) (last-j) at eq
  rwa [show last-(last-j)=j by omega] at eq

section Pencil

variable {K R : Type} [Field K] [CommRing R] (φ : RectangleCoordinateAlgebra.CoefficientMap K R)

open SpectralAlgebraIdeal (Poly leadingForm)
open BivariateTotalDegree (layer Low)
open HessenbergSpectralFactor (lower pencil pencil_bound right_coordinate_leading)

private theorem reversed_lower_entry (slope : Nat → K) (x : Nat → Nat → R) (last i j : Nat)
    (hi : i≤last) (hj : j≤last) :
    reversedLower (lower φ slope x) last i j =
      lower φ (fun k => slope (last-k)) (fun k l => x (last-l) (last-k)) i j := by
  unfold reversedLower lower
  have eq : last-j=last-i ↔ i=j := by omega
  by_cases h : i=j
  · subst j
    simp only [ite_true]
  · have different : last-j≠last-i := fun same => h (eq.mp same)
    simp only [different,h,ite_false]

theorem reversed_continuant (slope : Nat → K) (x : Nat → Nat → R) (last count : Nat)
    (bound : count≤last+1) :
    continuant (reversedLower (lower φ slope x) last) count =
      continuant (lower φ (fun k => slope (last-k)) (fun k l => x (last-l) (last-k))) count := by
  rw [← HessenbergDeterminant.determinant_eq_continuant,
    ← HessenbergDeterminant.determinant_eq_continuant]
  unfold HessenbergDeterminant.determinant
  congr 1
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  unfold hessenberg
  by_cases h : j.val≤i.val
  · simp only [h,ite_true]
    exact reversed_lower_entry φ slope x last i.val j.val (by omega) (by omega)
  · simp only [h,ite_false]

theorem left_coordinate_bound (slope : Nat → K) (x : Nat → Nat → R) (last j : Nat)
    (hj : j≤last) : Low (last-j : Nat) (leftVector (lower φ slope x) last j) := by
  rw [left_vector_reversed _ last j hj,reversed_continuant φ slope x last (last-j) (by omega),
    ← HessenbergDeterminant.determinant_eq_continuant]
  exact pencil_bound φ _ _ _

theorem left_coordinate_leading (slope : Nat → K) (x : Nat → Nat → R) (last j : Nat)
    (hj : j≤last) :
    layer (last-j : Nat) (leftVector (lower φ slope x) last j) =
      leadingForm φ (((initialSlopes slope (last+1)).reverse).take (last-j)) := by
  rw [left_vector_reversed _ last j hj,reversed_continuant φ slope x last (last-j) (by omega),
    right_coordinate_leading φ,
    ← initialSlopes_reversed slope last,
    initialSlopes_take _ _ _ (by omega)]

end Pencil
end HessenbergLeftContinuant

#print axioms HessenbergLeftContinuant.left_vector_reversed
#print axioms HessenbergLeftContinuant.left_coordinate_leading
