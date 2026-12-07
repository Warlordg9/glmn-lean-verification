import CollisionSubsetMasks
import DegenerateFiber

/-! Multiplicity of the extra coordinate of the four-point rectangular
collision. Each compatible outside mask contributes one such
coordinate, and Pascal's recurrence gives the exact total count. -/
namespace DoubleDoubleJump
open Lean.Grind CollisionSubsetMasks

section Counting

def genericContribution (m k : Nat) (w : List Bool) : Nat :=
  if weight w ≤ k then choose m (k-weight w) else 0

private theorem generic_false (m k : Nat) (w : List Bool) :
    genericContribution m k (false::w) = genericContribution m k w := by
  simp [genericContribution,weight]

private theorem generic_true_zero (m : Nat) (w : List Bool) :
    genericContribution m 0 (true::w) = 0 := by
  simp [genericContribution,weight,show ¬1+weight w ≤ 0 by omega]

private theorem generic_true_succ (m k : Nat) (w : List Bool) :
    genericContribution m (k+1) (true::w) = genericContribution m k w := by
  unfold genericContribution
  simp only [weight,ite_true]
  have h : 1+weight w ≤ k+1 ↔ weight w ≤ k := by omega
  have e : k+1-(1+weight w) = k-weight w := by omega
  simp only [h,e]

/-- Count a fixed-cardinality subset by its outside mask and the
number of choices remaining on the first `m` labels. -/
theorem generic_count (m n k : Nat) :
    ((masks n).map (genericContribution m k)).sum = choose (m+n) k := by
  induction n generalizing k with
  | zero => simp [masks,genericContribution,weight]
  | succ n ih =>
    rw [masks,List.map_append,List.sum_append_nat]
    simp only [List.map_map,Function.comp_def,generic_false,ih,Nat.add_succ]
    cases k with
    | zero =>
      have zeroSum {I : Type} (ls : List I) : (ls.map fun _ => (0 : Nat)).sum = 0 := by
        induction ls with
        | nil => rfl
        | cons a ls ih => simp only [List.map_cons,List.sum_cons,ih,Nat.zero_add]
      simp only [generic_true_zero,choose,zeroSum,Nat.add_zero]
    | succ k => simp only [generic_true_succ,ih,choose]

def localDimension (r : Nat) : Nat := choose 4 r + if r = 2 then 1 else 0

theorem local_dimensions : (List.range 5).map localDimension = [1,4,7,4,1] := by decide

def commutantContribution (k : Nat) (w : List Bool) : Nat :=
  if weight w ≤ k then localDimension (k-weight w) else 0

def extraContribution (k : Nat) (w : List Bool) : Nat := if weight w + 2 = k then 1 else 0

private theorem split_contribution (k : Nat) (w : List Bool) :
    commutantContribution k w = genericContribution 4 k w + extraContribution k w := by
  unfold commutantContribution genericContribution extraContribution localDimension
  by_cases le : weight w ≤ k
  · have eq : k-weight w = 2 ↔ weight w + 2 = k := by omega
    simp only [le,ite_true,eq]
  · have eq : weight w + 2 ≠ k := by omega
    simp [le,eq]

private theorem sum_add_nat {I : Type} (ls : List I) (f g : I → Nat) :
    (ls.map (fun x => f x+g x)).sum = (ls.map f).sum+(ls.map g).sum := by
  induction ls with
  | nil => rfl
  | cons x ls ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_filter {I : Type} (ls : List I) (accept : I → Bool) :
    (ls.map (fun x => if accept x then (1 : Nat) else 0)).sum = (ls.filter accept).length := by
  induction ls with
  | nil => rfl
  | cons x ls ih => cases h : accept x <;> simp [h,ih,Nat.add_comm]

theorem extra_count (n j : Nat) : ((masks n).map (extraContribution (j+2))).sum = choose n j := by
  have eq (w : List Bool) : extraContribution (j+2) w = if decide (weight w=j) then 1 else 0 := by
    simp only [extraContribution,decide_eq_true_eq,show weight w+2=j+2 ↔ weight w=j by omega]
  rw [List.map_congr_left (fun w _ => eq w),sum_filter]
  exact length_subsets n j

/-- Once the exterior blocks are identified, the local dimension jump
adds exactly one for every `(k-2)`-subset of the unaffected points. -/
theorem commutant_dimension (n j : Nat) :
    ((masks n).map (commutantContribution (j+2))).sum = choose (n+4) (j+2)+choose n j := by
  rw [List.map_congr_left (fun w _ => split_contribution (j+2) w),sum_add_nat,generic_count,
    extra_count,Nat.add_comm 4 n]

theorem commutant_dimension_small (n k : Nat) (small : k < 2) :
    ((masks n).map (commutantContribution k)).sum = choose (n+4) k := by
  have noExtra (w : List Bool) : extraContribution k w = 0 :=
    ite_eq_right (by omega)
  have eq (w : List Bool) : commutantContribution k w = genericContribution 4 k w := by
    rw [split_contribution,noExtra,Nat.add_zero]
  rw [List.map_congr_left (fun w _ => eq w),generic_count,Nat.add_comm 4 n]

end Counting

section ExtraCoordinate
variable {K : Type} [Field K] [IsCharP K 0]

abbrev ExtraIndex (n j : Nat) := {w : List Bool // w ∈ subsets n j}

def extraIndices (n j : Nat) : List (ExtraIndex n j) := (subsets n j).attach

theorem extraIndices_length (n j : Nat) : (extraIndices n j).length = choose n j := by
  rw [extraIndices,List.length_attach,length_subsets]

def LocalCommutant (M : DegenerateFiber.Mat K) : Prop :=
  DegenerateFiber.Commutes (DegenerateFiber.symmetricAction 0 1) M ∧
  DegenerateFiber.Commutes (DegenerateFiber.symmetricAction 0 2) M ∧
  DegenerateFiber.Commutes (DegenerateFiber.symmetricAction 0 3) M

def localExtra (M : DegenerateFiber.Mat K) : K := M 4 0 - M 5 1

/-- The extra direction is literally the difference of two entries
in the degree-two commutant. Its vanishing is the tensor-image test. -/
theorem localExtra_kernel (M : DegenerateFiber.Mat K) (commutes : LocalCommutant M) :
    localExtra M = 0 ↔
      ∃ terms : List (K × (Fin 4 × Fin 4)), DegenerateFiber.linearCombination terms = M := by
  rw [DegenerateFiber.image_iff_normalForm_constraint]
  obtain ⟨hx,hy,hz⟩ := commutes
  have form := DegenerateFiber.commutant_normalForm M hx hy hz
  change M 4 0 - M 5 1 = 0 ↔ _
  rw [AddCommGroup.sub_eq_zero_iff]
  exact ⟨fun h => ⟨form,h⟩,fun h => h.2⟩

def localSection (c : K) : DegenerateFiber.Mat K := DegenerateFiber.normalForm ⟨0,0,0,c,0,0,0⟩

omit [IsCharP K 0] in
theorem localSection_commutes (c : K) : LocalCommutant (localSection c) :=
  DegenerateFiber.normalForm_commutes _

omit [IsCharP K 0] in
theorem localExtra_section (c : K) : localExtra (localSection c) = c := by
  change c - 0 = c
  grind only

omit [IsCharP K 0] in
/-- The independent degree-two blocks have arbitrary extra coordinates,
indexed by the actual outside masks. -/
theorem family_extra_surjective (n j : Nat) (values : ExtraIndex n j → K) :
    ∃ M : ExtraIndex n j → DegenerateFiber.Mat K,
      (∀ w, LocalCommutant (M w)) ∧ (fun w => localExtra (M w)) = values :=
  ⟨fun w => localSection (values w),fun _ => localSection_commutes _,
    funext (fun _ => localExtra_section _)⟩

theorem family_extra_kernel (n j : Nat) (M : ExtraIndex n j → DegenerateFiber.Mat K)
    (commutes : ∀ w, LocalCommutant (M w)) :
    (∀ w, localExtra (M w) = 0) ↔
      ∀ w, ∃ terms : List (K × (Fin 4 × Fin 4)), DegenerateFiber.linearCombination terms = M w :=
  ⟨fun h w => (localExtra_kernel _ (commutes w)).1 (h w),
    fun h w => (localExtra_kernel _ (commutes w)).2 (h w)⟩

end ExtraCoordinate
end DoubleDoubleJump

#print axioms DoubleDoubleJump.commutant_dimension
#print axioms DoubleDoubleJump.extraIndices_length
#print axioms DoubleDoubleJump.family_extra_surjective
#print axioms DoubleDoubleJump.family_extra_kernel
