import ConcreteHessenbergDetection
import SymmetricKernelOddBalance

/-! Weighted grading of the even reduction of the literal Hessenberg
restriction. A lower entry (i,j) has weight 1+i-j, and each fixed upper
step has weight zero. Cartan invariance makes this weighted degree equal
to the original symmetric degree. -/
namespace HessenbergWeightedRestriction

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open HessenbergTraceTransverse HessenbergBlockPoint SymmetricAffineSliceDetection
open SymmetricOddSymbolDescent SymmetricSliceCoordinates SymmetricOffDiagonal
open ShiftCentralizerAssembly SymmetricKernelOddBalance SymmetricKernelWeights
open SuperTensorTrace (summation)
open SymmetricTranslation (shift shift_coeff shift_gen shift_add shift_mul evenOffset)

attribute [local instance] Semiring.natCast Ring.intCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

def retained (a : Root m n) : Bool := decide (rootParity a=false ∧ a.2.val≤a.1.val)

def weight (a : Root m n) : Nat := 1+(a.1.val-a.2.val)

def wordWeight (w : RootList m n) : Nat := (w.map weight).sum

def drift (w : RootList m n) : Int := (w.map fun a => (a.1.val : Int)-(a.2.val : Int)).sum

noncomputable def ordinary (x : S K m n) : S K m n := affineRestrict upperCut hessenbergPoint (oddSymbol 0 x)

omit [IsCharP K 0] in
theorem retained_iff (a : Root m n) : retained a=true ↔ rootParity a=false ∧ a.2.val≤a.1.val := by
  unfold retained
  exact decide_eq_true_iff

omit [IsCharP K 0] in
theorem weight_pos (a : Root m n) : 0<weight a := by unfold weight; omega

omit [IsCharP K 0] in
inductive Weighted (d : Nat) : S K m n → Prop where
  | zero : Weighted d 0
  | term (c : K) (w : RootList m n) (keep : ∀ a ∈ w, retained a=true)
      (exact' : wordWeight w=d) : Weighted d ((coeff c : S K m n)*sWord w)
  | add {x y : S K m n} : Weighted d x → Weighted d y → Weighted d (x+y)

omit [IsCharP K 0] in
private theorem summation_add (xs : List I) (f g : I → K) :
    summation xs (fun i => f i+g i)=summation xs f+summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i xs ih =>
    change (f i+g i)+summation xs (fun j => f j+g j) = _
    rw [ih]
    change _ = (f i+summation xs f)+(g i+summation xs g)
    grind

omit [IsCharP K 0] in
private theorem summation_neg (xs : List I) (f : I → K) :
    summation xs (fun i => -f i)=-(summation xs f) := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons i xs ih =>
    change -f i+summation xs (fun j => -f j)=-(f i+summation xs f)
    rw [ih, AddCommGroup.neg_add]

omit [IsCharP K 0] in
private theorem summation_zero (xs : List I) : summation xs (fun _ => (0 : K))=0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 0+summation xs (fun _ => (0 : K))=0
    rw [ih,AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem summation_delta (xs : List I) (a : I) (f : I → K) (nd : xs.Nodup) :
    summation xs (fun i => if i=a then f i else 0) = if a∈xs then f a else 0 := by
  induction xs with
  | nil => simp [summation]
  | cons i xs ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp nd
    change (if i=a then f i else 0)+summation xs (fun j => if j=a then f j else 0) =
      if a∈i::xs then f a else 0
    rw [ih tail]
    by_cases h : i=a
    · subst i; simp [avoid, AddCommMonoid.add_zero]
    · simp [h, Ne.symm h, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem root_drift (a : Root m n) :
    summation (List.finRange (m+n)) (fun i => (i.val : K)*SymmetricCartan.diagonalWeight i a) =
      (Int.cast (R := K) ((a.1.val : Int)-(a.2.val : Int))) := by
  unfold SymmetricCartan.diagonalWeight
  have calcDelta (x : I) : summation (List.finRange (m+n))
      (fun i : I => (i.val : K)*(if i=x then 1 else 0))=(x.val : K) := by
    have e (i : I) : (i.val : K)*(if i=x then 1 else 0) = if i=x then (i.val : K) else 0 := by
      by_cases eq : i=x <;> simp [eq,Semiring.mul_one,Semiring.mul_zero]
    simp only [e]
    rw [summation_delta _ _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange x)]
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,summation_add,
    summation_neg,calcDelta,Ring.intCast_add,Ring.intCast_neg,Ring.intCast_natCast]

omit [IsCharP K 0] in
private theorem word_drift (w : RootList m n) :
    summation (List.finRange (m+n)) (fun i => (i.val : K)*cartanWord i w) =
      Int.cast (R := K) (drift w) := by
  induction w with
  | nil => simp [cartanWord, drift, Semiring.mul_zero, summation_zero,Ring.intCast_zero]
  | cons a w ih =>
    change summation (List.finRange (m+n)) (fun i => (i.val : K)*
      (SymmetricCartan.diagonalWeight i a+cartanWord i w)) = Int.cast (R := K) (_+drift w)
    rw [Ring.intCast_add,← root_drift a,← ih]
    simp only [Semiring.left_distrib,summation_add]

theorem drift_zero_of_cartan (w : RootList m n) (h : ∀ i : I, cartanWord (K := K) i w=0) :
    drift w=0 := by
  have eq := word_drift (K := K) w
  simp only [h,Semiring.mul_zero,summation_zero] at eq
  simpa only [Int.ofNat_zero,Int.emod_zero] using (IsCharP.intCast_eq_zero_iff (α := K) (p := 0) _).1 eq.symm

def upperStep (a : Root m n) : Prop := a.2.val=a.1.val+1 ∧ coordinateParity a.1=coordinateParity a.2

omit [IsCharP K 0] in
private theorem affine_gen (a : Root m n) (even : rootParity a=false) :
    affineRestrict upperCut hessenbergPoint (sGen (K := K) a) =
      (if retained a then sGen a else coeff (hessenbergPoint a)) := by
  have off : evenOffset (hessenbergPoint (K := K)) a=hessenbergPoint a := by simp [evenOffset,even]
  unfold affineRestrict
  have g : shift (hessenbergPoint (K := K)) (sGen a)=sGen a+coeff (evenOffset hessenbergPoint a) := shift_gen _ a
  rw [g,off,cut_add,cut_gen,cut_coeff]
  by_cases le : a.2.val≤a.1.val
  · have yes := (retained_iff a).2 ⟨even,le⟩
    have no : upperCut a=false := by
      cases h : upperCut a
      · rfl
      · have := (upperCut_true a).1 h |>.2; omega
    have ne : a.2.val ≠ a.1.val+1 := by omega
    simp [yes,no,hessenbergPoint,ne,AddCommMonoid.add_zero]
  · have yes := (upperCut_true a).2 ⟨even,by omega⟩
    have no : retained a=false := by
      cases h : retained a
      · rfl
      · exact False.elim (le ((retained_iff a).1 h |>.2))
    simp [yes,no,AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem reduction_word (w : RootList m n) (even : ∀ a ∈ w, rootParity a=false) :
    (affineRestrict upperCut hessenbergPoint (sWord (K := K) w)=0) ∨
    ((∀ a ∈ w, retained a=true ∨ upperStep a) ∧
      ∃ c : K, affineRestrict upperCut hessenbergPoint (sWord w)=
        (coeff c : S K m n)*sWord (w.filter retained)) := by
  induction w with
  | nil =>
    right; refine ⟨by simp,1,?_⟩
    change cut _ (shift _ (coeff (1 : K)))=(coeff (1 : K) : S K m n)*coeff (1 : K)
    rw [shift_coeff,cut_coeff,← coeff_mul,Semiring.one_mul]
  | cons a w ih =>
    have ea := even a (by simp)
    have ew : ∀ b∈w, rootParity b=false := fun b h => even b (by simp [h])
    have prod (x y : S K m n) : affineRestrict upperCut hessenbergPoint (x*y)=
        affineRestrict upperCut hessenbergPoint x*affineRestrict upperCut hessenbergPoint y := by
      simp only [affineRestrict,shift_mul,cut_mul]
    rw [sWord_cons,prod,affine_gen a ea]
    rcases ih ew with z | ⟨ok,c,val⟩
    · left; rw [z,Semiring.mul_zero]
    rw [val]
    by_cases kept : retained a=true
    · simp only [kept,ite_true]
      right
      refine ⟨fun b hb => (List.mem_cons.mp hb).elim (fun h => Or.inl (h ▸ kept)) (ok b),c,?_⟩
      simp only [List.filter_cons,kept,ite_true,sWord_cons]
      rw [← Semiring.mul_assoc,← coeff_central,Semiring.mul_assoc]
    · rw [ite_eq_right kept]
      by_cases step : upperStep a
      · right
        refine ⟨fun b hb => (List.mem_cons.mp hb).elim (fun h => Or.inr (h ▸ step)) (ok b),
          hessenbergPoint a*c,?_⟩
        rw [← Semiring.mul_assoc,← coeff_mul,List.filter_cons,ite_eq_right kept]
      · left
        unfold upperStep at step
        simp [hessenbergPoint,step,Semiring.zero_mul]

omit [IsCharP K 0] in
theorem restricted_weight (w : RootList m n) (ok : ∀ a∈w,retained a=true ∨ upperStep a) :
    (wordWeight (w.filter retained) : Int) = (w.length : Int)+drift w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have oa := ok a (by simp)
    have ow : ∀ b∈w,retained b=true ∨ upperStep b := fun b h => ok b (by simp [h])
    rw [List.filter_cons]
    by_cases kept : retained a=true
    · have le := (retained_iff a).1 kept |>.2
      simp only [kept,ite_true,wordWeight,List.map_cons,List.sum_cons,Int.natCast_add,
        List.length_cons,Int.natCast_succ,drift]
      change ((weight a : Nat) : Int)+(wordWeight (w.filter retained):Int) =
        ((w.length : Int)+1)+((a.1.val : Int)-(a.2.val : Int)+drift w)
      rw [ih ow]
      unfold weight
      omega
    · have step := oa.resolve_left kept |>.1
      rw [ite_eq_right kept,ih ow]
      change (w.length : Int)+drift w =
        ((w.length+1 : Nat):Int)+((a.1.val : Int)-(a.2.val : Int)+drift w)
      omega

omit [IsCharP K 0] in
theorem affine_add (x y : S K m n) :
    affineRestrict upperCut hessenbergPoint (x+y)=
      affineRestrict upperCut hessenbergPoint x+affineRestrict upperCut hessenbergPoint y := by
  simp only [affineRestrict,shift_add,cut_add]

omit [IsCharP K 0] in
theorem affine_scale (c : K) (x : S K m n) :
    affineRestrict upperCut hessenbergPoint ((coeff c : S K m n)*x)=
      (coeff c : S K m n)*affineRestrict upperCut hessenbergPoint x := by
  simp only [affineRestrict,shift_mul,shift_coeff,cut_mul,cut_coeff]

omit [IsCharP K 0] in
private theorem affine_zero : affineRestrict upperCut hessenbergPoint (0 : S K m n)=0 := by
  change cut _ (shift _ (coeff (0 : K)))=0
  rw [shift_coeff,cut_coeff,coeff_zero]

omit [IsCharP K 0] in
private theorem weighted_combination (d : Nat) (xs : List (K × RootWord m n))
    (support : ∀ t∈xs,t.1≠0 → t.2.val.length=d ∧ drift t.2.val=0 ∧
      ∀ a∈t.2.val,rootParity a=false) :
    Weighted d (affineRestrict upperCut hessenbergPoint (combination false xs)) := by
  induction xs with
  | nil => rw [show combination false ([] : List (K × RootWord m n))=0 from rfl,affine_zero]; exact .zero
  | cons t xs ih =>
    change Weighted d (affineRestrict upperCut hessenbergPoint
      ((coeff t.1 : S K m n)*sWord t.2.val+combination false xs))
    rw [affine_add,affine_scale]
    apply Weighted.add _ (ih (fun u hu => support u (by simp [hu])))
    by_cases z : t.1=0
    · rw [z,coeff_zero,Semiring.zero_mul]; exact .zero
    obtain ⟨len,balanced,even⟩ := support t (by simp) z
    rcases reduction_word (K := K) t.2.val even with zero | ⟨ok,c,val⟩
    · rw [zero,Semiring.mul_zero]; exact .zero
    rw [val,← Semiring.mul_assoc,← coeff_mul]
    apply Weighted.term
    · intro a ha
      exact (List.mem_filter.mp ha).2
    · have h := restricted_weight t.2.val ok
      rw [len,balanced,Int.add_zero] at h
      omega

/-- The even restriction of every homogeneous quadratic-kernel element
has exactly its original degree in the weighted Hessenberg coordinates. -/
theorem weighted_kernel (mu : I → K) (simple : Function.Injective mu) (d : Nat)
    {x : S K m n} (kernel : ClassicalKernel mu x) (hom : SymmetricHomogeneousPieces.Homogeneous d x) :
    Weighted d (ordinary x) := by
  obtain ⟨raw,exact',eq⟩ := hom
  let xs := PBWBasisCoordinates.collect raw
  have nd : (xs.map Prod.snd).Nodup := PBWBasisCoordinates.collect_distinct raw
  have vals : combination false xs=x := (PBWBasisCoordinates.combination_collect false raw).trans eq
  rw [← vals] at kernel ⊢
  unfold ordinary oddSymbol
  rw [project_combination]
  apply weighted_combination
  intro t ht nz
  obtain ⟨old,odd⟩ := List.mem_filter.mp ht
  refine ⟨?_,?_,?_⟩
  · have key : t.2∈raw.map Prod.snd := by
      apply Classical.byContradiction
      intro absent
      have z := PBWBasisCoordinates.sumAt_eq_zero_of_absent raw t.2 absent
      have g := PBWBasisCoordinates.sumAt_distinct_entry xs t nd old
      change PBWBasisCoordinates.sumAt (PBWBasisCoordinates.collect raw) t.2=t.1 at g
      rw [PBWBasisCoordinates.sumAt_collect] at g
      exact nz (g.symm.trans z)
    obtain ⟨u,hu,ue⟩ := List.mem_map.mp key
    rw [← ue]
    exact exact' u hu
  · apply drift_zero_of_cartan (K := K)
    intro i
    exact coefficient_zero_cartan_weight xs nd old nz i
      (classical_kernel_cartan_zero mu simple kernel i)
  · intro a ha
    have no := List.countP_eq_zero.mp (beq_iff_eq.mp odd) a ha
    cases e : rootParity a
    · rfl
    · exact False.elim (no e)


end HessenbergWeightedRestriction

#print axioms HessenbergWeightedRestriction.restricted_weight
#print axioms HessenbergWeightedRestriction.weighted_kernel
