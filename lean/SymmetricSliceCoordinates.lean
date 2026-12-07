import SymmetricCoordinateDetection
import SymmetricOddSymbolDescent

/-! Coordinate restriction to a linear slice at the origin and the
simultaneous total-degree and odd-degree projections on actual PBW
words of the symmetric algebra. -/
namespace SymmetricSliceCoordinates

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricOddSymbolDescent

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n

private def cutGen (kill : Root m n → Bool) (a : Root m n) : S K m n :=
  if kill a then 0 else sGen a

private def cutModel (kill : Root m n → Bool) : Model 𝒮 (S K m n) where
  c := coeff
  g := cutGen kill
  map_zero := coeff_zero _
  map_one := coeff_one _
  map_add := coeff_add _
  map_neg := coeff_neg _
  map_mul := coeff_mul _
  central := coeff_central _
  equations a b := by
    change cutGen kill a*cutGen kill b =
      usigned (rootParity a && rootParity b) (cutGen kill b*cutGen kill a)+0
    rw [AddCommMonoid.add_zero]
    have rel := defining_relation 𝒮 a b
    change sGen (K := K) a*sGen b =
      usigned (rootParity a && rootParity b) (sGen b*sGen a)+0 at rel
    rw [AddCommMonoid.add_zero] at rel
    cases h₁ : kill a <;> cases h₂ : kill b <;>
      simp only [cutGen,h₁,h₂,Bool.false_eq_true,ite_true,ite_false,Semiring.zero_mul,Semiring.mul_zero]
    · exact rel
    all_goals
      cases rootParity a && rootParity b <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_zero]

/-- Restrict to the slice defined by zeroing the indicated coordinates. -/
def cut (kill : Root m n → Bool) (x : S K m n) : S K m n := realize 𝒮 (cutModel kill) x

theorem cut_coeff (kill : Root m n → Bool) (c : K) :
    cut kill (coeff c : S K m n)=coeff c := realize_coeff _ _ _

theorem cut_gen (kill : Root m n → Bool) (a : Root m n) :
    cut kill (sGen (K := K) a)=(if kill a then 0 else sGen a) := rfl

theorem cut_add (kill : Root m n → Bool) (x y : S K m n) :
    cut kill (x+y)=cut kill x+cut kill y := realize_add _ _ _ _

theorem cut_mul (kill : Root m n → Bool) (x y : S K m n) :
    cut kill (x*y)=cut kill x*cut kill y := realize_mul _ _ _ _

theorem cut_word (kill : Root m n → Bool) (w : RootList m n) :
    cut kill (sWord (K := K) w) = if w.any kill then 0 else sWord w := by
  induction w with
  | nil => exact cut_coeff kill (1 : K)
  | cons a w ih =>
    rw [sWord_cons,cut_mul,cut_gen,ih]
    simp only [List.any_cons]
    by_cases ha : kill a = true
    · simp [ha,Semiring.zero_mul]
    · have hFalse : kill a = false := by cases h : kill a <;> simp_all
      by_cases hw : w.any kill = true <;>
        simp only [hFalse,Bool.false_eq_true,ite_false,Bool.false_or,hw,ite_true,Semiring.mul_zero]

theorem cut_combination (kill : Root m n → Bool) (xs : List (K × RootWord m n)) :
    cut kill (combination false xs) =
      combination false (xs.filter fun t => !(t.2.val.any kill)) := by
  induction xs with
  | nil => exact cut_coeff kill (0 : K)
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    let G : S K m n := combination false (xs.filter fun t => !(t.2.val.any kill))
    have ih' : cut kill V=G := ih
    change cut kill ((coeff a.1 : S K m n)*W+V) = _
    rw [cut_add,cut_mul,cut_coeff,ih']
    have hW : cut kill W = if a.2.val.any kill then 0 else W := cut_word kill a.2.val
    rw [hW]
    cases h : a.2.val.any kill <;>
      simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false,Semiring.mul_zero,AddCommMonoid.zero_add]
    all_goals rfl

variable [IsCharP K 0]

theorem cut_zero_word_contains (kill : Root m n → Bool) (xs : List (K × RootWord m n))
    (distinct : (xs.map Prod.snd).Nodup) (zero : cut kill (combination false xs)=0)
    {t : K × RootWord m n} (mt : t∈xs) (nt : t.1≠0) :
    ∃ a∈t.2.val, kill a=true := by
  apply List.any_eq_true.mp
  cases h : t.2.val.any kill
  · rw [cut_combination] at zero
    have nd : ((xs.filter (fun t => !(t.2.val.any kill))).map Prod.snd).Nodup :=
      (List.filter_sublist.map Prod.snd).nodup distinct
    have mem : t ∈ xs.filter (fun t => !(t.2.val.any kill)) :=
      List.mem_filter.mpr ⟨mt,by simp [h]⟩
    exact False.elim (nt (MatrixPBWTheorem.independent false _ nd zero t mem))
  · rfl

noncomputable def totalSymbol (d : Nat) (x : S K m n) : S K m n :=
  project (fun w => w.val.length == d) x

noncomputable def jointSymbol (q d : Nat) (x : S K m n) : S K m n :=
  project (fun w => (oddDegree w.val == q) && (w.val.length == d)) x

theorem project_compose (f g : RootWord m n → Bool) (x : S K m n) :
    project f (project g x) = project (fun w => g w && f w) x := by
  let xs := PBWBasisCoordinates.representative false x
  have e : combination false xs=x := PBWBasisCoordinates.representative_combination _ _
  rw [← e,project_combination,project_combination,project_combination,List.filter_filter]
  simp only [Bool.and_comm]

theorem joint_as_total_odd (q d : Nat) (x : S K m n) :
    jointSymbol q d x = totalSymbol d (oddSymbol q x) := (project_compose _ _ x).symm

theorem jointSymbol_add (q d : Nat) (x y : S K m n) :
    jointSymbol q d (x+y)=jointSymbol q d x+jointSymbol q d y := project_add _ x y

theorem jointSymbol_scale (q d : Nat) (c : K) (x : S K m n) :
    jointSymbol q d ((coeff c : S K m n)*x)=(coeff c : S K m n)*jointSymbol q d x := project_scale _ c x

theorem jointSymbol_zero (q d : Nat) : jointSymbol q d (0 : S K m n)=0 := project_zero _

theorem jointSymbol_word (q d : Nat) (w : RootList m n) :
    jointSymbol q d (sWord (K := K) w) =
      if (oddDegree w == q) && (w.length == d) then sWord w else 0 := by
  apply project_word _ (fun u => (oddDegree u == q) && (u.length == d)) (fun _ => rfl)
  intro u v p
  have hinv : oddDegree u=oddDegree v := p.countP_eq _
  rw [hinv,p.length_eq]

/-- The subspace of order at least k at the coordinate origin. -/
inductive OriginOrder (k : Nat) : S K m n → Prop
  | zero : OriginOrder k 0
  | add {x y : S K m n} : OriginOrder k x → OriginOrder k y → OriginOrder k (x+y)
  | neg {x : S K m n} : OriginOrder k x → OriginOrder k (-x)
  | scale (c : K) {x : S K m n} : OriginOrder k x → OriginOrder k ((coeff c : S K m n)*x)
  | word (w : RootList m n) : k≤w.length → OriginOrder k (sWord w)

omit [IsCharP K 0] in
theorem OriginOrder.mono {k l : Nat} {x : S K m n} (h : OriginOrder k x) (bd : l≤k) :
    OriginOrder l x := by
  induction h with
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | neg _ ih => exact .neg ih
  | scale c _ ih => exact .scale c ih
  | word w hw => exact .word _ (Nat.le_trans bd hw)

omit [IsCharP K 0] in
theorem OriginOrder.mul_word {k : Nat} {x : S K m n} (h : OriginOrder k x) (w : RootList m n) :
    OriginOrder (k+w.length) (x*sWord w) := by
  induction h with
  | zero => rw [Semiring.zero_mul]; exact .zero
  | add _ _ h₁ h₂ => rw [Semiring.right_distrib]; exact .add h₁ h₂
  | neg _ ih => rw [Ring.neg_mul]; exact .neg ih
  | scale c _ ih => rw [Semiring.mul_assoc]; exact .scale c ih
  | word v hv =>
    rw [← sWord_append]
    exact .word _ (by rw [List.length_append]; omega)

omit [IsCharP K 0] in
theorem OriginOrder.word_mul {k : Nat} {x : S K m n} (h : OriginOrder k x) (w : RootList m n) :
    OriginOrder (w.length+k) (sWord w*x) := by
  induction h with
  | zero => rw [Semiring.mul_zero]; exact .zero
  | add _ _ h₁ h₂ => rw [Semiring.left_distrib]; exact .add h₁ h₂
  | neg _ ih => rw [Ring.mul_neg]; exact .neg ih
  | scale c _ ih =>
    rw [← Semiring.mul_assoc,← coeff_central _ c (sWord w),Semiring.mul_assoc]
    exact .scale c ih
  | word v hv =>
    rw [← sWord_append]
    exact .word _ (by rw [List.length_append]; omega)

theorem OriginOrder.joint_zero {k d q : Nat} {x : S K m n} (h : OriginOrder k x) (bd : d<k) :
    jointSymbol q d x=0 := by
  induction h with
  | zero => exact jointSymbol_zero _ _
  | add _ _ h₁ h₂ => rw [jointSymbol_add,h₁,h₂,AddCommMonoid.zero_add]
  | @neg x h ih =>
    have e := jointSymbol_scale q d (-1 : K) x
    simp only [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul,ih,AddCommGroup.neg_zero] at e
    exact e
  | scale c _ ih => rw [jointSymbol_scale,ih,Semiring.mul_zero]
  | word w hw =>
    have ne : w.length≠d := by omega
    rw [jointSymbol_word,beq_eq_false_iff_ne.mpr ne]
    simp

end SymmetricSliceCoordinates

#print axioms SymmetricSliceCoordinates.cut_combination
#print axioms SymmetricSliceCoordinates.cut_zero_word_contains
#print axioms SymmetricSliceCoordinates.OriginOrder.joint_zero
