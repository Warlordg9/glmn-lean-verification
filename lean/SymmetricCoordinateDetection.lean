import SymmetricOffDiagonal
import QuasiderivativeSymbols

/-! Ordinary partial differentiation in an even coordinate detects
the presence of that coordinate in the actual symmetric PBW basis. -/
namespace SymmetricCoordinateDetection

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal
open SymmetricDirectionalDerivative (differentiate differentiate_add differentiate_mul differentiate_coeff
  differentiate_gen)
open SymmetricTranslation (evenOffset)
open QuasiderivativeSymbols (coordinateOffset)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

def derivative (a : Root m n) (x : S K m n) : S K m n := differentiate (coordinateOffset a) x

omit [IsCharP K 0] in
theorem derivative_coeff (a : Root m n) (c : K) :
    derivative a (coeff c : S K m n) = 0 := differentiate_coeff _ c

omit [IsCharP K 0] in
theorem derivative_add (a : Root m n) (x y : S K m n) :
    derivative a (x+y) = derivative a x+derivative a y := differentiate_add _ _ _

omit [IsCharP K 0] in
theorem derivative_mul (a : Root m n) (x y : S K m n) :
    derivative a (x*y) = derivative a x*y+x*derivative a y := differentiate_mul _ _ _

omit [IsCharP K 0] in
theorem derivative_scale (a : Root m n) (c : K) (x : S K m n) :
    derivative a ((coeff c : S K m n)*x) = (coeff c : S K m n)*derivative a x := by
  rw [derivative_mul,derivative_coeff,Semiring.zero_mul,AddCommMonoid.zero_add]

omit [IsCharP K 0] in
theorem derivative_gen (a b : Root m n) (even : rootParity a=false) :
    derivative a (sGen (K := K) b) = coeff (if b=a then 1 else 0) := by
  have eq : derivative a (sGen (K := K) b) = coeff (evenOffset (coordinateOffset a) b) :=
    differentiate_gen _ _
  rw [eq]
  by_cases e : b=a
  · subst b
    simp [coordinateOffset,evenOffset,even]
  · cases h : rootParity b <;> simp [coordinateOffset,evenOffset,h,e]

omit [IsCharP K 0] in
theorem even_generator_commutes (a : Root m n) (even : rootParity a=false) (x : S K m n) :
    sGen a*x=x*sGen a := by
  have h := SymmetricHamiltonian.generator_twist_commutes (K := K) a x
  rw [even,SymmetricHamiltonian.twist_even] at h
  exact h

omit [IsCharP K 0] in
private theorem reconstruct (a : Root m n) (even : rootParity a=false) (w : RootList m n)
    (mem : a ∈ w) : sGen (K := K) a*sWord (w.erase a)=sWord w := by
  induction w with
  | nil => simp at mem
  | cons b w ih =>
    by_cases h : b=a
    · subst b
      rw [List.erase_cons_head,sWord_cons]
    · have h' : ¬ (b==a)=true := fun e => h (beq_iff_eq.mp e)
      rw [List.erase_cons_tail h',sWord_cons,sWord_cons,← Semiring.mul_assoc,
        even_generator_commutes a even (sGen b),Semiring.mul_assoc]
      exact congrArg (sGen b * ·) (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h)))

omit [IsCharP K 0] in
theorem derivative_word (a : Root m n) (even : rootParity a=false) (w : RootList m n) :
    derivative a (sWord (K := K) w) =
      (coeff (Nat.cast (w.count a) : K) : S K m n)*sWord (w.erase a) := by
  induction w with
  | nil =>
    change derivative a (coeff (1 : K) : S K m n) = (coeff (Nat.cast 0 : K) : S K m n)*1
    rw [derivative_coeff,Semiring.natCast_zero,coeff_zero,Semiring.zero_mul]
  | cons b w ih =>
    rw [sWord_cons,derivative_mul,derivative_gen a b even,ih]
    by_cases h : b=a
    · subst b
      rw [List.count_cons_self,List.erase_cons_head,Semiring.natCast_succ,coeff_add,Semiring.right_distrib]
      simp only [eq_self,ite_true,coeff_one,Semiring.one_mul]
      rw [← Semiring.mul_assoc,← coeff_central _ (Nat.cast (w.count a)) (sGen a),Semiring.mul_assoc]
      by_cases mem : a∈w
      · rw [reconstruct a even w mem,AddCommMonoid.add_comm]
      · simp only [List.count_eq_zero.mpr mem,Semiring.natCast_zero,coeff_zero,Semiring.zero_mul,
          AddCommMonoid.add_zero,AddCommMonoid.zero_add]
    · have hn : ¬ (b==a)=true := fun e => h (beq_iff_eq.mp e)
      rw [List.count_cons_of_ne h,List.erase_cons_tail hn,sWord_cons]
      simp only [h,ite_false,coeff_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
      rw [← Semiring.mul_assoc,← coeff_central _ (Nat.cast (w.count a)) (sGen b),Semiring.mul_assoc]

def eraseWord (a : Root m n) (w : RootWord m n) : RootWord m n :=
  ⟨w.val.erase a,w.property.sublist List.erase_sublist⟩

private theorem erase_injective (a : Root m n) {u v : RootWord m n}
    (hu : a ∈ u.val) (hv : a ∈ v.val) (eq : eraseWord a u=eraseWord a v) : u=v := by
  have es : u.val.erase a = v.val.erase a := congrArg Subtype.val eq
  have p := List.perm_cons_erase hu
  have q := List.perm_cons_erase hv
  rw [es] at p
  apply Subtype.ext
  apply (p.trans q.symm).eq_of_pairwise _ u.property v.property
  intro x y _ _ hxy hyx
  rcases hxy with lt₁ | eq₁
  · rcases hyx with lt₂ | eq₂
    · omega
    · exact eq₂.1.symm
  · exact eq₁.1

def relevant (a : Root m n) (xs : List (K × RootWord m n)) : List (K × RootWord m n) :=
  xs.filter (fun t => decide (a ∈ t.2.val))

def derivativeEntry (a : Root m n) (t : K × RootWord m n) : K × RootWord m n :=
  (t.1*(Nat.cast (t.2.val.count a) : K),eraseWord a t.2)

omit [IsCharP K 0] in
theorem derivative_combination (a : Root m n) (even : rootParity a=false) (xs : List (K × RootWord m n)) :
    derivative a (combination false xs) = combination false ((relevant a xs).map (derivativeEntry a)) := by
  induction xs with
  | nil => exact derivative_coeff a 0
  | cons t xs ih =>
    let W : S K m n := sWord t.2.val
    let V : S K m n := combination false xs
    let F : S K m n := combination false ((relevant a xs).map (derivativeEntry a))
    have ih' : derivative a V=F := ih
    have dW : derivative a W = (coeff (Nat.cast (t.2.val.count a) : K) : S K m n)*sWord (eraseWord a t.2).val :=
      derivative_word a even t.2.val
    change derivative a ((coeff t.1 : S K m n)*W+V) = _
    rw [derivative_add,derivative_scale,ih',dW,← Semiring.mul_assoc,← coeff_mul]
    by_cases mt : a ∈ t.2.val
    · simp [relevant,mt,derivativeEntry,combination,F,sWord]
    · have c := List.count_eq_zero.mpr mt
      simp [relevant,mt,c,Semiring.natCast_zero,Semiring.mul_zero,Semiring.zero_mul,
        AddCommMonoid.zero_add,F]

omit [IsCharP K 0] in
private theorem derivative_distinct (a : Root m n) (xs : List (K × RootWord m n))
    (distinct : (xs.map Prod.snd).Nodup) :
    (((relevant a xs).map (derivativeEntry a)).map Prod.snd).Nodup := by
  have h : ((relevant a xs).map Prod.snd).Nodup := (List.filter_sublist.map Prod.snd).nodup distinct
  rw [List.map_map]
  apply List.pairwise_map.mpr
  have q := List.pairwise_map.mp h
  apply q.imp_of_mem
  intro u v hu hv ne same
  have au : a ∈ u.2.val := _root_.of_decide_eq_true (List.mem_filter.mp hu).2
  have av : a ∈ v.2.val := _root_.of_decide_eq_true (List.mem_filter.mp hv).2
  exact ne (erase_injective a au av same)

/-- Annihilation by the actual coordinate derivative excludes that
coordinate from every nonzero ordered PBW term. -/
theorem derivative_zero_excludes (a : Root m n) (even : rootParity a=false) (xs : List (K × RootWord m n))
    (distinct : (xs.map Prod.snd).Nodup) (zero : derivative a (combination false xs)=0)
    {t : K × RootWord m n} (mt : t∈xs) (nt : t.1≠0) : a∉t.2.val := by
  intro inside
  rw [derivative_combination a even] at zero
  have member : derivativeEntry a t ∈ (relevant a xs).map (derivativeEntry a) :=
    List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨mt,decide_eq_true inside⟩,rfl⟩
  have coeffZero := MatrixPBWTheorem.independent false _
    (derivative_distinct a xs distinct) zero _ member
  change t.1*(Nat.cast (t.2.val.count a) : K)=0 at coeffZero
  have ne : (Nat.cast (t.2.val.count a) : K)≠0 := Field.natCast_ne_zero
    (Nat.ne_of_gt (List.count_pos_iff.mpr inside))
  exact ne ((Field.of_mul_eq_zero coeffZero).resolve_left nt)

end SymmetricCoordinateDetection

#print axioms SymmetricCoordinateDetection.derivative_word
#print axioms SymmetricCoordinateDetection.derivative_zero_excludes
