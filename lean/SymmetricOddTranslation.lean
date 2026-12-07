import SymmetricTransverseDetection

/-! Even translations preserve the exact odd grading on S, so an
affine coordinate chart can be used without changing odd symbols. -/
namespace SymmetricOddTranslation

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricOddSymbolDescent SymmetricSliceCoordinates
open SymmetricTranslation (Offset shift shift_coeff shift_gen shift_add shift_mul evenOffset)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

def ExactOdd (q : Nat) (x : S K m n) : Prop :=
  ∃ xs : List (K × RootWord m n), (∀ t ∈ xs, oddDegree t.2.val=q) ∧ combination false xs=x

omit [IsCharP K 0] in
theorem exact_zero (q : Nat) : ExactOdd q (0 : S K m n) := ⟨[],by simp,rfl⟩

omit [IsCharP K 0] in
theorem exact_add {q : Nat} {x y : S K m n} (hx : ExactOdd q x) (hy : ExactOdd q y) :
    ExactOdd q (x+y) := by
  obtain ⟨xs,Px,ex⟩ := hx
  obtain ⟨ys,Py,ey⟩ := hy
  exact ⟨xs++ys,fun t h => (List.mem_append.mp h).elim (Px t) (Py t),
    (combination_append false xs ys).trans (by rw [ex,ey])⟩

omit [IsCharP K 0] in
theorem exact_scale {q : Nat} {x : S K m n} (c : K) (hx : ExactOdd q x) :
    ExactOdd q ((coeff c : S K m n)*x) := by
  obtain ⟨xs,P,ex⟩ := hx
  refine ⟨xs.map (fun t => (c*t.1,t.2)), ?_, ?_⟩
  · intro t h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact P u hu
  · exact (combination_scale false c xs).trans (by rw [ex])

theorem exact_word (w : RootList m n) : ExactOdd (oddDegree w) (sWord (K := K) w) := by
  rcases straighten (K := K) w with zero | ⟨c,u,p,value⟩
  · rw [zero]; exact exact_zero _
  · refine ⟨[(c,u)],?_,?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst t
      exact p.countP_eq _
    · change (coeff c : S K m n)*sWord u.val+0=sWord w
      rw [AddCommMonoid.add_zero]
      exact value.symm

omit [IsCharP K 0] in
theorem exactCoeff (c : K) : ExactOdd 0 (coeff c : S K m n) := by
  let w : RootWord m n := ⟨[],List.Pairwise.nil⟩
  refine ⟨[(c,w)],?_,?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst t
    rfl
  · let C : S K m n := coeff c
    change C*1+0=C
    rw [Semiring.mul_one,AddCommMonoid.add_zero]

theorem exact_word_mul (w : RootList m n) {q : Nat} {x : S K m n} (hx : ExactOdd q x) :
    ExactOdd (oddDegree w+q) (sWord w*x) := by
  obtain ⟨xs,rfl' ,rfl⟩ := hx
  induction xs with
  | nil =>
    change ExactOdd (oddDegree w+q) (sWord (K := K) w*0)
    rw [Semiring.mul_zero]
    exact exact_zero _
  | cons a xs ih =>
    let W : S K m n := sWord w
    let A : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change ExactOdd (oddDegree w+q) (W*((coeff a.1 : S K m n)*A+V))
    rw [Semiring.left_distrib,← Semiring.mul_assoc W,← coeff_central _ a.1 W,Semiring.mul_assoc]
    have first : ExactOdd (oddDegree w+q) (W*A) := by
      change ExactOdd (oddDegree w+q) (sWord (K := K) w*sWord a.2.val)
      rw [← sWord_append]
      have equality : oddDegree (w++a.2.val)=oddDegree w+q := by
        simp only [oddDegree,List.countP_append]
        exact congrArg (oddDegree w + ·) (rfl' a (by simp))
      rw [← equality]
      exact exact_word _
    have rest : ExactOdd (oddDegree w+q) (W*V) := ih (fun t ht => rfl' t (by simp [ht]))
    exact exact_add (exact_scale a.1 first) rest

private theorem exact_shift_word (c : Offset K m n) (w : RootList m n) :
    ExactOdd (oddDegree w) (shift c (sWord (K := K) w)) := by
  induction w with
  | nil =>
    change ExactOdd 0 (shift c (coeff (1 : K) : S K m n))
    rw [shift_coeff]
    exact exactCoeff _
  | cons a w ih =>
    let Y : S K m n := shift c (sWord w)
    have h : shift c (sGen (K := K) a) = sGen a+coeff (evenOffset c a) := shift_gen _ _
    rw [sWord_cons,shift_mul,h,Semiring.right_distrib]
    change ExactOdd (oddDegree (a::w)) (sGen a*Y+(coeff (evenOffset c a) : S K m n)*Y)
    have e : sWord (K := K) [a]=sGen a := Semiring.mul_one _
    have first := exact_word_mul [a] ih
    rw [e] at first
    have same : oddDegree [a]+oddDegree w = oddDegree (a::w) := by
      change oddDegree [a]+oddDegree w=oddDegree ([a]++w)
      simp only [oddDegree,List.countP_append]
    rw [same] at first
    apply exact_add first
    cases ha : rootParity a with
    | false =>
      have d : oddDegree (a::w)=oddDegree w := by simp [oddDegree,ha]
      rw [d]
      exact exact_scale _ ih
    | true =>
      simp only [evenOffset,ha,ite_true,coeff_zero,Semiring.zero_mul]
      exact exact_zero _

theorem shift_exact {q : Nat} (c : Offset K m n) {x : S K m n} (hx : ExactOdd q x) :
    ExactOdd q (shift c x) := by
  obtain ⟨xs,P,rfl⟩ := hx
  induction xs with
  | nil =>
    change ExactOdd q (shift c (coeff (0 : K) : S K m n))
    rw [shift_coeff]
    exact exact_zero _
  | cons a xs ih =>
    let A : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change ExactOdd q (shift c ((coeff a.1 : S K m n)*A+V))
    rw [shift_add,shift_mul,shift_coeff]
    have head : ExactOdd q (shift c A) := P a (by simp) ▸ exact_shift_word c a.2.val
    have tail : ExactOdd q (shift c V) := ih (fun t ht => P t (by simp [ht]))
    exact exact_add (exact_scale a.1 head) tail

theorem exact_of_symbol (q : Nat) (x : S K m n) : ExactOdd q (oddSymbol q x) := by
  obtain ⟨xs,_,rfl⟩ := PBWBasisCoordinates.finite_combination false x
  unfold oddSymbol
  rw [project_combination]
  exact ⟨_,fun t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2,rfl⟩

theorem symbol_of_exact (k q : Nat) {x : S K m n} (hx : ExactOdd q x) :
    oddSymbol k x = if q=k then x else 0 := by
  obtain ⟨xs,P,rfl⟩ := hx
  unfold oddSymbol
  rw [project_combination]
  rw [show (xs.filter fun t => oddDegree t.2.val == k)=xs.filter (fun _ => q==k) by
    apply List.filter_congr
    intro t ht
    rw [P t ht]]
  by_cases same : q=k
  · have h : xs.filter (fun _ => true)=xs := List.filter_eq_self.mpr (by simp)
    simp only [same,beq_self_eq_true,ite_true,h]
  · have e : (q==k)=false := beq_eq_false_iff_ne.mpr same
    have h : xs.filter (fun _ => false)=[] := List.filter_eq_nil_iff.mpr (by simp)
    simp only [e,same,ite_false,h]
    rfl

theorem symbol_idempotent (q : Nat) (x : S K m n) : oddSymbol q (oddSymbol q x)=oddSymbol q x := by
  rw [symbol_of_exact q q (exact_of_symbol q x),ite_eq_left rfl]

theorem symbol_in_oddSpan (q : Nat) (x : S K m n) :
    OddFiltration.OddSpan q (oddSymbol q x) := by
  obtain ⟨xs,h,e⟩ := exact_of_symbol q x
  exact (oddSpan_support q _).mpr ⟨xs,fun t ht => Nat.le_of_eq (h t ht).symm,e⟩

theorem symbol_remainder (q : Nat) {x : S K m n} (hx : OddFiltration.OddSpan q x) :
    OddFiltration.OddSpan (q+1) (x-oddSymbol q x) := by
  have diff : OddFiltration.OddSpan q (x-oddSymbol q x) := by
    rw [AddCommGroup.sub_eq_add_neg]
    exact .add hx (.neg (symbol_in_oddSpan q x))
  apply oddSpan_next q diff
  rw [oddSymbol_sub,symbol_idempotent,AddCommGroup.sub_self]

/-- Every even affine translation commutes with the exact odd symbols. -/
theorem shift_symbol (q : Nat) (c : Offset K m n) (x : S K m n) :
    shift c (oddSymbol q x) = oddSymbol q (shift c x) := by
  obtain ⟨xs,nd,rfl⟩ := PBWBasisCoordinates.finite_combination false x
  clear nd
  induction xs with
  | nil =>
    change shift c (oddSymbol q (0 : S K m n)) = oddSymbol q (shift c 0)
    have h : shift c (0 : S K m n)=0 := shift_coeff _ (0 : K)
    rw [oddSymbol_zero,h,oddSymbol_zero]
  | cons a xs ih =>
    let A : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    have tail : shift c (oddSymbol q V)=oddSymbol q (shift c V) := ih
    have head : shift c (oddSymbol q A)=oddSymbol q (shift c A) := by
      have Aexact := exact_word (K := K) a.2.val
      rw [symbol_of_exact q _ Aexact,symbol_of_exact q _ (shift_exact c Aexact)]
      by_cases e : oddDegree a.2.val=q
      · simp [e]
      · simp only [e,ite_false]
        exact shift_coeff _ (0 : K)
    change shift c (oddSymbol q ((coeff a.1 : S K m n)*A+V)) =
      oddSymbol q (shift c ((coeff a.1 : S K m n)*A+V))
    have sm (r : K) (t : S K m n) :
        oddSymbol q ((coeff r : S K m n)*t)=(coeff r : S K m n)*oddSymbol q t :=
      project_scale _ r t
    rw [oddSymbol_add,sm,shift_add,shift_mul,shift_coeff,head,tail,
      shift_add,shift_mul,shift_coeff,oddSymbol_add,sm]

end SymmetricOddTranslation

#print axioms SymmetricOddTranslation.symbol_remainder
#print axioms SymmetricOddTranslation.shift_symbol
