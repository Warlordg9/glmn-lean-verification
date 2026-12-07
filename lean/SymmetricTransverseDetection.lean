import SymmetricSliceCoordinates

/-! A coordinate proof of uniqueness for a horizontal odd symbol
vanishing on a transverse linear slice, in the actual symmetric
algebra. Only the values of the derivations at the slice point enter. -/
namespace SymmetricTransverseDetection

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricOddSymbolDescent SymmetricCoordinateDetection
open SymmetricSliceCoordinates

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}

/-- A linear derivation of the concrete symmetric algebra, with the
ordinary product rule. Even Hamiltonians give examples. -/
structure Derivation (D : S K m n → S K m n) : Prop where
  add : ∀ x y, D (x+y)=D x+D y
  mul : ∀ x y, D (x*y)=D x*y+x*D y
  coeff : ∀ c : K, D (TensorPresentation.coeff c)=0

theorem Derivation.scale {D : S K m n → S K m n} (law : Derivation D) (c : K) (x : S K m n) :
    D ((TensorPresentation.coeff c : S K m n)*x)=(TensorPresentation.coeff c : S K m n)*D x := by
  rw [law.mul,law.coeff,Semiring.zero_mul,AddCommMonoid.zero_add]

theorem derivative_derivation (a : Root m n) :
    Derivation (derivative (K := K) a) :=
  ⟨derivative_add a,derivative_mul a,derivative_coeff a⟩

private theorem remainder_word {D E : S K m n → S K m n}
    (lawD : Derivation D) (lawE : Derivation E)
    (remainder : ∀ a : Root m n, OriginOrder 1 (D (sGen a)-E (sGen a))) (w : RootList m n) :
    OriginOrder w.length (D (sWord w)-E (sWord w)) := by
  induction w with
  | nil =>
    change OriginOrder 0 (D (coeff (1 : K))-E (coeff (1 : K)))
    rw [lawD.coeff,lawE.coeff,AddCommGroup.sub_self]
    exact .zero
  | cons a w ih =>
    let A : S K m n := sGen a
    let W : S K m n := sWord w
    change OriginOrder (w.length+1) (D (A*W)-E (A*W))
    have equality : D (A*W)-E (A*W) = (D A-E A)*W + A*(D W-E W) := by
      rw [lawD.mul,lawE.mul]
      simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Semiring.left_distrib,
        Ring.mul_neg,Ring.neg_mul]
      grind
    rw [equality]
    have left := (remainder a).mul_word w
    have right := ih.word_mul [a]
    have hs : sWord (K := K) [a]=A := Semiring.mul_one _
    rw [hs] at right
    rw [Nat.add_comm]
    exact .add left right

variable [IsCharP K 0]

private theorem joint_neg (q d : Nat) (x : S K m n) :
    jointSymbol q d (-x)=-jointSymbol q d x := by
  have h := jointSymbol_scale q d (-1 : K) x
  simpa only [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul] using h

private theorem joint_sub (q d : Nat) (x y : S K m n) :
    jointSymbol q d (x-y)=jointSymbol q d x-jointSymbol q d y := by
  simp only [AddCommGroup.sub_eq_add_neg,jointSymbol_add,joint_neg]

private theorem erased_degree (a : Root m n) (w : RootList m n)
    (even : rootParity a=false) (mem : a ∈ w) : oddDegree (w.erase a)=oddDegree w := by
  have h := (List.perm_cons_erase mem).countP_eq (p := rootParity)
  have he : oddDegree (a::w.erase a)=oddDegree (w.erase a) := by
    simp [oddDegree,even]
  exact he.symm.trans h.symm

private theorem derivative_joint (a : Root m n) (even : rootParity a=false) (q d : Nat) (w : RootList m n)
    (ex : oddDegree w=q) (pos : 0<d) (min : d≤w.length) :
    jointSymbol q (d-1) (derivative a (sWord (K := K) w)) =
      if w.length == d then derivative a (sWord w) else 0 := by
  rw [derivative_word a even w]
  by_cases mem : a ∈ w
  · have length : (w.erase a).length=w.length-1 := List.length_erase_of_mem mem
    have odd : oddDegree (w.erase a)=q := (erased_degree a w even mem).trans ex
    rw [jointSymbol_scale,jointSymbol_word,length,odd]
    by_cases h : w.length=d
    · simp [h]
    · have h' : w.length-1≠d-1 := by omega
      simp only [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr h',beq_self_eq_true,
        Bool.true_and,Bool.false_eq_true,ite_false,Semiring.mul_zero]
  · have count : w.count a=0 := List.count_eq_zero.mpr mem
    simp only [count,Semiring.natCast_zero,coeff_zero,Semiring.zero_mul,jointSymbol_zero,ite_self]

private theorem leading_word {D : S K m n → S K m n} (law : Derivation D)
    (a : Root m n) (even : rootParity a=false)
    (remainder : ∀ b : Root m n, OriginOrder 1 (D (sGen b)-derivative a (sGen b)))
    (q d : Nat) (w : RootList m n) (ex : oddDegree w=q) (pos : 0<d) (min : d≤w.length) :
    jointSymbol q (d-1) (D (sWord (K := K) w)) =
      if w.length == d then derivative a (sWord w) else 0 := by
  have h := (remainder_word law (derivative_derivation a) remainder w).joint_zero
    (q := q) (d := d-1) (by omega)
  rw [joint_sub,AddCommGroup.sub_eq_zero_iff] at h
  exact h.trans (derivative_joint a even q d w ex pos min)

/-- For a fixed odd layer, the first nonzero total-degree term of an
even derivation sees only its constant direction at the origin. -/
theorem leading_differential {D : S K m n → S K m n} (law : Derivation D)
    (a : Root m n) (even : rootParity a=false)
    (remainder : ∀ b : Root m n, OriginOrder 1 (D (sGen b)-derivative a (sGen b)))
    (q d : Nat) (xs : List (K × RootWord m n)) (pos : 0<d)
    (ex : ∀ t ∈ xs, oddDegree t.2.val=q)
    (min : ∀ t ∈ xs, t.1≠0 → d≤t.2.val.length) :
    jointSymbol q (d-1) (D (combination false xs)) =
      derivative a (combination false (xs.filter fun t => t.2.val.length == d)) := by
  induction xs with
  | nil =>
    have zero : D (0 : S K m n)=0 := law.coeff (0 : K)
    change jointSymbol q (d-1) (D (0 : S K m n))=derivative a (0 : S K m n)
    rw [zero,jointSymbol_zero]
    exact (derivative_coeff a 0).symm
  | cons t xs ih =>
    let W : S K m n := sWord t.2.val
    let V : S K m n := combination false xs
    let F : S K m n := combination false (xs.filter fun u => u.2.val.length == d)
    have tail : jointSymbol q (d-1) (D V) = derivative a F :=
      ih (fun u hu => ex u (by simp [hu])) (fun u hu => min u (by simp [hu]))
    change jointSymbol q (d-1) (D ((coeff t.1 : S K m n)*W+V)) = _
    rw [law.add,law.scale,jointSymbol_add,jointSymbol_scale,tail]
    have head : (coeff t.1 : S K m n)*jointSymbol q (d-1) (D W) =
        if t.2.val.length == d then (coeff t.1 : S K m n)*derivative a W else 0 := by
      by_cases h : t.1=0
      · rw [h,coeff_zero,Semiring.zero_mul,Semiring.zero_mul,ite_self]
      · have row : jointSymbol q (d-1) (D W) =
          if t.2.val.length == d then derivative a W else 0 :=
          leading_word law a even remainder q d t.2.val (ex t (by simp)) pos (min t (by simp) h)
        rw [row]
        by_cases hl : (t.2.val.length == d)=true
        · simp only [hl,ite_true]
        · simp only [hl,Bool.false_eq_true,ite_false,Semiring.mul_zero]
    rw [head]
    by_cases hl : (t.2.val.length == d)=true
    · simp only [List.filter_cons,hl,ite_true]
      change _ = derivative a ((coeff t.1 : S K m n)*W+F)
      rw [derivative_add,derivative_scale]
    · have false' : (t.2.val.length == d)=false := by cases h : (t.2.val.length == d) <;> simp_all
      simp only [List.filter_cons,false',Bool.false_eq_true,ite_false,AddCommMonoid.zero_add]
      rfl

omit [IsCharP K 0] in
private theorem combination_zero_of_term_zero (xs : List (K × RootWord m n))
    (h : ∀ t ∈ xs,t.1=0) : combination false xs=0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change (coeff t.1 : S K m n)*sWord t.2.val+combination false xs=0
    rw [h t (by simp),coeff_zero,Semiring.zero_mul,AddCommMonoid.zero_add,
      ih (fun u hu => h u (by simp [hu]))]

/-- Global uniqueness for a polynomial odd symbol in a transverse
coordinate chart. The generator condition says that after subtracting
the transverse coordinate derivative there is no constant coefficient. -/
theorem detects_exact_odd_symbol (q : Nat) (kill : Root m n → Bool)
    (transverseEven : ∀ a, kill a=true → rootParity a=false)
    (D : Root m n → S K m n → S K m n)
    (law : ∀ a, kill a=true → Derivation (D a))
    (atOrigin : ∀ a, kill a=true → ∀ b : Root m n, OriginOrder 1 (D a (sGen b)-derivative a (sGen b)))
    {x : S K m n} (exactOdd : oddSymbol q x=x) (slice : cut kill x=0)
    (horizontal : ∀ a, kill a=true → oddSymbol q (D a x)=0) : x=0 := by
  classical
  apply Classical.byContradiction
  intro nz
  obtain ⟨ys,dist,value⟩ := PBWBasisCoordinates.finite_combination false x
  let xs := ys.filter (fun t => oddDegree t.2.val == q)
  have actual : combination false xs=x := by
    rw [← value] at exactOdd
    unfold oddSymbol at exactOdd
    rwa [project_combination,value] at exactOdd
  have exact' : ∀ t ∈ xs, oddDegree t.2.val=q :=
    fun t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2
  have distinct : (xs.map Prod.snd).Nodup := (List.filter_sublist.map Prod.snd).nodup dist
  have one : ∃ t ∈ xs,t.1≠0 := by
    apply Classical.byContradiction
    intro none
    apply nz
    rw [← actual]
    apply combination_zero_of_term_zero
    intro t ht
    apply Classical.byContradiction
    intro h
    exact none ⟨t,ht,h⟩
  let live := xs.filter (fun t => decide (t.1≠0))
  have mem_live (t : K × RootWord m n) : t ∈ live ↔ t ∈ xs ∧ t.1≠0 := by
    simp [live,List.mem_filter]
  have nonempty : live≠[] := by
    intro e
    obtain ⟨t,tM,tNZ⟩ := one
    have h := (mem_live t).mpr ⟨tM,tNZ⟩
    simp [e] at h
  let t := live.minOn (fun (t : K × RootWord m n) => t.2.val.length) nonempty
  have tLive : t ∈ xs ∧ t.1≠0 := (mem_live t).mp (List.minOn_mem (h := nonempty))
  let d := t.2.val.length
  have min : ∀ u ∈ xs,u.1≠0 → d≤u.2.val.length := by
    intro u uM uNZ
    exact List.apply_minOn_le_of_mem (f := fun (t : K × RootWord m n) => t.2.val.length)
      ((mem_live u).mpr ⟨uM,uNZ⟩)
  have sliced : cut kill (combination false xs)=0 := by rwa [actual]
  obtain ⟨a,ma,ka⟩ := cut_zero_word_contains kill xs distinct sliced tLive.1 tLive.2
  have pos : 0<d := by
    have n : t.2.val≠[] := fun h => by simp [h] at ma
    exact List.length_pos_iff.mpr n
  let top := xs.filter (fun u => u.2.val.length == d)
  have nd : (top.map Prod.snd).Nodup := (List.filter_sublist.map Prod.snd).nodup distinct
  have mt : t ∈ top := List.mem_filter.mpr ⟨tLive.1,by simp [d]⟩
  have lead := leading_differential (law a ka) a (transverseEven a ka) (atOrigin a ka)
    q d xs pos exact' min
  rw [actual,joint_as_total_odd,horizontal a ka] at lead
  have jz : totalSymbol (d-1) (0 : S K m n)=0 := project_zero _
  rw [jz] at lead
  exact (derivative_zero_excludes a (transverseEven a ka) top nd lead.symm mt tLive.2) ma

end SymmetricTransverseDetection

#print axioms SymmetricTransverseDetection.leading_differential
#print axioms SymmetricTransverseDetection.detects_exact_odd_symbol
