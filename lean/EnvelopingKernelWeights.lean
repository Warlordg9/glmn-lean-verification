import SymmetricKernelOddBalance
import QuadraticShiftCommutativity

/-! No Cartan hypothesis is needed in the quantum quadratic centralizer:
the verified classical zero-weight statement descends through the
concrete enveloping PBW basis. -/
namespace EnvelopingKernelWeights

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricKernelWeights ShiftCentralizerAssembly

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "𝒰" => envelopingRelations (K := K) m n

def cartanCommutator (d : I) (x : U K m n) : U K m n :=
  PBWSupercommutator.bracket false false (uGen (d,d)) x

omit [IsCharP K 0] in
private theorem cartan_generator (d : I) (a : Root m n) :
    cartanCommutator d (uGen (K := K) a) =
      (coeff (SymmetricCartan.diagonalWeight d a) : U K m n)*uGen a := by
  have p : rootParity ((d,d) : Root m n)=false := Bool.xor_self _
  have rule := PBWSupercommutator.generator_bracket (K := K) (d,d) a
  rw [p] at rule
  change cartanCommutator d (uGen (K := K) a) = mk (S := 𝒰) (bracketOfUnits m n (d,d) a) at rule
  rw [rule]
  rcases a with ⟨i,j⟩
  by_cases hi : d=i <;> by_cases hj : d=j
  · subst i
    subst j
    simp [TensorPresentation.signed,p,SymmetricCartan.diagonalWeight,mk_neg,
      AddCommGroup.sub_self,Semiring.zero_mul,AddCommGroup.add_neg_cancel,uGen,gen]
  · subst i
    simp [TensorPresentation.signed,p,SymmetricCartan.diagonalWeight,Ne.symm hj,hj,
      AddCommGroup.neg_zero,AddCommMonoid.add_zero,AddCommGroup.sub_eq_add_neg,Semiring.one_mul,uGen,gen]
  · subst j
    simp [TensorPresentation.signed,p,SymmetricCartan.diagonalWeight,hi,mk_neg,
      AddCommGroup.sub_eq_add_neg,AddCommMonoid.zero_add,Ring.neg_mul,Semiring.one_mul,uGen,gen]
  · simp [TensorPresentation.signed,p,SymmetricCartan.diagonalWeight,hi,Ne.symm hj,hj,
      AddCommGroup.neg_zero,AddCommMonoid.add_zero,AddCommGroup.sub_self,Semiring.zero_mul]

omit [IsCharP K 0] in
private theorem cartan_product (d : I) (x y : U K m n) :
    cartanCommutator d (x*y) = cartanCommutator d x*y+x*cartanCommutator d y :=
  PBWSupercommutator.bracket_product_right false false false _ _ _

omit [IsCharP K 0] in
private theorem cartan_word (d : I) (w : List (Root m n)) :
    cartanCommutator d (uWord (K := K) w) =
      (coeff (cartanWord d w) : U K m n)*uWord w := by
  induction w with
  | nil =>
    change PBWSupercommutator.bracket false false (uGen (K := K) (d,d)) 1 = (coeff (0 : K) : U K m n)*1
    rw [PBWSupercommutator.bracket_one_right,coeff_zero,Semiring.zero_mul]
  | cons a w ih =>
    let A : U K m n := uGen a
    let W : U K m n := uWord w
    change cartanCommutator d (A*W) =
      (coeff (SymmetricCartan.diagonalWeight d a+cartanWord d w) : U K m n)*(A*W)
    have hA : cartanCommutator d A = (coeff (SymmetricCartan.diagonalWeight d a) : U K m n)*A :=
      cartan_generator d a
    have hW : cartanCommutator d W = (coeff (cartanWord d w) : U K m n)*W := ih
    rw [cartan_product,hA,hW,coeff_add,Semiring.right_distrib,Semiring.mul_assoc,
      ← Semiring.mul_assoc A,← coeff_central _ (cartanWord d w) A,Semiring.mul_assoc]

omit [IsCharP K 0] in
theorem cartan_commutator_combination (d : I) (xs : List (K × RootWord m n)) :
    cartanCommutator d (combination true xs) = combination true (weightTerms d xs) := by
  induction xs with
  | nil => exact PBWSupercommutator.bracket_zero_right _ _ _
  | cons a xs ih =>
    let A : U K m n := uWord a.2.val
    let X : U K m n := combination true xs
    let Y : U K m n := combination true (weightTerms d xs)
    change cartanCommutator d ((coeff a.1 : U K m n)*A+X) =
      (coeff (a.1*cartanWord d a.2.val) : U K m n)*A+Y
    have add' : cartanCommutator d ((coeff a.1 : U K m n)*A+X) =
        cartanCommutator d ((coeff a.1 : U K m n)*A)+cartanCommutator d X :=
      PBWSupercommutator.bracket_add_right _ _ _ _ _
    have scale' : cartanCommutator d ((coeff a.1 : U K m n)*A) =
        (coeff a.1 : U K m n)*cartanCommutator d A :=
      PBWSupercommutator.bracket_central_right _ _ _ _ _ (coeff_central _ _)
    have word : cartanCommutator d A = (coeff (cartanWord d a.2.val) : U K m n)*A :=
      cartan_word d a.2.val
    have ih' : cartanCommutator d X=Y := ih
    rw [add',scale',word,← Semiring.mul_assoc,← coeff_mul,ih']

omit [IsCharP K 0] in
private theorem commutator_in_kernel (mu : I → K) (d : I) {x : U K m n}
    (hx : QuantumKernel mu x) : QuantumKernel mu (cartanCommutator d x) := by
  intro i
  let T := QuadraticShiftSymbols.T mu i
  let D : U K m n := uGen (d,d)
  have hc : T*D=D*T := by
    have h := QuadraticShiftCommutativity.T_commutes_cartan mu i d
    change T*D-D*T=0 at h
    exact AddCommGroup.sub_eq_zero_iff.mp h
  have hX : T*x=x*T := hx i
  have move1 : T*(D*x)=(D*x)*T := by
    rw [← Semiring.mul_assoc,hc,Semiring.mul_assoc,hX,← Semiring.mul_assoc]
  have move2 : T*(x*D)=(x*D)*T := by
    rw [← Semiring.mul_assoc,hX,Semiring.mul_assoc,hc,← Semiring.mul_assoc]
  change T*(D*x-x*D)=(D*x-x*D)*T
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.mul_neg,
    Ring.neg_mul,move1,move2]

private noncomputable def nonzeroTerms (xs : List (K × RootWord m n)) : List (K × RootWord m n) := by
  classical
  exact xs.filter (fun t => decide (t.1≠0))

omit [IsCharP K 0] in
private theorem nonzero_combination (xs : List (K × RootWord m n)) :
    combination true (nonzeroTerms xs)=combination true xs := by
  classical
  unfold nonzeroTerms
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let F : U K m n := combination true (xs.filter fun t => decide (t.1≠0))
    let X : U K m n := combination true xs
    let A : U K m n := (coeff a.1 : U K m n)*uWord a.2.val
    have ih' : F=X := ih
    by_cases h : a.1=0
    · simp only [List.filter_cons,h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
      change F=A+X
      unfold A
      rw [ih',h,coeff_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
    · simp only [List.filter_cons,decide_eq_true h,ite_true]
      change A+F=A+X
      rw [ih']

omit [IsCharP K 0] [Field K] in
private theorem max_length (xs : List (K × RootWord m n)) (ne : xs≠[]) :
    ∃ t ∈ xs, ∀ u ∈ xs, u.2.val.length≤t.2.val.length := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons a xs ih =>
    by_cases tail : xs=[]
    · subst xs
      refine ⟨a,by simp,?_⟩
      intro u hu
      have h : u=a := by simpa using hu
      subst u
      exact Nat.le_refl _
    · obtain ⟨t,mt,ht⟩ := ih tail
      by_cases useHead : t.2.val.length≤a.2.val.length
      · refine ⟨a,by simp,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | inner
        · exact Nat.le_refl _
        · exact Nat.le_trans (ht u inner) useHead
      · refine ⟨t,by simp [mt],?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | inner
        · omega
        · exact ht u inner

omit [IsCharP K 0] in
private theorem length_split (d : Nat) (xs : List (K × RootWord m n)) :
    combination true xs = combination true (xs.filter fun t => t.2.val.length == d) +
      combination true (xs.filter fun t => t.2.val.length != d) := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a xs ih =>
    by_cases h : a.2.val.length=d
    · simp only [List.filter_cons,h,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,
        ite_true,ite_false,combination,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih, AddCommMonoid.add_assoc]
    · have h₁ : (a.2.val.length == d)=false := beq_eq_false_iff_ne.mpr h
      have h₂ : (a.2.val.length != d)=true := bne_iff_ne.mpr h
      simp only [List.filter_cons,h₁,h₂,Bool.false_eq_true,ite_true,ite_false,
        combination,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      grind

private theorem combination_symbol (n' : Nat) (xs : List (K × RootWord m n))
    (h : ∀ t ∈ xs,t.2.val.length≤n')
    (bound : Span true n' (combination true xs)) :
    σ n' (combination true xs) bound = combination false (xs.filter fun t => t.2.val.length == n') := by
  let top := xs.filter (fun t => t.2.val.length == n')
  let lower := xs.filter (fun t => t.2.val.length != n')
  let X : U K m n := combination true xs
  let T : U K m n := combination true top
  let L : U K m n := combination true lower
  have hex : ∀ t ∈ top,t.2.val.length=n' := fun t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2
  have bounded : Span true n' T := (span_iff_combination true n' _).mpr
    ⟨top,fun t ht => Nat.le_of_eq (hex t ht),rfl⟩
  have lowerBound : Below true n' L := (below_iff_combination true n' _).mpr
    ⟨lower,fun t ht => by
      obtain ⟨hm,ne⟩ := List.mem_filter.mp ht
      exact Nat.lt_of_le_of_ne (h t hm) (bne_iff_ne.mp ne),rfl⟩
  have residual : Below true n' (X-T) := by
    have eq : X=T+L := length_split n' xs
    rw [eq]
    have e : (T+L)-T=L := by grind
    rwa [e]
  exact (symbol_congr_below bound bounded residual).trans (MatrixPBWTheorem.gradedSymbol_top n' top hex)

/-- An element commuting with the actual ordered quadratic shifts
already commutes with every diagonal matrix generator. -/
theorem quantum_kernel_cartan_zero (mu : I → K) (simple : Function.Injective mu)
    {x : U K m n} (kernel : QuantumKernel mu x) (d : I) :
    cartanCommutator d x=0 := by
  classical
  obtain ⟨xs,distinct,value⟩ := PBWBasisCoordinates.finite_combination true x
  let Y := cartanCommutator d x
  let all := weightTerms d xs
  let ys := nonzeroTerms all
  have eval : combination true ys=Y := by
    have e := cartan_commutator_combination d xs
    rw [value] at e
    exact (nonzero_combination all).trans e.symm
  have ky : QuantumKernel mu Y := commutator_in_kernel mu d kernel
  apply Classical.byContradiction
  intro ne
  have notEmpty : ys≠[] := by
    intro eq
    rw [eq] at eval
    exact ne eval.symm
  obtain ⟨t,mt,maximal⟩ := max_length ys notEmpty
  let h := t.2.val.length
  let top := ys.filter (fun u => u.2.val.length == h)
  have distinctAll : (all.map Prod.snd).Nodup := by
    simpa only [all,weightTerms,List.map_map,Function.comp_def] using distinct
  have distinctYs : (ys.map Prod.snd).Nodup := (List.filter_sublist.map Prod.snd).nodup distinctAll
  have distinctTop : (top.map Prod.snd).Nodup := (List.filter_sublist.map Prod.snd).nodup distinctYs
  have member : t ∈ top := List.mem_filter.mpr ⟨mt,by simp [h]⟩
  have bound : Span true h (combination true ys) := (span_iff_combination true h _).mpr
    ⟨ys,maximal,rfl⟩
  have ykernel : QuantumKernel mu (combination true ys) := eval ▸ ky
  have cokernel : ClassicalKernel mu (σ h (combination true ys) bound) :=
    symbol_in_classical_kernel mu bound ykernel
  have symbolEval := combination_symbol h ys maximal bound
  rw [symbolEval] at cokernel
  have cartanZero := classical_kernel_cartan_zero mu simple cokernel d
  have weightNonzero : t.1≠0 := by
    have ht : t ∈ nonzeroTerms all := mt
    unfold nonzeroTerms at ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  have cartanWordZero := SymmetricKernelOddBalance.coefficient_zero_cartan_weight top
    distinctTop member weightNonzero d cartanZero
  have htAll : t ∈ all := (List.mem_filter.mp mt).1
  obtain ⟨a,_,eq⟩ := List.mem_map.mp htAll
  have eq1 : a.1*cartanWord d a.2.val=t.1 := congrArg Prod.fst eq
  have eq2 := congrArg Prod.snd eq
  change a.2=t.2 at eq2
  rw [eq2,cartanWordZero,Semiring.mul_zero] at eq1
  exact weightNonzero eq1.symm

theorem quantum_kernel_commutes_diagonal (mu : I → K) (simple : Function.Injective mu)
    {x : U K m n} (kernel : QuantumKernel mu x) (d : I) :
    uGen (d,d)*x=x*uGen (d,d) :=
  AddCommGroup.sub_eq_zero_iff.mp (quantum_kernel_cartan_zero mu simple kernel d)

end EnvelopingKernelWeights

#print axioms EnvelopingKernelWeights.quantum_kernel_cartan_zero
#print axioms EnvelopingKernelWeights.quantum_kernel_commutes_diagonal
