import HessenbergTraceTransverse
import HessenbergBlockPoint
import AffinePoissonPencil

/-! Literal matrix coordinates and affine restriction for the diagonal
frozen Poisson operation on the symmetric superalgebra. -/
namespace HessenbergFrozenPoisson

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil SymmetricPoissonLaws
open SymmetricHamiltonian (twist twist_gen twist_coeff twist_zero twist_add twist_mul twist_neg)
open SymmetricTranslation (Offset shift shift_mul shift_add shift_neg shift_twist shift_gen shift_coeff
  diagonalOffset bracketConstant even_diagonalOffset)
open SymmetricSliceCoordinates (cut cut_coeff cut_mul cut_add cut_gen)
open SymmetricAffineSliceDetection (affineRestrict)
open HessenbergTraceTransverse (upperCut upperCut_true)
open HessenbergBlockPoint (hessenbergPoint)
open SymmetricPoissonParity (homogeneous_generator)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "𝒮" => symmetricRelations (K := K) m n

omit [IsCharP K 0] in
theorem bracketConstant_zero_of_not_opposite (mu : I → K) (a b : Root m n)
    (different : (b.1,b.2) ≠ (a.2,a.1)) :
    bracketConstant (diagonalOffset mu) a b=0 := by
  by_cases h : a.2=b.1
  · have g : a.1≠b.2 := by
      intro eq
      exact different (Prod.ext h.symm eq.symm)
    have ng : b.2≠a.1 := Ne.symm g
    simp [bracketConstant, h, g, ng, even_diagonalOffset, diagonalOffset, PBWSpanning.signed,
      AddCommGroup.neg_zero,AddCommMonoid.zero_add]
  · have nh : b.1≠a.2 := Ne.symm h
    by_cases g : b.2=a.1
    · simp [bracketConstant, h, g, nh, even_diagonalOffset, diagonalOffset, PBWSpanning.signed,
        AddCommGroup.neg_zero,AddCommMonoid.zero_add]
    · simp [bracketConstant, h, g, PBWSpanning.signed, AddCommGroup.neg_zero,AddCommMonoid.zero_add]

omit [IsCharP K 0] in
theorem bracketConstant_zero_of_parity_ne (mu : I → K) (a b : Root m n)
    (different : rootParity a ≠ rootParity b) :
    bracketConstant (diagonalOffset mu) a b=0 := by
  apply bracketConstant_zero_of_not_opposite
  intro eq
  have hb : b = (a.2,a.1) := eq
  apply different
  rw [hb]
  unfold rootParity
  exact Bool.xor_comm _ _

omit [IsCharP K 0] in
private theorem cut_neg (kill : Root m n → Bool) (x : S K m n) : cut kill (-x)=-cut kill x := by
  have h := cut_add kill x (-x)
  rw [AddCommGroup.add_neg_cancel] at h
  have hz : cut kill (0 : S K m n)=0 := cut_coeff _ (0 : K)
  rw [hz] at h
  grind

omit [IsCharP K 0] in
private theorem cut_twist (kill : Root m n → Bool) (p : Bool) (x : S K m n) :
    cut kill (twist p x) = twist p (cut kill x) := by
  refine Quot.inductionOn x ?_
  intro e
  change cut kill (twist p (mk (S := 𝒮) e)) = twist p (cut kill (mk (S := 𝒮) e))
  induction e with
  | scalar c => rw [mk_scalar,twist_coeff,cut_coeff,twist_coeff]
  | generator a =>
    change cut kill (twist p (sGen a)) = twist p (cut kill (sGen a))
    have eval := cut_gen (K := K) kill a
    have t : twist p (sGen (K := K) a) = Signed (p && rootParity a) (sGen a) := twist_gen p a
    rw [t,eval]
    cases h : p && rootParity a <;> cases k : kill a <;>
      simp only [Signed,PBWSupercommutator.signed,h,k,Bool.false_eq_true,ite_true,ite_false,
        cut_neg,eval,twist_zero,t,AddCommGroup.neg_zero]
  | add a b ha hb => rw [mk_add,twist_add,cut_add,cut_add,twist_add,ha,hb]
  | mul a b ha hb => rw [mk_mul,twist_mul,cut_mul,cut_mul,twist_mul,ha,hb]
  | neg a ha => rw [mk_neg,twist_neg,cut_neg,cut_neg,twist_neg,ha]

omit [IsCharP K 0] in
private theorem restrict_add (kill : Root m n → Bool) (c : Offset K m n) (x y : S K m n) :
    affineRestrict kill c (x+y)=affineRestrict kill c x+affineRestrict kill c y := by
  simp only [affineRestrict,shift_add,cut_add]

omit [IsCharP K 0] in
private theorem restrict_mul (kill : Root m n → Bool) (c : Offset K m n) (x y : S K m n) :
    affineRestrict kill c (x*y)=affineRestrict kill c x*affineRestrict kill c y := by
  simp only [affineRestrict,shift_mul,cut_mul]

omit [IsCharP K 0] in
private theorem restrict_neg (kill : Root m n → Bool) (c : Offset K m n) (x : S K m n) :
    affineRestrict kill c (-x)=-affineRestrict kill c x := by
  simp only [affineRestrict,shift_neg,cut_neg]

omit [IsCharP K 0] in
private theorem restrict_coeff (kill : Root m n → Bool) (c : Offset K m n) (k : K) :
    affineRestrict kill c (coeff k : S K m n) = coeff k := by
  simp only [affineRestrict,shift_coeff,cut_coeff]

omit [IsCharP K 0] in
private theorem restrict_twist (kill : Root m n → Bool) (c : Offset K m n) (p : Bool)
    (x : S K m n) : affineRestrict kill c (twist p x)=twist p (affineRestrict kill c x) := by
  simp only [affineRestrict,shift_twist,cut_twist]

omit [IsCharP K 0] in
private theorem restrict_gen (kill : Root m n → Bool) (c : Offset K m n) (b : Root m n) :
    affineRestrict kill c (sGen (K := K) b) =
      (if kill b then 0 else sGen b)+coeff (SymmetricTranslation.evenOffset c b) := by
  have sh : shift c (sGen (K := K) b)=sGen b+coeff (SymmetricTranslation.evenOffset c b) :=
    shift_gen c b
  simp only [affineRestrict,sh,cut_add,cut_gen,cut_coeff]

omit [IsCharP K 0] in
private theorem frozen_linear_neg (c : Offset K m n) (a : Root m n) (x : S K m n) :
    SymmetricTranslation.frozen c a (-x)=-SymmetricTranslation.frozen c a x := by
  have h := SymmetricTranslation.frozen_add c a x (-x)
  rw [AddCommGroup.add_neg_cancel,← coeff_zero (K := K),SymmetricTranslation.frozen_coeff] at h
  grind

/-- Odd linear frozen contractions commute with every affine slice that
substitutes constants only into even variables. -/
theorem restrict_odd_frozen_generator (mu : I → K) (kill : Root m n → Bool)
    (killsEven : ∀ b, kill b=true → rootParity b=false) (c : Offset K m n)
    (a : Root m n) (odd : rootParity a=true) (x : S K m n) :
    affineRestrict kill c (frozen (diagonalOffset mu) (sGen a) x) =
      frozen (diagonalOffset mu) (sGen a) (affineRestrict kill c x) := by
  simp only [frozen_generator_left]
  refine Quot.inductionOn x ?_
  intro e
  let D := fun x => SymmetricTranslation.frozen (diagonalOffset mu) a x
  let ρ := fun x => affineRestrict kill c x
  have hD (x y : S K m n) : D (x*y)=D x*y+twist (rootParity a) x*D y :=
    SymmetricTranslation.frozen_leibniz _ _ x y
  have hρ (x : S K m n) : ρ (twist (rootParity a) x)=twist (rootParity a) (ρ x) :=
    restrict_twist kill c _ x
  change ρ (D (mk (S := 𝒮) e))=D (ρ (mk (S := 𝒮) e))
  induction e with
  | scalar k =>
    rw [mk_scalar]
    change affineRestrict kill c (SymmetricTranslation.frozen (diagonalOffset mu) a (coeff k))=
      SymmetricTranslation.frozen (diagonalOffset mu) a (affineRestrict kill c (coeff k))
    rw [restrict_coeff,SymmetricTranslation.frozen_coeff]
    exact restrict_coeff kill c (0 : K)
  | generator b =>
    change affineRestrict kill c (SymmetricTranslation.frozen _ a (sGen b)) =
      SymmetricTranslation.frozen _ a (affineRestrict kill c (sGen b))
    have fb : SymmetricTranslation.frozen (diagonalOffset mu) a (sGen (K := K) b) =
        coeff (bracketConstant (diagonalOffset mu) a b) :=
      SymmetricTranslation.frozen_generator _ a b
    rw [fb,restrict_coeff,restrict_gen,
      SymmetricTranslation.frozen_add,SymmetricTranslation.frozen_coeff,AddCommMonoid.add_zero]
    cases h : kill b with
    | false =>
      simpa only [h,Bool.false_eq_true,ite_false] using fb.symm
    | true =>
      have bp := killsEven b h
      have zero := bracketConstant_zero_of_parity_ne mu a b (by simp [odd,bp])
      simp only [ite_true,zero]
      exact (SymmetricTranslation.frozen_coeff _ _ (0 : K)).symm
  | add e f he hf =>
    simp only [mk_add,D,ρ,restrict_add,SymmetricTranslation.frozen_add] at he hf ⊢
    rw [he,hf]
  | mul e f he hf =>
    rw [mk_mul,hD,show ∀ x y, ρ (x+y)=ρ x+ρ y from restrict_add kill c,
      show ∀ x y, ρ (x*y)=ρ x*ρ y from restrict_mul kill c,
      show ∀ x y, ρ (x*y)=ρ x*ρ y from restrict_mul kill c, he,hf,hρ,
      show ∀ x y, ρ (x*y)=ρ x*ρ y from restrict_mul kill c,hD]
  | neg e he =>
    simp only [mk_neg,D,ρ,restrict_neg,frozen_linear_neg] at he ⊢
    rw [he]

/-- At the literal Hessenberg slice, no odd matrix variable is cut. -/
theorem hessenberg_odd_frozen_generator (mu : I → K) (a : Root m n)
    (odd : rootParity a=true) (x : S K m n) :
    affineRestrict upperCut hessenbergPoint (frozen (diagonalOffset mu) (sGen a) x) =
      frozen (diagonalOffset mu) (sGen a) (affineRestrict upperCut hessenbergPoint x) :=
  restrict_odd_frozen_generator mu upperCut
    (fun b h => ((upperCut_true b).mp h).1) hessenbergPoint a odd x

private theorem frozen_coeff_right (c : Offset K m n) (x : S K m n) (k : K) :
    frozen c x (coeff k)=0 := by
  unfold frozen translated
  rw [shift_coeff,poisson_coeff_right,poisson_coeff_right]
  rw [← coeff_zero (K := K),shift_coeff,AddCommGroup.sub_self,coeff_zero]

private theorem frozen_coeff_left (c : Offset K m n) (x : S K m n) (k : K) :
    frozen c (coeff k) x=0 := by
  unfold frozen translated
  rw [shift_coeff,poisson_coeff_left,poisson_coeff_left]
  rw [← coeff_zero (K := K),shift_coeff,AddCommGroup.sub_self,coeff_zero]

private theorem frozen_neg_left (c : Offset K m n) (x y : S K m n) :
    frozen c (-x) y= -frozen c x y := by
  have h := frozen_add_left c x (-x) y
  rw [AddCommGroup.add_neg_cancel,← coeff_zero (K := K),frozen_coeff_left] at h
  grind

/-- The nonzero pairing of the upper and lower odd matrix units in
the column-sign convention (B_{ij}=-E_{ij}), (C_{ji}=E_{ji}). -/
theorem frozen_signed_mixed_entry (mu : I → K) (i j k l : I)
    (hi : MatrixSuperalgebra.coordinateParity (m := m) (n := n) i=false) :
    frozen (diagonalOffset mu) (-(sGen (i,j) : S K m n)) (sGen (l,k)) =
      coeff (if i=k ∧ j=l then mu j-mu i else 0) := by
  rw [frozen_neg_left]
  by_cases same : i=k ∧ j=l
  · rcases same with ⟨rfl,rfl⟩
    have hic : HamiltonianPBWComparison.coordinateParity (m := m) (n := n) i=false := hi
    rw [frozen_diagonal_opposite,hic,ite_eq_left ⟨rfl,rfl⟩]
    rw [← coeff_neg]
    simp [usigned,PBWSupercommutator.signed,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_add,
      AddCommGroup.neg_neg,AddCommMonoid.add_comm]
  · have notOpposite : ((l,k) : Root m n) ≠ (j,i) := by
      intro eq
      exact same ⟨(congrArg Prod.snd eq).symm,(congrArg Prod.fst eq).symm⟩
    rw [frozen_generators,bracketConstant_zero_of_not_opposite mu _ _ notOpposite,ite_eq_right same,
      coeff_zero,AddCommGroup.neg_zero]

private theorem frozen_even_derivation (c : Offset K m n) {h : S K m n}
    (even : Homogeneous false h) :
    SymmetricTransverseDetection.Derivation (frozen c h) := by
  refine ⟨frozen_add_right c h,?_,frozen_coeff_right c h⟩
  intro x y
  obtain ⟨xs,_,value⟩ := PBWBasisCoordinates.finite_combination false x
  let A : S K m n := combination false (SymmetricPoissonParity.parityWords false xs)
  let B : S K m n := combination false (SymmetricPoissonParity.parityWords true xs)
  have he : x=A+B := value.symm.trans (SymmetricPoissonParity.split_parity xs)
  have ha : Homogeneous false A := ⟨_,rfl,fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  have hb : Homogeneous true B := ⟨_,rfl,fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  have la := AffinePoissonPencil.frozen_super_leibniz c false false y even ha
  have lb := AffinePoissonPencil.frozen_super_leibniz c false true y even hb
  change frozen c h (A*y)=frozen c h A*y+A*frozen c h y at la
  change frozen c h (B*y)=frozen c h B*y+B*frozen c h y at lb
  rw [he,Semiring.right_distrib,frozen_add_right,la,lb,frozen_add_right,Semiring.right_distrib,
    Semiring.right_distrib]
  grind

private theorem multiplied_frozen_derivation (c : Offset K m n) (a b : Root m n)
    (same : rootParity a=rootParity b) :
    SymmetricTransverseDetection.Derivation (fun x : S K m n => sGen a * frozen c (sGen b) x) := by
  simp only [frozen_generator_left]
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [SymmetricTranslation.frozen_add,Semiring.left_distrib]
  · intro x y
    have tw : (sGen a : S K m n)*twist (rootParity a) x = x*sGen a :=
      SymmetricHamiltonian.generator_twist_commutes a x
    rw [SymmetricTranslation.frozen_leibniz,Semiring.left_distrib,← Semiring.mul_assoc,
      ← Semiring.mul_assoc,← same,tw,Semiring.mul_assoc x]
  · intro k
    rw [SymmetricTranslation.frozen_coeff,Semiring.mul_zero]

omit [IsCharP K 0] in
private theorem derivation_sub {D E : S K m n → S K m n}
    (hD : SymmetricTransverseDetection.Derivation D) (hE : SymmetricTransverseDetection.Derivation E) :
    SymmetricTransverseDetection.Derivation (fun x => D x-E x) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [hD.add,hE.add]
    grind
  · intro x y
    rw [hD.mul,hE.mul]
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
      Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_add]
    grind
  · intro k
    rw [hD.coeff,hE.coeff,AddCommGroup.sub_self]

omit [IsCharP K 0] in
private theorem derivation_eq {D E : S K m n → S K m n}
    (hD : SymmetricTransverseDetection.Derivation D) (hE : SymmetricTransverseDetection.Derivation E)
    (gens : ∀ a : Root m n, D (sGen a)=E (sGen a)) (x : S K m n) :
    D x=E x := by
  have dneg (D : S K m n → S K m n) (law : SymmetricTransverseDetection.Derivation D)
      (x : S K m n) : D (-x)= -D x := by
    have h := law.add x (-x)
    rw [AddCommGroup.add_neg_cancel,← coeff_zero (K := K),law.coeff] at h
    grind
  refine Quot.inductionOn x ?_
  intro e
  change D (mk (S := 𝒮) e)=E (mk (S := 𝒮) e)
  induction e with
  | scalar k => rw [mk_scalar,hD.coeff,hE.coeff]
  | generator a => exact gens a
  | add a b ha hb => rw [mk_add,hD.add,hE.add,ha,hb]
  | mul a b ha hb => rw [mk_mul,hD.mul,hE.mul,ha,hb]
  | neg a ha => rw [mk_neg,dneg D hD,dneg E hE,ha]

/-- For an odd–odd quadratic, the actual frozen Hamiltonian is the
difference of its two linear contractions, with generators on the left. -/
theorem frozen_odd_quadratic (mu : I → K) (a b : Root m n)
    (oa : rootParity a=true) (ob : rootParity b=true) (x : S K m n) :
    frozen (diagonalOffset mu) (sGen a*sGen b) x =
      sGen a * frozen (diagonalOffset mu) (sGen b) x -
        sGen b * frozen (diagonalOffset mu) (sGen a) x := by
  let c := diagonalOffset mu
  have ah : Homogeneous true (sGen (K := K) a) := oa ▸ homogeneous_generator a
  have bh : Homogeneous true (sGen (K := K) b) := ob ▸ homogeneous_generator b
  have hh : Homogeneous false ((sGen a*sGen b) : S K m n) :=
    SymmetricPoissonParity.homogeneous_product true true ah bh
  apply derivation_eq (frozen_even_derivation c hh)
    (derivation_sub (multiplied_frozen_derivation c a b (oa.trans ob.symm))
      (multiplied_frozen_derivation c b a (ob.trans oa.symm))) _ x
  intro t
  change frozen c (sGen a*sGen b) (sGen t) =
    sGen a * frozen c (sGen b) (sGen t) - sGen b * frozen c (sGen a) (sGen t)
  have th := homogeneous_generator (K := K) t
  have out := AffinePoissonPencil.frozen_super_skew c false (rootParity t) hh th
  have ins := AffinePoissonPencil.frozen_super_leibniz c (rootParity t) true (sGen b) th ah
  have ska := AffinePoissonPencil.frozen_super_skew c (rootParity t) true th ah
  have skb := AffinePoissonPencil.frozen_super_skew c (rootParity t) true th bh
  rw [out,ins,ska,skb]
  cases ot : rootParity t
  · have a0 : frozen c (sGen a) (sGen t)=0 := by
      rw [frozen_generators,bracketConstant_zero_of_parity_ne mu a t (by simp [oa,ot]),coeff_zero]
    have b0 : frozen c (sGen b) (sGen t)=0 := by
      rw [frozen_generators,bracketConstant_zero_of_parity_ne mu b t (by simp [ob,ot]),coeff_zero]
    simp [Signed,PBWSupercommutator.signed,a0,b0,Semiring.mul_zero,Semiring.zero_mul,
      AddCommGroup.neg_zero,AddCommGroup.sub_self,AddCommMonoid.zero_add]
  · simp only [Signed,PBWSupercommutator.signed,Bool.true_and,Bool.false_and,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,AddCommGroup.neg_add,AddCommGroup.neg_neg,
      AddCommGroup.sub_eq_add_neg,frozen_generators]
    rw [coeff_central]
    exact AddCommMonoid.add_comm _ _

/-- After restriction, the quadratic odd Hamiltonian still acts by
the literal frozen bracket on every polynomial. -/
theorem hessenberg_frozen_odd_quadratic (mu : I → K) (a b : Root m n)
    (oa : rootParity a=true) (ob : rootParity b=true) (x : S K m n) :
    affineRestrict upperCut hessenbergPoint (frozen (diagonalOffset mu) (sGen a*sGen b) x) =
      frozen (diagonalOffset mu) (sGen a*sGen b) (affineRestrict upperCut hessenbergPoint x) := by
  have fixes (z : Root m n) (odd : rootParity z=true) :
      affineRestrict upperCut hessenbergPoint (sGen (K := K) z)=sGen z := by
    have kept : upperCut z=false := by
      cases h : upperCut z
      · rfl
      · exact False.elim (Bool.noConfusion (odd.symm.trans ((upperCut_true z).mp h).1))
    rw [restrict_gen,kept]
    simp only [Bool.false_eq_true,ite_false,SymmetricTranslation.evenOffset,odd,ite_true,
      coeff_zero,AddCommMonoid.add_zero]
  rw [frozen_odd_quadratic mu a b oa ob x,SymmetricAffineSliceDetection.affineRestrict_sub,
    restrict_mul,restrict_mul,fixes a oa,fixes b ob,hessenberg_odd_frozen_generator mu b ob,
    hessenberg_odd_frozen_generator mu a oa,frozen_odd_quadratic mu a b oa ob]

open SymmetricOddTranslation (ExactOdd exact_zero exact_add exact_scale exact_word exact_word_mul)
open SymmetricOddSymbolDescent (oddDegree oddSymbol)
open SymmetricOffDiagonal (sWord_cons)

private theorem exact_generator_mul (a : Root m n) {q : Nat} {x : S K m n} (hx : ExactOdd q x) :
    ExactOdd ((if rootParity a then 1 else 0)+q) (sGen a*x) := by
  have rep : sWord (K := K) [a]=sGen a := Semiring.mul_one _
  simpa only [rep,oddDegree,List.countP_cons,List.countP_nil,Nat.zero_add]
    using exact_word_mul [a] hx

private theorem exact_twist_generator_mul (p : Bool) (a : Root m n)
    {q : Nat} {x : S K m n} (hx : ExactOdd q x) :
    ExactOdd ((if rootParity a then 1 else 0)+q) (twist p (sGen a)*x) := by
  have eq : twist p (sGen (K := K) a)=Signed (p && rootParity a) (sGen a) := twist_gen p a
  rw [eq]
  cases h : p && rootParity a
  · exact exact_generator_mul a hx
  · change ExactOdd _ (-(sGen a : S K m n)*x)
    rw [Ring.neg_mul,← Semiring.one_mul (sGen a*x),← coeff_one,← Ring.neg_mul,← coeff_neg]
    exact exact_scale (-1 : K) (exact_generator_mul a hx)

private theorem frozen_word_exact (mu : I → K) (a : Root m n) (w : List (Root m n)) :
    let da := if rootParity a then 1 else 0
    ExactOdd (oddDegree w-da) (SymmetricTranslation.frozen (diagonalOffset mu) a (sWord w : S K m n)) ∧
      (oddDegree w<da → SymmetricTranslation.frozen (diagonalOffset mu) a (sWord w : S K m n)=0) := by
  dsimp only
  let c := diagonalOffset mu
  let da : Nat := if rootParity a then 1 else 0
  let D := fun x => SymmetricTranslation.frozen c a x
  change ExactOdd (oddDegree w-da) (D (sWord w)) ∧ (oddDegree w<da → D (sWord w)=0)
  induction w with
  | nil =>
    change ExactOdd (0-da) (D (coeff (1 : K))) ∧ (0<da → D (coeff (1 : K))=0)
    have z : D (coeff (1 : K))=0 := SymmetricTranslation.frozen_coeff _ _ _
    rw [z]
    exact ⟨exact_zero _,fun _ => rfl⟩
  | cons b w ih =>
    let db : Nat := if rootParity b then 1 else 0
    have count : oddDegree (b::w)=db+oddDegree w := by
      unfold db
      simp only [oddDegree,List.countP_cons]
      exact Nat.add_comm _ _
    have rule : D (sGen b*sWord w)=D (sGen b)*sWord w+twist (rootParity a) (sGen b)*D (sWord w) :=
      SymmetricTranslation.frozen_leibniz _ _ _ _
    have value : D (sGen b)=coeff (bracketConstant c a b) := SymmetricTranslation.frozen_generator _ _ _
    rw [sWord_cons,count,rule,value]
    have first : ExactOdd (db+oddDegree w-da) ((coeff (bracketConstant c a b) : S K m n)*sWord w) := by
      by_cases same : rootParity a=rootParity b
      · have d : db=da := by simp only [da,db,same]
        have e : db+oddDegree w-da=oddDegree w := by omega
        rw [e]
        exact exact_scale _ (exact_word w)
      · have z := bracketConstant_zero_of_parity_ne mu a b same
        change bracketConstant c a b=0 at z
        rw [z,coeff_zero,Semiring.zero_mul]
        exact exact_zero _
    have second : ExactOdd (db+oddDegree w-da) (twist (rootParity a) (sGen b)*D (sWord w)) := by
      by_cases small : oddDegree w<da
      · rw [ih.2 small,Semiring.mul_zero]
        exact exact_zero _
      · have e : db+oddDegree w-da=db+(oddDegree w-da) := by omega
        rw [e]
        exact exact_twist_generator_mul _ b ih.1
    refine ⟨exact_add first second,?_⟩
    intro small
    have wp : oddDegree w<da := by omega
    rw [ih.2 wp,Semiring.mul_zero,AddCommMonoid.add_zero]
    have bound : da ≤ 1 := by cases h : rootParity a <;> simp [da,h]
    have neq : rootParity a≠rootParity b := by
      intro eq
      have d : db=da := by simp only [da,db,eq]
      omega
    have z := bracketConstant_zero_of_parity_ne mu a b neq
    change bracketConstant c a b=0 at z
    rw [z,coeff_zero,Semiring.zero_mul]

/-- Every literal frozen derivative removes exactly one odd factor if
its generator is odd. An even generator instead preserves odd degree. -/
theorem frozen_generator_exact (mu : I → K) (a : Root m n) {q : Nat} {x : S K m n}
    (hx : ExactOdd q x) :
    let da := if rootParity a then 1 else 0
    ExactOdd (q-da) (frozen (diagonalOffset mu) (sGen a) x) ∧
      (q<da → frozen (diagonalOffset mu) (sGen a) x=0) := by
  simp only [frozen_generator_left]
  let c := diagonalOffset mu
  let da : Nat := if rootParity a then 1 else 0
  let D := fun x => SymmetricTranslation.frozen c a x
  change ExactOdd (q-da) (D x) ∧ (q<da → D x=0)
  obtain ⟨xs,P,rfl⟩ := hx
  induction xs with
  | nil =>
    change ExactOdd (q-da) (D (coeff (0 : K))) ∧ (q<da → D (coeff (0 : K))=0)
    have z : D (coeff (0 : K))=0 := SymmetricTranslation.frozen_coeff _ _ _
    rw [z]
    exact ⟨exact_zero _,fun _ => rfl⟩
  | cons t xs ih =>
    let W : S K m n := sWord t.2.val
    let V : S K m n := combination false xs
    change ExactOdd (q-da) (D ((coeff t.1 : S K m n)*W+V)) ∧
      (q<da → D ((coeff t.1 : S K m n)*W+V)=0)
    have p : oddDegree t.2.val=q := P t (by simp)
    have h := frozen_word_exact mu a t.2.val
    change ExactOdd (oddDegree t.2.val-da) (D W) ∧
      (oddDegree t.2.val<da → D W=0) at h
    rw [p] at h
    have tail : ExactOdd (q-da) (D V) ∧ (q<da → D V=0) :=
      ih (fun v hv => P v (by simp [hv]))
    have eq : D ((coeff t.1 : S K m n)*W+V)=(coeff t.1 : S K m n)*D W+D V := by
      change SymmetricTranslation.frozen c a ((coeff t.1 : S K m n)*W+V)=_
      rw [SymmetricTranslation.frozen_add,SymmetricTranslation.frozen_leibniz,
        SymmetricTranslation.frozen_coeff,Semiring.zero_mul,AddCommMonoid.zero_add,twist_coeff]
    rw [eq]
    refine ⟨exact_add (exact_scale t.1 h.1) tail.1,?_⟩
    intro small
    rw [h.2 small,tail.2 small,Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem exact_mul {p q : Nat} {x y : S K m n} (hx : ExactOdd p x) (hy : ExactOdd q y) :
    ExactOdd (p+q) (x*y) := by
  obtain ⟨xs,P,rfl⟩ := hx
  induction xs with
  | nil =>
    change ExactOdd (p+q) ((0 : S K m n)*y)
    rw [Semiring.zero_mul]
    exact exact_zero _
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change ExactOdd (p+q) (((coeff a.1 : S K m n)*W+V)*y)
    rw [Semiring.right_distrib,Semiring.mul_assoc]
    have head : ExactOdd (p+q) (W*y) := P a (by simp) ▸ exact_word_mul a.2.val hy
    exact exact_add (exact_scale a.1 head) (ih (fun t ht => P t (by simp [ht])))

omit [IsCharP K 0] in
private theorem exact_neg {q : Nat} {x : S K m n} (hx : ExactOdd q x) : ExactOdd q (-x) := by
  simpa only [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul] using exact_scale (-1 : K) hx

omit [IsCharP K 0] in
private theorem exact_sub {q : Nat} {x y : S K m n} (hx : ExactOdd q x) (hy : ExactOdd q y) :
    ExactOdd q (x-y) := by
  rw [AddCommGroup.sub_eq_add_neg]
  exact exact_add hx (exact_neg hy)

/-- A bare odd quadratic Hamiltonian preserves the exact odd grading;
it removes and then inserts a single odd variable. -/
theorem frozen_odd_quadratic_exact (mu : I → K) (a b : Root m n)
    (oa : rootParity a=true) (ob : rootParity b=true) {q : Nat} {x : S K m n}
    (hx : ExactOdd q x) :
    ExactOdd q (frozen (diagonalOffset mu) (sGen a*sGen b) x) := by
  rw [frozen_odd_quadratic mu a b oa ob]
  have fa := frozen_generator_exact mu a hx
  have fb := frozen_generator_exact mu b hx
  simp only [oa,ite_true] at fa
  simp only [ob,ite_true] at fb
  cases q with
  | zero =>
    rw [fa.2 (by decide),fb.2 (by decide),Semiring.mul_zero,Semiring.mul_zero,AddCommGroup.sub_self]
    exact exact_zero 0
  | succ q =>
    have px := exact_generator_mul a fb.1
    have py := exact_generator_mul b fa.1
    have sa : (if rootParity a then 1 else 0)=1 := ite_eq_left oa
    have sb : (if rootParity b then 1 else 0)=1 := ite_eq_left ob
    rw [sa,show 1+(q+1-1)=q+1 by omega] at px
    rw [sb,show 1+(q+1-1)=q+1 by omega] at py
    exact exact_sub px py

private theorem wordParity_false_of_no_odd (w : List (Root m n))
    (p : ∀ a∈w, rootParity a=false) : PBWSupercommutator.wordParity w=false := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h := ih (fun b hb => p b (by simp [hb]))
    change xor (rootParity a) (PBWSupercommutator.wordParity w)=false
    rw [p a (by simp),h]
    rfl

omit [IsCharP K 0] in
private theorem exact_zero_odd_is_even {x : S K m n} (h : ExactOdd 0 x) : Homogeneous false x := by
  obtain ⟨xs,P,value⟩ := h
  refine ⟨xs,value,?_⟩
  intro t ht
  apply wordParity_false_of_no_odd
  have count : (t.2.val.countP rootParity)=0 := P t ht
  intro a ha
  have no := List.countP_eq_zero.mp count a ha
  cases e : rootParity a
  · rfl
  · exact False.elim (no e)

private theorem frozen_even_left_product (c : Offset K m n) {x y z : S K m n}
    (hx : Homogeneous false x) (hy : Homogeneous false y) (hz : Homogeneous false z) :
    frozen c (x*y) z = frozen c x z*y+x*frozen c y z := by
  have hp := SymmetricPoissonParity.homogeneous_product false false hx hy
  have sp := AffinePoissonPencil.frozen_super_skew c false false hp hz
  have sx := AffinePoissonPencil.frozen_super_skew c false false hz hx
  have sy := AffinePoissonPencil.frozen_super_skew c false false hz hy
  change frozen c (x*y) z= -(frozen c z (x*y)) at sp
  change frozen c z x= -(frozen c x z) at sx
  change frozen c z y= -(frozen c y z) at sy
  rw [sp,(frozen_even_derivation c hz).mul,sx,sy,AddCommGroup.neg_add,
    Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg,AddCommGroup.neg_neg]

private theorem frozen_even_word_exact (mu : I → K) {q : Nat} {x : S K m n}
    (hx : ExactOdd q x) (xe : Homogeneous false x) (w : List (Root m n))
    (we : ∀ a∈w, rootParity a=false) :
    ExactOdd q (frozen (diagonalOffset mu) (sWord w) x) := by
  let c := diagonalOffset mu
  induction w with
  | nil =>
    change ExactOdd q (frozen c (coeff (1 : K)) x)
    rw [frozen_coeff_left]
    exact exact_zero _
  | cons a w ih =>
    have aEven := we a (by simp)
    have wEven (b : Root m n) (hb : b∈w) : rootParity b=false :=
      we b (List.mem_cons_of_mem _ hb)
    have pa : Homogeneous false (sGen (K := K) a) := aEven ▸ homogeneous_generator a
    have pw : Homogeneous false (sWord (K := K) w) :=
      wordParity_false_of_no_odd w wEven ▸ SymmetricPoissonParity.homogeneous_word w
    have dw : oddDegree w=0 := List.countP_eq_zero.mpr (fun b hb t => Bool.noConfusion (t.symm.trans (wEven b hb)))
    have hw : ExactOdd 0 (sWord (K := K) w) := dw ▸ exact_word w
    have ra := (frozen_generator_exact mu a hx).1
    simp only [aEven,Bool.false_eq_true,ite_false,Nat.sub_zero] at ra
    have rw' := ih wEven
    rw [sWord_cons,frozen_even_left_product c pa pw xe]
    have l := exact_mul ra hw
    have r := exact_generator_mul a rw'
    simp only [Nat.add_zero] at l
    simp only [aEven,Bool.false_eq_true,ite_false,Nat.zero_add] at r
    exact exact_add l r

private theorem frozen_even_coefficient_exact (mu : I → K) {q : Nat} {r x : S K m n}
    (hr : ExactOdd 0 r) (hx : ExactOdd q x) (xe : Homogeneous false x) :
    ExactOdd q (frozen (diagonalOffset mu) r x) := by
  let c := diagonalOffset mu
  obtain ⟨xs,P,rfl⟩ := hr
  induction xs with
  | nil =>
    change ExactOdd q (frozen c (coeff (0 : K)) x)
    rw [frozen_coeff_left]
    exact exact_zero _
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    have count : a.2.val.countP rootParity=0 := P a (by simp)
    have all (b : Root m n) (hb : b∈a.2.val) : rootParity b=false := by
      have not := List.countP_eq_zero.mp count b hb
      cases h : rootParity b
      · rfl
      · exact False.elim (not h)
    have head := frozen_even_word_exact mu hx xe a.2.val all
    have tail := ih (fun t ht => P t (by simp [ht]))
    change ExactOdd q (frozen c ((coeff a.1 : S K m n)*W+V) x)
    rw [frozen_add_left,frozen_scale_left]
    exact exact_add (exact_scale a.1 head) tail

/-- On the exact symbol of odd order q, the even coefficient is inert:
its own frozen bracket contributes only to odd order q+2. -/
theorem frozen_weighted_odd_quadratic_symbol (mu : I → K) (a b : Root m n)
    (oa : rootParity a=true) (ob : rootParity b=true) {q : Nat} {r x : S K m n}
    (hr : ExactOdd 0 r) (hx : ExactOdd q x) (xe : Homogeneous false x) :
    oddSymbol q (frozen (diagonalOffset mu) (r*(sGen a*sGen b)) x) =
      r*frozen (diagonalOffset mu) (sGen a*sGen b) x := by
  have ah : Homogeneous true (sGen (K := K) a) := oa ▸ homogeneous_generator a
  have bh : Homogeneous true (sGen (K := K) b) := ob ▸ homogeneous_generator b
  have ab := SymmetricPoissonParity.homogeneous_product true true ah bh
  have s : ExactOdd 1 (sGen (K := K) b) := by
    have rep : sWord (K := K) [b]=sGen b := Semiring.mul_one _
    simpa only [rep,oddDegree,List.countP_cons,ob,ite_true,List.countP_nil,Nat.zero_add]
      using exact_word (K := K) [b]
  have e : ExactOdd 2 ((sGen a*sGen b) : S K m n) := by
    simpa only [oa,ite_true] using exact_generator_mul a s
  rw [frozen_even_left_product _ (exact_zero_odd_is_even hr) ab xe,
    SymmetricOddSymbolDescent.oddSymbol_add]
  have first := exact_mul (frozen_even_coefficient_exact mu hr hx xe) e
  have second := exact_mul hr (frozen_odd_quadratic_exact mu a b oa ob hx)
  rw [Nat.zero_add] at second
  rw [SymmetricOddTranslation.symbol_of_exact q (q+2) first,
    SymmetricOddTranslation.symbol_of_exact q q second,ite_eq_right (by omega),ite_eq_left rfl,
    AddCommMonoid.zero_add]

/-- The order-q action of an even-coefficient odd quadratic can be
computed on the literal Hessenberg slice. -/
theorem hessenberg_frozen_weighted_odd_quadratic (mu : I → K) (a b : Root m n)
    (oa : rootParity a=true) (ob : rootParity b=true) {q : Nat} {r x : S K m n}
    (hr : ExactOdd 0 r) (hx : ExactOdd q x) (xe : Homogeneous false x) :
    affineRestrict upperCut hessenbergPoint
      (oddSymbol q (frozen (diagonalOffset mu) (r*(sGen a*sGen b)) x)) =
      affineRestrict upperCut hessenbergPoint r *
        frozen (diagonalOffset mu) (sGen a*sGen b) (affineRestrict upperCut hessenbergPoint x) := by
  rw [frozen_weighted_odd_quadratic_symbol mu a b oa ob hr hx xe,restrict_mul,
    hessenberg_frozen_odd_quadratic mu a b oa ob]

end HessenbergFrozenPoisson

#print axioms HessenbergFrozenPoisson.bracketConstant_zero_of_not_opposite
#print axioms HessenbergFrozenPoisson.restrict_odd_frozen_generator
#print axioms HessenbergFrozenPoisson.hessenberg_odd_frozen_generator

#print axioms HessenbergFrozenPoisson.frozen_signed_mixed_entry
#print axioms HessenbergFrozenPoisson.frozen_odd_quadratic
#print axioms HessenbergFrozenPoisson.hessenberg_frozen_odd_quadratic

#print axioms HessenbergFrozenPoisson.frozen_generator_exact

#print axioms HessenbergFrozenPoisson.frozen_odd_quadratic_exact
#print axioms HessenbergFrozenPoisson.frozen_weighted_odd_quadratic_symbol
#print axioms HessenbergFrozenPoisson.hessenberg_frozen_weighted_odd_quadratic
