import SymmetricKernelOddBalance
import OddFiltration
import PolynomialEquality

/-! Concrete symbol removal in the finite odd filtration of the symmetric
superalgebra. The geometric inputs needed for the reverse inclusion
are stated as detection and lifting on an exact odd layer. -/
namespace SymmetricOddSymbolDescent

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricKernelOddBalance SymmetricLeadingKernel OddFiltration
open ShiftCentralizerAssembly QuasiderivativeShiftAlgebra

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

def oddDegree (w : RootList m n) : Nat := w.countP rootParity

noncomputable def oddSymbol (k : Nat) (x : S K m n) : S K m n :=
  project (fun w => oddDegree w.val == k) x

theorem oddSymbol_add (k : Nat) (x y : S K m n) :
    oddSymbol k (x+y) = oddSymbol k x+oddSymbol k y := project_add _ x y

theorem oddSymbol_zero (k : Nat) : oddSymbol k (0 : S K m n) = 0 := project_zero _

theorem oddSymbol_sub (k : Nat) (x y : S K m n) :
    oddSymbol k (x-y) = oddSymbol k x-oddSymbol k y := by
  have neg := project_scale (fun w : RootWord m n => oddDegree w.val == k) (-1 : K) y
  have neg : oddSymbol k (-y) = -oddSymbol k y := by
    unfold oddSymbol
    simpa only [coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] using neg
  simp only [AddCommGroup.sub_eq_add_neg, oddSymbol_add, neg]

/-- The actual odd ideal powers are exactly spans of ordered words
having at least the indicated number of odd letters. -/
theorem oddSpan_support (k : Nat) (x : S K m n) :
    OddSpan k x ↔ ∃ xs : List (K × RootWord m n),
      (∀ a ∈ xs, k ≤ oddDegree a.2.val) ∧ combination false xs=x := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨[],by simp,rfl⟩
    | word w hw =>
      rcases straighten (K := K) w with zero | ⟨c,u,perm,e⟩
      · exact ⟨[],by simp,zero.symm⟩
      · refine ⟨[(c,u)],?_,?_⟩
        · intro a ha
          simp only [List.mem_singleton] at ha
          subst a
          change k ≤ u.val.countP rootParity
          rw [perm.countP_eq]
          exact hw
        · change (coeff c : S K m n)*sWord u.val + 0 = sWord w
          rw [AddCommMonoid.add_zero]
          exact e.symm
    | add h₁ h₂ ih₁ ih₂ =>
      obtain ⟨xs,Px,ex⟩ := ih₁
      obtain ⟨ys,Py,ey⟩ := ih₂
      refine ⟨xs++ys,fun t ht => (List.mem_append.mp ht).elim (Px t) (Py t),?_⟩
      rw [combination_append, ex, ey]
    | neg h ih =>
      obtain ⟨xs,P,e⟩ := ih
      refine ⟨xs.map (fun t => (-t.1,t.2)), ?_, ?_⟩
      · intro w hw
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
        exact P u hu
      · rw [combination_neg,e]
    | scalar c h ih =>
      obtain ⟨xs,P,e⟩ := ih
      refine ⟨xs.map (fun t => (c*t.1,t.2)), ?_, ?_⟩
      · intro w hw
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
        exact P u hu
      · rw [combination_scale,e]
  · rintro ⟨xs,P,rfl⟩
    induction xs with
    | nil => exact .zero
    | cons a xs ih =>
      exact .add (.scalar a.1 (.word a.2.val (P a (by simp)))) (ih (fun t ht => P t (by simp [ht])))

omit [IsCharP K 0] in
private theorem combination_split (f : RootWord m n → Bool) (xs : List (K × RootWord m n)) :
    combination false xs = combination false (xs.filter fun a => f a.2) +
      combination false (xs.filter fun a => !(f a.2)) := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a xs ih =>
    cases h : f a.2 <;>
      simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false,combination,List.map_cons,List.sum_cons] at ih ⊢
    · rw [ih]
      grind
    · rw [ih, AddCommMonoid.add_assoc]

/-- Once an exact odd symbol vanishes, the element belongs to the
next actual odd ideal power. -/
theorem oddSpan_next (k : Nat) {x : S K m n} (hx : OddSpan k x)
    (zero : oddSymbol k x=0) : OddSpan (k+1) x := by
  obtain ⟨xs,P,value⟩ := (oddSpan_support k x).mp hx
  let keep : RootWord m n → Bool := fun a => oddDegree a.val == k
  let high := xs.filter (fun a => !(keep a.2))
  have s := combination_split keep xs
  have z : combination false (xs.filter fun a => keep a.2)=0 := by
    rw [← value] at zero
    unfold oddSymbol at zero
    rwa [project_combination] at zero
  rw [z, AddCommMonoid.zero_add] at s
  apply (oddSpan_support (k+1) x).mpr
  refine ⟨high, ?_, s.symm.trans value⟩
  intro t ht
  obtain ⟨old, ne⟩ := List.mem_filter.mp ht
  have le := P t old
  have neq : oddDegree t.2.val≠k := by
    intro eq
    change (!(oddDegree t.2.val == k)) = true at ne
    rw [eq] at ne
    simp at ne
  omega

private theorem parity_count_iff (w : RootList m n) :
    PBWSupercommutator.wordParity w = true ↔ oddDegree w % 2 = 1 := by
  induction w with
  | nil => simp [PBWSupercommutator.wordParity, PBWDeletion.wordParity, oddDegree]
  | cons a w ih =>
    change xor (rootParity a) (PBWSupercommutator.wordParity w) = true ↔ _
    cases h₁ : rootParity a <;> cases hw : PBWSupercommutator.wordParity w <;>
      simp [oddDegree, h₁, hw] at ih ⊢ <;> omega

/-- An even element has no PBW terms in an odd-numbered odd layer. -/
theorem oddSymbol_of_even_zero (k : Nat) (odd : k%2=1) {x : S K m n}
    (even : SymmetricPoissonLaws.Homogeneous false x) : oddSymbol k x=0 := by
  obtain ⟨xs,rfl,parity⟩ := even
  unfold oddSymbol
  rw [project_combination]
  have z : xs.filter (fun a => oddDegree a.2.val == k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨h,eq⟩ := List.mem_filter.mp ht
    have e : oddDegree t.2.val = k := beq_iff_eq.mp eq
    have wordOdd := (parity_count_iff t.2.val).mpr (e.symm ▸ odd)
    rw [parity t h] at wordOdd
    exact Bool.noConfusion wordOdd
  rw [z]
  rfl

omit [IsCharP K 0] in
private theorem generated_zero (mu : I → K) (d : Nat) :
    ClassicalGenerated mu d (0 : S K m n) := by
  have h := ClassicalGenerated.mul (.scalar (mu := mu) (0 : K))
    (.differentiate (mu := mu) d 0)
  rw [Nat.zero_add] at h
  change ClassicalGenerated mu d ((coeff (0 : K) : S K m n)*classicalIterate mu d 0) at h
  rwa [coeff_zero, Semiring.zero_mul] at h

theorem generated_homogeneous (mu : I → K) (d : Nat) {x : S K m n}
    (hx : ClassicalGenerated mu d x) : SymmetricHomogeneousPieces.Homogeneous d x := by
  obtain ⟨y,hy,_,eq⟩ := lift_classical_generated mu hx
  exact (MatrixPBWTheorem.gradedSymbol_range d x).mp
    ⟨PBWGradedPieces.symbol true d ⟨y,hy⟩,eq⟩

omit [IsCharP K 0] in
private theorem homogeneous_sub (d : Nat) {x y : S K m n}
    (hx : SymmetricHomogeneousPieces.Homogeneous d x)
    (hy : SymmetricHomogeneousPieces.Homogeneous d y) :
    SymmetricHomogeneousPieces.Homogeneous d (x-y) := by
  obtain ⟨xs,Px,ex⟩ := hx
  obtain ⟨ys,Py,ey⟩ := hy
  refine ⟨xs++ys.map (fun t => (-t.1,t.2)), ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact Px t h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact Py u hu
  · rw [combination_append,combination_neg,ex,ey,AddCommGroup.sub_eq_add_neg]

private theorem classical_sub (mu : I → K) {x y : S K m n}
    (hx : ClassicalKernel mu x) (hy : ClassicalKernel mu y) : ClassicalKernel mu (x-y) := by
  intro i
  have h := shifted_scale mu i (-1 : K) y
  have neg : SymmetricHamiltonian.shiftedHamiltonian mu i (-y) =
      -(SymmetricHamiltonian.shiftedHamiltonian mu i y) := by
    simpa only [coeff_neg, coeff_one,Ring.neg_mul,Semiring.one_mul] using h
  simp only [AddCommGroup.sub_eq_add_neg, shifted_add, neg, hx i, hy i,
    AddCommGroup.neg_zero, AddCommMonoid.zero_add]

/-- The concrete homogeneous reverse inclusion reduces to detection and
lifting on the restricted even symbols of the odd filtration. -/
theorem eq_classicalKernel_from_restricted_lifts (mu : I → K) (simple : Function.Injective mu)
    (d : Nat) {A : Type} [AddCommGroup A] (restrict : S K m n → A)
    (sub : ∀ x y, restrict (x-y) = restrict x-restrict y)
    (detect : ∀ k x, k%2=0 → ClassicalKernel mu x →
      SymmetricHomogeneousPieces.Homogeneous d x → OddSpan k x →
      restrict (oddSymbol k x)=0 → oddSymbol k x=0)
    (lift : ∀ k x, k%2=0 → k≤2*m*n → ClassicalKernel mu x →
      SymmetricHomogeneousPieces.Homogeneous d x → OddSpan k x →
      ∃ y, ClassicalGenerated mu d y ∧ OddSpan k y ∧ restrict (oddSymbol k x)=restrict (oddSymbol k y)) :
    ∀ x, (ClassicalKernel mu x ∧ SymmetricHomogeneousPieces.Homogeneous d x) ↔
      ClassicalGenerated mu d x := by
  let C : S K m n → Prop := fun x => ClassicalKernel mu x ∧ SymmetricHomogeneousPieces.Homogeneous d x
  let G := ClassicalGenerated mu d
  have inside (x : S K m n) (hx : G x) : C x :=
    ⟨ClassicalShiftPoisson.inside_classical_kernel mu simple hx,generated_homogeneous mu d hx⟩
  have subtract (x y : S K m n) (hx : C x) (hy : C y) : C (x-y) :=
    ⟨classical_sub mu hx.1 hy.1,homogeneous_sub d hx.2 hy.2⟩
  apply PolynomialEquality.equality_from_nilpotent_filtration G C OddSpan (2*m*n+1)
    (generated_zero mu d) (fun _ _ => ClassicalGenerated.add) inside subtract
    OddFiltration.exhaustive_at_zero
    (fun _ hx => OddFiltration.oddSpan_zero (by omega) hx)
  intro k bound x hc hx
  by_cases even : k%2=0
  · obtain ⟨y,gy,hy,eq⟩ := lift k x even (by omega) hc.1 hc.2 hx
    have cxy := subtract x y hc (inside y gy)
    have hxy : OddSpan k (x-y) := by
      rw [AddCommGroup.sub_eq_add_neg]
      exact .add hx (.neg hy)
    have z : restrict (oddSymbol k (x-y))=0 := by
      rw [oddSymbol_sub, sub, eq, AddCommGroup.sub_self]
    exact ⟨y, gy, oddSpan_next k hxy (detect k (x-y) even cxy.1 cxy.2 hxy z)⟩
  · have odd : k%2=1 := by omega
    refine ⟨0,generated_zero mu d,?_⟩
    rw [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero]
    exact oddSpan_next k hx (oddSymbol_of_even_zero k odd (classical_kernel_even mu simple hc.1))

end SymmetricOddSymbolDescent

#print axioms SymmetricOddSymbolDescent.oddSpan_support
#print axioms SymmetricOddSymbolDescent.oddSpan_next
#print axioms SymmetricOddSymbolDescent.eq_classicalKernel_from_restricted_lifts
