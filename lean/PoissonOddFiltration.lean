import SymmetricOddSymbolDescent
import OddTruncatedAlgebra

/-! The concrete Lie--Poisson bracket is parity preserving. All even
Hamiltonians preserve the odd filtration and act on its actual quotients. -/
namespace PoissonOddFiltration

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricOddSymbolDescent SymmetricPoissonPencil
open SymmetricPoissonLaws SymmetricPoissonParity OddFiltration
open PBWSupercommutator (wordParity)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

omit [IsCharP K 0] in
private theorem sign_add (p : Bool) (x y : S K m n) :
    Signed p (x+y)=Signed p x+Signed p y := by
  cases p <;> simp [Signed, PBWSupercommutator.signed, AddCommGroup.neg_add]

omit [IsCharP K 0] in
private theorem sign_scale (p : Bool) (c : K) (x : S K m n) :
    Signed p ((coeff c : S K m n)*x)=(coeff c : S K m n)*Signed p x := by
  cases p <;> simp [Signed, PBWSupercommutator.signed, Ring.mul_neg]

private theorem homogeneous_add (p : Bool) {x y : S K m n}
    (hx : Homogeneous p x) (hy : Homogeneous p y) : Homogeneous p (x+y) := by
  apply homogeneous_of_twist
  rw [SymmetricHamiltonian.twist_add, twist_homogeneous true p hx, twist_homogeneous true p hy]
  exact (sign_add p x y).symm

private theorem homogeneous_scale (p : Bool) (c : K) {x : S K m n}
    (hx : Homogeneous p x) : Homogeneous p ((coeff c : S K m n)*x) := by
  apply homogeneous_of_twist
  rw [SymmetricHamiltonian.twist_mul, SymmetricHamiltonian.twist_coeff, twist_homogeneous true p hx]
  exact (sign_scale p c x).symm

omit [IsCharP K 0] in
private theorem homogeneous_zero (p : Bool) : Homogeneous p (0 : S K m n) :=
  ⟨[], rfl, by simp⟩

private theorem poisson_nil_left (x : S K m n) : poisson 0 x=0 := poisson_coeff_left 0 x
private theorem poisson_nil_right (x : S K m n) : poisson x 0=0 := poisson_coeff_right 0 x

private theorem poisson_word_parity (w z : RootList m n) :
    Homogeneous (xor (wordParity w) (wordParity z)) (poisson (sWord (K := K) w) (sWord z)) := by
  rw [← symbol_word w, ← symbol_word z]
  have hw := PBWSupercommutator.parity_word (K := K) w
  have hz := PBWSupercommutator.parity_word (K := K) z
  rw [poisson_symbol_lifts _ _ (uWord_span w) (uWord_span z) hw hz]
  apply PoissonShiftCommutation.symbol_homogeneous
  exact PBWSupercommutator.bracket_parity _ _ _ _ hw hz

private theorem poisson_word_right_parity (w : RootList m n) (q : Bool) {y : S K m n}
    (hy : Homogeneous q y) : Homogeneous (xor (wordParity w) q) (poisson (sWord w) y) := by
  obtain ⟨ys,rfl,py⟩ := hy
  induction ys with
  | nil =>
    change Homogeneous (xor (wordParity w) q) (poisson (sWord (K := K) w) 0)
    rw [poisson_nil_right]
    exact homogeneous_zero _
  | cons a ys ih =>
    let W : S K m n := sWord w
    let A : S K m n := sWord a.2.val
    let Y : S K m n := combination false ys
    change Homogeneous (xor (wordParity w) q) (poisson W ((coeff a.1 : S K m n)*A+Y))
    have head : Homogeneous (xor (wordParity w) q) (poisson W A) := by
      have h := poisson_word_parity (K := K) w a.2.val
      rwa [py a (by simp)] at h
    have tail : Homogeneous (xor (wordParity w) q) (poisson W Y) := ih (fun t ht => py t (by simp [ht]))
    rw [poisson_add_right, poisson_scale_right]
    exact homogeneous_add _ (homogeneous_scale _ _ head) tail

theorem poisson_homogeneous (p q : Bool) {x y : S K m n}
    (hx : Homogeneous p x) (hy : Homogeneous q y) : Homogeneous (xor p q) (poisson x y) := by
  obtain ⟨xs,rfl,px⟩ := hx
  induction xs with
  | nil =>
    change Homogeneous (xor p q) (poisson 0 y)
    rw [poisson_nil_left]
    exact homogeneous_zero _
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let X : S K m n := combination false xs
    change Homogeneous (xor p q) (poisson ((coeff a.1 : S K m n)*W+X) y)
    have head : Homogeneous (xor p q) (poisson W y) := by
      have h := poisson_word_right_parity a.2.val q hy
      rwa [px a (by simp)] at h
    have tail : Homogeneous (xor p q) (poisson X y) := ih (fun t ht => px t (by simp [ht]))
    rw [poisson_add_left, poisson_scale_left]
    exact homogeneous_add _ (homogeneous_scale _ _ head) tail

omit [IsCharP K 0] in
private theorem oddSpan_mono {k l : Nat} {x : S K m n} (hx : OddSpan k x) (bound : l ≤ k) :
    OddSpan l x := by
  induction hx with
  | zero => exact .zero
  | word w hw => exact .word w (Nat.le_trans bound hw)
  | add h₁ h₂ ih₁ ih₂ => exact .add ih₁ ih₂
  | neg h ih => exact .neg ih
  | scalar c h ih => exact .scalar c ih

private theorem odd_word_pos (w : RootList m n) (odd : wordParity w=true) : 1≤oddDegree w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases ha : rootParity a
    · have hw : wordParity w=true := by
        simpa [PBWSupercommutator.wordParity, PBWDeletion.wordParity, ha] using odd
      simpa only [oddDegree, List.countP_cons, ha, Bool.false_eq_true, ite_false, Nat.add_zero] using ih hw
    · simp [oddDegree, ha]

private theorem odd_in_span {x : S K m n} (odd : Homogeneous true x) : OddSpan 1 x := by
  obtain ⟨xs,rfl,hx⟩ := odd
  apply (oddSpan_support 1 _).mpr
  exact ⟨xs,fun t ht => odd_word_pos t.2.val (hx t ht),rfl⟩

private theorem poisson_word_odd_span {x : S K m n} (even : Homogeneous false x) (w : RootList m n) :
    OddSpan (oddDegree w) (poisson x (sWord w)) := by
  induction w with
  | nil =>
    change OddSpan 0 (poisson x (coeff (1 : K)))
    rw [poisson_coeff_right]
    exact .zero
  | cons a w ih =>
    let A : S K m n := sGen a
    let W : S K m n := sWord w
    change OddSpan (oddDegree (a::w)) (poisson x (A*W))
    have ha : Homogeneous (rootParity a) A := homogeneous_generator a
    have hW : OddSpan (oddDegree w) W := .word w (Nat.le_refl _)
    rw [poisson_super_leibniz false (rootParity a) W even ha]
    change OddSpan (oddDegree (a::w)) (poisson x A*W + A*poisson x W)
    cases h : rootParity a with
    | false =>
      have degree : oddDegree (a::w)=oddDegree w := by simp [oddDegree,h]
      rw [degree]
      have h₁ := oddSpan_mul (exhaustive_at_zero (poisson x A)) hW
      have h₂ := oddSpan_mul (exhaustive_at_zero A) ih
      rw [Nat.zero_add] at h₁ h₂
      exact .add h₁ h₂
    | true =>
      have degree : oddDegree (a::w)=oddDegree w+1 := by simp [oddDegree,h]
      have hA : OddSpan 1 A := odd_generator_in_ideal a h
      have hP : Homogeneous true (poisson x A) := by
        have hp := poisson_homogeneous false (rootParity a) even ha
        rwa [h] at hp
      have t₁ := oddSpan_mul (odd_in_span hP) hW
      have t₂ := oddSpan_mul hA ih
      rw [degree, Nat.add_comm]
      exact .add t₁ t₂

private theorem poisson_neg_right (x y : S K m n) : poisson x (-y)=-poisson x y := by
  have h := poisson_scale_right (-1 : K) x y
  simpa only [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul] using h

private theorem poisson_sub_right (x y z : S K m n) : poisson x (y-z)=poisson x y-poisson x z := by
  simp only [AddCommGroup.sub_eq_add_neg,poisson_add_right,poisson_neg_right]

/-- Every even Hamiltonian preserves each true odd power, with no
restriction on its polynomial degree. -/
theorem hamiltonian_preserves_oddSpan {x y : S K m n} (even : Homogeneous false x)
    {k : Nat} (hy : OddSpan k y) : OddSpan k (poisson x y) := by
  induction hy with
  | zero => rw [poisson_nil_right]; exact .zero
  | word w bound => exact oddSpan_mono (poisson_word_odd_span even w) bound
  | add h₁ h₂ ih₁ ih₂ => rw [poisson_add_right]; exact .add ih₁ ih₂
  | neg h ih => rw [poisson_neg_right]; exact .neg ih
  | scalar c h ih => rw [poisson_scale_right]; exact .scalar c ih

/-- An even Hamiltonian acts on the concrete quotient of S by the
k-th power of its odd ideal. -/
noncomputable def hamiltonianOnTruncated {x : S K m n} (even : Homogeneous false x) (k : Nat) :
    OddTruncatedAlgebra.Truncated K m n k → OddTruncatedAlgebra.Truncated K m n k :=
  Quotient.lift (fun y => OddTruncatedAlgebra.project (poisson x y)) (by
    intro y z h
    apply (TwoSidedIdealQuotient.mk_eq_mk (OddTruncatedAlgebra.stage k)).mpr
    change OddSpan k (poisson x y-poisson x z)
    rw [← poisson_sub_right]
    exact hamiltonian_preserves_oddSpan even h)

theorem hamiltonianOnTruncated_value {x : S K m n} (even : Homogeneous false x) (k : Nat)
    (y : S K m n) :
    hamiltonianOnTruncated even k (OddTruncatedAlgebra.project y) =
      OddTruncatedAlgebra.project (poisson x y) := rfl

theorem oddSymbol_zero_of_next {k : Nat} {x : S K m n} (hx : OddSpan (k+1) x) :
    oddSymbol k x=0 := by
  obtain ⟨xs,high,rfl⟩ := (oddSpan_support (k+1) x).mp hx
  unfold oddSymbol
  rw [project_combination]
  have z : xs.filter (fun t => oddDegree t.2.val == k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨mem,eq⟩ := List.mem_filter.mp ht
    have bd := high t mem
    have same := beq_iff_eq.mp eq
    omega
  rw [z]
  rfl

/-- The Hamiltonian action on the concrete k-th symbol depends only
on the symbol of the input, rather than its lift. -/
theorem hamiltonian_symbol_well_defined {x y z : S K m n} (even : Homogeneous false x)
    {k : Nat} (hy : OddSpan k y) (hz : OddSpan k z) (same : oddSymbol k y=oddSymbol k z) :
    oddSymbol k (poisson x y)=oddSymbol k (poisson x z) := by
  have diff : OddSpan k (y-z) := by
    rw [AddCommGroup.sub_eq_add_neg]
    exact .add hy (.neg hz)
  have fine : OddSpan (k+1) (y-z) := oddSpan_next k diff (by
    rw [oddSymbol_sub,same,AddCommGroup.sub_self])
  have out := oddSymbol_zero_of_next (hamiltonian_preserves_oddSpan even fine)
  rw [poisson_sub_right,oddSymbol_sub,AddCommGroup.sub_eq_zero_iff] at out
  exact out

end PoissonOddFiltration

#print axioms PoissonOddFiltration.poisson_homogeneous
#print axioms PoissonOddFiltration.hamiltonian_preserves_oddSpan
#print axioms PoissonOddFiltration.hamiltonian_symbol_well_defined
