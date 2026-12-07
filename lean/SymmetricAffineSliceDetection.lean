import SymmetricOddTranslation
import PoissonOddFiltration
import SymmetricKernelCommutativity

/-! The precise transversality condition for detection on an affine
slice of the concrete symmetric matrix algebra. This specializes the
transverse leading-coefficient argument to actual shifted Hamiltonians. -/
namespace SymmetricAffineSliceDetection

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricOddSymbolDescent SymmetricCoordinateDetection
open SymmetricSliceCoordinates SymmetricTransverseDetection SymmetricOddTranslation
open SymmetricPoissonPencil SymmetricPoissonLaws SymmetricPoissonParity PoissonOddFiltration
open ShiftCentralizerAssembly QuasiderivativeShiftAlgebra
open SymmetricTranslation (Offset shift shift_coeff shift_gen shift_add shift_mul shift_compose
  shift_zero shift_inverse)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

def constantPart (x : S K m n) : S K m n := cut (fun _ => true) x

def valueAt (c : Offset K m n) (x : S K m n) : S K m n := constantPart (shift c x)

def affineRestrict (kill : Root m n → Bool) (c : Offset K m n) (x : S K m n) : S K m n :=
  cut kill (shift c x)

omit [IsCharP K 0] in
private theorem cut_neg (kill : Root m n → Bool) (x : S K m n) : cut kill (-x)=-cut kill x := by
  have h := cut_add kill x (-x)
  rw [AddCommGroup.add_neg_cancel] at h
  have z : cut kill (0 : S K m n)=0 := cut_coeff _ (0 : K)
  rw [z] at h
  grind

omit [IsCharP K 0] in
theorem affineRestrict_sub (kill : Root m n → Bool) (c : Offset K m n) (x y : S K m n) :
    affineRestrict kill c (x-y)=affineRestrict kill c x-affineRestrict kill c y := by
  simp only [affineRestrict,AddCommGroup.sub_eq_add_neg,shift_add,SymmetricTranslation.shift_neg,
    cut_add,cut_neg]

omit [IsCharP K 0] in
private theorem span_order_of_nonempty (xs : List (K × RootWord m n))
    (nonempty : ∀ t ∈ xs,t.1≠0 → 0<t.2.val.length) :
    OriginOrder 1 (combination false xs) := by
  induction xs with
  | nil => exact .zero
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change OriginOrder 1 ((coeff a.1 : S K m n)*W+V)
    have hV : OriginOrder 1 V := ih (fun t ht => nonempty t (by simp [ht]))
    by_cases h : a.1=0
    · rw [h,coeff_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
      exact hV
    · exact .add (.scale a.1 (.word a.2.val (nonempty a (by simp) h))) hV

theorem originOrder_of_constant_zero {x : S K m n} (hx : constantPart x=0) :
    OriginOrder 1 x := by
  obtain ⟨xs,distinct,rfl⟩ := PBWBasisCoordinates.finite_combination false x
  apply span_order_of_nonempty
  intro t ht nz
  obtain ⟨a,ma,_⟩ := cut_zero_word_contains (fun _ => true) xs distinct hx ht nz
  exact List.length_pos_iff.mpr (fun z => by simp [z] at ma)

private theorem even_leibniz {h : S K m n} (even : Homogeneous false h) (x y : S K m n) :
    poisson h (x*y)=poisson h x*y+x*poisson h y := by
  obtain ⟨xs,_,value⟩ := PBWBasisCoordinates.finite_combination false x
  let A : S K m n := combination false (parityWords false xs)
  let B : S K m n := combination false (parityWords true xs)
  have he : x=A+B := value.symm.trans (split_parity xs)
  have ha : Homogeneous false A := ⟨_,rfl,fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  have hb : Homogeneous true B := ⟨_,rfl,fun _t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2⟩
  have la := poisson_super_leibniz false false y even ha
  have lb := poisson_super_leibniz false true y even hb
  change poisson h (A*y)=poisson h A*y+A*poisson h y at la
  change poisson h (B*y)=poisson h B*y+B*poisson h y at lb
  rw [he,Semiring.right_distrib,poisson_add_right,la,lb,poisson_add_right,Semiring.right_distrib,
    Semiring.right_distrib]
  grind

/-- The actual Hamiltonian in the affine chart centered at c. -/
noncomputable def chartHamiltonian (c : Offset K m n) (h x : S K m n) : S K m n :=
  shift c (poisson h (shift (fun a => -c a) x))

omit [IsCharP K 0] in
private theorem unshift (c : Offset K m n) (x : S K m n) :
    shift (fun i => -c i) (shift c x)=x := by
  rw [shift_compose]
  simpa only [AddCommGroup.neg_add_cancel] using shift_zero x

theorem chart_derivation (c : Offset K m n) {h : S K m n} (even : Homogeneous false h) :
    Derivation (chartHamiltonian c h) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [chartHamiltonian,shift_add,poisson_add_right]
  · intro x y
    unfold chartHamiltonian
    rw [shift_mul,even_leibniz even,shift_add,shift_mul,shift_mul,shift_inverse,shift_inverse]
  · intro t
    simp only [chartHamiltonian,shift_coeff,poisson_coeff_right]
    exact shift_coeff _ (0 : K)

theorem chart_generator (c : Offset K m n) (h : S K m n) (b : Root m n) :
    chartHamiltonian c h (sGen b)=shift c (poisson h (sGen b)) := by
  unfold chartHamiltonian
  have g : shift (fun a => -c a) (sGen (K := K) b) =
      sGen b + coeff (SymmetricTranslation.evenOffset (fun a => -c a) b) := shift_gen _ _
  rw [g,poisson_add_right,poisson_coeff_right,AddCommMonoid.add_zero]

theorem chart_generator_order (c : Offset K m n) (h : S K m n) (a b : Root m n)
    (even : rootParity a=false)
    (tangent : valueAt c (poisson h (sGen b)) = coeff (if b=a then (1 : K) else 0)) :
    OriginOrder 1 (chartHamiltonian c h (sGen b)-derivative a (sGen b)) := by
  apply originOrder_of_constant_zero
  unfold constantPart
  rw [chart_generator,derivative_gen a b even,AddCommGroup.sub_eq_add_neg,cut_add,cut_neg,cut_coeff]
  change valueAt c (poisson h (sGen b)) + -(coeff (if b=a then (1 : K) else 0) : S K m n)=0
  rw [tangent,AddCommGroup.add_neg_cancel]

private theorem symbol_horizontal (q : Nat) (c : Offset K m n)
    {h x : S K m n} (even : Homogeneous false h) (hx : OddFiltration.OddSpan q x)
    (commute : poisson h x=0) :
    oddSymbol q (chartHamiltonian c h (shift c (oddSymbol q x)))=0 := by
  have sym := hamiltonian_symbol_well_defined even hx (symbol_in_oddSpan q x)
    (symbol_idempotent q x).symm
  rw [commute,oddSymbol_zero] at sym
  unfold chartHamiltonian
  rw [unshift,← shift_symbol,sym.symm]
  exact shift_coeff _ (0 : K)

/-- The concrete geometric hypothesis: at the point c the classical
shift Hamiltonians have all coordinate vectors normal to the slice
in their span. A witness h may be an arbitrary homogeneous polynomial
in the checked trace coefficients. -/
def Transverse (mu : I → K) (kill : Root m n → Bool) (c : Offset K m n) : Prop :=
  ∀ a : Root m n, kill a=true → ∃ d : Nat, ∃ h : S K m n, ClassicalGenerated mu d h ∧
    ∀ b : Root m n, valueAt c (poisson h (sGen b)) = coeff (if b=a then (1 : K) else 0)

/-- At an affine slice with computed transverse Hamiltonian values,
restriction of the actual odd symbols of the quadratic centralizer
is injective in every odd layer. This needs no formal completion. -/
theorem detects_kernel_on_affine_slice (mu : I → K) (simple : Function.Injective mu)
    (kill : Root m n → Bool) (transverseEven : ∀ a, kill a=true → rootParity a=false)
    (c : Offset K m n) (transverse : Transverse mu kill c)
    (q : Nat) {x : S K m n} (kernel : ClassicalKernel mu x) (hx : OddFiltration.OddSpan q x)
    (restricted : affineRestrict kill c (oddSymbol q x)=0) : oddSymbol q x=0 := by
  classical
  let selected (a : Root m n) : S K m n :=
    if e : kill a=true then Classical.choose (Classical.choose_spec (transverse a e)) else 0
  have props (a : Root m n) (e : kill a=true) :
      ∃ d : Nat, ClassicalGenerated mu d (selected a) ∧
      ∀ b : Root m n, valueAt c (poisson (selected a) (sGen b))=coeff (if b=a then (1 : K) else 0) := by
    refine ⟨Classical.choose (transverse a e),?_⟩
    unfold selected
    rw [dite_eq_left e]
    exact Classical.choose_spec (Classical.choose_spec (transverse a e))
  let D := fun a => chartHamiltonian c (selected a)
  have law (a : Root m n) (e : kill a=true) : Derivation (D a) := by
    obtain ⟨_,generated,_⟩ := props a e
    exact chart_derivation c (ClassicalShiftPoisson.classical_generated_even mu generated)
  have order (a : Root m n) (e : kill a=true) (b : Root m n) :
      OriginOrder 1 (D a (sGen b)-derivative a (sGen b)) := by
    obtain ⟨_,_,values⟩ := props a e
    exact chart_generator_order c (selected a) a b (transverseEven a e) (values b)
  let X := shift c (oddSymbol q x)
  have exact' : ExactOdd q X := shift_exact c (exact_of_symbol q x)
  have exactSym : oddSymbol q X=X := by rw [symbol_of_exact q q exact',ite_eq_left rfl]
  have ann (a : Root m n) (e : kill a=true) : oddSymbol q (D a X)=0 := by
    obtain ⟨_,generated,_⟩ := props a e
    have even := ClassicalShiftPoisson.classical_generated_even mu generated
    have ker := ClassicalShiftPoisson.inside_classical_kernel mu simple generated
    have comm := SymmetricKernelCommutativity.classical_kernel_poisson_commutative mu simple ker kernel
    exact symbol_horizontal q c even hx comm
  have xz : X=0 := detects_exact_odd_symbol q kill transverseEven D law order exactSym restricted ann
  have res := congrArg (shift (fun a => -c a)) xz
  change shift (fun a => -c a) (shift c (oddSymbol q x)) = shift (fun a => -c a) 0 at res
  rw [unshift] at res
  exact res.trans (shift_coeff _ (0 : K))

end SymmetricAffineSliceDetection

#print axioms SymmetricAffineSliceDetection.chart_derivation
#print axioms SymmetricAffineSliceDetection.detects_kernel_on_affine_slice
