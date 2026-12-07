import SymmetricKernelWeights

/-! The two mixed blocks occur with equal multiplicity in every
nonzero PBW coefficient of the concrete quadratic kernel. -/
namespace SymmetricKernelOddBalance

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricKernelWeights
open ClassicalCentralizer (parityUp parityDown)
open SuperTensorTrace (summation)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)
private abbrev p (i : I) := coordinateParity i

theorem coefficient_zero_cartan_weight (xs : List (K × RootWord m n))
    (distinct : (xs.map Prod.snd).Nodup) {t : K × RootWord m n}
    (mem : t ∈ xs) (nz : t.1≠0) (d : I)
    (zero : SymmetricCartan.cartan d (combination false xs) = 0) :
    cartanWord (K := K) d t.2.val = 0 := by
  let ys := weightTerms d xs
  have v : combination false ys=0 := (cartan_combination d xs).symm.trans zero
  have distinct' : (ys.map Prod.snd).Nodup := by
    simpa only [ys, weightTerms, List.map_map, Function.comp_def] using distinct
  have mt : (t.1*cartanWord d t.2.val,t.2) ∈ ys := List.mem_map.mpr ⟨t,mem,rfl⟩
  have hz : t.1*cartanWord d t.2.val=0 := MatrixPBWTheorem.independent false ys distinct' v _ mt
  exact (Field.of_mul_eq_zero hz).resolve_left nz

private def oddIndices (m n : Nat) : List (Fin (m+n)) :=
  (List.finRange _).filter coordinateParity

omit [IsCharP K 0] in
private theorem sum_zero (xs : List I) : summation xs (fun _ => (0 : K))=0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 0+summation xs (fun _ => (0 : K))=0
    rw [AddCommMonoid.zero_add, ih]

omit [IsCharP K 0] in
private theorem sum_add (xs : List I) (f g : I → K) :
    summation xs (fun i => f i+g i)=summation xs f+summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i xs ih =>
    change (f i+g i)+summation xs (fun j => f j+g j) =
      (f i+summation xs f)+(g i+summation xs g)
    rw [ih]
    grind

omit [IsCharP K 0] in
private theorem sum_neg (xs : List I) (f : I → K) :
    summation xs (fun i => -f i)=-(summation xs f) := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons i xs ih =>
    change -f i+summation xs (fun j => -f j)=-(f i+summation xs f)
    rw [ih, AddCommGroup.neg_add]

omit [IsCharP K 0] in
private theorem sum_point (xs : List I) (d : I) (distinct : xs.Nodup) :
    summation xs (fun i => if i=d then (1 : K) else 0) = if d∈xs then 1 else 0 := by
  induction xs with
  | nil => simp [summation]
  | cons i xs ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp distinct
    change (if i=d then (1 : K) else 0)+summation xs (fun j => if j=d then 1 else 0) =
      if d∈i::xs then 1 else 0
    rw [ih tail]
    by_cases h : i=d
    · subst i
      simp [avoid, AddCommMonoid.add_zero]
    · simp [h, Ne.symm h, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
private theorem odd_sum_delta (d : I) :
    summation (oddIndices m n) (fun i => if i=d then (1 : K) else 0) =
      if p d then 1 else 0 := by
  have nd : (oddIndices m n).Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  rw [sum_point (K := K) (oddIndices m n) d nd]
  have e : d∈oddIndices m n ↔ p d=true := ⟨fun h => (List.mem_filter.mp h).2,
    fun h => List.mem_filter.mpr ⟨List.mem_finRange d,h⟩⟩
  simp only [e]

omit [IsCharP K 0] in
private theorem block_weight (a : Root m n) :
    summation (oddIndices m n) (fun d => SymmetricCartan.diagonalWeight (K := K) d a) =
      (if p a.1 then 1 else 0)-(if p a.2 then 1 else 0) := by
  unfold SymmetricCartan.diagonalWeight
  simp only [AddCommGroup.sub_eq_add_neg, sum_add, sum_neg, odd_sum_delta]

omit [IsCharP K 0] in
theorem block_word_weight (w : RootList m n) :
    summation (oddIndices m n) (fun d => cartanWord (K := K) d w) =
      (w.countP (parityDown p) : K)-(w.countP (parityUp p) : K) := by
  induction w with
  | nil => simp [cartanWord, sum_zero, Semiring.natCast_zero, AddCommGroup.sub_self]
  | cons a w ih =>
    change summation (oddIndices m n) (fun d => SymmetricCartan.diagonalWeight d a+cartanWord d w) = _
    rw [sum_add, block_weight, ih]
    cases h₁ : p a.1 <;> cases h₂ : p a.2 <;>
      simp [parityDown, parityUp, h₁, h₂, Semiring.natCast_succ] <;> grind

/-- All individual Cartan weights zero force equal numbers of letters
in the two odd rectangular blocks. -/
theorem balanced_of_zero_weight (w : RootList m n)
    (zero : ∀ d : I, cartanWord (K := K) d w=0) :
    w.countP (parityUp p) = w.countP (parityDown p) := by
  have hz := block_word_weight (K := K) w
  simp only [zero, sum_zero] at hz
  have eq := AddCommGroup.sub_eq_zero_iff.mp hz.symm
  have nat := (IsCharP.natCast_ext_iff (α := K) (p := 0)).mp eq
  simpa only [Nat.mod_zero] using nat.symm

private theorem parity_count_iff (w : RootList m n) :
    PBWSupercommutator.wordParity w = true ↔
      (w.countP (parityUp p)+w.countP (parityDown p)) % 2 = 1 := by
  induction w with
  | nil => simp [PBWSupercommutator.wordParity, PBWDeletion.wordParity]
  | cons a w ih =>
    change xor (rootParity a) (PBWSupercommutator.wordParity w) = true ↔ _
    cases h₁ : p a.1 <;> cases h₂ : p a.2 <;> cases hw : PBWSupercommutator.wordParity w <;>
      simp [rootParity, h₁, h₂, parityUp, parityDown, hw] at ih ⊢ <;> omega

theorem parity_of_balanced (w : RootList m n)
    (counts : w.countP (parityUp p) = w.countP (parityDown p)) :
    PBWSupercommutator.wordParity w = false := by
  cases h : PBWSupercommutator.wordParity w with
  | false => rfl
  | true =>
    have val := (parity_count_iff w).mp h
    omega

/-- Every nonzero PBW coefficient of a true quadratic-kernel element
has equal multiplicity from the two odd blocks. -/
theorem kernel_coefficients_balanced (mu : I → K) (simple : Function.Injective mu)
    (xs : List (K × RootWord m n)) (distinct : (xs.map Prod.snd).Nodup)
    (kernel : ShiftCentralizerAssembly.ClassicalKernel mu (combination false xs))
    {t : K × RootWord m n} (mem : t ∈ xs) (nz : t.1≠0) :
    t.2.val.countP (parityUp p) = t.2.val.countP (parityDown p) := by
  apply balanced_of_zero_weight (K := K)
  intro d
  exact coefficient_zero_cartan_weight xs distinct mem nz d
    (classical_kernel_cartan_zero mu simple kernel d)

omit [IsCharP K 0] in
private noncomputable def filterNonzero (xs : List (K × RootWord m n)) : List (K × RootWord m n) := by
  classical
  exact xs.filter fun t => decide (t.1≠0)

omit [IsCharP K 0] in
private theorem filter_nonzero (xs : List (K × RootWord m n)) :
    combination false (filterNonzero xs) = combination false xs := by
  classical
  unfold filterNonzero
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.1=0
    · simp only [List.filter_cons, h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      let V : S K m n := combination false xs
      let F : S K m n := combination false (xs.filter fun t => decide (t.1≠0))
      let A : S K m n := (coeff a.1 : S K m n)*sWord a.2.val
      change F=A+V
      change F=V at ih
      unfold A
      rw [ih, h, coeff_zero, Semiring.zero_mul, AddCommMonoid.zero_add]
    · simp only [List.filter_cons, decide_eq_true h, ite_true]
      let V : S K m n := combination false xs
      let F : S K m n := combination false (xs.filter fun t => decide (t.1≠0))
      let A : S K m n := (coeff a.1 : S K m n)*sWord a.2.val
      change A+F=A+V
      change F=V at ih
      rw [ih]

/-- Every element of the actual quadratic Poisson centralizer is even. -/
theorem classical_kernel_even (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (kernel : ShiftCentralizerAssembly.ClassicalKernel mu x) :
    SymmetricPoissonLaws.Homogeneous false x := by
  classical
  obtain ⟨xs,distinct,value⟩ := PBWBasisCoordinates.finite_combination false x
  have ker : ShiftCentralizerAssembly.ClassicalKernel mu (combination false xs) := value ▸ kernel
  refine ⟨filterNonzero xs, (filter_nonzero xs).trans value, ?_⟩
  intro t ht
  unfold filterNonzero at ht
  obtain ⟨mem, nz⟩ := List.mem_filter.mp ht
  exact parity_of_balanced t.2.val (kernel_coefficients_balanced mu simple xs distinct ker mem
    (of_decide_eq_true nz))

end SymmetricKernelOddBalance

#print axioms SymmetricKernelOddBalance.kernel_coefficients_balanced
#print axioms SymmetricKernelOddBalance.classical_kernel_even
