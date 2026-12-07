import SymmetricLeadingKernel
import ClassicalShiftPoisson
import SymmetricAffineRegularity

/-! The coordinates of the leading diagonal multiplier and the Cartan
action on the genuine matrix-unit symmetric presentation. -/
namespace SymmetricKernelWeights

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricOffDiagonalHamiltonian SymmetricLeadingKernel SymmetricHamiltonian
open SymmetricTranslation (Offset shift shift_coeff shift_add shift_mul shift_neg shift_gen
  evenOffset diagonalOffset even_diagonalOffset)
open SuperTensorTrace (summation)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

def diagonalDirection (d : I) : Offset K m n :=
  diagonalOffset (fun i => if i=d then 1 else 0)

def rowSlope (mu : I → K) (i d : I) (w : RootList m n) : K :=
  -((mu i-mu d)⁻¹ * pairWeight i d w)

omit [IsCharP K 0] in
private theorem scale_evenOffset (a : K) (c : Offset K m n) (x : Root m n) :
    evenOffset (fun u => a*c u) x = a*evenOffset c x := by
  cases h : rootParity x <;> simp [evenOffset, h, Semiring.mul_zero]

omit [IsCharP K 0] in
private theorem shift_sub (c : Offset K m n) (x y : S K m n) :
    shift c (x-y) = shift c x - shift c y := by
  simp only [AddCommGroup.sub_eq_add_neg, shift_add, shift_neg]

omit [IsCharP K 0] in
private theorem shift_diag_coordinate (t : K) (d i : I) :
    shift (fun a => t*diagonalDirection (K := K) d a) (diagonalCoordinate i) =
      diagonalCoordinate i + coeff (if i=d then t else 0) := by
  let c : Offset K m n := fun a => t*diagonalDirection d a
  let p := coordinateParity i
  have move (b : Bool) (x : S K m n) : shift c (usigned b x) = usigned b (shift c x) := by
    cases b <;> simp [PBWSupercommutator.signed, shift_neg]
  change shift c (usigned p (sGen (K := K) (i,i))) =
    usigned p (sGen (i,i)) + coeff (if i=d then t else 0)
  rw [move]
  have z : shift c (sGen (K := K) (i,i)) = sGen (i,i) + coeff (evenOffset c (i,i)) := shift_gen _ _
  rw [z]
  unfold c diagonalDirection
  rw [scale_evenOffset, even_diagonalOffset]
  simp only [diagonalOffset, eq_self, ite_true]
  change usigned p (sGen (K := K) (i,i) +
      coeff (t*PBWSpanning.signed p (if i=d then (1 : K) else 0))) = _
  cases p <;> by_cases eq : i=d <;>
    simp [eq, PBWSupercommutator.signed, PBWSpanning.signed, coeff_neg, Ring.mul_neg,
      AddCommGroup.neg_add, AddCommGroup.neg_zero, AddCommGroup.neg_neg, Semiring.mul_one,
      Semiring.mul_zero, AddCommMonoid.add_zero]

omit [IsCharP K 0] in
private theorem shift_row_term (mu : I → K) (i d j : I) (h : i≠d) (t : K)
    (w : RootList m n) :
    shift (fun a => t*diagonalDirection (K := K) d a)
        ((coeff ((mu i-mu j)⁻¹) : S K m n)*pairLead i j w) =
      (coeff ((mu i-mu j)⁻¹) : S K m n)*pairLead i j w +
        (if j=d then coeff (t*rowSlope mu i d w) else 0) := by
  unfold pairLead
  rw [shift_mul, shift_coeff, shift_mul, shift_coeff, shift_sub, shift_diag_coordinate, shift_diag_coordinate]
  simp only [h, ite_false, coeff_zero, AddCommMonoid.add_zero]
  by_cases eq : j=d
  · subst j
    simp only [eq_self, ite_true]
    have s : diagonalCoordinate (K := K) i-(diagonalCoordinate d+coeff t) =
        (diagonalCoordinate i-diagonalCoordinate d) + -(coeff t : S K m n) := by grind
    rw [s]
    simp only [Semiring.left_distrib, Ring.mul_neg, ← Semiring.mul_assoc, ← coeff_mul, rowSlope]
    have cEq : -((((mu i-mu d)⁻¹)*pairWeight i d w)*t) =
        t*(-((mu i-mu d)⁻¹*pairWeight i d w)) := by grind
    rw [← coeff_neg, cEq]
    simp only [Ring.mul_neg, Semiring.mul_assoc]
  · simp only [eq, ite_false, coeff_zero, AddCommMonoid.add_zero]

omit [IsCharP K 0] in
private theorem shift_sum (c : Offset K m n) (xs : List I) (f : I → S K m n) :
    shift c (summation xs f) = summation xs (fun j => shift c (f j)) := by
  induction xs with
  | nil => exact shift_coeff _ (0 : K)
  | cons j xs ih =>
    change shift c (f j+summation xs f) = shift c (f j)+summation xs (fun j => shift c (f j))
    rw [shift_add, ih]

omit [IsCharP K 0] in
private theorem sum_plus (xs : List I) (f g : I → S K m n) :
    summation xs (fun j => f j+g j) = summation xs f+summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i xs ih =>
    change (f i+g i)+summation xs (fun j => f j+g j) =
      (f i+summation xs f)+(g i+summation xs g)
    rw [ih]
    grind

omit [IsCharP K 0] in
private theorem sum_point (xs : List I) (d : I) (v : S K m n)
    (distinct : xs.Nodup) :
    summation xs (fun i => if i=d then v else 0) = if d∈xs then v else 0 := by
  induction xs with
  | nil => simp [summation]
  | cons i xs ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp distinct
    change (if i=d then v else 0)+summation xs (fun j => if j=d then v else 0) =
      if d∈i::xs then v else 0
    rw [ih tail]
    by_cases h : i=d
    · subst i
      simp [avoid, AddCommMonoid.add_zero]
    · simp [h, Ne.symm h, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
/-- Translating the chosen diagonal coordinate reads off precisely the
opposite-root multiplicity difference in one row. -/
theorem leading_row_affine (mu : I → K) (i d : I) (h : i≠d) (w : RootList m n) (t : K) :
    shift (fun a => t*diagonalDirection (K := K) d a) (leadingRow mu i w) =
      leadingRow mu i w + coeff (t*rowSlope mu i d w) := by
  let js := QuadraticShiftSymbols.offDiagonal i
  let f : I → S K m n := fun j => (coeff ((mu i-mu j)⁻¹) : S K m n)*pairLead i j w
  let v : S K m n := coeff (t*rowSlope mu i d w)
  change shift (fun a => t*diagonalDirection (K := K) d a) (summation js f) =
    summation js f+v
  rw [shift_sum]
  have terms : (fun j => shift (fun a => t*diagonalDirection (K := K) d a) (f j)) =
      (fun j => f j+(if j=d then v else 0)) := funext (fun j => shift_row_term mu i d j h t w)
  rw [terms, sum_plus, sum_point]
  · have mem : d ∈ js := List.mem_filter.mpr ⟨List.mem_finRange d, decide_eq_true (Ne.symm h)⟩
    rw [ite_eq_left mem]
  · exact List.filter_sublist.nodup (List.nodup_finRange _)

theorem row_slope_ne_zero (mu : I → K) (simple : Function.Injective mu)
    (i j : I) (h : i≠j) (w : RootList m n) (counts : w.count (i,j) ≠ w.count (j,i)) :
    rowSlope mu i j w ≠ 0 := by
  have denom : mu i-mu j≠0 := fun z => h (simple (AddCommGroup.sub_eq_zero_iff.mp z))
  have inv : (mu i-mu j)⁻¹≠0 := by
    intro hz
    have e := Field.mul_inv_cancel denom
    rw [hz, Semiring.mul_zero] at e
    exact Field.zero_ne_one e
  have cast : pairWeight (K := K) i j w ≠ 0 := by
    intro hz
    have eq := AddCommGroup.sub_eq_zero_iff.mp hz
    have eq := (IsCharP.natCast_ext_iff (α := K) (p := 0)).mp eq
    exact counts (by simpa only [Nat.mod_zero] using eq.symm)
  intro z
  have hz := congrArg (fun x : K => -x) z
  simp only [rowSlope, AddCommGroup.neg_neg, AddCommGroup.neg_zero] at hz
  exact ((Field.of_mul_eq_zero hz).resolve_left inv) |> cast

private abbrev cartan (d : I) (x : S K m n) : S K m n := SymmetricCartan.cartan d x

private theorem poisson_diagonal (i : I) (x : S K m n) :
    SymmetricPoissonPencil.poisson (sGen (i,i)) x = cartan i x :=
  (SymmetricPoissonPencil.poisson_generator_left (i,i) x).trans
    (hamiltonian_diagonal_eq_cartan i x)

theorem shifted_cartan_commute (mu : I → K) (simple : Function.Injective mu) (i d : I)
    (x : S K m n) :
    shiftedHamiltonian mu i (cartan d x) = cartan d (shiftedHamiltonian mu i x) := by
  open SymmetricPoissonPencil in
  open SymmetricPoissonLaws in
  have pg := TraceMomentsAssembly.quadratic_generated mu simple i
  have pd := TraceMomentsAssembly.diagonal_generated mu simple d
  have z := (ClassicalShiftPoisson.generated_poisson_commute mu pg pd).1
  have jac := poisson_super_jacobi false false x
    (ClassicalShiftPoisson.classical_generated_even mu pg)
    (ClassicalShiftPoisson.classical_generated_even mu pd)
  rw [z] at jac
  have q : poisson (0 : S K m n) x = 0 := poisson_coeff_left 0 x
  rw [q] at jac
  change poisson (QuadraticShiftSymbols.G mu i) (poisson (sGen (d,d)) x) =
    0 + poisson (sGen (d,d)) (poisson (QuadraticShiftSymbols.G mu i) x) at jac
  rw [AddCommMonoid.zero_add, poisson_diagonal, poisson_diagonal,
    QuadraticPoissonComparison.poisson_G, QuadraticPoissonComparison.poisson_G] at jac
  exact jac

def cartanWord (d : I) (w : RootList m n) : K :=
  (w.map (SymmetricCartan.diagonalWeight d)).sum

def weightTerms (d : I) (xs : List (K × RootWord m n)) : List (K × RootWord m n) :=
  xs.map (fun x => (x.1*cartanWord d x.2.val,x.2))

omit [IsCharP K 0] in
theorem cartan_combination (d : I) (xs : List (K × RootWord m n)) :
    cartan d (combination false xs) = combination false (weightTerms d xs) := by
  induction xs with
  | nil => exact SymmetricCartan.weighted_scalar _ (0 : K)
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    let V' : S K m n := combination false (weightTerms d xs)
    change SymmetricCartan.weightedDerivation (SymmetricCartan.diagonalWeight d)
      ((coeff a.1 : S K m n)*W+V) =
      (coeff (a.1*cartanWord d a.2.val) : S K m n)*W+V'
    have hW : SymmetricCartan.weightedDerivation (SymmetricCartan.diagonalWeight d) W =
        (coeff (cartanWord d a.2.val) : S K m n)*W := SymmetricCartan.weighted_word _ _
    rw [SymmetricCartan.weighted_add, SymmetricCartan.weighted_leibniz,
      SymmetricCartan.weighted_scalar, Semiring.zero_mul, AddCommMonoid.zero_add, hW,
      ← Semiring.mul_assoc, ← coeff_mul]
    change SymmetricCartan.weightedDerivation (SymmetricCartan.diagonalWeight d) V = V' at ih
    rw [ih]

omit [IsCharP K 0] in
private theorem cartanWord_counts (d : I) (w : RootList m n) :
    cartanWord (K := K) d w =
      (w.countP (fun x => x.1 == d) : K) - (w.countP (fun x => x.2 == d) : K) := by
  induction w with
  | nil => simp [cartanWord, Semiring.natCast_zero, AddCommGroup.sub_self]
  | cons a w ih =>
    simp only [cartanWord, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases left : a.1=d <;> by_cases right : a.2=d <;>
      simp [SymmetricCartan.diagonalWeight, left, right, Ne.symm,
        Semiring.natCast_succ] <;> grind

omit [IsCharP K 0] in
theorem cartanWord_of_paired (d : I) (w : RootList m n)
    (paired : ∀ i j : I, w.count (i,j) = w.count (j,i)) : cartanWord (K := K) d w = 0 := by
  have h0 := ClassicalCentralizer.cartan_weight_eq_zero_of_paired w paired d
  change ((w.countP (fun x => x.1 == d) : Nat) : Int) -
    ((w.countP (fun x => x.2 == d) : Nat) : Int) = 0 at h0
  have h : (w.countP fun x => x.1 == d) = (w.countP fun x => x.2 == d) := by omega
  rw [cartanWord_counts, h, AddCommGroup.sub_self]


/-- Every nonzero coefficient at the lowest off-diagonal degree of the
true common Hamiltonian kernel has matching opposite-root multiplicities. -/
theorem lowest_word_paired (mu : I → K) (simple : Function.Injective mu)
    (xs : List (K × RootWord m n)) (distinct : (xs.map Prod.snd).Nodup)
    {t : K × RootWord m n} (mem : t ∈ xs) (nz : t.1≠0)
    (minDegree : ∀ u ∈ xs, u.1≠0 → degree t.2.val≤degree u.2.val)
    (kernel : ShiftCentralizerAssembly.ClassicalKernel mu (combination false xs)) :
    ∀ i j : I, t.2.val.count (i,j) = t.2.val.count (j,i) := by
  intro i j
  by_cases same : i=j
  · subst j
    rfl
  · apply Classical.byContradiction
    intro diff
    have ann := leading_row_annihilates_sector mu i xs minDegree (kernel i)
    have slope := row_slope_ne_zero mu simple i j same t.2.val diff
    have impossible := SymmetricAffineRegularity.regular_of_affine_shift
      (leadingRow mu i t.2.val) (rowSlope mu i j t.2.val) slope (diagonalDirection j)
      (leading_row_affine mu i j same t.2.val) ann
    exact sector_projection_nonzero xs distinct mem nz impossible

omit [IsCharP K 0] in
private theorem combination_zero_of_coefficients (xs : List (K × RootWord m n))
    (h : ∀ t ∈ xs, t.1=0) : combination false xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change (coeff a.1 : S K m n)*W+V=0
    have z : V=0 := ih (fun t ht => h t (by simp [ht]))
    rw [h a (by simp), coeff_zero, Semiring.zero_mul, AddCommMonoid.zero_add, z]

omit [IsCharP K 0] in
private theorem minimal_nonzero (xs : List (K × RootWord m n)) (haveOne : ∃ t ∈ xs, t.1≠0) :
    ∃ t ∈ xs, t.1≠0 ∧ ∀ u ∈ xs, u.1≠0 → degree t.2.val≤degree u.2.val := by
  induction xs with
  | nil => simp at haveOne
  | cons a xs ih =>
    by_cases tail : ∃ t ∈ xs, t.1≠0
    · obtain ⟨t,mt,nt,minT⟩ := ih tail
      by_cases useHead : a.1≠0 ∧ degree a.2.val≤degree t.2.val
      · refine ⟨a, by simp, useHead.1, ?_⟩
        intro u mu nu
        rcases List.mem_cons.mp mu with rfl | inner
        · exact Nat.le_refl _
        · exact Nat.le_trans useHead.2 (minT u inner nu)
      · refine ⟨t, by simp [mt], nt, ?_⟩
        intro u mu nu
        rcases List.mem_cons.mp mu with rfl | inner
        · have notLow : ¬degree u.2.val≤degree t.2.val := fun hl => useHead ⟨nu,hl⟩
          omega
        · exact minT u inner nu
    · obtain ⟨t,mt,nt⟩ := haveOne
      rcases List.mem_cons.mp mt with rfl | inner
      · refine ⟨t, by simp, nt, ?_⟩
        intro u mu nu
        rcases List.mem_cons.mp mu with rfl | inner
        · exact Nat.le_refl _
        · exact False.elim (tail ⟨u,inner,nu⟩)
      · exact False.elim (tail ⟨t,inner,nt⟩)

/-- The genuine common Poisson centralizer of the quadratic shifts has
zero weight for every diagonal generator. -/
theorem classical_kernel_cartan_zero (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (kernel : ShiftCentralizerAssembly.ClassicalKernel mu x) (d : I) :
    SymmetricCartan.cartan d x = 0 := by
  obtain ⟨xs,distinct,expansion⟩ := PBWBasisCoordinates.finite_combination false x
  let ys := weightTerms d xs
  have weights : combination false ys = cartan d x := by
    have w := cartan_combination (K := K) d xs
    rw [expansion] at w
    exact w.symm
  have key : ShiftCentralizerAssembly.ClassicalKernel mu (combination false ys) := by
    intro i
    have z : cartan d (0 : S K m n) = 0 := SymmetricCartan.weighted_scalar _ (0 : K)
    rw [weights, shifted_cartan_commute mu simple, kernel i, z]
  have distinct' : (ys.map Prod.snd).Nodup := by
    simpa only [ys, weightTerms, List.map_map, Function.comp_def] using distinct
  apply Classical.byContradiction
  intro nz
  have one : ∃ t ∈ ys, t.1≠0 := by
    apply Classical.byContradiction
    intro all
    have hz : combination false ys = 0 := combination_zero_of_coefficients ys (fun t ht => by
      apply Classical.byContradiction
      intro contra
      exact all ⟨t,ht,contra⟩)
    exact nz (weights.symm.trans hz)
  obtain ⟨t,mt,nt,minT⟩ := minimal_nonzero ys one
  have paired := lowest_word_paired mu simple ys distinct' mt nt minT key
  have wt := cartanWord_of_paired (K := K) d t.2.val paired
  obtain ⟨u,_,e⟩ := List.mem_map.mp mt
  have e₁ : u.1*cartanWord d u.2.val=t.1 := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  change u.2=t.2 at e₂
  rw [e₂, wt, Semiring.mul_zero] at e₁
  exact nt e₁.symm

end SymmetricKernelWeights

#print axioms SymmetricKernelWeights.leading_row_affine
#print axioms SymmetricKernelWeights.shifted_cartan_commute

#print axioms SymmetricKernelWeights.lowest_word_paired
#print axioms SymmetricKernelWeights.classical_kernel_cartan_zero
