import SymmetricOffDiagonalHamiltonian
import QuadraticPoissonComparison

/-! The leading operator of the actual weighted quadratic Hamiltonian
on each exact off-diagonal multiplicity sector. -/
namespace SymmetricLeadingKernel

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricOffDiagonalHamiltonian SymmetricHamiltonian
open SuperTensorTrace (summation)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

def leadingRow (mu : I → K) (i : I) (w : RootList m n) : S K m n :=
  summation (QuadraticShiftSymbols.offDiagonal i) (fun j =>
    (coeff ((mu i-mu j)⁻¹) : S K m n)*pairLead i j w)

omit [IsCharP K 0] in
private theorem shifted_as_signed (mu : I → K) (i : I) (x : S K m n) :
    shiftedHamiltonian mu i x =
      summation (QuadraticShiftSymbols.offDiagonal i) (fun j =>
        (coeff ((mu i-mu j)⁻¹) : S K m n)*signedQuadraticHamiltonian i j x) := by
  unfold shiftedHamiltonian weightedQuadraticHamiltonian summation
  change List.sum (List.map _ (QuadraticShiftSymbols.offDiagonal i)) = _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  let p := coordinateParity j
  let c := (mu i-mu j)⁻¹
  let h : S K m n := quadraticHamiltonian i j x
  change (coeff (usigned p c) : S K m n)*h = (coeff c : S K m n)*usigned p h
  cases p <;> simp [PBWSupercommutator.signed, coeff_neg, Ring.neg_mul, Ring.mul_neg]

omit [IsCharP K 0] in
private theorem weighted_remainder (mu : I → K) (i : I) (w : RootList m n)
    (js : List I) (off : ∀ j ∈ js, j ≠ i) :
    High (degree w+1)
      (summation js (fun j => (coeff ((mu i-mu j)⁻¹) : S K m n)*signedQuadraticHamiltonian i j (sWord w)) -
      summation js (fun j => (coeff ((mu i-mu j)⁻¹) : S K m n)*pairLead i j w)*sWord w) := by
  induction js with
  | nil =>
    change High (degree w+1) (0-0*sWord (K := K) w)
    rw [Semiring.zero_mul, AddCommGroup.sub_self]
    exact .zero
  | cons j js ih =>
    let c := (mu i-mu j)⁻¹
    let W : S K m n := sWord w
    let H : S K m n := signedQuadraticHamiltonian i j W
    let L : S K m n := pairLead i j w
    let Hs : S K m n := summation js (fun j =>
      (coeff ((mu i-mu j)⁻¹) : S K m n)*signedQuadraticHamiltonian i j W)
    let Ls : S K m n := summation js (fun j => (coeff ((mu i-mu j)⁻¹) : S K m n)*pairLead i j w)
    have h₁ := High.scale c (paired_word_remainder (K := K) i j (Ne.symm (off j (by simp))) w)
    have h₂ : High (degree w+1) (Hs-Ls*W) := ih (fun a ha => off a (by simp [ha]))
    have eq : ((coeff c : S K m n)*H+Hs)-((coeff c : S K m n)*L+Ls)*W =
        (coeff c : S K m n)*(H-L*W)+(Hs-Ls*W) := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Semiring.left_distrib,
        Semiring.mul_assoc, AddCommGroup.neg_add, Ring.mul_neg]
      grind
    change High (degree w+1) (((coeff c : S K m n)*H+Hs)-((coeff c : S K m n)*L+Ls)*W)
    rw [eq]
    exact .add h₁ h₂

omit [IsCharP K 0] in
/-- The actual weighted quadratic Hamiltonian has the indicated
diagonal linear multiplier on its lowest off-diagonal component. -/
theorem shifted_word_remainder (mu : I → K) (i : I) (w : RootList m n) :
    High (degree w+1) (shiftedHamiltonian mu i (sWord (K := K) w)-leadingRow mu i w*sWord w) := by
  rw [shifted_as_signed]
  apply weighted_remainder
  intro j hj
  exact of_decide_eq_true (List.mem_filter.mp hj).2

noncomputable def sector (a w : RootList m n) : Bool := by
  classical
  exact decide (degree w=degree a ∧ offCount w=offCount a)

theorem sector_true (a w : RootList m n) :
    sector a w = true ↔ degree w=degree a ∧ offCount w=offCount a := by
  unfold sector
  classical
  exact decide_eq_true_iff

theorem sector_perm (a : RootList m n) (w v : RootList m n) (h : w.Perm v) :
    sector a w = sector a v := by
  unfold sector
  rw [degree_perm h, offCount_perm h]

theorem sector_diag (a w : RootList m n) (i : I) :
    sector a ((i,i)::w) = sector a w := by
  have hd : degree ((i,i)::w) = degree w := by
    simp [degree_cons, ClassicalCentralizer.offDiagonalDegree]
  unfold sector
  rw [hd, offCount_prepend_diagonal]

noncomputable def sectorProjection (a : RootList m n) (x : S K m n) : S K m n :=
  project (fun w => sector a w.val) x

private theorem sectorProjection_word (a w : RootList m n) :
    sectorProjection a (sWord (K := K) w) = if sector a w then sWord w else 0 :=
  project_word _ (sector a) (fun _ => rfl) (sector_perm a) w

private theorem project_neg (keep : RootWord m n → Bool) (x : S K m n) :
    project keep (-x) = -project keep x := by
  have h := project_scale keep (-1 : K) x
  simpa only [coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] using h

private theorem project_sub (keep : RootWord m n → Bool) (x y : S K m n) :
    project keep (x-y) = project keep x-project keep y := by
  simp only [AddCommGroup.sub_eq_add_neg, project_add, project_neg]

omit [IsCharP K 0] in
private theorem row_eq_of_offCount (mu : I → K) (i : I) (w a : RootList m n)
    (eq : offCount w=offCount a) : leadingRow mu i w=leadingRow mu i a := by
  unfold leadingRow summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have ne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
  have wf := congrFun eq (i,j)
  have wr := congrFun eq (j,i)
  simp only [offCount, ne, Ne.symm ne, ite_false] at wf wr
  rw [pairLead, pairLead, pairWeight, pairWeight, wf, wr]

private theorem projection_diag_word (a w : RootList m n) (i : I) :
    sectorProjection a (diagonalCoordinate i*sWord (K := K) w) =
      if sector a w then diagonalCoordinate i*sWord w else 0 := by
  have eq : sGen (K := K) (i,i)*sWord w = sWord ((i,i)::w) := rfl
  have pp := sectorProjection_word (K := K) a ((i,i)::w)
  rw [sector_diag, ← eq] at pp
  unfold diagonalCoordinate
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
  · exact pp
  · change sectorProjection a ((-sGen (K := K) (i,i))*sWord w) = _
    rw [Ring.neg_mul]
    change project (fun u => sector a u.val) (-(sGen (K := K) (i,i)*sWord w)) = _
    rw [project_neg]
    change -(sectorProjection a (sGen (K := K) (i,i)*sWord w)) = _
    rw [pp]
    cases sector a w <;> simp [PBWSpanning.signed, sGen, Ring.neg_mul, AddCommGroup.neg_zero]

private theorem projection_pair (a w : RootList m n) (i j : I) :
    sectorProjection a (pairLead (K := K) i j w*sWord w) =
      if sector a w then pairLead i j w*sWord w else 0 := by
  unfold pairLead
  rw [Semiring.mul_assoc, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]
  change project (fun u => sector a u.val)
      ((coeff (pairWeight i j w) : S K m n)*(diagonalCoordinate i*sWord w + -(diagonalCoordinate j*sWord w))) = _
  rw [project_scale, project_add, project_neg]
  change (coeff (pairWeight i j w) : S K m n)*
      (sectorProjection a (diagonalCoordinate i*sWord w) + -(sectorProjection a (diagonalCoordinate j*sWord w))) = _
  rw [projection_diag_word, projection_diag_word]
  cases sector a w <;> simp [AddCommGroup.neg_zero, AddCommMonoid.zero_add, Semiring.mul_zero]

private theorem projection_row_natural (mu : I → K) (i : I) (a w : RootList m n) :
    sectorProjection a (leadingRow mu i w*sWord w) =
      if sector a w then leadingRow mu i w*sWord w else 0 := by
  unfold leadingRow
  generalize QuadraticShiftSymbols.offDiagonal i = js
  induction js with
  | nil =>
    change sectorProjection a (0*sWord (K := K) w) = if sector a w then 0*sWord w else 0
    simp only [Semiring.zero_mul, ite_self]
    exact project_zero _
  | cons j js ih =>
    let c := (mu i-mu j)⁻¹
    let V : S K m n := summation js (fun j =>
      (coeff ((mu i-mu j)⁻¹) : S K m n)*pairLead i j w)
    let A : S K m n := pairLead i j w
    let W : S K m n := sWord w
    change sectorProjection a (((coeff c : S K m n)*A+V)*W) =
      if sector a w then ((coeff c : S K m n)*A+V)*W else 0
    rw [Semiring.right_distrib, Semiring.mul_assoc]
    change project (fun u => sector a u.val) ((coeff c : S K m n)*(A*W)+V*W) = _
    rw [project_add, project_scale]
    change (coeff c : S K m n)*sectorProjection a (A*W)+sectorProjection a (V*W) = _
    have eq1 : sectorProjection a (A*W) = if sector a w then A*W else 0 :=
      projection_pair (K := K) a w i j
    have eq2 : sectorProjection a (V*W) = if sector a w then V*W else 0 := ih
    rw [eq1, eq2]
    cases sector a w <;> simp [Semiring.mul_zero, AddCommMonoid.zero_add]

private theorem projection_row_word (mu : I → K) (i : I) (a w : RootList m n) :
    sectorProjection a (leadingRow mu i w*sWord w) =
      leadingRow mu i a*sectorProjection a (sWord w) := by
  rw [sectorProjection_word, projection_row_natural]
  cases hw : sector a w
  · simp [Semiring.mul_zero]
  · have eq := row_eq_of_offCount mu i w a ((sector_true a w).1 hw).2
    simp only [eq, ite_true]

/-- At the smallest permitted off-diagonal degree, the exact sector
projection of the true Hamiltonian is multiplication by a diagonal
linear form. -/
theorem projection_shifted_word (mu : I → K) (i : I) (a w : RootList m n)
    (bound : degree a ≤ degree w) :
    sectorProjection a (shiftedHamiltonian mu i (sWord (K := K) w)) =
       leadingRow mu i a*sectorProjection a (sWord w) := by
  have zero := (shifted_word_remainder (K := K) mu i w).project_zero (sector a) (sector_perm a)
    (fun z hz => by have h := ((sector_true a z).1 hz).1; omega)
  rw [project_sub, AddCommGroup.sub_eq_zero_iff] at zero
  exact zero.trans (projection_row_word mu i a w)


theorem shifted_add (mu : I → K) (i : I) (x y : S K m n) :
    shiftedHamiltonian mu i (x+y) = shiftedHamiltonian mu i x+shiftedHamiltonian mu i y := by
  simp only [← QuadraticPoissonComparison.poisson_G, SymmetricPoissonPencil.poisson_add_right]

theorem shifted_scale (mu : I → K) (i : I) (c : K) (x : S K m n) :
    shiftedHamiltonian mu i ((coeff c : S K m n)*x) =
      (coeff c : S K m n)*shiftedHamiltonian mu i x := by
  simp only [← QuadraticPoissonComparison.poisson_G, SymmetricPoissonPencil.poisson_scale_right]

theorem shifted_zero (mu : I → K) (i : I) : shiftedHamiltonian mu i (0 : S K m n) = 0 := by
  rw [← QuadraticPoissonComparison.poisson_G]
  exact SymmetricPoissonPencil.poisson_coeff_right 0 _

theorem projection_shifted_combination (mu : I → K) (i : I) (a : RootList m n)
    (xs : List (K × RootWord m n))
    (bound : ∀ t ∈ xs, t.1≠0 → degree a≤degree t.2.val) :
    sectorProjection a (shiftedHamiltonian mu i (combination false xs)) =
      leadingRow mu i a*sectorProjection a (combination false xs) := by
  induction xs with
  | nil =>
    change sectorProjection a (shiftedHamiltonian mu i (0 : S K m n)) = leadingRow mu i a*sectorProjection a 0
    rw [shifted_zero]
    have z : sectorProjection a (0 : S K m n) = 0 := project_zero _
    rw [z, Semiring.mul_zero]
  | cons t xs ih =>
    let W : S K m n := sWord t.2.val
    let V : S K m n := combination false xs
    let P := sectorProjection (K := K) a
    let H := shiftedHamiltonian mu i
    let L := leadingRow mu i a
    have tail : P (H V) = L*P V := ih (fun u hu => bound u (by simp [hu]))
    have head : P ((coeff t.1 : S K m n)*H W) = L*P ((coeff t.1 : S K m n)*W) := by
      by_cases hz : t.1=0
      · change sectorProjection a ((coeff t.1 : S K m n)*H W) =
          L*sectorProjection a ((coeff t.1 : S K m n)*W)
        rw [hz, coeff_zero, Semiring.zero_mul, Semiring.zero_mul]
        have z : sectorProjection a (0 : S K m n) = 0 := project_zero _
        rw [z, Semiring.mul_zero]
      · have hW : P (H W) = L*P W := projection_shifted_word mu i a t.2.val (bound t (by simp) hz)
        unfold P at *
        simp only [sectorProjection, project_scale] at hW ⊢
        rw [hW, ← Semiring.mul_assoc, ← Semiring.mul_assoc, coeff_central _ t.1 L]
    change P (H ((coeff t.1 : S K m n)*W+V)) = L*P ((coeff t.1 : S K m n)*W+V)
    have Hadd : H ((coeff t.1 : S K m n)*W+V) = (coeff t.1 : S K m n)*H W + H V := by
      have ha := shifted_add mu i ((coeff t.1 : S K m n)*W) V
      have hs := shifted_scale mu i t.1 W
      rw [hs] at ha
      exact ha
    rw [Hadd]
    unfold P sectorProjection at *
    rw [project_add, project_add, head, tail, Semiring.left_distrib]

theorem sector_projection_nonzero (xs : List (K × RootWord m n))
    (distinct : (xs.map Prod.snd).Nodup) {t : K × RootWord m n}
    (mem : t ∈ xs) (nz : t.1≠0) :
    sectorProjection t.2.val (combination false xs) ≠ 0 := by
  intro zero
  unfold sectorProjection at zero
  rw [project_combination] at zero
  have sub : ((xs.filter (fun u => sector t.2.val u.2.val)).map Prod.snd).Nodup :=
    (List.filter_sublist.map Prod.snd).nodup distinct
  have mem' : t ∈ xs.filter (fun u => sector t.2.val u.2.val) :=
    List.mem_filter.mpr ⟨mem, (sector_true _ _).mpr ⟨rfl,rfl⟩⟩
  exact nz (MatrixPBWTheorem.independent false _ sub zero t mem')

/-- The lowest sector of a kernel element is killed by each concrete
diagonal linear multiplier. -/
theorem leading_row_annihilates_sector (mu : I → K) (i : I)
    (xs : List (K × RootWord m n)) {t : K × RootWord m n}
    (bound : ∀ u ∈ xs, u.1≠0 → degree t.2.val≤degree u.2.val)
    (kernel : shiftedHamiltonian mu i (combination false xs) = 0) :
    leadingRow mu i t.2.val*sectorProjection t.2.val (combination false xs) = 0 := by
  have e := projection_shifted_combination mu i t.2.val xs bound
  rw [kernel] at e
  exact e.symm.trans (project_zero _)

end SymmetricLeadingKernel

#print axioms SymmetricLeadingKernel.shifted_word_remainder
#print axioms SymmetricLeadingKernel.projection_shifted_word

#print axioms SymmetricLeadingKernel.leading_row_annihilates_sector
