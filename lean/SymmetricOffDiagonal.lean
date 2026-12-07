import SymmetricPoissonPencil
import ClassicalCentralizer

/-! The PBW decomposition of the concrete symmetric algebra by the
multiplicities of the off-diagonal matrix units. -/
namespace SymmetricOffDiagonal

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open MatrixPBWSpanning (position position_injective odd_square_zero)
open PBWBasisCoordinates (representative sumAt)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

abbrev RootList (m n : Nat) := List (Root m n)

def offCount (w : RootList m n) (a : Root m n) : Nat :=
  if a.1=a.2 then 0 else w.count a

abbrev degree (w : RootList m n) := ClassicalCentralizer.wordDegree w

theorem degree_nil : degree ([] : RootList m n) = 0 := rfl

theorem degree_cons (a : Root m n) (w : RootList m n) :
    degree (a::w) = ClassicalCentralizer.offDiagonalDegree a + degree w := rfl

theorem degree_append (x y : RootList m n) : degree (x++y) = degree x+degree y := by
  simp [ClassicalCentralizer.wordDegree, List.sum_append]

theorem degree_perm {x y : RootList m n} (p : x.Perm y) : degree x = degree y := by
  induction p with
  | nil => rfl
  | cons a _ h => rw [degree_cons, degree_cons, h]
  | swap a b w =>
    simp only [degree_cons]
    omega
  | trans p q hp hq => exact hp.trans hq

theorem offCount_perm {x y : RootList m n} (p : x.Perm y) : offCount x = offCount y := by
  funext a
  unfold offCount
  rw [p.count_eq a]

theorem offCount_prepend_diagonal (i : Fin (m+n)) (w : RootList m n) :
    offCount ((i,i)::w) = offCount w := by
  funext a
  by_cases h : a.1=a.2
  · simp [offCount, h]
  · have ne : (i,i) ≠ a := by
      intro eq
      apply h
      rw [← eq]
    simp [offCount, h, ne]

omit [IsCharP K 0] in
theorem sWord_cons (a : Root m n) (w : RootList m n) :
    sWord (K := K) (a::w) = sGen a * sWord w := rfl

omit [IsCharP K 0] in
theorem sWord_append (u v : RootList m n) :
    sWord (K := K) (u++v) = sWord u * sWord v :=
  PBWSpanning.wordValue_append _ u v

omit [IsCharP K 0] in
private theorem swap_word (pre post : RootList m n) (a b : Root m n) :
    sWord (K := K) (pre ++ a :: b :: post) =
      PBWSupercommutator.signed (rootParity a && rootParity b)
        (sWord (pre ++ b :: a :: post)) := by
  have rel := defining_relation (symmetricRelations (K := K) m n) a b
  change sGen (K := K) a*sGen b =
    PBWSupercommutator.signed (rootParity a && rootParity b) (sGen b*sGen a) + 0 at rel
  rw [AddCommMonoid.add_zero] at rel
  simp only [sWord_append, sWord_cons]
  simp only [← Semiring.mul_assoc (sGen (K := K) a) (sGen b),
    ← Semiring.mul_assoc (sGen (K := K) b) (sGen a), rel]
  cases rootParity a && rootParity b <;>
    simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg]

private theorem repeated_odd_word_zero (pre post : RootList m n) (a : Root m n)
    (odd : rootParity a = true) : sWord (K := K) (pre ++ a :: a :: post) = 0 := by
  have sq : sGen (K := K) a*sGen a = 0 := odd_square_zero false a odd
  simp only [sWord_append, sWord_cons, ← Semiring.mul_assoc (sGen (K := K) a) (sGen a),
    sq, Semiring.zero_mul, Semiring.mul_zero]

/-- A nonzero word straightens by a sign and a permutation of the exact
same letters. No other exponent vectors arise in the symmetric algebra. -/
theorem straighten (w : RootList m n) :
    sWord (K := K) w = 0 ∨ ∃ (c : K) (a : RootWord m n),
      a.val.Perm w ∧ sWord w = (coeff c : S K m n)*sWord a.val := by
  let inv := PBWSpanning.inversions (position (m := m) (n := n))
  suffices bound : ∀ i w, inv w = i → sWord (K := K) w = 0 ∨
      ∃ (c : K) (a : RootWord m n), a.val.Perm w ∧ sWord w = (coeff c : S K m n)*sWord a.val by
    exact bound (inv w) w rfl
  intro i
  induction i using Nat.strongRecOn with
  | ind i smaller =>
    intro w hi
    by_cases ordered : PBWSpanning.Ordered position rootParity w
    · exact Or.inr ⟨1, ⟨w, ordered⟩, List.Perm.refl _,
        by rw [coeff_one, Semiring.one_mul]⟩
    · obtain ⟨pre,a,b,post,rfl,obstruction⟩ :=
        PBWSpanning.adjacent_obstruction position rootParity w ordered
      by_cases dec : position b < position a
      · let swapped := pre ++ b :: a :: post
        have less : inv swapped < i := by
          change PBWSpanning.inversions position (pre ++ a :: b :: post) = i at hi
          rw [PBWSpanning.inversions_adjacent position pre post a b dec] at hi
          exact Nat.lt_of_succ_le (Nat.le_of_eq hi)
        let bit := rootParity a && rootParity b
        have step : sWord (K := K) (pre ++ a :: b :: post) =
            PBWSupercommutator.signed bit (sWord swapped) := swap_word pre post a b
        have perm : swapped.Perm (pre ++ a :: b :: post) :=
          (List.Perm.swap a b post).append_left pre
        rcases smaller _ less swapped rfl with z | ⟨c,u,p,value⟩
        · rw [step, z]
          exact Or.inl (by cases bit <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_zero])
        · rw [step, value]
          refine Or.inr ⟨PBWSupercommutator.signed bit c, u, p.trans perm, ?_⟩
          cases bit <;> simp [PBWSupercommutator.signed, coeff_neg, Ring.neg_mul]
      · have na : ¬ position a < position b := fun h => obstruction (Or.inl h)
        have eq : a=b := position_injective (by omega)
        subst b
        have odd : rootParity a = true := by
          cases h : rootParity a
          · exact False.elim (obstruction (Or.inr ⟨rfl,h⟩))
          · rfl
        exact Or.inl (repeated_odd_word_zero pre post a odd)

/-- Coordinate projection onto any specified family of ordered words. -/
noncomputable def project (keep : RootWord m n → Bool) (x : S K m n) : S K m n :=
  combination false ((representative false x).filter (fun a => keep a.2))

theorem project_combination (keep : RootWord m n → Bool) (xs : List (K × RootWord m n)) :
    project keep (combination false xs) = combination false (xs.filter fun a => keep a.2) := by
  apply (PBWBasisCoordinates.combination_eq_iff_sumAt false
    (MatrixPBWTheorem.independent false) _ _).mpr
  intro w
  simp only [PBWBasisCoordinates.sumAt_filter]
  have equality :=
    (PBWBasisCoordinates.combination_eq_iff_sumAt false (MatrixPBWTheorem.independent false) _ _).mp
      (PBWBasisCoordinates.representative_combination false (combination false xs)) w
  rw [equality]

theorem project_add (keep : RootWord m n → Bool) (x y : S K m n) :
    project keep (x+y) = project keep x + project keep y := by
  let xs := representative false x
  let ys := representative false y
  have hx : combination false xs = x := PBWBasisCoordinates.representative_combination _ _
  have hy : combination false ys = y := PBWBasisCoordinates.representative_combination _ _
  rw [← hx, ← hy, ← combination_append, project_combination, project_combination,
    project_combination, List.filter_append, combination_append]

theorem project_scale (keep : RootWord m n → Bool) (c : K) (x : S K m n) :
    project keep ((coeff c : S K m n)*x) = (coeff c : S K m n)*project keep x := by
  let xs := representative false x
  have hx : combination false xs = x := PBWBasisCoordinates.representative_combination _ _
  let X : S K m n := combination false xs
  have hs : (coeff c : S K m n)*X = combination false (xs.map (fun x => (c*x.1,x.2))) :=
    (combination_scale false c xs).symm
  change X=x at hx
  rw [← hx, hs]
  dsimp only [X]
  rw [project_combination, project_combination]
  have filt (xs : List (K × RootWord m n)) :
      (xs.map (fun x => (c*x.1,x.2))).filter (fun a => keep a.2) =
        (xs.filter (fun a => keep a.2)).map (fun x => (c*x.1,x.2)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases ha : keep a.2 <;> simp [ha, ih]
  rw [filt]
  exact combination_scale false c _

theorem project_zero (keep : RootWord m n → Bool) :
    project keep (0 : S K m n) = 0 :=
  project_combination keep ([] : List (K × RootWord m n))

theorem project_word (keep : RootWord m n → Bool) (P : RootList m n → Bool)
    (compatible : ∀ a : RootWord m n, keep a = P a.val)
    (perm : ∀ a b, List.Perm a b → P a = P b) (w : RootList m n) :
    project keep (sWord (K := K) w) = if P w then sWord w else 0 := by
  rcases straighten (K := K) w with zero | ⟨c,u,hperm,value⟩
  · rw [zero, project_zero]
    cases P w <;> rfl
  · have eq : (combination false [(c,u)] : S K m n) = (coeff c : S K m n)*sWord u.val := by
      simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        AddCommMonoid.add_zero, sWord]
    rw [value, ← eq, project_combination]
    rw [List.filter_cons, compatible u, perm u.val w hperm]
    cases P w <;> rfl

end SymmetricOffDiagonal

#print axioms SymmetricOffDiagonal.straighten
#print axioms SymmetricOffDiagonal.project_word
