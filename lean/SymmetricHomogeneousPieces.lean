import PBWGradedComparison

/-!
The filtered quotients of the symmetric presentation are its actual
homogeneous subspaces. Independence of ordered words ensures that
the value of an exact-degree representative is well defined.
-/
namespace SymmetricHomogeneousPieces

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open PBWGradedPieces PBWGradedComparison PBWBasisCoordinates

variable {K : Type} [Field K] {m n : Nat}

abbrev Homogeneous (d : Nat) (s : Symmetric K m n) : Prop :=
  ∃ xs : List (K × RootWord m n), Exact d xs ∧ combination false xs = s

theorem symmetric_independent : Independent (K := K) (m := m) (n := n) false :=
  SymmetricPBWBasis.ordered_words_independent

/-- A combination of words of one degree can belong to the strictly
lower piece only if its value is zero. -/
theorem exact_degree_below_eq_zero (d : Nat) (xs : List (K × RootWord m n))
    (exactDegree : Exact d xs) (lower : Below false d (combination false xs)) :
    combination false xs = 0 := by
  have high := (below_combination_iff_sumAt false symmetric_independent d xs).1 lower
  apply (combination_eq_zero_iff_sumAt false symmetric_independent xs).2
  intro w
  by_cases cutoff : d ≤ w.val.length
  · exact high w cutoff
  · apply sumAt_eq_zero_of_absent
    intro hm
    obtain ⟨t, ht, eq⟩ := List.mem_map.1 hm
    have len := exactDegree t ht
    rw [eq] at len
    exact cutoff (Nat.le_of_eq len.symm)

theorem top_eq_iff_combination_eq (d : Nat) (xs ys : List (K × RootWord m n))
    (hx : Exact d xs) (hy : Exact d ys) :
    top false d xs hx = top false d ys hy ↔ combination false xs = combination false ys := by
  constructor
  · intro eq
    have below : Below false d (combination false xs - combination false ys) :=
      (symbol_eq_iff false d _ _).1 eq
    let diff := xs ++ ys.map (fun x => (-x.1, x.2))
    have length : Exact d diff := by
      intro t ht
      rcases List.mem_append.1 ht with first | second
      · exact hx t first
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 second
        exact hy u hu
    have diffEq : combination false diff = combination false xs - combination false ys := by
      dsimp only [diff]
      rw [combination_append, combination_neg, AddCommGroup.sub_eq_add_neg]
    have diffZero := exact_degree_below_eq_zero d diff length (diffEq.symm ▸ below)
    rw [diffEq] at diffZero
    grind
  · intro eq
    apply congrArg (symbol false d)
    exact Subtype.ext eq

theorem exists_top (d : Nat) (x : Piece (K := K) (m := m) (n := n) false d) :
    ∃ (xs : List (K × RootWord m n)) (hx : Exact d xs), top false d xs hx = x :=
  symbol_represented false d x

noncomputable def value (d : Nat) (x : Piece (K := K) (m := m) (n := n) false d) :
    Symmetric K m n :=
  combination false (Classical.choose (exists_top d x))

theorem value_top (d : Nat) (xs : List (K × RootWord m n)) (hx : Exact d xs) :
    value d (top false d xs hx) = combination false xs := by
  let x := top false d xs hx
  let ys := Classical.choose (exists_top d x)
  obtain ⟨hy, eq⟩ := Classical.choose_spec (exists_top d x)
  change combination false ys = combination false xs
  exact (top_eq_iff_combination_eq d ys xs hy hx).1 eq

theorem value_injective (d : Nat) :
    Function.Injective (value (K := K) (m := m) (n := n) d) := by
  intro x y heq
  obtain ⟨xs, hx, ex⟩ := exists_top d x
  obtain ⟨ys, hy, ey⟩ := exists_top d y
  rw [← ex, ← ey, value_top, value_top] at heq
  rw [← ex, ← ey]
  exact (top_eq_iff_combination_eq d xs ys hx hy).2 heq

theorem value_range (d : Nat) (s : Symmetric K m n) :
    (∃ x : Piece (K := K) (m := m) (n := n) false d, value d x = s) ↔ Homogeneous d s := by
  constructor
  · rintro ⟨x, eq⟩
    obtain ⟨xs, len, rep⟩ := exists_top d x
    exact ⟨xs, len, ((value_top d xs len).symm.trans (congrArg (value d) rep)).trans eq⟩
  · rintro ⟨xs, len, rfl⟩
    exact ⟨top false d xs len, value_top d xs len⟩

theorem value_zero (d : Nat) :
    value (K := K) (m := m) (n := n) d (PBWGradedPieces.zero false d) = 0 :=
  value_top d [] (by simp)

theorem value_add (d : Nat) (x y : Piece (K := K) (m := m) (n := n) false d) :
    value d (add false d x y) = value d x + value d y := by
  obtain ⟨xs, hx, ex⟩ := exists_top d x
  obtain ⟨ys, hy, ey⟩ := exists_top d y
  rw [← ex, ← ey, top_add false d xs ys hx hy, value_top,
    value_top d xs hx, value_top d ys hy, combination_append]
  rfl

theorem value_smul (d : Nat) (c : K) (x : Piece (K := K) (m := m) (n := n) false d) :
    value d (smul false d c x) = coeff c * value d x := by
  obtain ⟨xs, hx, ex⟩ := exists_top d x
  rw [← ex, top_smul false d c xs hx, value_top, value_top, combination_scale]
  rfl

variable [IsCharP K 0]

theorem value_mul (d e : Nat) (x : Piece (K := K) (m := m) (n := n) false d)
    (y : Piece (K := K) (m := m) (n := n) false e) :
    value (d+e) (mul false d e x y) = value d x * value e y := by
  obtain ⟨xs, hx, ex⟩ := exists_top d x
  obtain ⟨ys, hy, ey⟩ := exists_top e y
  obtain ⟨zs, hz, eqSym, _⟩ :=
    PBWGradedMultiplication.combination_mul_straightens_at_top d e xs ys hx hy
  have eqPiece : top false (d+e) zs hz = mul false d e (top false d xs hx) (top false e ys hy) := by
    apply congrArg (symbol false (d+e))
    exact Subtype.ext eqSym
  rw [← ex, ← ey, ← eqPiece, value_top, value_top, value_top]
  exact eqSym

end SymmetricHomogeneousPieces

#print axioms SymmetricHomogeneousPieces.top_eq_iff_combination_eq
#print axioms SymmetricHomogeneousPieces.value_injective
#print axioms SymmetricHomogeneousPieces.value_range
#print axioms SymmetricHomogeneousPieces.value_add
#print axioms SymmetricHomogeneousPieces.value_smul
#print axioms SymmetricHomogeneousPieces.value_mul
