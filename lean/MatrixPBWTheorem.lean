import EnvelopingPBWBasis
import SymmetricHomogeneousPieces

/-! PBW for the concrete presentations of gl(m|n) in characteristic
zero. This module combines the basis theorem with the maps from each
filtration quotient to the symmetric superalgebra and the product law. -/
namespace MatrixPBWTheorem

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open PBWBasisCoordinates PBWGradedPieces PBWGradedComparison
open SymmetricHomogeneousPieces

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

theorem independent (q : Bool) : Independent (K := K) (m := m) (n := n) q := by
  cases q
  · exact symmetric_independent
  · exact EnvelopingPBWBasis.ordered_words_independent

/-- Each element has an expansion with distinct ordered words, and its
coefficients are unique among all finite expansions. -/
theorem ordered_basis (q : Bool) (x : MatAlgebra K m n q) :
    ∃ xs : List (K × RootWord m n), (xs.map Prod.snd).Nodup ∧ combination q xs = x ∧
      ∀ ys, (combination q ys = x ↔ ∀ w, sumAt ys w = sumAt xs w) := by
  refine ⟨representative q x, representative_distinct q x, representative_combination q x, ?_⟩
  intro ys
  conv => lhs; rhs; rw [← representative_combination q x]
  exact combination_eq_iff_sumAt q (independent q) ys (representative q x)

theorem symbol_agreement : Agreement (K := K) (m := m) (n := n) :=
  agreement_of_independent EnvelopingPBWBasis.ordered_words_independent symmetric_independent

/-- The degree-d part of the PBW isomorphism, with target in S. -/
noncomputable def gradedSymbol (d : Nat)
    (x : Piece (K := K) (m := m) (n := n) true d) : Symmetric K m n :=
  value d (pieceMap d x)

theorem gradedSymbol_injective (d : Nat) :
    Function.Injective (gradedSymbol (K := K) (m := m) (n := n) d) :=
  fun _ _ h => (pieceMap_bijective symbol_agreement d).1 (value_injective d h)

theorem gradedSymbol_range (d : Nat) (s : Symmetric K m n) :
    (∃ x, gradedSymbol d x = s) ↔ Homogeneous d s := by
  rw [← value_range]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨pieceMap d x, h⟩
  · rintro ⟨y, h⟩
    obtain ⟨x, hx⟩ := (pieceMap_bijective symbol_agreement d).2 y
    exact ⟨x, (congrArg (value d) hx).trans h⟩

theorem gradedSymbol_top (d : Nat) (xs : List (K × RootWord m n)) (len : Exact d xs) :
    gradedSymbol d (top true d xs len) = combination false xs := by
  unfold gradedSymbol
  rw [(pieceMap_eq_iff symbol_agreement _ _).mpr ⟨xs, len, rfl, rfl⟩]
  exact value_top d xs len

theorem gradedSymbol_zero (d : Nat) :
    gradedSymbol d (zero (K := K) (m := m) (n := n) true d) = 0 := by
  unfold gradedSymbol
  rw [(pieceMap_eq_iff symbol_agreement _ _).mpr (paired_zero d), value_zero]

theorem gradedSymbol_add (d : Nat) (x y : Piece (K := K) (m := m) (n := n) true d) :
    gradedSymbol d (add true d x y) = gradedSymbol d x + gradedSymbol d y := by
  unfold gradedSymbol
  rw [pieceMap_add symbol_agreement, value_add]

theorem gradedSymbol_smul (d : Nat) (c : K) (x : Piece (K := K) (m := m) (n := n) true d) :
    gradedSymbol d (smul true d c x) = coeff c * gradedSymbol d x := by
  unfold gradedSymbol
  rw [pieceMap_smul symbol_agreement, value_smul]

theorem gradedSymbol_mul (d e : Nat) (x : Piece (K := K) (m := m) (n := n) true d)
    (y : Piece (K := K) (m := m) (n := n) true e) :
    gradedSymbol (d+e) (mul true d e x y) = gradedSymbol d x * gradedSymbol e y := by
  unfold gradedSymbol
  rw [pieceMap_mul symbol_agreement, value_mul]

end MatrixPBWTheorem

#print axioms MatrixPBWTheorem.independent
#print axioms MatrixPBWTheorem.ordered_basis
#print axioms MatrixPBWTheorem.gradedSymbol_injective
#print axioms MatrixPBWTheorem.gradedSymbol_range
#print axioms MatrixPBWTheorem.gradedSymbol_top
#print axioms MatrixPBWTheorem.gradedSymbol_zero
#print axioms MatrixPBWTheorem.gradedSymbol_add
#print axioms MatrixPBWTheorem.gradedSymbol_smul
#print axioms MatrixPBWTheorem.gradedSymbol_mul
