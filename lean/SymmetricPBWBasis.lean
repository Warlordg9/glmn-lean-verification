import MatrixPBWSpanning
import SuperMonomials

/-!
The ordered-supermonomial coefficient model realizes the symmetric
presentation of the matrix Lie superalgebra. This proves independence
of its ordered words, separately from enveloping PBW independence.
-/
namespace SymmetricPBWBasis

open Lean.Grind TensorPresentation
open SuperMonomials (Term SuperPolynomial)

noncomputable section

variable {m n : Nat} {K : Type} [CommRing K]

abbrev rank (m n : Nat) : Nat := (m+n)*(m+n)

def encode (a : Root m n) : Fin (rank m n) :=
  ⟨MatrixPBWSpanning.position a, by
    have first := a.1.isLt
    have second := a.2.isLt
    unfold MatrixPBWSpanning.position rank
    calc
      _ < a.1.val * (m+n) + (m+n) := Nat.add_lt_add_left second _
      _ = (a.1.val + 1)*(m+n) := by simp [Nat.add_mul]
      _ ≤ (m+n)*(m+n) := Nat.mul_le_mul_right _ (by omega)⟩

theorem encode_injective : Function.Injective (encode (m := m) (n := n)) := by
  intro a b h
  exact MatrixPBWSpanning.position_injective (congrArg Fin.val h)

def indexParity (m n : Nat) (i : Fin (rank m n)) : Bool := by
  classical
  exact if h : ∃ a : Root m n, encode a = i then rootParity (Classical.choose h) else false

theorem index_parity_encode (a : Root m n) :
    indexParity m n (encode a) = rootParity a := by
  have h : ∃ b : Root m n, encode b = encode a := ⟨a, rfl⟩
  unfold indexParity
  rw [dite_eq_left h]
  rw [encode_injective (Classical.choose_spec h)]

abbrev ModelAlgebra (K : Type) [CommRing K] (m n : Nat) :=
  SuperPolynomial (r := rank m n) (odd := indexParity m n) (K := K)

def model (K : Type) [CommRing K] (m n : Nat) :
    TensorPresentation.Model (symmetricRelations (K := K) m n) (ModelAlgebra K m n) where
  c := SuperMonomials.scalarPolynomial
  g a := SuperMonomials.generatorPolynomial (encode a)
  map_zero := rfl
  map_one := rfl
  map_add a b := (SuperMonomials.scalar_poly_add a b).symm
  map_neg a := (SuperMonomials.scalar_poly_neg a).symm
  map_mul a b := (SuperMonomials.scalar_poly_mul a b).symm
  central a x := by
    change SuperMonomials.mulPolynomial (SuperMonomials.scalarPolynomial a) x =
      SuperMonomials.mulPolynomial x (SuperMonomials.scalarPolynomial a)
    rw [SuperMonomials.scalar_mul_polynomial, SuperMonomials.polynomial_mul_scalar]
  equations a b := by
    change SuperMonomials.generatorPolynomial (odd := indexParity m n) (encode a) *
      SuperMonomials.generatorPolynomial (K := K) (encode b) =
      (if rootParity a && rootParity b then
        -(SuperMonomials.generatorPolynomial (encode b) * SuperMonomials.generatorPolynomial (encode a))
      else SuperMonomials.generatorPolynomial (encode b) * SuperMonomials.generatorPolynomial (encode a))
        + 0
    rw [Semiring.add_zero]
    simpa only [index_parity_encode] using
      (SuperMonomials.generator_polynomial_relation (odd := indexParity m n) (K := K)
        (encode a) (encode b))

def realize (x : Symmetric K m n) : ModelAlgebra K m n :=
  TensorPresentation.realize _ (model K m n) x

abbrev RootWord (m n : Nat) :=
  {w : List (Root m n) // PBWSpanning.Ordered MatrixPBWSpanning.position rootParity w}

private theorem encoded_ordered (w : RootWord m n) :
    SuperMonomials.orderedWord (indexParity m n) (w.val.map encode) := by
  apply List.pairwise_map.2
  apply w.property.imp
  intro a b h
  rcases h with lt | ⟨same, even⟩
  · exact Or.inl lt
  · exact Or.inr ⟨congrArg encode same, (index_parity_encode a).trans even⟩

def rootPowers (w : RootWord m n) : SuperMonomials.Exponents (rank m n) :=
  SuperMonomials.wordPowers (w.val.map encode)

theorem root_powers_injective : Function.Injective (rootPowers (m := m) (n := n)) := by
  intro a b h
  apply Subtype.ext
  apply (List.map_inj_right (f := encode) (fun _ _ eq => encode_injective eq)).1
  exact SuperMonomials.ordered_words_eq_of_powers (encoded_ordered a) (encoded_ordered b) h

def wordValue (w : List (Root m n)) : Symmetric K m n :=
  PBWSpanning.wordValue (TensorPresentation.gen (S := symmetricRelations (K := K) m n)) w

theorem realize_word (w : List (Root m n)) :
    realize (wordValue (K := K) w) =
      SuperMonomials.wordPolynomial (odd := indexParity m n) (w.map encode) := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    change TensorPresentation.realize _ (model K m n)
      (TensorPresentation.gen a * wordValue rest) =
        SuperMonomials.generatorPolynomial (encode a) *
          SuperMonomials.wordPolynomial (odd := indexParity m n) (rest.map encode)
    rw [TensorPresentation.realize_mul, TensorPresentation.realize_gen]
    change SuperMonomials.generatorPolynomial (encode a) * realize (wordValue rest) = _
    rw [ih]

def term (c : K) (w : RootWord m n) : Term (rank m n) (indexParity m n) K :=
  ⟨c, rootPowers w, SuperMonomials.ordered_word_powers_admissible _ (encoded_ordered w)⟩

def combination (xs : List (K × RootWord m n)) : Symmetric K m n :=
  (xs.map (fun (c, w) => TensorPresentation.coeff c * wordValue w.val)).sum

theorem realize_combination (xs : List (K × RootWord m n)) :
    realize (combination xs) = SuperMonomials.promote
      (xs.map fun (c, w) => some (term c w)) := by
  induction xs with
  | nil => exact SuperMonomials.scalar_zero
  | cons x xs ih =>
    obtain ⟨c, w⟩ := x
    simp only [combination, List.map_cons, List.sum_cons] at ih ⊢
    change TensorPresentation.realize _ (model K m n)
      (TensorPresentation.coeff c * wordValue w.val + _) = _
    rw [TensorPresentation.realize_add, TensorPresentation.realize_mul, TensorPresentation.realize_coeff]
    change SuperMonomials.scalarPolynomial c * realize (wordValue w.val) + realize _ = _
    rw [realize_word, SuperMonomials.ordered_word_polynomial _ (encoded_ordered w), ih]
    change SuperMonomials.addPolynomial
      (SuperMonomials.mulPolynomial (SuperMonomials.scalarPolynomial c)
          (SuperMonomials.promote [some (term 1 w)])) _ = _
    rw [SuperMonomials.scalar_mul_polynomial]
    apply congrArg SuperMonomials.promote
    simp [SuperMonomials.scale, term, Semiring.mul_one]

/-- Linear independence inside the actual generators-and-relations
symmetric superalgebra. Every finite zero combination of distinct
ordered words has all scalar coefficients zero. -/
theorem ordered_words_independent (xs : List (K × RootWord m n))
    (distinct : (xs.map Prod.snd).Nodup) (zero : combination xs = 0) :
    ∀ x ∈ xs, x.1 = 0 := by
  have mapZero := congrArg realize zero
  rw [realize_combination] at mapZero
  change SuperMonomials.promote (xs.map fun (c, w) => some (term c w)) =
    SuperMonomials.scalarPolynomial 0 at mapZero
  rw [SuperMonomials.scalar_zero] at mapZero
  let ts := xs.map fun (c, w) => term c w
  have hz : SuperMonomials.promote (ts.map some) = SuperMonomials.promote [] := by
    simpa only [ts, List.map_map, Function.comp_def] using mapZero
  have hd : (ts.map Term.powers).Nodup := by
    simp only [ts, List.map_map, Function.comp_def, term]
    change (xs.map fun x => rootPowers x.2).Nodup
    have nodup := List.nodup_iff_pairwise_ne.1 distinct
    apply List.nodup_iff_pairwise_ne.2
    exact List.pairwise_map.2 ((List.pairwise_map.1 nodup).imp
      (fun h eq => h (root_powers_injective eq)))
  intro x mem
  have ht : term x.1 x.2 ∈ ts := List.mem_map.2 ⟨x, mem, rfl⟩
  exact SuperMonomials.canonical_monomials_independent ts hd hz _ ht

end
end SymmetricPBWBasis

#print axioms SymmetricPBWBasis.model
#print axioms SymmetricPBWBasis.realize_combination
#print axioms SymmetricPBWBasis.ordered_words_independent
