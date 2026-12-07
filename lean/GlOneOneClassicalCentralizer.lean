import GlOneOneCentralizer
import SymmetricPoissonPencil

/-!
The Poisson centralizer of the classical quadratic shift Hamiltonians
for gl(1|1) in the actual symmetric presentation.
-/
namespace GlOneOneClassicalCentralizer
open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open GlOneOne GlOneOneWeights GlOneOneOrderedAction GlOneOneCentralizer
open HamiltonianPBWComparison (σ)
open SymmetricPoissonPencil (poisson poisson_symbol_lifts bracket_span)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K]
abbrev S (K : Type) [Field K] := MatAlgebra K 1 1 false

private theorem congr_binary {A B C : Type} (f : A → B → C) {a a' : A} {b b' : B}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by
  cases ha
  cases hb
  rfl

private theorem b_commutes_gen (g : Root 1 1) :
    b false * unit false g = unit false g * (b false : S K) := by
  have eq := defining_relation (symmetricRelations (K := K) 1 1) (1,1) g
  change b false * unit false g = unit false g * (b false : S K) + 0 at eq
  exact eq.trans (AddCommMonoid.add_zero _)

private theorem b_commutes_word (ls : List (Root 1 1)) :
    b false * wordValue false ls = wordValue false ls * (b false : S K) := by
  induction ls with
  | nil => simp [wordValue,PBWSpanning.wordValue,Semiring.one_mul,Semiring.mul_one]
  | cons g ls ih =>
    change b false * (unit false g * wordValue false ls) =
      (unit false g * wordValue false ls) * (b false : S K)
    rw [← Semiring.mul_assoc,b_commutes_gen,Semiring.mul_assoc,ih,← Semiring.mul_assoc]

private theorem h_shift : ShiftRule (K := K) false (fun _ => 0) := by
  intro t
  have moveA : word (incA t) = (0,0)::word t := rfl
  have moveB : word (incB t) = word t ++ [(1,1)] := by
    unfold word
    simp only [incB,List.replicate_succ',List.append_assoc]
    rfl
  have addB : tagValue (K := K) false (incB t) = b false * tagValue false t := by
    unfold tagValue
    rw [moveB, b_commutes_word]
    have concat : wordValue (K := K) false (word t ++ [(1,1)]) =
        wordValue false (word t) * wordValue false [(1,1)] :=
      PBWSpanning.wordValue_append _ _ _
    rw [concat]
    change wordValue false (word t) * (b false * 1) = _
    rw [Semiring.mul_one]
  have addA : tagValue (K := K) false (incA t) = a false * tagValue false t := by
    unfold tagValue
    rw [moveA]
    rfl
  change ((a false+b false : S K)*tagValue false t) = _
  rw [Semiring.right_distrib, addA, addB,coeff_zero,Semiring.zero_mul,AddCommMonoid.add_zero]

variable [IsCharP K 0]

theorem h_left_regular (x : S K) (ann : h false * x = 0) : x = 0 :=
  h_left_regular_of_shift false (fun _ => 0) h_shift x ann

private abbrev tagBound (t : Tag) : Span true (word t).length (value (K := K) t) :=
  HamiltonianPBWComparison.uWord_span (word t)

private theorem tag_symbol (t : Tag) :
    σ (word t).length (value (K := K) t) (tagBound t) = tagValue false t :=
  HamiltonianPBWComparison.symbol_word (word t)

private abbrev hBound : Span true 1 (h (K := K) true) :=
  .add (HamiltonianPBWComparison.uGen_span (0,0)) (HamiltonianPBWComparison.uGen_span (1,1))

private theorem h_symbol : σ 1 (h (K := K) true) hBound = h false := by
  exact (HamiltonianPBWComparison.symbol_add _ _).trans
    (congr_binary (·+·) (HamiltonianPBWComparison.symbol_generator (0,0))
      (HamiltonianPBWComparison.symbol_generator (1,1)))

private abbrev pairBound : Span true 2 (pair (K := K) true) :=
  span_mul true (HamiltonianPBWComparison.uGen_span (0,1))
    (HamiltonianPBWComparison.uGen_span (1,0))

private theorem pair_symbol : σ 2 (pair (K := K) true) pairBound = pair false := by
  exact (HamiltonianPBWComparison.symbol_mul_at
    (HamiltonianPBWComparison.uGen_span (0,1)) (HamiltonianPBWComparison.uGen_span (1,0))
    rfl pairBound).trans (congr_binary (·*·)
      (HamiltonianPBWComparison.symbol_generator (0,1))
      (HamiltonianPBWComparison.symbol_generator (1,0)))

omit [IsCharP K 0] in
private theorem pair_hom : PBWPoissonBracket.Homogeneous false (pair (K := K) true) := by
  let w : List (Root 1 1) := [(0,1),(1,0)]
  have parity : PBWSupercommutator.wordParity w = false := by decide
  have product : wordValue (K := K) true w = pair true := by
    change xi true * (eta true*1) = pair true
    rw [Semiring.mul_one,pair]
  have hom := PBWSupercommutator.parity_word (K := K) w
  rw [parity, product] at hom
  exact hom

theorem poisson_value (t : Tag) :
    poisson (pair (K := K) false) (tagValue false t) =
      h false * (coeff (vWeight t.2.2.1 t.2.2.2) * tagValue false t) := by
  let d := (word t).length
  let q := PBWSupercommutator.wordParity (word t)
  let c : K := vWeight t.2.2.1 t.2.2.2
  have hom : PBWPoissonBracket.Homogeneous q (value (K := K) t) :=
    PBWSupercommutator.parity_word (word t)
  have scalar_bound : Span true d (coeff c * value t) := .smul ⟨c,rfl⟩ (tagBound t)
  have degree : 1+d = 2+d-1 := by omega
  have rhs_bound : Span true (2+d-1) (h true * (coeff c * value t)) :=
    degree ▸ span_mul true hBound scalar_bound
  calc
    _ = poisson (σ 2 (pair true) pairBound) (σ d (value t) (tagBound t)) :=
      congr_binary poisson pair_symbol.symm (tag_symbol t).symm
    _ = σ (2+d-1) (PBWSupercommutator.bracket false q (pair true) (value t))
          (bracket_span false q pairBound (tagBound t) pair_hom hom) :=
      poisson_symbol_lifts false q pairBound (tagBound t) pair_hom hom
    _ = σ (2+d-1) (h true * (coeff c * value t)) rhs_bound :=
      HamiltonianPBWComparison.symbol_congr _ _ (adjoint_value t)
    _ = (h false * ((coeff c : S K) * tagValue false t) : S K) :=
      (HamiltonianPBWComparison.symbol_mul_at hBound scalar_bound degree rhs_bound).trans
        (congr_binary (fun x y : S K => x*y) h_symbol
          ((HamiltonianPBWComparison.symbol_scale c (tagBound t)).trans
            (congrArg (fun z : S K => (coeff c : S K) * z) (tag_symbol t))))

private theorem poisson_evaluate (xs : List (K × Tag)) :
    poisson (pair (K := K) false) (evalTags false xs) = h false * evalTags false (weighted xs) := by
  induction xs with
  | nil =>
    change poisson (pair (K := K) false) (0 : S K) = h false * 0
    rw [Semiring.mul_zero, ← coeff_zero]
    exact SymmetricPoissonPencil.poisson_coeff_right 0 (pair false)
  | cons t xs ih =>
    change poisson (pair (K := K) false) (coeff t.1 * tagValue false t.2 + evalTags false xs) =
      h false * (coeff (t.1*vWeight t.2.2.2.1 t.2.2.2.2) * tagValue false t.2 +
        evalTags false (weighted xs))
    rw [SymmetricPoissonPencil.poisson_add_right,SymmetricPoissonPencil.poisson_scale_right,
      poisson_value,ih,Semiring.left_distrib,← Semiring.mul_assoc (coeff t.1) (h false),
      coeff_central _ t.1 (h false),Semiring.mul_assoc (h false),
      ← Semiring.mul_assoc (coeff t.1),coeff_mul]

theorem poisson_pair_zero_iff_polynomial_pairs (x : S K) :
    poisson (pair (K := K) false) x = 0 ↔
      ∃ xs : List (K × GlOneOneModule.Tag),
        FilteredFreeness.evaluate false (GlOneOneModule.value false) xs = x :=
  (zero_iff_evenPBW false (poisson (pair false)) poisson_evaluate h_left_regular x).trans
    (evenPBW_iff_polynomial_pairs false x)

abbrev GAt (mu : Fin 2 → K) (i : Fin 2) : S K :=
  QuadraticShiftSymbols.G (m := 1) (n := 1) mu i

omit [IsCharP K 0] in
private theorem G_zero_formula (mu : Fin 2 → K) :
    GAt mu 0 = (coeff ((-(1 : K))/(mu 0-mu 1)) : S K) * pair false := by
  change ((coeff ((-(1 : K))/(mu 0-mu 1)) : S K) * pair false+0 : S K) = _
  exact AddCommMonoid.add_zero _

omit [IsCharP K 0] in
private theorem G_one_formula (mu : Fin 2 → K) :
    GAt mu 1 = (coeff ((1 : K)/(mu 1-mu 0)) : S K) * (-(pair false)) := by
  change ((coeff ((1 : K)/(mu 1-mu 0)) : S K) * (eta false*xi false)+0 : S K) = _
  have rel := defining_relation (symmetricRelations (K := K) 1 1) (1,0) (0,1)
  change eta false*xi false = -(xi false*eta false)+0 at rel
  have reverse : eta false*xi false = -(pair (K := K) false) :=
    rel.trans (AddCommMonoid.add_zero _)
  rw [AddCommMonoid.add_zero,reverse]

theorem poisson_G_zero_iff_polynomial_pairs (mu : Fin 2 → K) (distinct : mu 0 ≠ mu 1) (x : S K) :
    (∀ i : Fin 2, poisson (GAt mu i) x = 0) ↔
      ∃ xs : List (K × GlOneOneModule.Tag),
        FilteredFreeness.evaluate false (GlOneOneModule.value false) xs = x := by
  rw [← poisson_pair_zero_iff_polynomial_pairs]
  constructor
  · intro kernels
    let c : K := (-(1 : K))/(mu 0-mu 1)
    have nonzero : c ≠ 0 :=
      neg_one_div_ne_zero _ (fun h => distinct (AddCommGroup.sub_eq_zero_iff.1 h))
    have eq := kernels 0
    rw [G_zero_formula] at eq
    have linear := SymmetricPoissonPencil.poisson_scale_left c (pair false) x
    let p : S K := poisson (pair false) x
    have zero : (coeff c : S K) * p = 0 := linear.symm.trans eq
    have cancel := congrArg (fun z : S K => (coeff c⁻¹ : S K)*z) zero
    simpa only [← Semiring.mul_assoc,inverse_scalar false c nonzero,Semiring.one_mul,
      Semiring.mul_zero] using cancel
  · intro pair_zero i
    have cases_i : i = 0 ∨ i = 1 := by
      have bound := i.isLt
      have h : i.val = 0 ∨ i.val = 1 := by omega
      exact h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    rcases cases_i with rfl | rfl
    · rw [G_zero_formula,SymmetricPoissonPencil.poisson_scale_left,pair_zero,Semiring.mul_zero]
    · have negative : -(pair (K := K) false) = (coeff (-(1 : K)) : S K) * pair false := by
        rw [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul]
      rw [G_one_formula,negative,SymmetricPoissonPencil.poisson_scale_left,
        SymmetricPoissonPencil.poisson_scale_left,pair_zero,Semiring.mul_zero,Semiring.mul_zero]

end GlOneOneClassicalCentralizer

#print axioms GlOneOneClassicalCentralizer.h_left_regular
#print axioms GlOneOneClassicalCentralizer.poisson_value
#print axioms GlOneOneClassicalCentralizer.poisson_pair_zero_iff_polynomial_pairs
#print axioms GlOneOneClassicalCentralizer.poisson_G_zero_iff_polynomial_pairs
