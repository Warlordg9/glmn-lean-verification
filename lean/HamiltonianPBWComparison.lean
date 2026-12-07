import PBWSupercommutator
import QuadraticShiftSymbols
import SymmetricHamiltonian

/-!
Comparison of actual enveloping commutators and Hamiltonian derivations
through the PBW symbol map.
-/
namespace HamiltonianPBWComparison

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open PBWSupercommutator (bracket wordParity)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations


variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

abbrev U (K : Type) [Field K] (m n : Nat) := Enveloping K m n
abbrev S (K : Type) [Field K] (m n : Nat) := Symmetric K m n

def uGen (a : Root m n) : U K m n := gen a
def sGen (a : Root m n) : S K m n := gen a

def uWord (w : List (Root m n)) : U K m n := wordValue true w
def sWord (w : List (Root m n)) : S K m n := wordValue false w

noncomputable def σ (d : Nat) (x : U K m n) (h : Span true d x) : S K m n :=
  MatrixPBWTheorem.gradedSymbol d (PBWGradedPieces.symbol true d ⟨x, h⟩)

omit [IsCharP K 0] in
theorem symbol_congr {d : Nat} {x y : U K m n}
    (hx : Span true d x) (hy : Span true d y) (same : x = y) :
    σ d x hx = σ d y hy := by
  subst y
  rfl

omit [IsCharP K 0] in
theorem symbol_congr_below {d : Nat} {x y : U K m n}
    (hx : Span true d x) (hy : Span true d y) (same : Below true d (x-y)) :
    σ d x hx = σ d y hy := by
  unfold σ
  apply congrArg (MatrixPBWTheorem.gradedSymbol d)
  exact (PBWGradedPieces.symbol_eq_iff true d _ _).2 same

theorem symbol_zero (d : Nat) : σ (K := K) (m := m) (n := n) d 0 .zero = 0 :=
  MatrixPBWTheorem.gradedSymbol_zero d

theorem symbol_add {d : Nat} {x y : U K m n}
    (hx : Span true d x) (hy : Span true d y) :
    σ d (x+y) (.add hx hy) = σ d x hx + σ d y hy :=
  MatrixPBWTheorem.gradedSymbol_add d
    (PBWGradedPieces.symbol true d ⟨x,hx⟩) (PBWGradedPieces.symbol true d ⟨y,hy⟩)

theorem symbol_scale {d : Nat} (c : K) {x : U K m n} (hx : Span true d x) :
    σ d ((coeff c : U K m n) * x) (.smul ⟨c, rfl⟩ hx) =
      (coeff c : S K m n) * σ d x hx :=
  MatrixPBWTheorem.gradedSymbol_smul d c (PBWGradedPieces.symbol true d ⟨x,hx⟩)

theorem symbol_neg {d : Nat} {x : U K m n} (hx : Span true d x) :
    σ d (-x) (.neg hx) = -σ d x hx := by
  have scale := symbol_scale (-1 : K) hx
  simpa only [coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] using scale

omit [IsCharP K 0] in
private theorem signed_span (p : Bool) {d : Nat} {x : U K m n}
    (hx : Span true d x) : Span true d (PBWSupercommutator.signed p x) := by
  cases p
  · exact hx
  · exact .neg hx

theorem symbol_signed (p : Bool) {d : Nat} {x : U K m n} (hx : Span true d x) :
    σ d (PBWSupercommutator.signed p x) (signed_span p hx) =
      PBWSupercommutator.signed p (σ d x hx) := by
  cases p
  · rfl
  · exact symbol_neg hx

theorem symbol_mul_at {d e r : Nat} {x y : U K m n}
    (hx : Span true d x) (hy : Span true e y)
    (degree : d+e=r) (target : Span true r (x*y)) :
    σ r (x*y) target = σ d x hx * σ e y hy := by
  subst r
  exact MatrixPBWTheorem.gradedSymbol_mul d e
    (PBWGradedPieces.symbol true d ⟨x,hx⟩) (PBWGradedPieces.symbol true e ⟨y,hy⟩)

theorem uGen_span (a : Root m n) : Span true 1 (uGen (K := K) a) :=
  expression_spans true (.generator a)

theorem uWord_span (w : List (Root m n)) : Span true w.length (uWord (K := K) w) :=
  word_spans true w w.length (Nat.le_refl _)

theorem coeff_span_zero (c : K) : Span true 0 (coeff c : U K m n) :=
  expression_spans true (.scalar c)

theorem symbol_constant (c : K) :
    σ 0 (coeff c) (coeff_span_zero (m := m) (n := n) c) = (coeff c : S K m n) := by
  let w : RootWord m n := ⟨[], by simp [PBWSpanning.Ordered]⟩
  have a : ∀ q : Bool, combination q ([(c,w)] : List (K × RootWord m n)) = coeff c := by
    intro q
    simp [combination, w, wordValue, PBWSpanning.wordValue, Semiring.mul_one,
      AddCommMonoid.add_zero]
  have h := MatrixPBWTheorem.gradedSymbol_top 0 ([(c,w)] : List (K × RootWord m n))
    (by intro t ht; simp at ht; rw [ht]; rfl)
  unfold σ
  rw [← a false]
  calc
    _ = MatrixPBWTheorem.gradedSymbol 0 (PBWGradedComparison.top true 0 [(c,w)]
          (by intro t ht; simp at ht; rw [ht]; rfl)) := by
      apply congrArg (MatrixPBWTheorem.gradedSymbol 0)
      apply congrArg (PBWGradedPieces.symbol true 0)
      exact Subtype.ext (a true).symm
    _ = combination false [(c,w)] := h

theorem symbol_generator (a : Root m n) :
    σ 1 (uGen (K := K) a) (uGen_span a) = sGen a := by
  let w : RootWord m n := ⟨[a], by simp [PBWSpanning.Ordered]⟩
  have e : ∀ q : Bool, combination q ([(1,w)] : List (K × RootWord m n)) = unit q a := by
    intro q
    simp [combination, w, wordValue, PBWSpanning.wordValue, Semiring.mul_one,
      Semiring.one_mul, AddCommMonoid.add_zero]
  have h := MatrixPBWTheorem.gradedSymbol_top 1 ([(1,w)] : List (K × RootWord m n))
    (by intro t ht; simp at ht; rw [ht]; rfl)
  calc
    _ = MatrixPBWTheorem.gradedSymbol 1 (PBWGradedComparison.top true 1 [(1,w)]
          (by intro t ht; simp at ht; rw [ht]; rfl)) := by
      unfold σ
      apply congrArg (MatrixPBWTheorem.gradedSymbol 1)
      apply congrArg (PBWGradedPieces.symbol true 1)
      exact Subtype.ext (e true).symm
    _ = combination false [(1,w)] := h
    _ = _ := e false

theorem symbol_word (w : List (Root m n)) :
    σ w.length (uWord (K := K) w) (uWord_span w) = sWord w := by
  induction w with
  | nil => exact symbol_constant (1 : K)
  | cons a w ih =>
    have deg : 1+w.length = (a::w).length := by simp; omega
    let x := uGen (K := K) a
    let y := uWord (K := K) w
    have h : Span true (a::w).length (x*y) := deg ▸ span_mul true (uGen_span a) (uWord_span w)
    calc
      _ = σ (a::w).length (x*y) h := symbol_congr (uWord_span _) h rfl
      _ = σ 1 x (uGen_span a) * σ w.length y (uWord_span w) :=
        symbol_mul_at (uGen_span a) (uWord_span w) deg h
      _ = _ := by dsimp only [x,y]; rw [symbol_generator, ih]; rfl

private theorem mk_bracket_span (a b : Root m n) :
    Span true 1 (mk (S := envelopingRelations (K := K) m n) (bracketOfUnits m n a b)) := by
  have original := PBWSupercommutator.generator_bracket_below (K := K) a b
  rw [PBWSupercommutator.generator_bracket] at original
  exact original

private def conditionalGenerator (test : Prop) [Decidable test] (a : Root m n) :
    Expr K (Root m n) :=
  if test then .generator a else .scalar (0 : K)

private theorem conditionalGenerator_span (test : Prop) [Decidable test] (a : Root m n) :
    Span true 1 (mk (S := envelopingRelations (K := K) m n) (conditionalGenerator test a)) := by
  by_cases h : test
  · simpa only [conditionalGenerator, h, ite_true, uGen, gen] using uGen_span (K := K) a
  · simp only [conditionalGenerator, h, ite_false, mk_scalar, coeff_zero]
    exact .zero

private theorem symbol_conditionalGenerator (test : Prop) [Decidable test] (a : Root m n) :
    σ 1 (mk (S := envelopingRelations (K := K) m n) (conditionalGenerator test a))
      (conditionalGenerator_span test a) =
      mk (S := symmetricRelations (K := K) m n) (conditionalGenerator test a) := by
  by_cases h : test
  · have eu : mk (S := envelopingRelations (K := K) m n) (conditionalGenerator test a) = uGen a := by
      simp only [conditionalGenerator, h, ite_true]
      rfl
    have es : mk (S := symmetricRelations (K := K) m n) (conditionalGenerator test a) = sGen a := by
      simp only [conditionalGenerator, h, ite_true]
      rfl
    rw [symbol_congr _ (uGen_span a) eu, symbol_generator, es]
  · have eu : mk (S := envelopingRelations (K := K) m n) (conditionalGenerator test a) = 0 := by
      simp only [conditionalGenerator, h, ite_false, mk_scalar, coeff_zero]
    have es : mk (S := symmetricRelations (K := K) m n) (conditionalGenerator test a) = 0 := by
      simp only [conditionalGenerator, h, ite_false, mk_scalar, coeff_zero]
    rw [symbol_congr _ .zero eu, symbol_zero, es]

omit [IsCharP K 0] in
private theorem mk_signed_expression (rel : Presentation K (Root m n)) (p : Bool)
    (e : Expr K (Root m n)) :
    mk (S := rel) (TensorPresentation.signed p e) = PBWSupercommutator.signed p (mk (S := rel) e) := by
  cases p <;> rfl

theorem symbol_matrix_bracket (a b : Root m n) :
    σ 1 (mk (S := envelopingRelations (K := K) m n) (bracketOfUnits m n a b))
      (mk_bracket_span a b) = SymmetricHamiltonian.linearBracket a b := by
  let e : Expr K (Root m n) := conditionalGenerator (a.2 = b.1) (a.1,b.2)
  let f : Expr K (Root m n) := conditionalGenerator (b.2 = a.1) (b.1,a.2)
  let x : U K m n := mk e
  let y : U K m n := mk f
  let p := !(rootParity a && rootParity b)
  have ex : Span true 1 x := conditionalGenerator_span (a.2 = b.1) (a.1,b.2)
  have ey : Span true 1 y := conditionalGenerator_span (b.2 = a.1) (b.1,a.2)
  have eqU : mk (S := envelopingRelations (K := K) m n) (bracketOfUnits m n a b) =
      x + PBWSupercommutator.signed p y := by
    change mk (S := envelopingRelations (K := K) m n) (.add e (TensorPresentation.signed p f)) = _
    rw [mk_add, mk_signed_expression]
  have eqS : SymmetricHamiltonian.linearBracket (K := K) a b =
      mk (S := symmetricRelations (K := K) m n) e +
        PBWSupercommutator.signed p (mk (S := symmetricRelations (K := K) m n) f) := by
    change mk (S := symmetricRelations (K := K) m n) (.add e (TensorPresentation.signed p f)) = _
    rw [mk_add, mk_signed_expression]
  have sx : σ 1 x ex = mk (S := symmetricRelations (K := K) m n) e :=
    symbol_conditionalGenerator (a.2 = b.1) (a.1,b.2)
  have sy : σ 1 y ey = mk (S := symmetricRelations (K := K) m n) f :=
    symbol_conditionalGenerator (b.2 = a.1) (b.1,a.2)
  rw [symbol_congr (mk_bracket_span a b) (.add ex (signed_span p ey)) eqU,
    symbol_add ex (signed_span p ey), symbol_signed p ey, sx, sy, eqS]

omit [IsCharP K 0] in

private theorem twist_word (p : Bool) (w : List (Root m n)) :
    SymmetricHamiltonian.twist p (sWord (K := K) w) =
      PBWSupercommutator.signed (p && wordParity w) (sWord w) := by
  induction w with
  | nil =>
    change SymmetricHamiltonian.twist p (coeff (1 : K)) = _
    rw [SymmetricHamiltonian.twist_coeff]
    cases p <;> rfl
  | cons a w ih =>
    change SymmetricHamiltonian.twist p (sGen a * sWord (K := K) w) =
      PBWSupercommutator.signed (p && xor (rootParity a) (wordParity w)) (sGen a * sWord w)
    have hgen : SymmetricHamiltonian.twist p (sGen (K := K) a) =
        PBWSupercommutator.signed (p && rootParity a) (sGen a) :=
      SymmetricHamiltonian.twist_gen p a
    rw [SymmetricHamiltonian.twist_mul, hgen, ih]
    cases p <;> cases rootParity a <;> cases wordParity w <;>
      simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

def linearCommutator (a : Root m n) (w : List (Root m n)) : U K m n :=
  bracket (rootParity a) (wordParity w) (uGen a) (uWord w)

theorem linearCommutator_span (a : Root m n) (w : List (Root m n)) :
    Span true w.length (linearCommutator (K := K) a w) := by
  have h := PBWSupercommutator.generator_word_bracket_below (K := K) a w
  rw [Nat.add_comm 1] at h
  exact h

theorem linear_commutator_symbol (a : Root m n) (w : List (Root m n)) :
    σ w.length (linearCommutator (K := K) a w) (linearCommutator_span a w) =
      SymmetricHamiltonian.hamiltonian a (sWord w) := by
  induction w with
  | nil =>
    have zero : linearCommutator (K := K) a [] = 0 :=
      PBWSupercommutator.bracket_one_right _ _
    change σ 0 _ _ = SymmetricHamiltonian.hamiltonian a (coeff (1 : K))
    rw [symbol_congr (d := 0) (linearCommutator_span a []) .zero zero, symbol_zero,
      SymmetricHamiltonian.hamiltonian_coeff]
  | cons b w ih =>
    let x := mk (S := envelopingRelations (K := K) m n) (bracketOfUnits m n a b)
    have hx : Span true 1 x := mk_bracket_span a b
    have d₁ : 1+w.length = (b::w).length := by simp; omega
    have hp : Span true (b::w).length (x * uWord w) :=
      d₁ ▸ span_mul true hx (uWord_span w)
    have hq : Span true (b::w).length (uGen (K := K) b * linearCommutator a w) :=
      d₁ ▸ span_mul true (uGen_span b) (linearCommutator_span a w)
    have splitting :
        linearCommutator (K := K) a (b::w) =
          x*uWord w + PBWSupercommutator.signed (rootParity a && rootParity b)
            (uGen b * linearCommutator a w) := by
      have h := PBWSupercommutator.bracket_product_right (rootParity a) (rootParity b)
        (wordParity w) (uGen (K := K) a) (uGen b) (uWord w)
      have gen :
          bracket (rootParity a) (rootParity b) (uGen (K := K) a) (uGen b) = x :=
        PBWSupercommutator.generator_bracket a b
      rw [gen] at h
      exact h
    rw [symbol_congr _ (.add hp (signed_span _ hq)) splitting, symbol_add hp (signed_span _ hq),
      symbol_signed _ hq, symbol_mul_at hx (uWord_span w) d₁ hp, symbol_mul_at (uGen_span b)
        (linearCommutator_span a w) d₁ hq, symbol_word, symbol_generator, ih]
    have hs : σ 1 x hx = SymmetricHamiltonian.linearBracket a b := symbol_matrix_bracket a b
    rw [hs]
    change _ = SymmetricHamiltonian.hamiltonian a (sGen b * sWord (K := K) w)
    rw [SymmetricHamiltonian.hamiltonian_leibniz]
    have hgen : SymmetricHamiltonian.hamiltonian a (sGen (K := K) b) =
        SymmetricHamiltonian.linearBracket a b := SymmetricHamiltonian.hamiltonian_generator a b
    rw [hgen]
    have htwist : SymmetricHamiltonian.twist (rootParity a) (sGen (K := K) b) =
        PBWSupercommutator.signed (rootParity a && rootParity b) (sGen b) :=
      SymmetricHamiltonian.twist_gen _ _
    rw [htwist]
    cases rootParity a && rootParity b <;> simp [PBWSupercommutator.signed, Ring.neg_mul]

abbrev usigned {R : Type} [Ring R] := fun (p : Bool) (x : R) => PBWSupercommutator.signed p x

private theorem signed_mul_left {R : Type} [Ring R] (p : Bool) (x y : R) :
    usigned p x * y = usigned p (x*y) := by
  cases p <;> simp [PBWSupercommutator.signed, Ring.neg_mul]

private theorem signed_comp {R : Type} [Ring R] (p q : Bool) (x : R) :
    usigned p (usigned q x) = usigned (xor p q) x := by
  cases p <;> cases q <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]

/-- Homogeneous products commute with their exact Koszul sign on PBW
symbols. The source ring here is the concrete enveloping presentation. -/
theorem symbol_products_supercommute {d e : Nat} {p q : Bool}
    {x y : U K m n} (hx : Span true d x) (hy : Span true e y)
    (px : EnvelopingParity.parityAutomorphism x = usigned p x)
    (py : EnvelopingParity.parityAutomorphism y = usigned q y) :
    σ d x hx * σ e y hy = usigned (p && q) (σ e y hy * σ d x hx) := by
  have prod := span_mul true hx hy
  have reverse : Span true (d+e) (y*x) := Nat.add_comm e d ▸ span_mul true hy hx
  have lower := PBWSupercommutator.span_commutator_below p q hx hy px py
  calc
    _ = σ (d+e) (x*y) prod := (symbol_mul_at hx hy rfl prod).symm
    _ = σ (d+e) (usigned (p&&q) (y*x)) (signed_span _ reverse) :=
      symbol_congr_below prod (signed_span _ reverse) lower
    _ = _ := by rw [symbol_signed _ reverse, symbol_mul_at hy hx (Nat.add_comm e d) reverse]

omit [IsCharP K 0] in
theorem generator_parity (a : Root m n) :
    EnvelopingParity.parityAutomorphism (uGen (K := K) a) =
      usigned (rootParity a) (uGen a) := EnvelopingParity.parity_gen a

omit [IsCharP K 0] in
theorem linearCommutator_parity (a : Root m n) (w : List (Root m n)) :
    EnvelopingParity.parityAutomorphism (linearCommutator (K := K) a w) =
      usigned (xor (rootParity a) (wordParity w)) (linearCommutator a w) :=
  PBWSupercommutator.bracket_parity _ _ _ _ (generator_parity a) (PBWSupercommutator.parity_word w)

private theorem transposeParity (i j : Fin (m+n)) :
    rootParity ((i,j) : Root m n) = rootParity ((j,i) : Root m n) := Bool.xor_comm _ _

def oppositePair (i j : Fin (m+n)) : U K m n := uGen (i,j) * uGen (j,i)

def pairCommutator (i j : Fin (m+n)) (w : List (Root m n)) : U K m n :=
  bracket false (wordParity w) (oppositePair i j) (uWord w)

omit [IsCharP K 0] in
private theorem pairCommutator_split (i j : Fin (m+n)) (w : List (Root m n)) :
    pairCommutator (K := K) i j w =
      uGen (i,j) * linearCommutator (j,i) w +
        usigned (rootParity ((j,i) : Root m n) && wordParity w)
          (linearCommutator (i,j) w) * uGen (j,i) := by
  have hh : xor (rootParity ((i,j) : Root m n)) (rootParity ((j,i) : Root m n)) = false :=
    (congrArg (fun p => xor p (rootParity ((j,i) : Root m n))) (transposeParity i j)).trans
      (Bool.xor_self _)
  have exactRule := PBWSupercommutator.bracket_product_left (rootParity ((i,j) : Root m n))
    (rootParity ((j,i) : Root m n)) (wordParity w)
    (uGen (K := K) (i,j)) (uGen (j,i)) (uWord w)
  rw [hh] at exactRule
  exact exactRule

theorem pairCommutator_span (i j : Fin (m+n)) (w : List (Root m n)) :
    Span true (w.length+1) (pairCommutator (K := K) i j w) := by
  have h₁ := span_mul true (uGen_span (K := K) (i,j)) (linearCommutator_span (j,i) w)
  have h₂ := span_mul true
    (signed_span (rootParity ((j,i) : Root m n) && wordParity w)
      (linearCommutator_span (K := K) (i,j) w)) (uGen_span (j,i))
  rw [Nat.add_comm 1] at h₁
  rw [pairCommutator_split]
  exact .add h₁ h₂

/-- Under PBW, the ordinary commutator with one opposite-root pair is
exactly its quadratic Hamiltonian action on the symbol of a word. -/
theorem paired_commutator_symbol (i j : Fin (m+n)) (w : List (Root m n)) :
    σ (w.length+1) (pairCommutator (K := K) i j w) (pairCommutator_span i j w) =
      SymmetricHamiltonian.quadraticHamiltonian i j (sWord w) := by
  let a : Root m n := (i,j)
  let b : Root m n := (j,i)
  let p := rootParity a
  let q := rootParity b
  let r := wordParity w
  have eq : p = q := transposeParity i j
  have ha := uGen_span (K := K) a
  have hb := uGen_span (K := K) b
  have la := linearCommutator_span (K := K) a w
  have lb := linearCommutator_span (K := K) b w
  have h₁ : Span true (w.length+1) (uGen a * linearCommutator b w) :=
    Nat.add_comm 1 w.length ▸ span_mul true ha lb
  have h₂ : Span true (w.length+1) (usigned (q&&r) (linearCommutator a w) * uGen b) :=
    span_mul true (signed_span _ la) hb
  have compare := symbol_mul_at ha lb (Nat.add_comm 1 w.length) h₁
  have compare₂ := symbol_mul_at (signed_span (q&&r) la) hb rfl h₂
  rw [symbol_congr _ (.add h₁ h₂) (pairCommutator_split i j w), symbol_add h₁ h₂, compare,
    compare₂, symbol_signed _ la, symbol_generator, symbol_generator,
    linear_commutator_symbol, linear_commutator_symbol]
  have swap := symbol_products_supercommute la hb (linearCommutator_parity a w) (generator_parity b)
  rw [linear_commutator_symbol, symbol_generator] at swap
  rw [signed_mul_left, swap, signed_comp]
  have sign : xor (q&&r) ((xor p r)&&q) = p := by
    rw [eq]
    cases q <;> cases r <;> rfl
  rw [sign]
  rfl


def weightedPairs (weights : Fin (m+n) → K) (i : Fin (m+n))
    (indices : List (Fin (m+n))) : U K m n :=
  (indices.map fun j => coeff (weights j) * oppositePair i j).sum

def weightedAction (weights : Fin (m+n) → K) (i : Fin (m+n))
    (indices : List (Fin (m+n))) (x : S K m n) : S K m n :=
  (indices.map fun j => coeff (weights j) * SymmetricHamiltonian.quadraticHamiltonian i j x).sum

omit [IsCharP K 0] in
private theorem weighted_bracket_cons (weights : Fin (m+n) → K) (i j : Fin (m+n))
    (indices : List (Fin (m+n))) (w : List (Root m n)) :
    bracket false (wordParity w) (weightedPairs weights i (j::indices)) (uWord w) =
      (coeff (weights j) : U K m n) * pairCommutator i j w +
      bracket false (wordParity w) (weightedPairs weights i indices) (uWord w) := by
  change bracket false (wordParity w)
    ((coeff (weights j) : U K m n) * oppositePair i j + weightedPairs weights i indices)
    (uWord w) = _
  rw [PBWSupercommutator.bracket_add_left, PBWSupercommutator.bracket_central_left
    _ _ _ _ _ (coeff_central _ _)]
  rfl

theorem weighted_bracket_span (weights : Fin (m+n) → K) (i : Fin (m+n))
    (indices : List (Fin (m+n))) (w : List (Root m n)) :
    Span true (w.length+1)
      (bracket false (wordParity w) (weightedPairs weights i indices) (uWord w)) := by
  induction indices with
  | nil =>
    change Span true (w.length+1) (bracket false (wordParity w) (0 : U K m n) (uWord w))
    rw [PBWSupercommutator.bracket_zero_left]
    exact .zero
  | cons j js ih =>
    rw [weighted_bracket_cons]
    exact .add (.smul ⟨_,rfl⟩ (pairCommutator_span i j w)) ih

theorem weighted_bracket_symbol (weights : Fin (m+n) → K) (i : Fin (m+n))
    (indices : List (Fin (m+n))) (w : List (Root m n)) :
    σ (w.length+1) (bracket false (wordParity w) (weightedPairs weights i indices) (uWord w))
      (weighted_bracket_span weights i indices w) =
      weightedAction weights i indices (sWord w) := by
  induction indices with
  | nil =>
    have zero : bracket false (wordParity w) (weightedPairs weights i []) (uWord w) = 0 :=
      PBWSupercommutator.bracket_zero_left _ _ _
    rw [symbol_congr (weighted_bracket_span weights i [] w) .zero zero, symbol_zero]
    rfl
  | cons j js ih =>
    let x := pairCommutator (K := K) i j w
    let y := bracket false (wordParity w) (weightedPairs weights i js) (uWord w)
    have hx := pairCommutator_span (K := K) i j w
    have hy := weighted_bracket_span weights i js w
    have hx' : Span true (w.length+1) ((coeff (weights j) : U K m n) * x) :=
      .smul ⟨_,rfl⟩ hx
    rw [symbol_congr (weighted_bracket_span weights i (j::js) w) (.add hx' hy)
      (weighted_bracket_cons weights i j js w), symbol_add hx' hy, symbol_scale (weights j) hx,
      paired_commutator_symbol, ih]
    rfl

omit [IsCharP K 0] in
private theorem weightedAction_scale (c : K) (weights : Fin (m+n) → K) (i : Fin (m+n))
    (indices : List (Fin (m+n))) (x : S K m n) :
    weightedAction (fun j => c * weights j) i indices x =
      (coeff c : S K m n) * weightedAction weights i indices x := by
  induction indices with
  | nil => exact (Semiring.mul_zero _).symm
  | cons j js ih =>
    change (coeff (c*weights j) : S K m n) * SymmetricHamiltonian.quadraticHamiltonian i j x +
      weightedAction (fun j => c * weights j) i js x =
      (coeff c : S K m n) *
        (coeff (weights j) * SymmetricHamiltonian.quadraticHamiltonian i j x + weightedAction weights i js x)
    rw [ih, Semiring.left_distrib, coeff_mul, Semiring.mul_assoc]

abbrev coordinateParity (i : Fin (m+n)) : Bool :=
  MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

abbrev scalarSign (K : Type) [Field K] (i : Fin (m+n)) : K := usigned (coordinateParity i) 1

private def tWeights (mu : Fin (m+n) → K) (i j : Fin (m+n)) : K :=
  (scalarSign K i * scalarSign K j) / (mu i - mu j)

private def gWeights (mu : Fin (m+n) → K) (i j : Fin (m+n)) : K :=
  usigned (coordinateParity j) ((mu i - mu j)⁻¹)

omit [IsCharP K 0] in
private theorem tWeight_factor (mu : Fin (m+n) → K) (i : Fin (m+n)) :
    tWeights mu i = fun j => scalarSign K i * gWeights mu i j := by
  funext j
  simp only [tWeights, gWeights, Field.div_eq_mul_inv, Semiring.mul_assoc]
  apply congrArg (scalarSign K i * ·)
  have signedOne (p : Bool) (x : K) : usigned p (1 : K) * x = usigned p x := by
    cases p <;> simp [PBWSupercommutator.signed, Semiring.one_mul, Ring.neg_mul]
  exact signedOne _ _

def TCommutator (mu : Fin (m+n) → K) (i : Fin (m+n)) (w : List (Root m n)) : U K m n :=
  bracket false (wordParity w) (QuadraticShiftSymbols.T mu i) (uWord w)

theorem TCommutator_span (mu : Fin (m+n) → K) (i : Fin (m+n)) (w : List (Root m n)) :
    Span true (w.length+1) (TCommutator mu i w) :=
  weighted_bracket_span (tWeights mu i) i (QuadraticShiftSymbols.offDiagonal i) w

/-- On the PBW symbol of every word, the ordinary commutator with
the manuscript's ordered (T_i) is (s_i) times the Hamiltonian
derivation of (G_i). All signs and both algebra presentations
are the actual ones. -/
theorem T_commutator_symbol (mu : Fin (m+n) → K) (i : Fin (m+n)) (w : List (Root m n)) :
    σ (w.length+1) (TCommutator mu i w) (TCommutator_span mu i w) =
      (coeff (scalarSign K i) : S K m n) * SymmetricHamiltonian.shiftedHamiltonian mu i (sWord w) := by
  have formula := weighted_bracket_symbol (tWeights mu i) i (QuadraticShiftSymbols.offDiagonal i) w
  calc
    _ = weightedAction (tWeights mu i) i (QuadraticShiftSymbols.offDiagonal i) (sWord w) := formula
    _ = weightedAction (fun j => scalarSign K i * gWeights mu i j)
          i (QuadraticShiftSymbols.offDiagonal i) (sWord w) :=
      congrArg (fun weights => weightedAction weights i (QuadraticShiftSymbols.offDiagonal i) (sWord w))
        (tWeight_factor mu i)
    _ = _ := weightedAction_scale (scalarSign K i) (gWeights mu i) i (QuadraticShiftSymbols.offDiagonal i) _


def adT (mu : Fin (m+n) → K) (i : Fin (m+n)) (x : U K m n) : U K m n :=
  bracket false false (QuadraticShiftSymbols.T mu i) x

omit [IsCharP K 0] in
theorem adT_add (mu : Fin (m+n) → K) (i : Fin (m+n)) (x y : U K m n) :
    adT mu i (x+y) = adT mu i x + adT mu i y :=
  PBWSupercommutator.bracket_add_right _ _ _ _ _

omit [IsCharP K 0] in
theorem adT_sub (mu : Fin (m+n) → K) (i : Fin (m+n)) (x y : U K m n) :
    adT mu i (x-y) = adT mu i x - adT mu i y :=
  PBWSupercommutator.bracket_sub_right _ _ _ _ _

omit [IsCharP K 0] in
theorem adT_scale (mu : Fin (m+n) → K) (i : Fin (m+n)) (c : K) (x : U K m n) :
    adT mu i ((coeff c : U K m n) * x) = (coeff c : U K m n) * adT mu i x :=
  PBWSupercommutator.bracket_central_right _ _ _ _ _ (coeff_central _ _)

omit [IsCharP K 0] in
theorem adT_zero (mu : Fin (m+n) → K) (i : Fin (m+n)) : adT mu i 0 = 0 :=
  PBWSupercommutator.bracket_zero_right _ _ _

private theorem combination_adT_span (mu : Fin (m+n) → K) (i : Fin (m+n))
    (d : Nat) (xs : List (K × RootWord m n)) (bounded : ∀ t ∈ xs, t.2.val.length ≤ d) :
    Span true (d+1) (adT mu i (combination true xs)) := by
  induction xs with
  | nil =>
    change Span true (d+1) (adT mu i 0)
    rw [adT_zero]
    exact .zero
  | cons a xs ih =>
    change Span true (d+1) (adT mu i ((coeff a.1 : U K m n) * uWord a.2.val + combination true xs))
    rw [adT_add, adT_scale]
    have spanA := (TCommutator_span mu i a.2.val).mono
      (Nat.add_le_add_right (bounded a (by simp)) 1)
    exact .add (.smul ⟨_,rfl⟩ spanA) (ih fun t ht => bounded t (by simp [ht]))

theorem adT_span (mu : Fin (m+n) → K) (i : Fin (m+n)) {d : Nat} {x : U K m n}
    (hx : Span true d x) : Span true (d+1) (adT mu i x) := by
  obtain ⟨xs, bounded, rfl⟩ := (span_iff_combination true d x).1 hx
  exact combination_adT_span mu i d xs bounded

theorem adT_below (mu : Fin (m+n) → K) (i : Fin (m+n)) {d : Nat} {x : U K m n}
    (hx : Below true d x) : Below true (d+1) (adT mu i x) := by
  cases d with
  | zero =>
    change x = 0 at hx
    rw [hx, adT_zero]
    exact below_zero true _
  | succ d => exact adT_span mu i (d := d) hx

omit [IsCharP K 0] in
private theorem weightedAction_add (weights : Fin (m+n) → K) (i : Fin (m+n))
    (js : List (Fin (m+n))) (x y : S K m n) :
    weightedAction weights i js (x+y) =
      weightedAction weights i js x + weightedAction weights i js y := by
  induction js with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a js ih =>
    simp only [weightedAction, List.map_cons, List.sum_cons] at ih ⊢
    rw [SymmetricHamiltonian.quadraticHamiltonian_add, Semiring.left_distrib, ih]
    grind

omit [IsCharP K 0] in
private theorem weightedAction_smul (weights : Fin (m+n) → K) (i : Fin (m+n))
    (js : List (Fin (m+n))) (c : K) (x : S K m n) :
    weightedAction weights i js ((coeff c : S K m n) * x) =
      (coeff c : S K m n) * weightedAction weights i js x := by
  induction js with
  | nil => exact (Semiring.mul_zero _).symm
  | cons a js ih =>
    simp only [weightedAction, List.map_cons, List.sum_cons] at ih ⊢
    rw [SymmetricHamiltonian.quadraticHamiltonian_leibniz, SymmetricHamiltonian.quadraticHamiltonian_coeff,
      Semiring.zero_mul, AddCommMonoid.zero_add, ih, Semiring.left_distrib,
      ← Semiring.mul_assoc, ← Semiring.mul_assoc, coeff_central _ (weights a) (coeff c)]

omit [IsCharP K 0] in
private theorem weightedAction_zero (weights : Fin (m+n) → K) (i : Fin (m+n))
    (js : List (Fin (m+n))) : weightedAction weights i js (0 : S K m n) = 0 := by
  induction js with
  | nil => rfl
  | cons a js ih =>
    change coeff (weights a) * SymmetricHamiltonian.quadraticHamiltonian i a (coeff (0 : K)) +
      weightedAction weights i js 0 = 0
    rw [SymmetricHamiltonian.quadraticHamiltonian_coeff, Semiring.mul_zero, ih, AddCommMonoid.zero_add]

def TAction (mu : Fin (m+n) → K) (i : Fin (m+n)) (s : S K m n) : S K m n :=
  (coeff (scalarSign K i) : S K m n) * SymmetricHamiltonian.shiftedHamiltonian mu i s

omit [IsCharP K 0] in
theorem TAction_add (mu : Fin (m+n) → K) (i : Fin (m+n)) (x y : S K m n) :
    TAction mu i (x+y) = TAction mu i x + TAction mu i y := by
  have add := weightedAction_add (gWeights mu i) i (QuadraticShiftSymbols.offDiagonal i) x y
  change _ = _ at add
  unfold TAction
  rw [show SymmetricHamiltonian.shiftedHamiltonian mu i (x+y) =
    SymmetricHamiltonian.shiftedHamiltonian mu i x + SymmetricHamiltonian.shiftedHamiltonian mu i y from add,
    Semiring.left_distrib]

omit [IsCharP K 0] in
theorem TAction_scale (mu : Fin (m+n) → K) (i : Fin (m+n)) (c : K) (x : S K m n) :
    TAction mu i ((coeff c : S K m n) * x) = (coeff c : S K m n) * TAction mu i x := by
  have scale := weightedAction_smul (gWeights mu i) i (QuadraticShiftSymbols.offDiagonal i) c x
  unfold TAction
  rw [show SymmetricHamiltonian.shiftedHamiltonian mu i ((coeff c : S K m n)*x) =
       (coeff c : S K m n) * SymmetricHamiltonian.shiftedHamiltonian mu i x from scale,
    ← Semiring.mul_assoc, coeff_central _ (scalarSign K i), Semiring.mul_assoc]

omit [IsCharP K 0] in
theorem TAction_zero (mu : Fin (m+n) → K) (i : Fin (m+n)) : TAction mu i 0 = 0 := by
  have hz : SymmetricHamiltonian.shiftedHamiltonian mu i 0 = 0 :=
    weightedAction_zero (gWeights mu i) i (QuadraticShiftSymbols.offDiagonal i)
  unfold TAction
  rw [hz, Semiring.mul_zero]

private theorem exact_word_adT (mu : Fin (m+n) → K) (i : Fin (m+n)) (d : Nat)
    (w : List (Root m n)) (len : w.length = d)
    (h : Span true (d+1) (adT mu i (uWord w))) :
    σ (d+1) (adT mu i (uWord w)) h = TAction mu i (sWord w) := by
  subst d
  exact T_commutator_symbol mu i w

theorem exact_combination_adT (mu : Fin (m+n) → K) (i : Fin (m+n))
    (d : Nat) (xs : List (K × RootWord m n)) (len : ∀ t ∈ xs, t.2.val.length = d)
    (h : Span true (d+1) (adT mu i (combination true xs))) :
    σ (d+1) (adT mu i (combination true xs)) h = TAction mu i (combination false xs) := by
  induction xs with
  | nil =>
    have zero : adT mu i (combination true ([] : List (K × RootWord m n))) = 0 := adT_zero mu i
    rw [symbol_congr h .zero zero, symbol_zero]
    exact (TAction_zero mu i).symm
  | cons a xs ih =>
    let x := adT mu i (uWord a.2.val)
    let y := adT mu i (combination true xs)
    have h₁ : Span true (d+1) x :=
      (len a (by simp)) ▸ TCommutator_span mu i a.2.val
    have h₂ : Span true (d+1) y :=
      combination_adT_span mu i d xs (fun t ht => Nat.le_of_eq (len t (by simp [ht])))
    have h₁' : Span true (d+1) ((coeff a.1 : U K m n)*x) := .smul ⟨_,rfl⟩ h₁
    have split : adT mu i (combination true (a::xs)) = (coeff a.1 : U K m n)*x + y := by
      change adT mu i ((coeff a.1 : U K m n)*uWord a.2.val + combination true xs) = _
      rw [adT_add, adT_scale]
    rw [symbol_congr h (.add h₁' h₂) split, symbol_add h₁' h₂, symbol_scale a.1 h₁,
      exact_word_adT mu i d a.2.val (len a (by simp)) h₁,
      ih (fun t ht => len t (by simp [ht])) h₂]
    change _ = TAction mu i ((coeff a.1 : S K m n)*sWord a.2.val + combination false xs)
    rw [TAction_add, TAction_scale]

/-- The order-(d+1) symbol of the actual commutator with (T_i)
on every element of filtration stage (d) is the corresponding
Hamiltonian applied to its PBW symbol. -/
theorem T_ad_symbol (mu : Fin (m+n) → K) (i : Fin (m+n)) {d : Nat}
    {x : U K m n} (hx : Span true d x) :
    σ (d+1) (adT mu i x) (adT_span mu i hx) = TAction mu i (σ d x hx) := by
  let X := PBWGradedPieces.symbol (K := K) (m := m) (n := n) true d ⟨x,hx⟩
  obtain ⟨xs, len, same⟩ := PBWGradedPieces.symbol_represented true d X
  let y : U K m n := combination true xs
  have lower : Below true d (x-y) :=
    (PBWGradedPieces.symbol_eq_iff true d _ _).1 same.symm
  have adLower := adT_below mu i lower
  rw [adT_sub] at adLower
  have bound : Span true (d+1) (adT mu i y) :=
    combination_adT_span mu i d xs (fun t ht => Nat.le_of_eq (len t ht))
  have top : σ d x hx = combination false xs :=
    (congrArg (MatrixPBWTheorem.gradedSymbol d) same.symm).trans
      (MatrixPBWTheorem.gradedSymbol_top d xs len)
  have comparison : σ (d+1) (adT mu i y) bound = TAction mu i (combination false xs) :=
    exact_combination_adT mu i d xs len bound
  rw [symbol_congr_below (adT_span mu i hx) bound adLower, comparison, top]

/-- Centralizing the concrete (T_i) forces annihilation of the
principal symbol by the corresponding quadratic Hamiltonian. -/
theorem T_centralizing_symbol (mu : Fin (m+n) → K) (i : Fin (m+n)) {d : Nat}
    {x : U K m n} (hx : Span true d x) (central : adT mu i x = 0) :
    SymmetricHamiltonian.shiftedHamiltonian mu i (σ d x hx) = 0 := by
  have h := T_ad_symbol mu i hx
  rw [symbol_congr (adT_span mu i hx) .zero central, symbol_zero] at h
  have cancel (bit : Bool) (y : S K m n) :
      0 = (coeff (usigned bit (1 : K)) : S K m n) * y → y = 0 := by
    cases bit <;> simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] <;> grind
  exact cancel (coordinateParity i) _ h


end HamiltonianPBWComparison

#print axioms HamiltonianPBWComparison.symbol_word
#print axioms HamiltonianPBWComparison.symbol_matrix_bracket
#print axioms HamiltonianPBWComparison.linear_commutator_symbol

#print axioms HamiltonianPBWComparison.symbol_products_supercommute
#print axioms HamiltonianPBWComparison.paired_commutator_symbol

#print axioms HamiltonianPBWComparison.weighted_bracket_symbol
#print axioms HamiltonianPBWComparison.T_commutator_symbol

#print axioms HamiltonianPBWComparison.T_ad_symbol
#print axioms HamiltonianPBWComparison.T_centralizing_symbol
