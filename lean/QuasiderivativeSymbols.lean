import SymmetricDirectionalDerivative
import HamiltonianPBWComparison
import QuadraticShiftSymbols

/-! The leading symbol of the actual enveloping quasidifferential is
the classical directional derivative on the same matrix-unit quotient. -/
namespace QuasiderivativeSymbols

set_option backward.isDefEq.respectTransparency false

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open HamiltonianPBWComparison EnvelopingDifferentials
open SymmetricDirectionalDerivative SymmetricTranslation

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

local notation "ℰ" => envelopingRelations (K := K) m n

def coordinateOffset (a : Root m n) : Offset K m n :=
  fun i => if i = a then 1 else 0

omit [IsCharP K 0] in
private theorem coordinateOffset_even (a b : Root m n) (ha : rootParity a = false) :
    evenOffset (coordinateOffset (K := K) a) b = if b = a then 1 else 0 := by
  by_cases e : b = a
  · subst b
    simp [coordinateOffset, evenOffset, ha]
  · cases h : rootParity b <;> simp [coordinateOffset, evenOffset, h, e]

omit [IsCharP K 0] in
private theorem coordinate_scalar (a : Root m n) (k : K) :
    coordinate a (coeff (S := ℰ) k) = 0 := by
  simp [coordinate, delta_coeff, QuantumDefect.signed, AddCommGroup.neg_zero]

omit [IsCharP K 0] in
private theorem sWord_snoc (w : List (Root m n)) (b : Root m n) :
    sWord (K := K) (w ++ [b]) = sWord w * sGen b := by
  simp only [sWord, PBWFiltration.wordValue, sGen, PBWSpanning.wordValue_append, PBWSpanning.wordValue,
    Semiring.mul_one, unit]

private theorem add_snoc_induction {I : Type} {P : List I → Prop}
    (empty : P []) (next : ∀ w b, P w → P (w ++ [b])) (w : List I) : P w := by
  have h : ∀ v : List I, P (v.reverse) := by
    intro v
    induction v with
    | nil => exact empty
    | cons b v ih =>
      rw [List.reverse_cons]
      exact next v.reverse b ih
  simpa only [List.reverse_reverse] using h w.reverse

theorem coordinate_word_symbol (a : Root m n) (ha : rootParity a = false)
    (w : List (Root m n)) :
    σ (w.length-1) (coordinate a (uWord (K := K) w))
      (coordinate_degree_lower a (uWord_span w)) =
       differentiate (coordinateOffset a) (sWord w) := by
  refine add_snoc_induction (P := fun w => σ (w.length-1) (coordinate a (uWord (K := K) w))
    (coordinate_degree_lower a (uWord_span w)) = differentiate (coordinateOffset a) (sWord w)) ?_ ?_ w
  · change σ 0 (coordinate a (1 : Enveloping K m n)) _ = differentiate (coordinateOffset a) (1 : Symmetric K m n)
    have hz : differentiate (coordinateOffset a) (1 : Symmetric K m n) = 0 := rfl
    rw [hz]
    exact (symbol_congr _ .zero (coordinate_scalar a 1)).trans (symbol_zero 0)
  · intro w b ih
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    have value (w : List (Root m n)) : EnvelopingDifferentials.wordValue (K := K) w = uWord w := rfl
    have recurrence := coordinate_word_append (K := K) a b w
    simp only [value] at recurrence
    let tail := if a = b then uWord (K := K) w else 0
    have htail : Span true w.length tail := by
      unfold tail
      split
      · exact uWord_span w
      · exact .zero
    have htail_symbol :
        σ w.length tail htail =
          sWord (K := K) w * differentiate (coordinateOffset a) (sGen b) := by
      rw [sGen, differentiate_gen, coordinateOffset_even a b ha]
      by_cases eq : a = b
      · subst b
        simp only [eq_self, ite_true, coeff_one, Semiring.mul_one]
        exact (symbol_congr htail (uWord_span w) (ite_eq_left rfl)).trans (symbol_word w)
      · have rev : b ≠ a := Ne.symm eq
        simp only [rev, ite_false, coeff_zero, Semiring.mul_zero]
        exact (symbol_congr _ .zero (ite_eq_right eq)).trans (symbol_zero _)
    have hprod : Span true w.length (coordinate a (uWord (K := K) w) * uGen b) := by
      cases w with
      | nil =>
        change Span true 0 (coordinate a (1 : Enveloping K m n) * uGen b)
        rw [show coordinate a (1 : Enveloping K m n) = 0 from coordinate_scalar a (1 : K), Semiring.zero_mul]
        exact .zero
      | cons x w =>
        have h := span_mul (K := K) true (coordinate_degree_lower a (uWord_span (x::w))) (uGen_span b)
        simpa only [List.length_cons, Nat.add_sub_cancel] using h
    have hprod_symbol :
        σ w.length _ hprod = differentiate (coordinateOffset a) (sWord w) * sGen b := by
      cases w with
      | nil =>
        change σ 0 (coordinate a (1 : Enveloping K m n) * uGen b) _ =
          differentiate (coordinateOffset a) (1 : Symmetric K m n) * sGen b
        have hz : differentiate (coordinateOffset a) (1 : Symmetric K m n) = 0 := rfl
        rw [hz, Semiring.zero_mul]
        exact (symbol_congr _ .zero (by rw [show coordinate a (1 : Enveloping K m n) = 0 from coordinate_scalar a (1 : K), Semiring.zero_mul])).trans (symbol_zero 0)
      | cons x w =>
        rw [symbol_mul_at (coordinate_degree_lower a (uWord_span (x::w))) (uGen_span b)
          (by simp) hprod, ih, symbol_generator]
    rw [sWord_snoc, differentiate_mul]
    rw [← hprod_symbol, ← htail_symbol, ← symbol_add hprod htail]
    apply symbol_congr_below
    have error :=
      (EnvelopingPBWBasis.differentialModel (K := K) (m := m) (n := n)).correction_below a b w
    change Below true w.length (append_correction a b (uWord w)) at error
    have eq : coordinate a (uWord (K := K) (w++[b])) -
        (coordinate a (uWord w) * uGen b + tail) = -append_correction a b (uWord w) := by
      change coordinate a (uWord (K := K) (w++[b])) -
        (coordinate a (uWord w) * E b + (if a = b then uWord w else 0)) = _
      rw [recurrence]
      by_cases e : a = b
      · subst b
        simp [ha, QuantumDefect.signed]
        grind
      · simp only [e, ite_false]
        grind
    rw [eq]
    exact below_neg true _ error


private theorem symbol_vanishes {d : Nat} {x : Enveloping K m n}
    (hx : Span true d x) (h : Below true d x) : σ d x hx = 0 := by
  have eq : x-0=x := by grind
  have hh : Below true d (x-0) := by rwa [eq]
  exact (symbol_congr_below hx .zero hh).trans (symbol_zero d)

omit [IsCharP K 0] in
private theorem differentiate_zero (c : Offset K m n) :
    differentiate c (0 : Symmetric K m n) = 0 := rfl

omit [IsCharP K 0] in
private theorem differentiate_neg (c : Offset K m n) (x : Symmetric K m n) :
    differentiate c (-x) = -differentiate c x :=
  Quot.inductionOn x (fun _ => rfl)

omit [IsCharP K 0] in
private theorem differentiate_scale (c : Offset K m n) (k : K) (x : Symmetric K m n) :
    differentiate c (coeff k * x) = coeff k * differentiate c x := by
  rw [differentiate_mul, differentiate_coeff, Semiring.zero_mul, AddCommMonoid.zero_add]

/-- At every positive filtration stage, the symbol map intertwines an
even coordinate quasiderivative and its ordinary differentiation. -/
theorem coordinate_symbol (a : Root m n) (ha : rootParity a = false)
    (d : Nat) (x : Enveloping K m n) (hx : Span true (d+1) x) :
    σ d (coordinate a x) (coordinate_degree_lower a hx) =
      differentiate (coordinateOffset a) (σ (d+1) x hx) := by
  induction hx with
  | zero =>
    have hz : coordinate a (0 : Enveloping K m n) = 0 := coordinate_scalar a 0
    rw [symbol_zero, differentiate_zero]
    exact (symbol_congr _ .zero hz).trans (symbol_zero d)
  | word w hw ordered =>
    change σ d (coordinate a (uWord w)) _ = differentiate (coordinateOffset a) (σ (d+1) (uWord w) _)
    by_cases exactDegree : w.length = d+1
    · cases w with
      | nil => simp at exactDegree
      | cons b w =>
        have e : w.length = d := by simpa only [List.length_cons, Nat.succ.injEq] using exactDegree
        subst d
        exact (coordinate_word_symbol a ha (b::w)).trans
          (congrArg (differentiate (coordinateOffset a)) (symbol_word (K := K) (b::w)).symm)
    · have hlt : w.length ≤ d := by omega
      have hb : Below true (d+1) (uWord (K := K) w) := (uWord_span w).mono hlt
      have hc : Below true d (coordinate a (uWord (K := K) w)) :=
        (EnvelopingPBWBasis.differentialModel (K := K) (m := m) (n := n)).derivative_lower a hb
      rw [symbol_vanishes _ hb, differentiate_zero]
      exact symbol_vanishes _ hc
  | @add x y hx hy ihx ihy =>
    let dx : Span true d (coordinate a x) := coordinate_degree_lower a hx
    let dy : Span true d (coordinate a y) := coordinate_degree_lower a hy
    calc
      _ = σ d (coordinate a x + coordinate a y) (.add dx dy) :=
        symbol_congr _ _ (coordinate_add a x y)
      _ = _ := by
        rw [symbol_add dx dy, symbol_add hx hy, differentiate_add, ihx, ihy]
  | @neg x hx ih =>
    let dx : Span true d (coordinate a x) := coordinate_degree_lower a hx
    calc
      _ = σ d (-coordinate a x) (.neg dx) := symbol_congr _ _ (coordinate_neg a x)
      _ = _ := by rw [symbol_neg dx, symbol_neg hx, differentiate_neg, ih]
  | @smul x c hc hx ih =>
    obtain ⟨k, rfl⟩ := hc
    let dx : Span true d (coordinate a x) := coordinate_degree_lower a hx
    calc
      _ = σ d (coeff (S := ℰ) k * coordinate a x) (.smul ⟨k,rfl⟩ dx) :=
        symbol_congr _ _ (coordinate_coeff_mul a k x)
      _ = _ := by rw [symbol_scale k dx, symbol_scale k hx, differentiate_scale, ih]


abbrev Index (m n : Nat) := Fin (m+n)

def directionWeight (mu : Index m n → K) (i : Index m n) : K :=
  QuantumDefect.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (mu i)

private def sumClassical (mu : Index m n → K) (indices : List (Index m n))
    (x : Symmetric K m n) : Symmetric K m n :=
  SuperTensorTrace.summation indices (fun i =>
    coeff (directionWeight mu i) * differentiate (coordinateOffset (i,i)) x)

omit [IsCharP K 0] in
private theorem sumClassical_coeff (mu : Index m n → K) (indices : List (Index m n)) (k : K) :
    sumClassical mu indices (coeff (S := symmetricRelations (K := K) m n) k) = 0 := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change coeff _ * differentiate _ (coeff k) + sumClassical mu indices (coeff k) = 0
    rw [differentiate_coeff, Semiring.mul_zero, AddCommMonoid.zero_add, ih]

omit [IsCharP K 0] in
private theorem sumClassical_add (mu : Index m n → K) (indices : List (Index m n))
    (x y : Symmetric K m n) :
    sumClassical mu indices (x+y) = sumClassical mu indices x + sumClassical mu indices y := by
  induction indices with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i indices ih =>
    change coeff _ * differentiate _ (x+y) + sumClassical mu indices (x+y) =
      (coeff _ * differentiate _ x + sumClassical mu indices x) +
        (coeff _ * differentiate _ y + sumClassical mu indices y)
    rw [differentiate_add, Semiring.left_distrib, ih]
    grind

omit [IsCharP K 0] in
private theorem sumClassical_neg (mu : Index m n → K) (indices : List (Index m n))
    (x : Symmetric K m n) :
    sumClassical mu indices (-x) = -sumClassical mu indices x := by
  induction indices with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons i indices ih =>
    change coeff _ * differentiate _ (-x) + sumClassical mu indices (-x) =
      -(coeff _ * differentiate _ x + sumClassical mu indices x)
    rw [differentiate_neg, Ring.mul_neg, ih, AddCommGroup.neg_add]

omit [IsCharP K 0] in
private theorem sumClassical_mul (mu : Index m n → K) (indices : List (Index m n))
    (x y : Symmetric K m n) :
    sumClassical mu indices (x*y) = sumClassical mu indices x * y + x * sumClassical mu indices y := by
  induction indices with
  | nil => simp [sumClassical, SuperTensorTrace.summation, Semiring.zero_mul, Semiring.mul_zero,
      AddCommMonoid.zero_add]
  | cons i indices ih =>
    change coeff (directionWeight mu i) * differentiate (coordinateOffset (i,i)) (x*y) +
      sumClassical mu indices (x*y) =
      (coeff (directionWeight mu i) * differentiate (coordinateOffset (i,i)) x + sumClassical mu indices x) * y +
        x*(coeff (directionWeight mu i) * differentiate (coordinateOffset (i,i)) y + sumClassical mu indices y)
    simp only [differentiate_mul, ih, Semiring.left_distrib, Semiring.right_distrib]
    rw [← Semiring.mul_assoc (coeff (directionWeight mu i)) x,
      coeff_central _ (directionWeight mu i) x,
      Semiring.mul_assoc x, Semiring.mul_assoc (coeff (directionWeight mu i))]
    grind

omit [IsCharP K 0] in
private theorem sumClassical_gen_aux (mu : Index m n → K) (b : Root m n)
    (indices : List (Index m n)) (unique : indices.Nodup) :
    sumClassical mu indices (sGen b) =
      coeff (S := symmetricRelations (K := K) m n)
        (if b.1=b.2 ∧ b.1 ∈ indices then directionWeight mu b.1 else 0) := by
  induction indices with
  | nil => simp [sumClassical, SuperTensorTrace.summation]
  | cons i indices ih =>
    have odd : rootParity ((i,i) : Root m n) = false := Bool.xor_self _
    obtain ⟨avoid, unique⟩ := List.nodup_cons.mp unique
    change coeff (directionWeight mu i) * differentiate (coordinateOffset (i,i)) (sGen b) +
      sumClassical mu indices (sGen b) = _
    rw [sGen, differentiate_gen, coordinateOffset_even _ _ odd]
    change coeff _ * coeff _ + sumClassical mu indices (sGen b) = _
    rw [ih unique]
    by_cases same : b = (i,i)
    · subst b
      simp [avoid, coeff_one, coeff_zero, Semiring.mul_one, AddCommMonoid.add_zero]
    · have hnot : ¬ (b.1 = b.2 ∧ b.1 = i) := by
        intro ⟨eq, hi⟩
        exact same (Prod.ext hi (eq.symm.trans hi))
      by_cases diag : b.1 = b.2
      · have neq : b.2 ≠ i := fun hi => hnot ⟨diag, diag.trans hi⟩
        simp [same, diag, neq, List.mem_cons, coeff_zero, Semiring.mul_zero, AddCommMonoid.zero_add]
      · simp [same, diag, coeff_zero, Semiring.mul_zero, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
theorem diagonal_derivative_is_sum (mu : Index m n → K) (x : Symmetric K m n) :
    differentiate (diagonalOffset mu) x = sumClassical mu (List.finRange (m+n)) x := by
  refine Quot.inductionOn x ?_
  intro e
  change differentiate (diagonalOffset mu) (mk (S := symmetricRelations (K := K) m n) e) =
    sumClassical mu (List.finRange (m+n)) (mk e)
  induction e with
  | scalar k => rw [mk_scalar, differentiate_coeff, sumClassical_coeff]
  | generator b =>
    change differentiate (diagonalOffset mu) (sGen b) = sumClassical mu (List.finRange (m+n)) (sGen b)
    rw [sumClassical_gen_aux mu b _ (List.nodup_finRange _)]
    change differentiate (diagonalOffset mu) (gen b) = _
    rw [differentiate_gen, even_diagonalOffset, diagonalOffset]
    simp [directionWeight, List.mem_finRange, PBWSpanning.signed, QuantumDefect.signed]
  | add x y hx hy =>
    simp only [mk_add, differentiate_add, sumClassical_add, hx, hy]
  | neg x hx => simp only [mk_neg, differentiate_neg, sumClassical_neg, hx]
  | mul x y hx hy =>
    simp only [mk_mul, differentiate_mul, sumClassical_mul, hx, hy]

private def sumQuantum (mu : Index m n → K) (indices : List (Index m n))
    (x : Enveloping K m n) : Enveloping K m n :=
  SuperTensorTrace.summation indices (fun i => coeff (directionWeight mu i) * coordinate (i,i) x)

private theorem sumQuantum_span (mu : Index m n → K) (indices : List (Index m n))
    (d : Nat) (x : Enveloping K m n) (hx : Span true (d+1) x) :
    Span true d (sumQuantum mu indices x) := by
  induction indices with
  | nil => exact .zero
  | cons i indices ih =>
    exact .add (.smul ⟨directionWeight mu i,rfl⟩ (coordinate_degree_lower (i,i) hx)) ih

private theorem sum_symbol (mu : Index m n → K) (indices : List (Index m n))
    (d : Nat) (x : Enveloping K m n) (hx : Span true (d+1) x) :
    σ d (sumQuantum mu indices x) (sumQuantum_span mu indices d x hx) =
      sumClassical mu indices (σ (d+1) x hx) := by
  induction indices with
  | nil => exact symbol_zero d
  | cons i indices ih =>
    let hc : Span true d (coordinate (i,i) x) := coordinate_degree_lower (i,i) hx
    let hs : Span true d ((coeff (S := ℰ) (directionWeight mu i)) * coordinate (i,i) x) :=
      .smul ⟨directionWeight mu i,rfl⟩ hc
    change σ d ((coeff (S := ℰ) (directionWeight mu i)) * coordinate (i,i) x + sumQuantum mu indices x)
      (.add hs (sumQuantum_span mu indices d x hx)) =
      coeff (directionWeight mu i) * differentiate (coordinateOffset (i,i)) (σ (d+1) x hx) +
        sumClassical mu indices (σ (d+1) x hx)
    rw [symbol_add hs (sumQuantum_span mu indices d x hx), symbol_scale _ hc,
      coordinate_symbol (i,i) (Bool.xor_self _) d x hx, ih]

/-- At every positive PBW stage, Dμ induces differentiation
along the actual classical translation E ↦ E+μ. -/
theorem directional_symbol (mu : Index m n → K)
    (d : Nat) (x : Enveloping K m n) (hx : Span true (d+1) x) :
    σ d (QuadraticShiftSymbols.directional mu x) (QuadraticShiftSymbols.directional_degree_lower mu hx) =
      differentiate (diagonalOffset mu) (σ (d+1) x hx) := by
  rw [diagonal_derivative_is_sum]
  exact sum_symbol mu _ d x hx


omit [IsCharP K 0] in
private theorem same_degree {d e : Nat} {x : Enveloping K m n}
    (hd : Span true d x) (he : Span true e x) (same : d = e) :
    σ d x hd = σ e x he := by
  subst e
  rfl

/-- Iteration preserves the leading-symbol comparison at every stage,
including those where either principal symbol is zero. -/
theorem directional_iterate (mu : Index m n → K) (r d : Nat)
    (x : Enveloping K m n) (hx : Span true (d+r) x) :
    ∃ h : Span true d (QuantumDefect.iterate (QuadraticShiftSymbols.directional mu) x r),
      σ d _ h = QuantumDefect.iterate (differentiate (diagonalOffset mu)) (σ (d+r) x hx) r := by
  induction r generalizing d with
  | zero => exact ⟨hx, rfl⟩
  | succ r ih =>
    have hstart : Span true ((d+1)+r) x := hx.mono (by omega)
    obtain ⟨h,hs⟩ := ih (d+1) hstart
    let y := QuantumDefect.iterate (QuadraticShiftSymbols.directional mu) x r
    have same : σ ((d+1)+r) x hstart = σ (d+(r+1)) x hx := by
      exact same_degree hstart hx (by omega)
    have top := directional_symbol mu d y h
    change σ d (QuadraticShiftSymbols.directional mu y) _ =
      differentiate (diagonalOffset mu) (σ (d+1) y h) at top
    rw [hs, same] at top
    exact ⟨QuadraticShiftSymbols.directional_degree_lower mu h, top⟩

end QuasiderivativeSymbols

#print axioms QuasiderivativeSymbols.coordinate_word_symbol
#print axioms QuasiderivativeSymbols.coordinate_symbol
#print axioms QuasiderivativeSymbols.directional_symbol
#print axioms QuasiderivativeSymbols.directional_iterate
