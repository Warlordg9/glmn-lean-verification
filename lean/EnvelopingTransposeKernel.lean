import EnvelopingTranspose
import ShiftCentralizerAssembly
import GeneralRank

/-! Transposition preserves the PBW filtration, induces ordinary
transposition on the associated graded, and fixes the quadratic shifts. -/
namespace EnvelopingTransposeKernel

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration HamiltonianPBWComparison
open EnvelopingTranspose
open SymmetricSupertranspose (transpose)
open ShiftCentralizerAssembly (ClassicalKernel QuantumKernel symbol_in_classical_kernel
  difference_below_of_symbol_eq)
open SuperTensorTrace (summation)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "𝒰" => Enveloping K m n
local notation "𝒮" => Symmetric K m n
local notation "I" => Fin (m+n)

private theorem transpose_word_span (w : List (Root m n)) (d : Nat) (hw : w.length≤d) :
    Span true d (transposition true (uWord (K := K) w)) := by
  rw [uWord,transpose_word]
  exact word_spans true _ _ (by simpa only [List.length_map,List.length_reverse] using hw)

/-- The order-reversing involution preserves every filtration stage. -/
theorem transpose_span {d : Nat} {x : 𝒰} (hx : Span true d x) :
    Span true d (transposition true x) := by
  induction hx with
  | zero => exact .zero
  | word w hw _ => exact transpose_word_span w d hw
  | add _ _ ax ay =>
    rw [transpose_add]
    exact .add ax ay
  | neg _ ax =>
    rw [transpose_neg]
    exact .neg ax
  | smul h _ ax =>
    obtain ⟨c,rfl⟩ := h
    rw [transpose_scale]
    exact .smul ⟨c,rfl⟩ ax

private theorem symbol_of_below {d : Nat} {x : 𝒰} (hx : Span true d x)
    (below : Below true d x) : σ d x hx = 0 := by
  apply (symbol_congr_below hx (.zero) _).trans (symbol_zero d)
  have eq : x-0=x := by grind
  rwa [eq]

private theorem transpose_symbol_word (w : List (Root m n)) (d : Nat) (hw : w.length≤d)
    (hx : Span true d (uWord (K := K) w)) :
    σ d (transposition true (uWord w)) (transpose_word_span w d hw) =
      transposition false (σ d (uWord w) hx) := by
  by_cases exactDegree : w.length=d
  · subst d
    let v := w.reverse.map transpose
    have same : v.length=w.length := by simp [v]
    have equation : transposition true (uWord (K := K) w) = uWord v := transpose_word true w
    rw [symbol_word w, sWord, transpose_word]
    change σ w.length _ _ = sWord v
    apply Eq.trans (symbol_congr _ _ equation)
    have degree : ∀ i (hi : v.length=i), σ i (uWord (K := K) v)
        (hi ▸ uWord_span v) = sWord v := by
      intro i hi
      subst i
      exact symbol_word v
    exact degree _ same
  · cases d with
    | zero => omega
    | succ d =>
      have small : w.length≤d := by omega
      have a : Below true (d+1) (uWord (K := K) w) := word_spans true _ _ small
      have b : Below true (d+1) (transposition true (uWord (K := K) w)) :=
        transpose_word_span w d small
      rw [symbol_of_below _ a,symbol_of_below _ b]
      rfl

/-- Its PBW symbol is ordinary transposition on the symmetric algebra. -/
theorem transpose_symbol {d : Nat} {x : 𝒰} (hx : Span true d x) :
    σ d (transposition true x) (transpose_span hx) = transposition false (σ d x hx) := by
  induction hx with
  | zero =>
    change σ d (0 : 𝒰) .zero = transposition false (σ d (0 : 𝒰) .zero)
    rw [symbol_zero]
    rfl
  | word w hw _ => exact transpose_symbol_word w d hw _
  | @add x y hx hy ax ay =>
    have eq := transpose_add true x y
    exact (symbol_congr _ (.add (transpose_span hx) (transpose_span hy)) eq).trans
      (by rw [symbol_add (transpose_span hx) (transpose_span hy),ax,ay,symbol_add hx hy,transpose_add])
  | @neg x hx ax =>
    have eq := transpose_neg true x
    exact (symbol_congr _ (.neg (transpose_span hx)) eq).trans
      (by rw [symbol_neg (transpose_span hx),ax,symbol_neg hx,transpose_neg])
  | @smul x a ha hx ax =>
    obtain ⟨c,rfl⟩ := ha
    have eq := transpose_scale true c x
    exact (symbol_congr _ (.smul ⟨c,rfl⟩ (transpose_span hx)) eq).trans
      (by rw [symbol_scale c (transpose_span hx),ax,symbol_scale c hx,transpose_scale])

omit [IsCharP K 0] in
theorem transpose_T (mu : I → K) (i : I) :
    transposition true (QuadraticShiftSymbols.T mu i) = QuadraticShiftSymbols.T mu i := by
  let c (j : I) : K :=
    (QuantumDefect.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (1 : K)*
      QuantumDefect.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) j) (1 : K))/(mu i-mu j)
  let term (j : I) : MatAlgebra K m n true := coeff (c j) * (unit (K := K) true (i,j)*unit true (j,i))
  change transposition true (summation (QuadraticShiftSymbols.offDiagonal i) term) =
    summation (QuadraticShiftSymbols.offDiagonal i) term
  have fixed (j : I) : transposition true (term j) = term j := by
    unfold term
    rw [transpose_scale,transpose_mul,transpose_unit,transpose_unit]
    rfl
  generalize QuadraticShiftSymbols.offDiagonal i = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    change transposition true (term j+summation js term) = term j+summation js term
    rw [transpose_add,fixed,ih]

omit [IsCharP K 0] in
theorem transpose_quantumKernel (mu : I → K) {x : 𝒰} (hx : QuantumKernel mu x) :
    QuantumKernel mu (transposition true x) := by
  intro i
  have eq := congrArg (transposition true) (hx i)
  rw [transpose_mul,transpose_mul,transpose_T] at eq
  exact eq.symm

private theorem neg_eigenvector_zero (x : 𝒰) (eq : x = -x) : x = 0 := by
  let c : K := (1 : K)+1
  have nz : c ≠ 0 := by
    intro impossible
    have e := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at e
    exact (by decide : ¬ (2 % 0 = 0)) (e.1 impossible)
  have doubled : x+x = 0 :=
    (congrArg (fun y : 𝒰 => y+x) eq).trans (AddCommGroup.neg_add_cancel _)
  have killed : (coeff c : 𝒰)*x = 0 := by
    change (coeff ((1 : K)+1) : 𝒰)*x = 0
    rw [coeff_add,Semiring.right_distrib,coeff_one,Semiring.one_mul,doubled]
  have result := congrArg (fun y : 𝒰 => (coeff c⁻¹ : 𝒰)*y) killed
  change (coeff c⁻¹ : 𝒰)*((coeff c : 𝒰)*x) = (coeff c⁻¹ : 𝒰)*0 at result
  rwa [← Semiring.mul_assoc,← coeff_mul,CommSemiring.mul_comm c⁻¹ c,
    Field.mul_inv_cancel nz,coeff_one,Semiring.one_mul,Semiring.mul_zero] at result

/-- If ordinary transposition fixes the classical quadratic kernel, it
fixes the full filtered quantum kernel as well. -/
theorem transpose_fixed_of_classical_fixed (mu : I → K)
    (fixed : ∀ {s : 𝒮}, ClassicalKernel mu s → transposition false s=s)
    {x : 𝒰} (hx : QuantumKernel mu x) : transposition true x = x := by
  apply GeneralRank.fixed_by_filtered_involution
    (QuantumKernel mu) (transposition true) (fun _ _ => FilteredCentralizer.centralizes_sub _)
    (fun _ => transpose_quantumKernel mu) (transpose_sub true) _ _ x hx
  · intro y _
    exact transpose_involution true y
  · intro y ker odd
    obtain ⟨d,bound⟩ := exhaustive true y
    have elim : ∀ (d : Nat) (y : 𝒰), Span true d y → QuantumKernel mu y →
        transposition true y = -y → y=0 := by
      intro d
      induction d with
      | zero =>
        intro y h hy odd
        have hs := fixed (symbol_in_classical_kernel mu h hy)
        have e := (transpose_symbol h).trans hs
        have e' := (symbol_congr (transpose_span h) (.neg h) odd).symm.trans e
        have lower := difference_below_of_symbol_eq 0 (-y) y (.neg h) h e'
        change -y-y=0 at lower
        have t : y = -y := by grind
        exact neg_eigenvector_zero y t
      | succ d ih =>
        intro y h hy odd
        have hs := fixed (symbol_in_classical_kernel mu h hy)
        have e := (transpose_symbol h).trans hs
        have e' := (symbol_congr (transpose_span h) (.neg h) odd).symm.trans e
        have lower : Span true d (-y-y) := difference_below_of_symbol_eq (d+1) (-y) y (.neg h) h e'
        let c : K := ((1 : K)+1)⁻¹
        have nz : (1 : K)+1 ≠ 0 := by
          intro impossible
          have e := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
          rw [Semiring.ofNat_succ (α := K) 1] at e
          exact (by decide : ¬ (2 % 0 = 0)) (e.1 impossible)
        have scaled : Span true d ((coeff (-c) : 𝒰)*(-y-y)) := .smul ⟨-c,rfl⟩ lower
        have e'' : (coeff (-c) : 𝒰)*(-y-y)=y := by
          have ds : -y-y= -((coeff ((1 : K)+1) : 𝒰)*y) := by
            rw [coeff_add,coeff_one,Semiring.right_distrib,Semiring.one_mul,
              AddCommGroup.neg_add,AddCommGroup.sub_eq_add_neg]
          rw [ds,coeff_neg,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg,
            ← Semiring.mul_assoc,← coeff_mul,CommSemiring.mul_comm c,
            show ((1 : K)+1)*c=1 from Field.mul_inv_cancel nz,coeff_one,Semiring.one_mul]
        exact ih y (e'' ▸ scaled) hy odd
    exact elim d y bound ker odd

end EnvelopingTransposeKernel

#print axioms EnvelopingTransposeKernel.transpose_symbol
#print axioms EnvelopingTransposeKernel.transpose_fixed_of_classical_fixed
