import HessenbergEvenLifting
import GlOneOneClassicalCentralizer

/-! The positive Hessenberg lift in the first mixed rank. The explicit
description of the classical centralizer makes the lift global. -/
namespace GlOneOnePositiveLift

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open GlOneOne GlOneOneModule
open QuasiderivativeShiftAlgebra ShiftCentralizerAssembly
open SymmetricOffDiagonal (project project_combination)

attribute [local instance] Semiring.npow
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0]
local notation "𝒮" => MatAlgebra K 1 1 false
local notation "Generated" => ClassicalGenerated (m := 1) (n := 1)

omit [IsCharP K 0] in
private theorem scale_generated (mu : Fin 2 → K) (c : K) {d : Nat} {x : 𝒮}
    (generated : Generated mu d x) :
    Generated mu d ((coeff c : 𝒮)*x) := by
  have product := ClassicalGenerated.mul (.scalar (m := 1) (n := 1) (mu := mu) c) generated
  simpa only [Nat.zero_add] using product

omit [IsCharP K 0] in
private theorem zero_generated (mu : Fin 2 → K) (d : Nat) :
    Generated mu d (0 : 𝒮) := by
  have seed := ClassicalGenerated.differentiate (m := 1) (n := 1) (mu := mu) d 0
  have h := scale_generated mu 0 seed
  rw [coeff_zero,Semiring.zero_mul] at h
  exact h

/-- At simple spectrum, the odd pair is an invertible scalar multiple of `G_0`. -/
theorem pair_generated (mu : Fin 2 → K) (simple : Function.Injective mu) :
    Generated mu 2 (pair (K := K) false) := by
  let delta := mu 0-mu 1
  let c : K := (-1)/delta
  have distinct : mu 0 ≠ mu 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (simple h)
  have delta_ne_zero : delta ≠ 0 := fun h => distinct (AddCommGroup.sub_eq_zero_iff.1 h)
  have nonzero : c ≠ 0 := GlOneOneCentralizer.neg_one_div_ne_zero delta delta_ne_zero
  have formula : QuadraticShiftSymbols.G (m := 1) (n := 1) mu 0 =
      (coeff c : 𝒮) * pair (K := K) false := by
    change (coeff c : 𝒮)*pair (K := K) false+0 = _
    exact AddCommMonoid.add_zero _
  have g := TraceMomentsAssembly.quadratic_generated (m := 1) (n := 1) mu simple 0
  rw [formula] at g
  have mul := scale_generated mu c⁻¹ g
  rwa [← Semiring.mul_assoc,← coeff_mul,Field.inv_mul_cancel nonzero,coeff_one,
    Semiring.one_mul] at mul

omit [IsCharP K 0] in
private theorem power_generated (mu : Fin 2 → K) (x : 𝒮)
    (hx : Generated mu 1 x) (r : Nat) :
    Generated mu r (x^r) := by
  induction r with
  | zero => simpa only [Semiring.pow_zero,coeff_one] using
      ClassicalGenerated.scalar (m := 1) (n := 1) (mu := mu) (1 : K)
  | succ r ih =>
    rw [Semiring.pow_succ]
    exact .mul ih hx

private theorem monomial_generated (mu : Fin 2 → K) (simple : Function.Injective mu)
    (tag : GlOneOneModule.Tag) :
    Generated mu (GlOneOneModule.word tag).length (GlOneOneModule.value false tag) := by
  have aG := TraceMomentsAssembly.diagonal_generated (m := 1) (n := 1) mu simple 0
  have bG := TraceMomentsAssembly.diagonal_generated (m := 1) (n := 1) mu simple 1
  obtain ⟨r,s,e⟩ := tag
  have evenPart := ClassicalGenerated.mul (power_generated mu (a false) aG r)
    (power_generated mu (b false) bG s)
  cases e with
  | false =>
    simpa [GlOneOneModule.word,GlOneOneModule.value,Semiring.mul_one] using evenPart
  | true =>
    have h := ClassicalGenerated.mul evenPart (pair_generated mu simple)
    simpa [GlOneOneModule.word,GlOneOneModule.value,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using h

omit [IsCharP K 0] in
private theorem eval_to_words (xs : List (K × GlOneOneModule.Tag)) :
    FilteredFreeness.evaluate false (GlOneOneModule.value false) xs =
      combination false (xs.map (fun x => (x.1,GlOneOneModule.indexWord x.2))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (coeff x.1 : 𝒮)*GlOneOneModule.value false x.2+
      FilteredFreeness.evaluate false (GlOneOneModule.value false) xs =
      coeff x.1*wordValue false (GlOneOneModule.indexWord x.2).val+
        combination false (xs.map (fun t => (t.1,GlOneOneModule.indexWord t.2)))
    rw [GlOneOneModule.value_ordered,ih]

private theorem generated_in_degree (mu : Fin 2 → K) (simple : Function.Injective mu)
    (d : Nat) (xs : List (K × GlOneOneModule.Tag)) :
    Generated mu d (combination false
      ((xs.map (fun t => (t.1,GlOneOneModule.indexWord t.2))).filter
        (fun a => a.2.val.length == d))) := by
  induction xs with
  | nil => exact zero_generated mu d
  | cons t xs ih =>
    by_cases len : (GlOneOneModule.word t.2).length = d
    · simp only [List.map_cons,List.filter_cons,
        show ((GlOneOneModule.indexWord t.2).val.length == d) = true by simp [GlOneOneModule.indexWord,len],
        ↓reduceIte]
      change Generated mu d
        ((coeff t.1 : 𝒮)*wordValue false (GlOneOneModule.indexWord t.2).val + _)
      rw [← GlOneOneModule.value_ordered]
      exact .add (scale_generated mu t.1 (len ▸ monomial_generated mu simple t.2)) ih
    · simp only [List.map_cons,List.filter_cons,
        show ((GlOneOneModule.indexWord t.2).val.length == d) = false by simp [GlOneOneModule.indexWord,len],
        Bool.false_eq_true,↓reduceIte]
      exact ih

/-- The concrete gl(1|1) centralizer is generated in each homogeneous degree
by the two diagonal letters and the odd pair, all of which are generated
by the shifted supertraces. -/
theorem classical_generated_of_kernel (mu : Fin 2 → K) (simple : Function.Injective mu)
    (d : Nat) {x : 𝒮} (kernel : ClassicalKernel mu x)
    (homogeneous : SymmetricHomogeneousPieces.Homogeneous d x) :
    Generated mu d x := by
  have distinct : mu 0 ≠ mu 1 := fun eq => (by decide : (0 : Fin 2) ≠ 1) (simple eq)
  obtain ⟨ts, eq⟩ := (GlOneOneClassicalCentralizer.poisson_G_zero_iff_polynomial_pairs mu distinct x).1
    ((classical_kernel_iff (m := 1) (n := 1) mu x).1 kernel)
  obtain ⟨ws, degree, words⟩ := homogeneous
  let keep : RootWord 1 1 → Bool := fun w => w.val.length == d
  have fixed : project keep x = x := by
    rw [← words, project_combination, List.filter_eq_self.2]
    intro t ht
    simpa only [keep,beq_iff_eq] using degree t ht
  have g := generated_in_degree mu simple d ts
  rw [← project_combination keep,← eval_to_words,eq,fixed] at g
  exact g

/-- The remaining predicate in the general comparison is true in
the first mixed rank. The global representative `y = x` works. -/
theorem positive_hessenberg_lift (mu : Fin 2 → K) (simple : Function.Injective mu) :
    HessenbergEvenLifting.PositiveHessenbergLift (m := 1) (n := 1) mu := by
  intro d q x _ _ _ kernel hom oddSpan
  exact ⟨x,classical_generated_of_kernel mu simple d kernel hom,oddSpan,rfl⟩

/-- Both constructions and the quadratic centralizers agree at simple
spectrum in gl(1|1), with the comparison quantified over the full algebras. -/
theorem comparison (mu : Fin 2 → K) (simple : Function.Injective mu) :
    HessenbergEvenLifting.Comparison (m := 1) (n := 1) mu :=
  HessenbergEvenLifting.comparison_of_positive_hessenberg_lift (m := 1) (n := 1) mu simple
    (positive_hessenberg_lift mu simple)

end GlOneOnePositiveLift

#print axioms GlOneOnePositiveLift.pair_generated
#print axioms GlOneOnePositiveLift.classical_generated_of_kernel
#print axioms GlOneOnePositiveLift.positive_hessenberg_lift
#print axioms GlOneOnePositiveLift.comparison
