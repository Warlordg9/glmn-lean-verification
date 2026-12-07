import OddTruncatedAlgebra
import QuadraticBerezinianCorrection
import SymmetricPoissonParity

/-! The sign and quartic vanishing in the Schur trace calculation are
verified in the concrete symmetric superalgebra modulo the fourth odd
filtration term. -/
namespace OddTruncatedSchurTrace

open Lean.Grind TensorPresentation
open SymmetricHamiltonian
open HamiltonianPBWComparison (sWord)
open SymmetricPoissonLaws (Homogeneous Signed)
open PBWSupercommutator (wordParity)
open OddTruncatedAlgebra
open QuadraticBerezinianCorrection

variable {K : Type} [Field K] {m n : Nat}

private theorem twist_twist (p q : Bool) (x : Symmetric K m n) :
    twist p (twist q x) = twist (xor p q) x := by
  cases p <;> cases q
  · change twist false (twist false x) = twist false x
    exact twist_even _
  · change twist false (twist true x) = twist true x
    exact twist_even _
  · change twist true (twist false x) = twist true x
    rw [twist_even]
  · rw [show xor true true = false from rfl, twist_even]
    refine Quot.inductionOn x ?_
    intro e
    change twist true (twist true (mk e)) = mk e
    induction e with
    | scalar c => exact (congrArg (twist true) (twist_coeff true c)).trans (twist_coeff true c)
    | generator a =>
      change twist true (twist true (gen a)) = gen a
      rw [twist_gen]
      cases ha : rootParity a <;>
        simp [ha, PBWSpanning.signed, twist_gen, twist_neg, AddCommGroup.neg_neg]
    | add a b ha hb => rw [mk_add, twist_add, twist_add, ha, hb]
    | neg a ha => rw [mk_neg, twist_neg, twist_neg, ha]
    | mul a b ha hb => rw [mk_mul, twist_mul, twist_mul, ha, hb]

private theorem word_twist_commutes (w : List (Root m n)) (y : Symmetric K m n) :
    sWord w * twist (wordParity w) y = y * sWord w := by
  induction w generalizing y with
  | nil =>
    change 1 * twist false y = y * 1
    rw [twist_even, Semiring.one_mul, Semiring.mul_one]
  | cons a w ih =>
    let X : Symmetric K m n := gen a
    let W : Symmetric K m n := sWord w
    change (X * W) * twist (xor (rootParity a) (wordParity w)) y = y * (X * W)
    have wt (z : Symmetric K m n) : W * twist (wordParity w) z = z * W := ih z
    have xt : X * twist (rootParity a) y = y * X := generator_twist_commutes a y
    have twistOrder : xor (wordParity w) (rootParity a) =
        xor (rootParity a) (wordParity w) := by
      cases wordParity w <;> cases rootParity a <;> rfl
    rw [← twistOrder, ← twist_twist, Semiring.mul_assoc, wt, ← Semiring.mul_assoc,
      xt, Semiring.mul_assoc]

theorem homogeneous_twist_commutes {p : Bool} {x : Symmetric K m n}
    (hx : Homogeneous p x) (y : Symmetric K m n) :
    x * twist p y = y * x := by
  obtain ⟨words, rfl, hw⟩ := hx
  induction words with
  | nil =>
    change 0 * twist p y = y * 0
    rw [Semiring.zero_mul, Semiring.mul_zero]
  | cons t words ih =>
    let W : Symmetric K m n := sWord t.2.val
    let V : Symmetric K m n := PBWFiltration.combination false words
    have hW : W * twist p y = y * W := by
      have h := word_twist_commutes t.2.val y
      rwa [hw t (by simp)] at h
    have hV : V * twist p y = y * V := ih (fun z hz => hw z (by simp [hz]))
    change ((coeff t.1 : Symmetric K m n) * W + V) * twist p y =
      y * ((coeff t.1 : Symmetric K m n) * W + V)
    rw [Semiring.right_distrib, Semiring.left_distrib, hV, Semiring.mul_assoc, hW,
      ← Semiring.mul_assoc, ← Semiring.mul_assoc, coeff_central]

private theorem word_odd_count (w : List (Root m n)) (p : wordParity w = true) :
    1 ≤ w.countP rootParity := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases ha : rootParity a
    · have hp : wordParity w = true := by
        simpa [PBWSupercommutator.wordParity, PBWDeletion.wordParity, ha] using p
      simpa only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih hp
    · simp [ha]

theorem homogeneous_odd_span {x : Symmetric K m n} (hx : Homogeneous true x) :
    OddFiltration.OddSpan 1 x := by
  obtain ⟨words, rfl, hw⟩ := hx
  induction words with
  | nil => exact OddFiltration.OddSpan.zero
  | cons t words ih =>
    change OddFiltration.OddSpan 1
      ((coeff t.1 : Symmetric K m n) * sWord t.2.val + PBWFiltration.combination false words)
    apply OddFiltration.OddSpan.add
    · exact .scalar t.1 (.word t.2.val (word_odd_count _ (hw t (by simp))))
    · exact ih (fun t ht => hw t (by simp [ht]))

def HomogeneousLift {k : Nat} (p : Bool) (q : Truncated K m n k) : Prop :=
  ∃ x : Symmetric K m n, Homogeneous p x ∧ project x = q

theorem central_of_even_lift {k : Nat} {a : Truncated K m n k}
    (even : HomogeneousLift false a) (x : Truncated K m n k) : a * x = x * a := by
  obtain ⟨a, ha, rfl⟩ := even
  obtain ⟨x, rfl⟩ := TwoSidedIdealQuotient.mk_surjective (stage k) x
  have eq := homogeneous_twist_commutes ha x
  rw [twist_even] at eq
  exact congrArg (project (k := k)) eq

theorem anti_of_odd_lifts {k : Nat} {a b : Truncated K m n k}
    (oddA : HomogeneousLift true a) (oddB : HomogeneousLift true b) : a * b = -(b * a) := by
  obtain ⟨a, ha, rfl⟩ := oddA
  obtain ⟨b, hb, rfl⟩ := oddB
  have eq := homogeneous_twist_commutes ha b
  rw [SymmetricPoissonParity.twist_homogeneous true true hb] at eq
  change a * (-b) = b * a at eq
  rw [Ring.mul_neg] at eq
  have h : a * b = -(b * a) := by grind only
  exact congrArg (project (k := k)) h

theorem odd_ideal_of_odd_lift {k : Nat} {a : Truncated K m n k}
    (odd : HomogeneousLift true a) : FromOddIdeal a := by
  obtain ⟨a, ha, rfl⟩ := odd
  exact ⟨a, homogeneous_odd_span ha, rfl⟩

/-- All supercommutative sign and filtration hypotheses of the quadratic
Schur-trace theorem follow from the parity of the matrix entries in the
concrete quotient of the symmetric algebra. -/
theorem schur_trace_in_concrete_quotient {r s : Nat}
    (a aNew aInv : Matrix (Truncated K m n 4) r r)
    (d dNew dInv : Matrix (Truncated K m n 4) s s)
    (b u : Matrix (Truncated K m n 4) r s)
    (c v : Matrix (Truncated K m n 4) s r)
    (aEven : ∀ i j, HomogeneousLift false (a i j))
    (dInvEven : ∀ i j, HomogeneousLift false (dInv i j))
    (aRight : mul a aInv = identity r)
    (dRight : mul d dInv = identity s) (dLeft : mul dInv d = identity s)
    (bOdd : ∀ i j, HomogeneousLift true (b i j))
    (cOdd : ∀ i j, HomogeneousLift true (c i j))
    (uOdd : ∀ i j, HomogeneousLift true (u i j))
    (vOdd : ∀ i j, HomogeneousLift true (v i j))
    (h : blockMul ⟨a, b, c, d⟩ (normalizedChange u v) =
      blockMul (normalizedChange u v) (blockDiagonal aNew dNew)) :
    trace (mul aInv (matrixSub aNew a)) - trace (mul dInv (matrixSub dNew d)) =
      -trace (mul aInv (mul b (mul dInv c))) :=
  schur_trace_of_intertwining a aNew aInv d dNew dInv b u c v
    (fun i j => central_of_even_lift (aEven i j))
    (fun i j => central_of_even_lift (dInvEven i j))
    aRight dRight dLeft
    (fun i j k l => anti_of_odd_lifts (uOdd i j) (vOdd k l))
    FromOddIdeal (fun i j => odd_ideal_of_odd_lift (bOdd i j))
    (fun i j => odd_ideal_of_odd_lift (cOdd i j))
    (fun i j => odd_ideal_of_odd_lift (uOdd i j))
    (fun i j => odd_ideal_of_odd_lift (vOdd i j))
    four_odd_factors_zero h

end OddTruncatedSchurTrace

#print axioms OddTruncatedSchurTrace.homogeneous_twist_commutes
#print axioms OddTruncatedSchurTrace.homogeneous_odd_span
#print axioms OddTruncatedSchurTrace.schur_trace_in_concrete_quotient
