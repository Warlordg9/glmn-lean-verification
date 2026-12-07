import HessenbergDeterminant
import MatrixSuperalgebra

/-!
# Adjugate action by Hessenberg elimination

A Hessenberg pencil with superdiagonal `-1` admits a division-free
formula for its determinant-scaled inverse. Its specialization at
a zero of the determinant factors into a right continuant vector and
one linear functional. Both inverse equations use the determinant of
the literal Hessenberg matrix.
-/
namespace HessenbergAdjugateOperator

open Lean.Grind
open SpectralBezoutian (hessenberg continuant continuant_succ continuant_zero
  hessenberg_interior_row hessenberg_last_row)
open MatrixSuperalgebra (sumAdd sumNeg leftSum)

variable {R : Type} [CommRing R]

def contract (n : Nat) (f : Nat → R) : R := ((List.range n).map f).sum

private theorem contract_congr {f g : Nat → R} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : contract n f = contract n g := by
  apply congrArg List.sum
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

private theorem contract_add (n : Nat) (f g : Nat → R) :
    contract n (fun i => f i + g i) = contract n f + contract n g :=
  sumAdd _ _ _

private theorem contract_sub (n : Nat) (f g : Nat → R) :
    contract n (fun i => f i - g i) = contract n f - contract n g := by
  simp only [contract, Ring.sub_eq_add_neg, sumAdd, sumNeg]

private theorem contract_scale (n : Nat) (s : R) (f : Nat → R) :
    contract n (fun i => s * f i) = s * contract n f := leftSum _ _ _

def matrixAction (lower : Nat → Nat → R) (n : Nat) (w : Nat → R) (i : Nat) : R :=
  contract n (fun j => hessenberg lower i j * w j)

theorem action_congr (lower : Nat → Nat → R) (n i : Nat) {w v : Nat → R}
    (same : ∀ j, j < n → w j = v j) :
    matrixAction lower n w i = matrixAction lower n v i := by
  apply contract_congr
  intro j hj
  rw [same j hj]

private theorem action_add (lower : Nat → Nat → R) (n i : Nat) (w v : Nat → R) :
    matrixAction lower n (fun j => w j + v j) i =
      matrixAction lower n w i + matrixAction lower n v i := by
  simp only [matrixAction, Semiring.left_distrib, contract_add]

private theorem action_sub (lower : Nat → Nat → R) (n i : Nat) (w v : Nat → R) :
    matrixAction lower n (fun j => w j - v j) i =
      matrixAction lower n w i - matrixAction lower n v i := by
  unfold matrixAction
  rw [← contract_sub]
  apply contract_congr
  intro j _
  grind only

private theorem action_scale (lower : Nat → Nat → R) (n i : Nat) (s : R) (w : Nat → R) :
    matrixAction lower n (fun j => s * w j) i = s * matrixAction lower n w i := by
  unfold matrixAction
  rw [← contract_scale n s (fun j => hessenberg lower i j * w j)]
  apply contract_congr
  intro j _
  rw [← Semiring.mul_assoc, CommSemiring.mul_comm (hessenberg lower i j) s,
    Semiring.mul_assoc]

def leadingSolution (lower : Nat → Nat → R) (y : Nat → R) (j : Nat) : R :=
  match j with
  | 0 => 0
  | i + 1 => contract (i+1) (fun k =>
      if _ : k < i+1 then lower i k * leadingSolution lower y k else 0) - y i
termination_by j

theorem leadingSolution_succ (lower : Nat → Nat → R) (y : Nat → R) (i : Nat) :
    leadingSolution lower y (i+1) =
      contract (i+1) (fun k => lower i k * leadingSolution lower y k) - y i := by
  rw [leadingSolution]
  congr 1
  apply contract_congr
  intro j hj
  exact dite_eq_left hj

private theorem leadingSolution_zero (lower : Nat → Nat → R) (y : Nat → R) :
    leadingSolution lower y 0 = 0 := by rw [leadingSolution]

theorem leadingSolution_interior (lower : Nat → Nat → R) (y : Nat → R) {n i : Nat}
    (interior : i+1 < n) :
    matrixAction lower n (leadingSolution lower y) i = y i := by
  have row := hessenberg_interior_row lower (leadingSolution lower y) n i interior
  change matrixAction lower n (leadingSolution lower y) i =
    contract (i+1) (fun j => lower i j * leadingSolution lower y j) -
      leadingSolution lower y (i+1) at row
  rw [row, leadingSolution_succ]
  grind only

private theorem continuant_action_interior (lower : Nat → Nat → R) {n i : Nat}
    (interior : i+1 < n) :
    matrixAction lower n (continuant lower) i = 0 := by
  have row := hessenberg_interior_row lower (continuant lower) n i interior
  change matrixAction lower n (continuant lower) i =
    contract (i+1) (fun j => lower i j * continuant lower j) - continuant lower (i+1) at row
  have recurrence : continuant lower (i+1) =
      contract (i+1) (fun j => lower i j * continuant lower j) := continuant_succ lower i
  rw [row, ← recurrence]
  grind only

private theorem continuant_action_last (lower : Nat → Nat → R) (i : Nat) :
    matrixAction lower (i+1) (continuant lower) i = continuant lower (i+1) := by
  have row : matrixAction lower (i+1) (continuant lower) i =
      contract (i+1) (fun j => lower i j * continuant lower j) :=
    hessenberg_last_row lower (continuant lower) i
  exact row.trans (continuant_succ lower i).symm

/-- First coordinate of the adjugate action, obtained by imposing the
last row equation after the leading solution with first coordinate zero. -/
def leftFunctional (lower : Nat → Nat → R) (last : Nat) (y : Nat → R) : R :=
  y last - matrixAction lower (last+1) (leadingSolution lower y) last

def adjugateAction (lower : Nat → Nat → R) (last : Nat) (y : Nat → R) (i : Nat) : R :=
  leftFunctional lower last y * continuant lower i +
    continuant lower (last+1) * leadingSolution lower y i

/-- Left inverse equation with the verified literal Hessenberg determinant. -/
theorem matrix_adjugate (lower : Nat → Nat → R) (last : Nat) (y : Nat → R)
    {i : Nat} (hi : i < last+1) :
    matrixAction lower (last+1) (adjugateAction lower last y) i =
      HessenbergDeterminant.determinant lower (last+1) * y i := by
  rw [HessenbergDeterminant.determinant_eq_continuant]
  unfold adjugateAction
  rw [action_add, action_scale, action_scale]
  by_cases interior : i+1 < last+1
  · rw [leadingSolution_interior lower y interior, continuant_action_interior lower interior,
      Semiring.mul_zero, AddCommMonoid.zero_add]
  · have eq : i = last := by omega
    subst i
    rw [continuant_action_last]
    unfold leftFunctional
    grind only

theorem leading_solution_of_matrix_action (lower : Nat → Nat → R)
    (last : Nat) (x : Nat → R) {i : Nat} (hi : i < last+1) :
    leadingSolution lower (matrixAction lower (last+1) x) i =
      x i - x 0 * continuant lower i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      rw [leadingSolution_zero, continuant_zero, Semiring.mul_one]
      grind only
    | succ i =>
      rw [leadingSolution_succ]
      have replace :
          contract (i+1) (fun j => lower i j *
            leadingSolution lower (matrixAction lower (last+1) x) j) =
          contract (i+1) (fun j => lower i j * (x j - x 0 * continuant lower j)) := by
        apply contract_congr
        intro j hj
        rw [ih j hj (by omega)]
      rw [replace]
      have split :
          contract (i+1) (fun j => lower i j * (x j - x 0 * continuant lower j)) =
            contract (i+1) (fun j => lower i j * x j) -
            x 0 * continuant lower (i+1) := by
        have recurrence : continuant lower (i+1) =
            contract (i+1) (fun j => lower i j * continuant lower j) := continuant_succ lower i
        rw [recurrence, ← contract_scale (i+1) (x 0), ← contract_sub]
        apply contract_congr
        intro j _
        grind only
      rw [split]
      have rowEq : matrixAction lower (last+1) x i =
          contract (i+1) (fun j => lower i j * x j) - x (i+1) :=
        hessenberg_interior_row lower x _ i hi
      rw [rowEq]
      grind only

theorem left_functional_on_action (lower : Nat → Nat → R) (last : Nat) (x : Nat → R) :
    leftFunctional lower last (matrixAction lower (last+1) x) =
      x 0 * continuant lower (last+1) := by
  unfold leftFunctional
  have replace : matrixAction lower (last+1)
        (leadingSolution lower (matrixAction lower (last+1) x)) last =
      matrixAction lower (last+1) (fun j => x j - x 0 * continuant lower j) last :=
    action_congr lower (last+1) last (fun j hj => leading_solution_of_matrix_action lower last x hj)
  rw [replace, action_sub, action_scale, continuant_action_last]
  grind only

/-- Right inverse equation for the same literal determinant. -/
theorem adjugate_matrix (lower : Nat → Nat → R) (last : Nat) (x : Nat → R)
    {i : Nat} (hi : i < last+1) :
    adjugateAction lower last (matrixAction lower (last+1) x) i =
      HessenbergDeterminant.determinant lower (last+1) * x i := by
  rw [HessenbergDeterminant.determinant_eq_continuant]
  unfold adjugateAction
  rw [left_functional_on_action, leading_solution_of_matrix_action lower last x hi]
  grind only

/-- On the determinant-zero locus the operator is the product of its
normalized right vector and its left functional. -/
theorem adjugate_at_spectral_root (lower : Nat → Nat → R) (last : Nat)
    (root : HessenbergDeterminant.determinant lower (last+1) = 0) (y : Nat → R) (i : Nat) :
    adjugateAction lower last y i = leftFunctional lower last y * continuant lower i := by
  rw [HessenbergDeterminant.determinant_eq_continuant] at root
  rw [adjugateAction, root, Semiring.zero_mul, AddCommMonoid.add_zero]

theorem left_functional_last_unit (lower : Nat → Nat → R) (last : Nat) :
    leftFunctional lower last (fun j => if j = last then 1 else 0) = 1 := by
  let y (j : Nat) : R := if j = last then 1 else 0
  have leadingZero (j : Nat) (hj : j ≤ last) : leadingSolution lower y j = 0 := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero => exact leadingSolution_zero lower y
      | succ j =>
        rw [leadingSolution_succ]
        have eq : contract (j+1) (fun k => lower j k * leadingSolution lower y k) =
            contract (j+1) (fun _ => 0) := by
          apply contract_congr
          intro k hk
          rw [ih k hk (by omega), Semiring.mul_zero]
        rw [eq]
        simp only [contract, MatrixSuperalgebra.sumZeros, y, show j ≠ last by omega,
          ite_false, Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
  have zero : matrixAction lower (last+1) (leadingSolution lower y) last = 0 := by
    rw [action_congr lower _ _ (v := fun _ => 0) (fun j hj => leadingZero j (by omega))]
    simp only [matrixAction, contract, Semiring.mul_zero, MatrixSuperalgebra.sumZeros]
  change leftFunctional lower last y = 1
  rw [leftFunctional, zero]
  simp [y, Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]

private theorem leadingSolution_input_congr (lower : Nat → Nat → R) {y z : Nat → R}
    (j : Nat) (same : ∀ i, i < j → y i = z i) :
    leadingSolution lower y j = leadingSolution lower z j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => rw [leadingSolution_zero, leadingSolution_zero]
    | succ i =>
      rw [leadingSolution_succ, leadingSolution_succ, same i (by omega)]
      congr 1
      apply contract_congr
      intro k hk
      rw [ih k hk (fun t ht => same t (by omega))]

private theorem leftFunctional_input_congr (lower : Nat → Nat → R) (last : Nat)
    {y z : Nat → R} (same : ∀ i, i < last+1 → y i = z i) :
    leftFunctional lower last y = leftFunctional lower last z := by
  rw [leftFunctional, leftFunctional, same last (by omega)]
  congr 1
  apply action_congr
  intro j hj
  exact leadingSolution_input_congr lower j (fun t ht => same t (by omega))

theorem leadingSolution_add (lower : Nat → Nat → R) (y z : Nat → R) (j : Nat) :
    leadingSolution lower (fun i => y i + z i) j =
      leadingSolution lower y j + leadingSolution lower z j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => simp [leadingSolution_zero, AddCommMonoid.zero_add]
    | succ i =>
      rw [leadingSolution_succ, leadingSolution_succ, leadingSolution_succ]
      have split :
          contract (i+1) (fun k => lower i k * leadingSolution lower (fun j => y j + z j) k) =
            contract (i+1) (fun k => lower i k * leadingSolution lower y k) +
              contract (i+1) (fun k => lower i k * leadingSolution lower z k) := by
        rw [← contract_add]
        apply contract_congr
        intro k hk
        rw [ih k hk, Semiring.left_distrib]
      rw [split]
      grind only

theorem leadingSolution_scale (lower : Nat → Nat → R) (y : Nat → R) (s : R) (j : Nat) :
    leadingSolution lower (fun i => s * y i) j = s * leadingSolution lower y j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => simp [leadingSolution_zero, Semiring.mul_zero]
    | succ i =>
      rw [leadingSolution_succ, leadingSolution_succ]
      have split :
          contract (i+1) (fun k => lower i k * leadingSolution lower (fun j => s * y j) k) =
            s * contract (i+1) (fun k => lower i k * leadingSolution lower y k) := by
        rw [← contract_scale]
        apply contract_congr
        intro k hk
        rw [ih k hk, ← Semiring.mul_assoc, CommSemiring.mul_comm (lower i k) s,
          Semiring.mul_assoc]
      rw [split]
      grind only

theorem leftFunctional_add (lower : Nat → Nat → R) (last : Nat) (y z : Nat → R) :
    leftFunctional lower last (fun j => y j + z j) =
      leftFunctional lower last y + leftFunctional lower last z := by
  unfold leftFunctional
  have split := action_congr lower (last+1) last
    (fun j _ => leadingSolution_add lower y z j)
  rw [split, action_add]
  grind only

theorem leftFunctional_scale (lower : Nat → Nat → R) (last : Nat) (s : R) (y : Nat → R) :
    leftFunctional lower last (fun j => s * y j) = s * leftFunctional lower last y := by
  unfold leftFunctional
  have split := action_congr lower (last+1) last
    (fun j _ => leadingSolution_scale lower y s j)
  rw [split, action_scale]
  grind only

private theorem leftFunctional_sum (lower : Nat → Nat → R) (last : Nat)
    (indices : List Nat) (f : Nat → Nat → R) :
    leftFunctional lower last (fun j => (indices.map (fun i => f i j)).sum) =
      (indices.map (fun i => leftFunctional lower last (f i))).sum := by
  induction indices with
  | nil =>
    change leftFunctional lower last (fun _ => 0) = 0
    simpa only [Semiring.zero_mul] using
      leftFunctional_scale lower last 0 (fun _ => 0)
  | cons i indices ih =>
    simp only [List.map_cons, List.sum_cons, leftFunctional_add, ih]

def unitVector (j : Nat) : Nat → R := fun i => if i = j then 1 else 0

def leftVector (lower : Nat → Nat → R) (last : Nat) (j : Nat) : R :=
  leftFunctional lower last (unitVector j)

theorem left_vector_normalized (lower : Nat → Nat → R) (last : Nat) :
    leftVector lower last last = 1 := left_functional_last_unit lower last

theorem left_functional_coordinates (lower : Nat → Nat → R) (last : Nat) (y : Nat → R) :
    leftFunctional lower last y = contract (last+1) (fun j => y j * leftVector lower last j) := by
  let f (i j : Nat) := y i * unitVector i j
  have coord (j : Nat) (hj : j < last+1) : contract (last+1) (fun i => f i j) = y j := by
    have term (i : Nat) : f i j = if i = j then y j else 0 := by
      by_cases eq : i = j
      · subst i
        simp [f, unitVector, Semiring.mul_one]
      · simp [f, unitVector, eq, Ne.symm eq, Semiring.mul_zero]
    have convert := contract_congr (n := last+1) (fun i _ => term i)
    rw [convert]
    exact MatrixSuperalgebra.sumPoint _ j (y j) (List.nodup_range)
      (List.mem_range.mpr hj)
  have reduce : leftFunctional lower last (fun j => contract (last+1) (fun i => f i j)) =
      leftFunctional lower last y := leftFunctional_input_congr lower last coord
  have sum := leftFunctional_sum lower last (List.range (last+1)) f
  change leftFunctional lower last (fun j => contract (last+1) (fun i => f i j)) =
    contract (last+1) (fun i => leftFunctional lower last (f i)) at sum
  rw [← reduce, sum]
  apply contract_congr
  intro i _
  exact leftFunctional_scale lower last (y i) (unitVector i)

/-- The normalized row annihilates the literal matrix at every spectral root. -/
theorem left_null_at_spectral_root (lower : Nat → Nat → R) (last : Nat)
    (root : HessenbergDeterminant.determinant lower (last+1) = 0) (j : Nat) (hj : j < last+1) :
    contract (last+1) (fun i => hessenberg lower i j * leftVector lower last i) = 0 := by
  rw [HessenbergDeterminant.determinant_eq_continuant] at root
  have eq := left_functional_on_action lower last (unitVector j)
  rw [root, Semiring.mul_zero, left_functional_coordinates] at eq
  have term (i : Nat) : matrixAction lower (last+1) (unitVector j) i = hessenberg lower i j := by
    unfold matrixAction contract
    rw [List.map_congr_left (g := fun k => if k = j then hessenberg lower i j else 0)]
    · exact MatrixSuperalgebra.sumPoint _ j _ List.nodup_range (List.mem_range.mpr hj)
    · intro k _
      by_cases kj : k = j
      · subst k
        simp [unitVector, Semiring.mul_one]
      · simp [unitVector, kj, Semiring.mul_zero]
  have replace := contract_congr (n := last+1) (fun i _ => congrArg (· * leftVector lower last i)
      (term i))
  rwa [replace] at eq

end HessenbergAdjugateOperator

#print axioms HessenbergAdjugateOperator.matrix_adjugate
#print axioms HessenbergAdjugateOperator.adjugate_matrix
#print axioms HessenbergAdjugateOperator.adjugate_at_spectral_root
#print axioms HessenbergAdjugateOperator.left_functional_last_unit
#print axioms HessenbergAdjugateOperator.left_functional_coordinates
#print axioms HessenbergAdjugateOperator.left_null_at_spectral_root
