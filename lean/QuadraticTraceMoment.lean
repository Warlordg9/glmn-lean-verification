import QuadraticDividedDifference
import SugawaraLeadingSymbol

/-! The quadratic coefficient of the concrete shifted supertrace,
read directly from the evaluated matrix-power recurrence. -/
namespace QuadraticTraceMoment

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open QuadraticMomentSpan QuadraticDividedDifference SugawaraLeadingSymbol
open SuperTensorTrace (summation)

attribute [local instance] Semiring.natCast
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n
local notation "I" => Fin (m+n)

theorem geometric_rec_left (x y : K) (k : Nat) :
    geometric x y (k+1) = x*geometric x y k + y^k := by
  induction k with
  | zero =>
    simp only [geometric, Semiring.pow_zero, Semiring.mul_zero,
      AddCommMonoid.add_zero, AddCommMonoid.zero_add]
  | succ k ih =>
    change x^(k+1)+y*geometric x y (k+1) = x*geometric x y (k+1)+y^(k+1)
    calc
      _ = x^(k+1)+y*(x*geometric x y k+y^k) := by rw [← ih]
      _ = x*(x^k+y*geometric x y k)+y^(k+1) := by
        simp only [Semiring.pow_succ]
        grind

theorem geometric_symmetric (x y : K) (k : Nat) :
    geometric x y k = geometric y x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [geometric_rec_left, geometric, ih, AddCommMonoid.add_comm]

/-- Weight of an ordered two-step loop in the trace, before pairing its
two cyclic orders. -/
def loopWeight (x y : K) : Nat → K
  | 0 => 0
  | k+1 => x*loopWeight x y k + geometric x y k

theorem loopWeight_mul_difference (x y : K) (k : Nat) :
    (x-y)*loopWeight x y (k+1) = ((k+1 : Nat) : K)*x^k - geometric x y (k+1) := by
  induction k with
  | zero =>
    simp only [loopWeight, geometric, Semiring.pow_zero, Semiring.mul_zero,
      AddCommMonoid.zero_add, AddCommMonoid.add_zero, Semiring.natCast_one,
      Semiring.one_mul, AddCommGroup.sub_self]
  | succ k ih =>
    rw [loopWeight, Semiring.left_distrib, ← Semiring.mul_assoc (x-y),
      CommSemiring.mul_comm _ x, Semiring.mul_assoc x, ih, geometric_mul_difference,
      geometric_rec_left x y (k+1), Semiring.natCast_succ (k+1), Semiring.pow_succ]
    grind

theorem loopWeight_cycle (x y : K) (k : Nat) (ne : x ≠ y) :
    loopWeight x y (k+1) + loopWeight y x (k+1) = ((k+1 : Nat) : K)*geometric x y k := by
  have reverse : x-y = -(y-x) := by grind
  have h : (x-y)*(loopWeight x y (k+1) + loopWeight y x (k+1) -
      ((k+1 : Nat) : K)*geometric x y k) = 0 := by
    have swap : (x-y)*loopWeight y x (k+1) = -((y-x)*loopWeight y x (k+1)) := by
      conv => lhs; lhs; rw [reverse]
      rw [Ring.neg_mul]
    have geo : (x-y)*(((k+1 : Nat) : K)*geometric x y k) =
        ((k+1 : Nat) : K)*(x^k-y^k) := by
      rw [← Semiring.mul_assoc, CommSemiring.mul_comm (x-y), Semiring.mul_assoc,
        geometric_mul_difference]
    have split (a b c : K) : (x-y)*(a+b-c) = (x-y)*a+(x-y)*b-(x-y)*c := by
      conv => lhs; rhs; rw [AddCommGroup.sub_eq_add_neg]
      rw [Semiring.left_distrib, Semiring.left_distrib, Ring.mul_neg]
      exact (AddCommGroup.sub_eq_add_neg _ _).symm
    rw [split, loopWeight_mul_difference, swap, loopWeight_mul_difference,
      geometric_symmetric y x, geo]
    grind
  have nd : x-y ≠ 0 := fun h => ne (AddCommGroup.sub_eq_zero_iff.mp h)
  exact AddCommGroup.sub_eq_zero_iff.mp ((Field.of_mul_eq_zero h).resolve_left nd)

private abbrev p (i : I) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev scale (a : K) (x : S K m n) : S K m n := coeff a*x
private abbrev E (i j : I) : S K m n := signedUnit (P := 𝒮) i j
private abbrev C (mu : I → K) (k d : Nat) (i j : I) : S K m n :=
  classicalCoefficient mu k d i j
private abbrev sumIdx (f : I → S K m n) : S K m n :=
  summation (List.finRange (m+n)) f

private theorem sum_congr {T : Type} (ls : List T) (f g : T → S K m n)
    (h : ∀ i ∈ ls, f i = g i) : summation ls f = summation ls g :=
  congrArg List.sum (List.map_congr_left h)

private theorem sum_zero {T : Type} (ls : List T) : summation ls (fun _ => (0 : S K m n)) = 0 := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    change 0+summation ls (fun _ => (0 : S K m n)) = 0
    rw [ih, AddCommMonoid.zero_add]

private theorem sum_add {T : Type} (ls : List T) (f g : T → S K m n) :
    summation ls (fun i => f i+g i) = summation ls f + summation ls g := by
  induction ls with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i ls ih =>
    change (f i+g i)+summation ls (fun j => f j+g j) =
      (f i+summation ls f)+(g i+summation ls g)
    rw [ih]
    grind

private theorem mul_sum {T : Type} (a : S K m n) (ls : List T) (f : T → S K m n) :
    a*summation ls f = summation ls (fun i => a*f i) := by
  induction ls with
  | nil => exact Semiring.mul_zero _
  | cons i ls ih =>
    change a*(f i+summation ls f)=a*f i+summation ls (fun j => a*f j)
    rw [Semiring.left_distrib, ih]

private theorem sum_swap {T : Type} {W : Type} (ls : List T) (ws : List W)
    (f : T → W → S K m n) :
    summation ls (fun i => summation ws (f i)) =
      summation ws (fun j => summation ls (fun i => f i j)) := by
  induction ls with
  | nil => exact (sum_zero ws).symm
  | cons i ls ih =>
    change summation ws (f i)+summation ls (fun k => summation ws (f k)) =
      summation ws (fun j => f i j+summation ls (fun k => f k j))
    rw [ih, sum_add]

private theorem sum_point (j : I) (x : S K m n) :
    sumIdx (fun i => if i=j then x else 0) = x := by
  unfold sumIdx
  have present : j ∈ List.finRange (m+n) := List.mem_finRange j
  have distinct := List.nodup_finRange (m+n)
  generalize List.finRange (m+n) = ids at present distinct ⊢
  induction ids with
  | nil => cases present
  | cons i ids ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    change (if i=j then x else 0)+summation ids (fun k => if k=j then x else 0)=x
    by_cases h : i=j
    · subst i
      have z : summation ids (fun k => if k=j then x else 0) = 0 := by
        conv => rhs; rw [← sum_zero ids]
        apply sum_congr
        intro k hk
        exact ite_eq_right (fun (e : k=j) => absent (e ▸ hk))
      rw [ite_eq_left rfl, z, AddCommMonoid.add_zero]
    · rw [ite_eq_right h, AddCommMonoid.zero_add]
      exact ih ((List.mem_cons.mp present).resolve_left (Ne.symm h)) tail

private theorem coeff_zero_order (mu : I → K) (k : Nat) (i j : I) :
    C mu (k+1) 0 i j = scale (mu i) (C mu k 0 i j) := by
  unfold C classicalCoefficient
  rw [matrixCoefficient_succ, apply_zero]
  have z : sumIdx (fun _ => (0 : S K m n)) = 0 := sum_zero _
  simp only [AddCommMonoid.add_zero, Nat.not_le_of_lt (by decide : 0 < 1), ite_false]
  change scale (mu i) (C mu k 0 i j)+sumIdx (fun _ => (0 : S K m n)) = scale (mu i) (C mu k 0 i j)
  rw [z, AddCommMonoid.add_zero]

private theorem coeff_succ_order (mu : I → K) (k d : Nat) (i j : I) :
    C mu (k+1) (d+1) i j =
      scale (mu i) (C mu k (d+1) i j) + sumIdx (fun b => E i b * C mu k d b j) := by
  unfold C classicalCoefficient
  rw [matrixCoefficient_succ, apply_zero]
  simp only [AddCommMonoid.add_zero, Nat.le_add_left 1 d, Nat.add_sub_cancel, ite_true]
  rfl

theorem entry_constant (mu : I → K) (k : Nat) (i j : I) :
    C mu k 0 i j = if i=j then coeff ((mu i)^k) else 0 := by
  induction k with
  | zero =>
    unfold C classicalCoefficient
    rw [matrixCoefficient_zero]
    simp only [Semiring.pow_zero, coeff_one, eq_self, and_true]
  | succ k ih =>
    rw [coeff_zero_order, ih, Semiring.pow_succ]
    by_cases h : i=j
    · simp [h, ← coeff_mul, CommSemiring.mul_comm]
    · simp [h, Semiring.mul_zero]

private theorem linear_side (mu : I → K) (k : Nat) (i j : I) :
    sumIdx (fun b => E i b * C mu k 0 b j) = scale ((mu j)^k) (E i j) := by
  have diag (b : I) : E i b * C mu k 0 b j =
      if b=j then scale ((mu j)^k) (E i j) else 0 := by
    rw [entry_constant]
    by_cases h : b=j
    · subst b
      simp only [eq_self, ite_true]
      exact (coeff_central _ _ _).symm
    · simp only [h, ite_false, Semiring.mul_zero]
  simp only [diag, sum_point]

theorem entry_linear (mu : I → K) (k : Nat) (i j : I) :
    C mu k 1 i j = scale (geometric (mu i) (mu j) k) (E i j) := by
  induction k with
  | zero =>
    unfold C classicalCoefficient
    rw [matrixCoefficient_zero]
    simp [geometric, scale, coeff_zero, Semiring.zero_mul]
  | succ k ih =>
    rw [coeff_succ_order mu k 0 i j, linear_side, ih, geometric_rec_left]
    simp only [scale, coeff_add, coeff_mul, Semiring.mul_assoc, Semiring.right_distrib]

private theorem quadratic_side (mu : I → K) (k : Nat) (i : I) :
    sumIdx (fun j => E i j * C mu k 1 j i) =
      sumIdx (fun j => scale (geometric (mu i) (mu j) k) (E i j*E j i)) := by
  apply sum_congr
  intro j _
  rw [entry_linear, geometric_symmetric (mu j) (mu i), ← Semiring.mul_assoc,
    ← coeff_central _ _ (E i j), Semiring.mul_assoc]

theorem entry_quadratic_diagonal (mu : I → K) (k : Nat) (i : I) :
    C mu k 2 i i = sumIdx (fun j => scale (loopWeight (mu i) (mu j) k) (E i j*E j i)) := by
  induction k with
  | zero =>
    unfold C classicalCoefficient
    rw [matrixCoefficient_zero]
    simp only [show (2 : Nat) ≠ 0 by decide, and_false, ite_false, loopWeight, scale,
      coeff_zero, Semiring.zero_mul, sum_zero]
  | succ k ih =>
    rw [coeff_succ_order mu k 1 i i, quadratic_side, ih]
    unfold scale
    rw [mul_sum, ← sum_add]
    apply sum_congr
    intro j _
    simp only [loopWeight, coeff_add, coeff_mul, Semiring.mul_assoc, Semiring.right_distrib]


/-- The supertrace weight of an opposite-root product in the column-sign convention. -/
def pairProduct (i j : I) : S K m n :=
  scale (usigned (p j) (1 : K)) (sGen (i,j)*sGen (j,i))

private theorem sum_signed (b : Bool) (f : I → S K m n) :
    usigned b (sumIdx f) = sumIdx (fun i => usigned b (f i)) := by
  unfold sumIdx
  generalize List.finRange (m+n) = ids
  induction ids with
  | nil => cases b <;> simp [PBWSupercommutator.signed, summation, AddCommGroup.neg_zero]
  | cons i ids ih =>
    change usigned b (f i+summation ids f) =
      usigned b (f i)+summation ids (fun j => usigned b (f j))
    cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_add] at ih ⊢
    rw [ih]

private theorem signed_pair (a : K) (i j : I) :
    usigned (p i) (scale a (E i j*E j i)) = scale a (pairProduct i j) := by
  change usigned (p i) ((coeff a : S K m n)*
      (usigned (p j) (sGen (K := K) (i,j))*usigned (p i) (sGen (j,i)))) =
    (coeff a : S K m n)*((coeff (usigned (p j) (1 : K)) : S K m n)*(sGen (i,j)*sGen (j,i)))
  cases p i <;> cases p j <;>
    simp [ PBWSupercommutator.signed, coeff_one, coeff_neg, Ring.neg_mul, Ring.mul_neg,
      AddCommGroup.neg_neg, Semiring.one_mul]

theorem pairProduct_reverse (i j : I) : pairProduct (K := K) j i = pairProduct i j := by
  let X : S K m n := sGen (i,j)
  let Y : S K m n := sGen (j,i)
  have ys : Y*X = usigned (xor (p i) (p j)) (X*Y) := by
    have rel := defining_relation (symmetricRelations (K := K) m n) (j,i) (i,j)
    change Y*X = usigned (xor (p j) (p i) && xor (p i) (p j)) (X*Y) + 0 at rel
    rw [Bool.xor_comm (p j) (p i), Bool.and_self, AddCommMonoid.add_zero] at rel
    exact rel
  change (coeff (usigned (p i) (1 : K)) : S K m n)*(Y*X) =
    (coeff (usigned (p j) (1 : K)) : S K m n)*(X*Y)
  rw [ys]
  cases p i <;> cases p j <;>
    simp [ PBWSupercommutator.signed, coeff_one, coeff_neg, Ring.neg_mul, Ring.mul_neg,
      AddCommGroup.neg_neg, Semiring.one_mul]

theorem quadratic_trace_expansion (mu : I → K) (k : Nat) :
    classicalTraceCoefficient mu k 2 =
      sumIdx (fun i => sumIdx (fun j => scale (loopWeight (mu i) (mu j) k) (pairProduct i j))) := by
  change sumIdx (fun i => usigned (p i) (C mu k 2 i i)) = _
  apply sum_congr
  intro i _
  rw [entry_quadratic_diagonal, sum_signed]
  apply sum_congr
  intro j _
  exact signed_pair _ _ _

/-- The diagonal correction uses only squares of diagonal generators. -/
def diagonalCorrection (mu : I → K) (k : Nat) : S K m n :=
  sumIdx (fun i => scale (loopWeight (mu i) (mu i) k) (pairProduct i i))

private def offEntry (mu : I → K) (k : Nat) (i j : I) : S K m n :=
  if i=j then 0 else scale (loopWeight (mu i) (mu j) k) (pairProduct i j)

private def offTrace (mu : I → K) (k : Nat) : S K m n :=
  sumIdx (fun i => sumIdx (offEntry mu k i))

private theorem trace_split (mu : I → K) (k : Nat) :
    classicalTraceCoefficient mu k 2 = offTrace mu k + diagonalCorrection mu k := by
  rw [quadratic_trace_expansion]
  unfold offTrace diagonalCorrection sumIdx
  rw [← sum_add]
  apply sum_congr
  intro i _
  have one := sum_point (K := K) i (scale (loopWeight (mu i) (mu i) k) (pairProduct i i))
  rw [← one]
  unfold sumIdx
  rw [← sum_add]
  apply sum_congr
  intro j _
  by_cases h : i=j
  · subst j
    simp [offEntry, AddCommMonoid.zero_add]
  · simp [offEntry, h, Ne.symm h, AddCommMonoid.add_zero]

private theorem doubled_off_trace (mu : I → K) (simple : Function.Injective mu) (k : Nat) :
    offTrace mu (k+1)+offTrace mu (k+1) =
      scale (((k+1 : Nat) : K))
        (moment mu (QuadraticShiftSymbols.G mu) k + moment mu (QuadraticShiftSymbols.G mu) k) := by
  let coeffK := (((k+1 : Nat) : K))
  let M := moment mu (QuadraticShiftSymbols.G mu) k
  change offTrace mu (k+1)+offTrace mu (k+1) = scale coeffK (M+M)
  have mom := doubled_moment_geometric mu simple k
  change M+M = _ at mom
  rw [mom]
  unfold offTrace sumIdx scale
  rw [mul_sum]
  have changeOrder := sum_swap (List.finRange (m+n)) (List.finRange (m+n)) (offEntry mu (k+1))
  conv => lhs; rhs; rw [changeOrder]
  rw [← sum_add]
  apply sum_congr
  intro i _
  rw [← sum_add, mul_sum]
  apply sum_congr
  intro j _
  by_cases h : i=j
  · subst j
    simp [offEntry, AddCommMonoid.zero_add, Semiring.mul_zero]
  · have ne : mu i ≠ mu j := fun e => h (simple e)
    simp only [offEntry, h, Ne.symm h, ite_false, pairProduct_reverse i j]
    let P : S K m n := sGen (i,j)*sGen (j,i)
    let w : K := usigned (p j) (1 : K)
    change (coeff (loopWeight (mu i) (mu j) (k+1)) : S K m n)*((coeff w : S K m n)*P) +
      (coeff (loopWeight (mu j) (mu i) (k+1)) : S K m n)*((coeff w : S K m n)*P) =
      (coeff coeffK : S K m n)*((coeff (w*geometric (mu i) (mu j) k) : S K m n)*P)
    rw [← Semiring.right_distrib, ← coeff_add, loopWeight_cycle _ _ _ ne]
    simp only [← Semiring.mul_assoc, ← coeff_mul]
    apply congrArg (fun z : K => (coeff z : S K m n)*P)
    dsimp only [coeffK]
    grind

variable [IsCharP K 0]

private theorem cancel_double (a b : S K m n) (h : a+a=b+b) : a=b := by
  let two : K := (1 : K)+1
  have twoN : two ≠ 0 := by
    have hn := Field.natCast_ne_zero (α := K) (show (2 : Nat) ≠ 0 by decide)
    simpa only [two, Semiring.natCast_succ, Semiring.natCast_zero, AddCommMonoid.zero_add] using hn
  have scale_ab (x : S K m n) : scale two x = x+x := by
    change (coeff ((1 : K)+1) : S K m n)*x = x+x
    rw [coeff_add, coeff_one, Semiring.right_distrib, Semiring.one_mul]
  have scaled : scale two a = scale two b := by rw [scale_ab, scale_ab, h]
  have v := congrArg (scale two⁻¹) scaled
  change (coeff two⁻¹ : S K m n)*((coeff two : S K m n)*a) =
    (coeff two⁻¹ : S K m n)*((coeff two : S K m n)*b) at v
  simp only [← Semiring.mul_assoc, ← coeff_mul, Field.inv_mul_cancel twoN,
    coeff_one, Semiring.one_mul] at v
  exact v

/-- The actual quadratic coefficient equals the weighted spectral moment
and a concrete polynomial in the Cartan generators. -/
theorem trace_quadratic_eq_moment (mu : I → K) (simple : Function.Injective mu) (k : Nat) :
    classicalTraceCoefficient mu (k+1) 2 =
      scale (((k+1 : Nat) : K)) (moment mu (QuadraticShiftSymbols.G mu) k) +
        diagonalCorrection mu (k+1) := by
  rw [trace_split]
  apply congrArg (fun z : S K m n => z+diagonalCorrection mu (k+1))
  apply cancel_double
  have eq := doubled_off_trace mu simple k
  change _ = (coeff (((k+1 : Nat) : K)) : S K m n)*
    (moment mu (QuadraticShiftSymbols.G mu) k + moment mu (QuadraticShiftSymbols.G mu) k) at eq
  rw [Semiring.left_distrib] at eq
  exact eq

end QuadraticTraceMoment

#print axioms QuadraticTraceMoment.loopWeight_cycle
#print axioms QuadraticTraceMoment.entry_quadratic_diagonal

#print axioms QuadraticTraceMoment.trace_quadratic_eq_moment
