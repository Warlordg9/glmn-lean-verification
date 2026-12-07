import MatrixSuperalgebra

/-! The two-copy Manin symmetry for sums of commutators of powers.
The coefficients of the product of the two resolvents satisfy a
second-order recurrence. The antisymmetric row subspace is preserved
by each recurrence coefficient. -/
namespace ManinResolventSymmetry

open Lean.Grind
open MatrixSuperalgebra (leftSum sumAdd sumNeg)

variable {R : Type} [Ring R]

private theorem left_mul_sub (a b c : R) : a*(b-c) = a*b-a*c := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

private theorem right_mul_sub (a b c : R) : (a-b)*c = a*c-b*c := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]

theorem pow_mul_comm (x : R) (n : Nat) : x^n*x = x*x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.one_mul, Semiring.mul_one]
  | succ n ih =>
    rw [Semiring.pow_succ, ih, Semiring.mul_assoc, ih]

/-- The order-`r` coefficient of `(1-tY)⁻¹ (1-tX)⁻¹`. -/
def coefficient (X Y : R) : Nat → R
  | 0 => 1
  | r+1 => Y * coefficient X Y r + X^(r+1)

theorem coefficient_succ_succ (X Y : R) (r : Nat) :
    coefficient X Y (r+2) =
      (X+Y)*coefficient X Y (r+1) - (X*Y)*coefficient X Y r := by
  calc
    _ = Y*coefficient X Y (r+1)+X*X^(r+1) := by
      change Y*coefficient X Y (r+1)+X^(r+1+1) = _
      rw [Semiring.pow_succ, pow_mul_comm]
    _ = Y*coefficient X Y (r+1)+X*(coefficient X Y (r+1)-Y*coefficient X Y r) := by
      have hstep : coefficient X Y (r+1) = Y*coefficient X Y r+X^(r+1) := rfl
      rw [hstep]
      have eq : Y*coefficient X Y r + X^(r+1) - Y*coefficient X Y r = X^(r+1) := by grind
      rw [eq]
    _ = _ := by
      rw [left_mul_sub, Semiring.right_distrib, Semiring.mul_assoc]
      grind

theorem coefficient_sum (X Y : R) (r : Nat) :
    coefficient X Y r =
      ((List.finRange (r+1)).map (fun b => Y^b.val * X^(r-b.val))).sum := by
  induction r with
  | zero =>
    simp [coefficient, List.finRange_succ, Semiring.pow_zero,
      Semiring.mul_one, Semiring.add_zero]
  | succ r ih =>
    rw [coefficient, ih, List.finRange_succ (n := r+1), List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, Semiring.pow_zero, Semiring.one_mul, Nat.sub_zero]
    rw [AddCommMonoid.add_comm (X^(r+1)), ← leftSum, List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    change Y*(Y^b.val * X^(r-b.val)) = Y^(b.val+1)*X^(r+1-(b.val+1))
    have idx : r+1-(b.val+1)=r-b.val := by omega
    rw [idx, Semiring.pow_succ, pow_mul_comm, Semiring.mul_assoc]

/-- A matrix is stable on the rows selected by an idempotent `Q`
when multiplying those rows creates no component on the complement. -/
def RowStable (Q A : R) : Prop := Q*A = (Q*A)*Q

theorem rowStable_one {Q : R} (h : Q*Q=Q) : RowStable Q 1 := by
  unfold RowStable
  rw [Semiring.mul_one, h]

theorem rowStable_sub {Q A B : R} (ha : RowStable Q A) (hb : RowStable Q B) :
    RowStable Q (A-B) := by
  unfold RowStable at *
  rw [left_mul_sub, right_mul_sub, ← ha, ← hb]

theorem rowStable_mul {Q A B : R} (ha : RowStable Q A) (hb : RowStable Q B) :
    RowStable Q (A*B) := by
  unfold RowStable at *
  rw [← Semiring.mul_assoc Q A B]
  calc
    (Q*A)*B = ((Q*A)*Q)*B := by
      exact congrArg (·*B) ha
    _ = (Q*A)*(Q*B) := Semiring.mul_assoc _ _ _
    _ = (Q*A)*(Q*B*Q) := by rw [← hb]
    _ = (((Q*A)*Q)*B)*Q := by simp only [Semiring.mul_assoc]
    _ = ((Q*A)*B)*Q := by rw [← ha]

theorem coefficient_rowStable {Q X Y : R} (idem : Q*Q=Q)
    (linear : RowStable Q (X+Y)) (quad : RowStable Q (X*Y)) (r : Nat) :
    RowStable Q (coefficient X Y r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => exact rowStable_one idem
    | succ r =>
      cases r with
      | zero =>
        change RowStable Q (Y*1+X^1)
        rw [Semiring.mul_one, show X^1=X from (by
          rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]), Semiring.add_comm]
        exact linear
      | succ r =>
        rw [coefficient_succ_succ]
        exact rowStable_sub (rowStable_mul linear (ih _ (by omega)))
          (rowStable_mul quad (ih _ (by omega)))

private theorem moves_powers (P X Y : R) (h : P*X=Y*P) (r : Nat) : P*X^r = Y^r*P := by
  induction r with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.mul_one, Semiring.one_mul]
  | succ r ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ, ← Semiring.mul_assoc P, ih, Semiring.mul_assoc, h,
      ← Semiring.mul_assoc]

theorem moves_coefficient {P X Y : R} (hx : P*X=Y*P) (hy : P*Y=X*P) (r : Nat) :
    P*coefficient X Y r = coefficient Y X r * P := by
  induction r with
  | zero => simp [coefficient, Semiring.mul_one, Semiring.one_mul]
  | succ r ih =>
    simp only [coefficient, Semiring.left_distrib, Semiring.right_distrib]
    rw [← Semiring.mul_assoc P, hy, Semiring.mul_assoc X, ih, ← Semiring.mul_assoc X,
      moves_powers P X Y hx]

private theorem signed_row_of_swap {P Q X Y : R}
    (pq : Q*P = -Q) (hx : P*X=Y*P) (hy : P*Y=X*P)
    (stable : RowStable Q (coefficient X Y r)) :
    Q*coefficient X Y r = Q*coefficient Y X r := by
  have first : (Q*coefficient X Y r)*P = -(Q*coefficient X Y r) := by
    calc
      _ = ((Q*coefficient X Y r)*Q)*P := congrArg (·*P) stable
      _ = _ := by rw [Semiring.mul_assoc, pq, Ring.mul_neg, ← stable]
  have second : (Q*coefficient X Y r)*P = -(Q*coefficient Y X r) := by
    rw [Semiring.mul_assoc, ← moves_coefficient hy hx, ← Semiring.mul_assoc, pq, Ring.neg_mul]
  have e := first.symm.trans second
  have hh := congrArg Neg.neg e
  simpa only [AddCommGroup.neg_neg] using hh

theorem sum_fin_rev (r : Nat) (f : Fin (r+1) → R) :
    ((List.finRange (r+1)).map (fun i => f i.rev)).sum =
      ((List.finRange (r+1)).map f).sum := by
  haveI : Std.Associative (α := R) (· + ·) := ⟨AddCommMonoid.add_assoc⟩
  haveI : Std.Commutative (α := R) (· + ·) := ⟨AddCommMonoid.add_comm⟩
  haveI : Std.LeftIdentity (α := R) (· + ·) 0 := ⟨⟩
  haveI : Std.LawfulLeftIdentity (α := R) (· + ·) 0 := ⟨AddCommMonoid.zero_add⟩
  change ((List.finRange (r+1)).map (f ∘ Fin.rev)).sum = _
  rw [← List.map_map, ← List.finRange_reverse, List.map_reverse, List.sum_reverse]

/-- Manin symmetry for the two-copy commutator sum. The two
recurrence coefficients are required to preserve antisymmetric rows. -/
theorem rowStable_commutator_sum {P Q X Y : R}
    (idem : Q*Q=Q) (pq : Q*P= -Q) (hx : P*X=Y*P) (hy : P*Y=X*P)
    (linear : RowStable Q (X+Y)) (quad : RowStable Q (X*Y)) (r : Nat) :
    Q * ((List.finRange (r+1)).map (fun a =>
      X^a.val * Y^(r-a.val) - Y^(r-a.val)*X^a.val)).sum = 0 := by
  simp only [AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg]
  rw [← AddCommGroup.sub_eq_add_neg, left_mul_sub]
  have eq : ((List.finRange (r+1)).map fun a : Fin (r+1) => Y^(r-a.val) * X^a.val).sum =
      coefficient X Y r := by
    rw [coefficient_sum, ← sum_fin_rev r (fun b => Y^b.val * X^(r-b.val))]
    congr 1
    apply List.map_congr_left
    intro i _
    have rev : i.rev.val = r-i.val := by
      change r+1-(i.val+1) = r-i.val
      omega
    have idx : r-(r-i.val)=i.val := by have := i.isLt; omega
    rw [rev, idx]
  rw [← coefficient_sum, eq]
  have h := signed_row_of_swap pq hx hy (coefficient_rowStable idem linear quad r)
  rw [h, AddCommGroup.sub_self]

private theorem half_double (h : R) (ih : h*(1+1)=1) (x : R) : h*(x+x) = x := by
  calc
    _ = (h*((1 : R)+1))*x := by
      rw [Semiring.mul_assoc, Semiring.right_distrib, Semiring.one_mul]
    _ = _ := by rw [ih, Semiring.one_mul]

private theorem signedRow_stable (h P a : R) (hi : h*(1+1)=1)
    (central : ∀ x : R, h*x=x*h) (signed : a*P= -a) :
    a*(h*(1-P)) = a := by
  rw [← Semiring.mul_assoc, ← central a, Semiring.mul_assoc, left_mul_sub,
    Semiring.mul_one, signed]
  have two : a- -a = a+a := by grind
  rw [two]
  exact half_double h hi a

/-- Resolvent proof of the Manin powers identity. The same argument
works for every associative ring with a central half and a swap
involution; it uses only finite coefficient sums. -/
theorem manin_commutator_sum (P X Y half : R) (pp : P*P=1)
    (hd : half*(1+1)=1) (hc : ∀ x : R, half*x=x*half)
    (hx : P*X=Y*P) (hy : P*Y=X*P)
    (manin : (1-P)*(X*Y-Y*X)=0) (r : Nat) :
    (1-P)*((List.finRange (r+1)).map (fun a =>
      X^a.val * Y^(r-a.val) - Y^(r-a.val)*X^a.val)).sum = 0 := by
  let Q : R := half*(1-P)
  have pq : Q*P = -Q := by
    unfold Q
    rw [Semiring.mul_assoc, right_mul_sub, Semiring.one_mul, pp, ← Ring.mul_neg, AddCommGroup.neg_sub]
  have ii : Q*Q=Q := signedRow_stable half P Q hd hc pq
  have linear : RowStable Q (X+Y) := by
    unfold RowStable
    symm
    apply signedRow_stable half P _ hd hc
    rw [Semiring.mul_assoc, Semiring.right_distrib, ← hx, ← hy]
    have move : P*Y+P*X = P*(X+Y) := by
      rw [Semiring.left_distrib, AddCommMonoid.add_comm]
    rw [move, ← Semiring.mul_assoc, pq, Ring.neg_mul]
  have equality : Q*(X*Y) = Q*(Y*X) := by
    have e : Q*(X*Y-Y*X)=0 := by
      unfold Q
      rw [Semiring.mul_assoc, manin, Semiring.mul_zero]
    rw [left_mul_sub] at e
    grind
  have quad : RowStable Q (X*Y) := by
    unfold RowStable
    symm
    apply signedRow_stable half P _ hd hc
    have move : (X*Y)*P = P*(Y*X) := by
      rw [Semiring.mul_assoc X, ← hx, ← Semiring.mul_assoc X, ← hy, Semiring.mul_assoc]
    rw [Semiring.mul_assoc Q, move, ← Semiring.mul_assoc Q, pq, Ring.neg_mul, equality]
  have e := rowStable_commutator_sum ii pq hx hy linear quad r
  have recover : (1+1)*Q = 1-P := by
    unfold Q
    rw [← Semiring.mul_assoc, ← hc (1+1), hd, Semiring.one_mul]
  rw [← recover, Semiring.mul_assoc, e, Semiring.mul_zero]

end ManinResolventSymmetry

#print axioms ManinResolventSymmetry.coefficient_succ_succ
#print axioms ManinResolventSymmetry.rowStable_commutator_sum

#print axioms ManinResolventSymmetry.manin_commutator_sum
