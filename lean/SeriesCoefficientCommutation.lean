import CurrentSeriesOperators
import MatrixSuperalgebra

/-! Right-normal multiplication series have individually commuting
coefficients once one series commutes with every translated derivative
of the other. The interpolation uses rising-factorial moments. -/
namespace SeriesCoefficientCommutation

open Lean.Grind TensorPresentation CurrentSeriesOperators
open MatrixSuperalgebra (sumAdd sumNeg sumZeros leftSum)

attribute [local instance] Semiring.natCast
variable {K I : Type} [Field K] {P : Presentation K I}
local notation "𝒪" => Operator P
local notation "𝒜" => Algebra P
local notation "ℒ" => List (Nat × 𝒜)

/-- A finite Laurent-polynomial multiplier, expressed in (w=z^{-1}). -/
def weighted (xs : ℒ) (c : Nat → K) : 𝒪 :=
  (xs.map (fun x => monomial x.1 (coeff (c x.1)*x.2))).sum

def polynomial (xs : ℒ) : 𝒪 := weighted xs (fun _ => 1)

def rising (q : Nat) : Nat → K
  | 0 => 1
  | j+1 => (Nat.cast (q+j))*rising q j

private def commutator (X Y : 𝒪) : 𝒪 := X*Y-Y*X

def derivative : Nat → 𝒪 → 𝒪
  | 0, B => B
  | j+1, B => commutator translation (derivative j B)

private abbrev Commutes (A B : 𝒪) : Prop := A*B=B*A

private theorem commutator_add (A B C : 𝒪) :
    commutator A (B+C) = commutator A B+commutator A C := by
  simp only [commutator,Semiring.left_distrib,Semiring.right_distrib]
  grind

private theorem derivative_add (j : Nat) (A B : 𝒪) :
    derivative j (A+B) = derivative j A+derivative j B := by
  induction j with
  | zero => rfl
  | succ j ih => rw [derivative,ih,commutator_add]; rfl

private theorem derivative_sum (X : Type) (xs : List X) (f : X → 𝒪) (j : Nat) :
    derivative j (xs.map f).sum = (xs.map (fun x => derivative j (f x))).sum := by
  induction xs with
  | nil =>
    induction j with
    | zero => rfl
    | succ j ih => rw [derivative,ih]; simp [commutator,Semiring.mul_zero,Semiring.zero_mul,AddCommGroup.sub_self]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,derivative_add,ih]

private theorem derivative_monomial (q j : Nat) (x : 𝒜) :
    derivative j (monomial q x) = monomial (q+j) (coeff (rising q j)*x) := by
  induction j with
  | zero => rw [derivative,Nat.add_zero,rising,coeff_one,Semiring.one_mul]
  | succ j ih =>
    rw [derivative,ih,commutator,translation_monomial]
    rw [show ∀ x y : 𝒪, x+y-x=y from by intro x y; grind]
    rw [rising,coeff_mul,Semiring.mul_assoc]
    congr 1

theorem polynomial_as_sum (xs : ℒ) :
    polynomial xs = (xs.map (fun x => monomial x.1 x.2)).sum := by
  simp only [polynomial,weighted,coeff_one,Semiring.one_mul]

private theorem derivative_polynomial (xs : ℒ) (j : Nat) :
    derivative j (polynomial xs) = monomial j (1 : 𝒜)*weighted xs (fun q => rising q j) := by
  rw [polynomial_as_sum,derivative_sum,weighted,← leftSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [derivative_monomial,monomial_mul,Semiring.one_mul,Nat.add_comm]

private theorem cancel_shift (j : Nat) {X Y : 𝒪}
    (h : monomial j (1 : 𝒜)*X = monomial j (1 : 𝒜)*Y) : X=Y := by
  apply Operator.ext
  intro f d
  have eq := congrArg (fun A : 𝒪 => A.apply f (d+j)) h
  have le : j≤d+j := by omega
  simpa only [apply_mul,monomial,le,ite_true,Nat.add_sub_cancel,Semiring.one_mul] using eq

private theorem polynomial_commutes_shift (xs : ℒ) (j : Nat) :
    Commutes (polynomial xs) (monomial j (1 : 𝒜)) := by
  rw [polynomial_as_sum]
  induction xs with
  | nil => simp [Commutes,Semiring.mul_zero,Semiring.zero_mul]
  | cons x xs ih =>
    unfold Commutes at ih ⊢
    simp only [List.map_cons,List.sum_cons,Semiring.left_distrib,Semiring.right_distrib]
    rw [ih,monomial_mul,monomial_mul,Semiring.mul_one,Semiring.one_mul,Nat.add_comm]

private theorem weighted_add (xs : ℒ) (a b : Nat → K) :
    weighted xs (fun q => a q+b q) = weighted xs a+weighted xs b := by
  simp only [weighted,coeff_add,Semiring.right_distrib,monomial_add,sumAdd]

private theorem weighted_neg (xs : ℒ) (a : Nat → K) :
    weighted xs (fun q => -a q) = -(weighted xs a) := by
  simp only [weighted,coeff_neg,Ring.neg_mul,monomial_neg,sumNeg]

private theorem weighted_scale (xs : ℒ) (c : K) (f : Nat → K) :
    weighted xs (fun q => c*f q) = constant (coeff c : 𝒜)*weighted xs f := by
  simp only [weighted,← leftSum,monomial_mul,Nat.zero_add,← Semiring.mul_assoc,← coeff_mul]

private theorem moment_mul_linear (xs : ℒ) (A : 𝒪) (c : Nat → K) (t : Nat)
    (h : ∀ r, Commutes A (weighted xs (fun q => rising q r*c q))) :
    ∀ r, Commutes A (weighted xs (fun q => rising q r*((Nat.cast q-Nat.cast t)*c q))) := by
  intro r
  have formula (q : Nat) : rising (K := K) q r * ((Nat.cast q-Nat.cast t)*c q) =
      rising q (r+1)*c q-(Nat.cast t+Nat.cast r)*(rising q r*c q) := by
    rw [rising,Semiring.natCast_add]
    grind
  have eq := funext formula
  rw [eq]
  simp only [AddCommGroup.sub_eq_add_neg,weighted_add,weighted_neg,weighted_scale]
  have scale := scalar_central (P := P) ((t : K)+(r : K)) A
  have one := h r
  have two := h (r+1)
  unfold Commutes at one two ⊢
  rw [Semiring.left_distrib,Semiring.right_distrib,two,Ring.mul_neg,Ring.neg_mul,
    ← Semiring.mul_assoc,← scale,Semiring.mul_assoc,one,Semiring.mul_assoc]

variable [IsCharP K 0]

private theorem cast_ne {q t : Nat} (h : q≠t) : (Nat.cast q : K) ≠ Nat.cast t := by
  intro e
  apply h
  simpa only [Nat.mod_zero] using (IsCharP.natCast_ext_iff (α := K) (p := 0)).mp e

private def lagrangeFactor (q t d : Nat) : K :=
  ((Nat.cast q : K)-Nat.cast t)*((Nat.cast d : K)-Nat.cast t)⁻¹

private def lagrange (d : Nat) (ts : List Nat) (q : Nat) : K :=
  (ts.map (fun t => lagrangeFactor q t d)).prod

private theorem lagrange_target (d : Nat) (ts : List Nat) (avoid : d∉ts) :
    lagrange (K := K) d ts d = 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h : d≠t := fun e => avoid (e ▸ List.mem_cons_self)
    have tail : d∉ts := fun e => avoid (List.mem_cons_of_mem _ e)
    change lagrangeFactor (K := K) d t d*lagrange d ts d=1
    have nz : ((Nat.cast d : K)-Nat.cast t) ≠ 0 := fun e => cast_ne (K := K) h (AddCommGroup.sub_eq_zero_iff.mp e)
    rw [lagrangeFactor,Field.mul_inv_cancel nz,ih tail,Semiring.one_mul]

omit [IsCharP K 0] in
private theorem lagrange_at_blocker {d q : Nat} {ts : List Nat} (h : q∈ts) :
    lagrange (K := K) d ts q = 0 := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    change lagrangeFactor (K := K) q t d*lagrange d ts q=0
    rcases List.mem_cons.1 h with rfl | inner
    · rw [lagrangeFactor,AddCommGroup.sub_self,Semiring.zero_mul,Semiring.zero_mul]
    · rw [ih inner,Semiring.mul_zero]

omit [IsCharP K 0] in
private theorem moment_lagrange (xs : ℒ) (A : 𝒪) (d : Nat) (ts : List Nat)
    (h : ∀ r, Commutes A (weighted xs (fun q => rising q r))) :
    ∀ r, Commutes A (weighted xs (fun q => rising q r*lagrange d ts q)) := by
  induction ts with
  | nil => simpa only [lagrange,List.map_nil,List.prod_nil,Semiring.mul_one] using h
  | cons t ts ih =>
    intro r
    let c : K := ((Nat.cast d : K)-Nat.cast t)⁻¹
    have f (q : Nat) : rising q r*lagrange (K := K) d (t::ts) q =
        c*(rising q r*((Nat.cast q-Nat.cast t)*lagrange d ts q)) := by
      change rising q r*(((Nat.cast q-Nat.cast t)*c)*lagrange d ts q) = _
      grind
    simp only [f,weighted_scale]
    have h0 := moment_mul_linear xs A (lagrange d ts) t ih r
    have s := scalar_central (P := P) c A
    unfold Commutes at h0 ⊢
    rw [← Semiring.mul_assoc,← s,Semiring.mul_assoc,h0,Semiring.mul_assoc]

omit [IsCharP K 0] in
private theorem noDerivative_monomial (q d : Nat) (x : 𝒜) :
    noDerivative (monomial q x) d = if q=d then x else 0 := by
  change (if q≤d then x*(if d-q=0 then 1 else 0) else 0)=_
  by_cases e : q=d
  · subst d
    simp [Semiring.mul_one]
  · by_cases h : q≤d
    · have h' : d-q≠0 := by omega
      simp [e,h,h',Semiring.mul_zero]
    · simp [e,h]

omit [IsCharP K 0] in
private theorem noDerivative_polynomial (xs : ℒ) (d : Nat) :
    noDerivative (polynomial xs) d = (xs.map (fun x => if x.1=d then x.2 else 0)).sum := by
  rw [polynomial_as_sum]
  induction xs with
  | nil => exact Semiring.zero_mul _
  | cons x xs ih =>
    change noDerivative (monomial x.1 x.2) d+noDerivative ((xs.map fun y => monomial y.1 y.2).sum) d=_
    rw [noDerivative_monomial,ih]
    rfl

private theorem weighted_extract (xs : ℒ) (d : Nat) :
    weighted xs (lagrange d ((xs.map Prod.fst).filter fun q => decide (q≠d))) =
      monomial d (noDerivative (polynomial xs) d) := by
  let ts := (xs.map Prod.fst).filter fun q => decide (q≠d)
  have avoid : d∉ts := by simp [ts]
  have value : ∀ x ∈ xs, monomial x.1 (coeff (lagrange (K := K) d ts x.1)*x.2) =
      monomial d (if x.1=d then x.2 else 0) := by
    intro x hx
    by_cases same : x.1=d
    · rw [same,ite_eq_left rfl,lagrange_target d ts avoid,coeff_one,Semiring.one_mul]
    · have blocker : x.1∈ts := by
        simp [ts,same,List.mem_map_of_mem hx]
      rw [lagrange_at_blocker blocker,coeff_zero,Semiring.zero_mul,monomial_zero,
        ite_eq_right same,monomial_zero]
  rw [noDerivative_polynomial,weighted,List.map_congr_left value]
  clear value avoid ts
  let f : Nat × 𝒜 → 𝒜 := fun x => if x.1=d then x.2 else 0
  change (xs.map (fun x => monomial d (f x))).sum = monomial d (xs.map f).sum
  induction xs with
  | nil => exact (monomial_zero d).symm
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,monomial_add,ih]

private theorem commutes_extracted (xs : ℒ) (A : 𝒪) (d : Nat)
    (h : ∀ r, Commutes A (weighted xs (fun q => rising q r))) :
    Commutes A (monomial d (noDerivative (polynomial xs) d)) := by
  have e := moment_lagrange xs A d ((xs.map Prod.fst).filter fun q => decide (q≠d)) h 0
  simp only [rising,Semiring.one_mul,weighted_extract] at e
  exact e

omit [IsCharP K 0] in
private theorem noDerivative_poly_const (xs : ℒ) (a : 𝒜) (d : Nat) :
    noDerivative (polynomial xs * constant a) d = noDerivative (polynomial xs) d * a := by
  rw [noDerivative_polynomial,polynomial_as_sum]
  induction xs with
  | nil =>
    change noDerivative ((0 : 𝒪)*constant a) d=0*a
    rw [Semiring.zero_mul,Semiring.zero_mul]
    exact Semiring.zero_mul _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Semiring.right_distrib]
    change noDerivative (monomial x.1 x.2*constant a) d+
      noDerivative ((xs.map fun y => monomial y.1 y.2).sum*constant a) d=
      (if x.1=d then x.2 else 0)*a+(xs.map fun y => if y.1=d then y.2 else 0).sum*a
    rw [monomial_mul,Nat.add_zero,noDerivative_monomial,ih]
    by_cases h : x.1=d <;> simp only [h,ite_true,ite_false,Semiring.zero_mul]

/-- Commutation with every derivative under (-∂_z) implies pairwise
commutation of all coefficients, including the constant terms. -/
theorem coefficients_commute_of_derivatives (xs ys : ℒ)
    (h : ∀ r, Commutes (polynomial xs) (derivative r (polynomial ys))) (d e : Nat) :
    noDerivative (polynomial xs) d * noDerivative (polynomial ys) e =
      noDerivative (polynomial ys) e * noDerivative (polynomial xs) d := by
  let A := polynomial xs
  have moments (r : Nat) : Commutes A (weighted ys (fun q => rising q r)) := by
    have eq := h r
    unfold Commutes at eq ⊢
    rw [derivative_polynomial,← Semiring.mul_assoc,polynomial_commutes_shift xs r,Semiring.mul_assoc,
      Semiring.mul_assoc] at eq
    exact cancel_shift _ eq
  let a := noDerivative (polynomial ys) e
  have eq : Commutes A (monomial e a) := commutes_extracted ys A e moments
  have shape : monomial e a = monomial e (1 : 𝒜) * constant a := by
    rw [monomial_mul,Nat.add_zero,Semiring.one_mul]
  unfold Commutes at eq
  rw [shape,← Semiring.mul_assoc,polynomial_commutes_shift xs e,Semiring.mul_assoc,
    Semiring.mul_assoc] at eq
  have c := cancel_shift e eq
  have result := congrArg (fun x : 𝒪 => noDerivative x d) c
  change noDerivative (polynomial xs*constant a) d = a*noDerivative (polynomial xs) d at result
  rwa [noDerivative_poly_const] at result

end SeriesCoefficientCommutation

#print axioms SeriesCoefficientCommutation.coefficients_commute_of_derivatives
