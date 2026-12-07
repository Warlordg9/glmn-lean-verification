import GlOneOneWeights

/-!
Exact action of the two relevant operators on the concrete ordered
PBW words of gl(1|1). Multiplication by h=a+b shifts two even
exponents up and has a lower correction from the odd letters.
-/
namespace GlOneOneOrderedAction
open Lean.Grind TensorPresentation MatrixPBWSpanning
open GlOneOne GlOneOneWeights
attribute [local instance] Semiring.npow

variable {K : Type} [Field K]

private abbrev A : U K := a true
private abbrev B : U K := b true
private abbrev X : U K := xi true
private abbrev Y : U K := eta true
private abbrev H : U K := h true
private abbrev V : U K := pair true

private theorem ba : B*A = (A : U K)*B := by
  have eq := defining_relation (envelopingRelations (K := K) 1 1) (1,1) (0,0)
  change B*A = A*B + (0 + -0) at eq
  simpa only [AddCommGroup.neg_zero, AddCommMonoid.zero_add, AddCommMonoid.add_zero] using eq

private theorem bx : B*X = X*B + (-X : U K) := by
  have eq := defining_relation (envelopingRelations (K := K) 1 1) (1,1) (0,1)
  change B*X = X*B + (0 + -X) at eq
  simpa only [AddCommMonoid.zero_add] using eq

private theorem by' : B*Y = Y*B + (Y : U K) := by
  have eq := defining_relation (envelopingRelations (K := K) 1 1) (1,1) (1,0)
  change B*Y = Y*B + (Y + -0) at eq
  simpa only [AddCommGroup.neg_zero, AddCommMonoid.add_zero] using eq

private theorem ax : A*X = X*A + (X : U K) := by
  have eq := defining_relation (envelopingRelations (K := K) 1 1) (0,0) (0,1)
  change A*X = X*A + (X + -0) at eq
  simpa only [AddCommGroup.neg_zero, AddCommMonoid.add_zero] using eq

private theorem ay : A*Y = Y*A + (-Y : U K) := by
  have eq := defining_relation (envelopingRelations (K := K) 1 1) (0,0) (1,0)
  change A*Y = Y*A + (0 + -Y) at eq
  simpa only [AddCommMonoid.zero_add] using eq

private theorem av : A*V = V*(A : U K) := by
  change A*(X*Y) = X*Y*A
  rw [← Semiring.mul_assoc,ax,Semiring.right_distrib,Semiring.mul_assoc X A Y,ay,
    Semiring.left_distrib,Ring.mul_neg,← Semiring.mul_assoc (X : U K) Y A,
    AddCommMonoid.add_assoc,AddCommGroup.neg_add_cancel,AddCommMonoid.add_zero]

private theorem bv : B*V = V*(B : U K) := by
  change B*(X*Y) = X*Y*B
  rw [← Semiring.mul_assoc,bx,Semiring.right_distrib,Semiring.mul_assoc X B Y,by',
    Semiring.left_distrib,Ring.neg_mul,← Semiring.mul_assoc (X : U K) Y B,
    AddCommMonoid.add_assoc,AddCommGroup.add_neg_cancel,AddCommMonoid.add_zero]

private theorem ha : H*A = A*(H : U K) := by
  change (A+B)*A = A*(A+B)
  rw [Semiring.right_distrib,Semiring.left_distrib,ba]

private theorem pow_commute {R : Type} [Ring R] (x y : R) (commute : x*y = y*x) (s : Nat) :
    x*y^s = y^s*x := by
  induction s with
  | zero => simp [Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one]
  | succ s ih =>
    calc
      x*y^(s+1) = (x*y^s)*y := by simp only [Semiring.pow_succ,Semiring.mul_assoc]
      _ = y^s*(x*y) := by rw [ih,Semiring.mul_assoc]
      _ = y^(s+1)*x := by rw [commute,Semiring.pow_succ,Semiring.mul_assoc]

def oddPart (e f : Bool) : U K := (if e then X else 1)*(if f then Y else 1)

def bWeight (e f : Bool) : K := (if f then 1 else 0)-(if e then 1 else 0)

def vWeight (e f : Bool) : K := (if e then 1 else 0)-(if f then 1 else 0)

private theorem b_oddPart (e f : Bool) :
    B*oddPart e f = oddPart e f*B + coeff (bWeight (K := K) e f)*(oddPart e f : U K) := by
  cases e <;> cases f <;>
    simp [oddPart,bWeight,Semiring.one_mul,Semiring.mul_one,
      AddCommGroup.sub_self, AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,
      AddCommMonoid.add_zero,AddCommMonoid.zero_add,Semiring.zero_mul,bx,by',Ring.neg_mul]
  exact bv

def incA (t : Tag) : Tag := (t.1+1,t.2)
def incB (t : Tag) : Tag := (t.1,t.2.1+1,t.2.2)

theorem incA_injective : Function.Injective incA := by
  intro t u eq
  have first := congrArg (fun t : Tag => t.1) eq
  have rest := congrArg (fun t : Tag => t.2) eq
  exact Prod.ext (Nat.add_right_cancel first) rest

theorem value_factors (t : Tag) :
    value (K := K) t = (A : U K)^t.1 * oddPart t.2.2.1 t.2.2.2 * B^t.2.1 := by
  rw [value_ordered,oddPart,← Semiring.mul_assoc]

private theorem mul_power_succ {R : Type} [Ring R] (a : R) (s : Nat) :
    a*a^s = a^(s+1) := by rw [Nat.add_comm,Semiring.pow_add,Semiring.pow_one]

theorem a_mul_value (t : Tag) : A*value t = value (K := K) (incA t) := by
  rw [value_factors t,value_factors (incA t)]
  simp only [incA,← Semiring.mul_assoc,mul_power_succ]

theorem b_mul_value (t : Tag) :
    B*value t = value (K := K) (incB t) + coeff (bWeight t.2.2.1 t.2.2.2)*value t := by
  let o := oddPart (K := K) t.2.2.1 t.2.2.2
  let r := (A : U K)^t.1
  let s := (B : U K)^t.2.1
  let c : U K := coeff (bWeight t.2.2.1 t.2.2.2)
  rw [value_factors t,value_factors (incB t)]
  change B*(r*o*s) = r*o*B^(t.2.1+1) + c*(r*o*s)
  calc
    B*(r*o*s) = r*(B*o)*s := by
      rw [← Semiring.mul_assoc,← Semiring.mul_assoc,pow_commute B A ba,Semiring.mul_assoc r]
    _ = r*(o*B+c*o)*s := by rw [b_oddPart]
    _ = r*o*B^(t.2.1+1)+ c*(r*o*s) := by
      rw [Semiring.left_distrib,Semiring.right_distrib,← Semiring.mul_assoc r o,
        Semiring.mul_assoc (r*o),mul_power_succ,← Semiring.mul_assoc r c,
        ← coeff_central, Semiring.mul_assoc c, Semiring.mul_assoc c]

theorem h_mul_value (t : Tag) :
    H * value t = value (K := K) (incA t) + value (incB t) +
      coeff (bWeight t.2.2.1 t.2.2.2)*value t := by
  change (A+B)*value t = _
  rw [Semiring.right_distrib,a_mul_value,b_mul_value,AddCommMonoid.add_assoc]

private theorem hb : H*B = B*(H : U K) := by
  change (A+B)*B = B*(A+B)
  rw [Semiring.right_distrib,Semiring.left_distrib,ba]

private theorem cancel_middle {R : Type} [AddCommGroup R] (p q z : R) :
    p+z+(q+-z) = p+q := by
  rw [AddCommMonoid.add_assoc p z,← AddCommMonoid.add_assoc z q,
    AddCommMonoid.add_comm z q,AddCommMonoid.add_assoc q z,
    AddCommGroup.add_neg_cancel,AddCommMonoid.add_zero]

private theorem hx : H*X = X*(H : U K) := by
  change (A+B)*X = X*(A+B)
  rw [Semiring.right_distrib,Semiring.left_distrib,ax,bx]
  exact cancel_middle (X*A) (X*B) (X : U K)

private theorem hy : H*Y = Y*(H : U K) := by
  change (A+B)*Y = Y*(A+B)
  rw [Semiring.right_distrib,Semiring.left_distrib,ay,by']
  simpa only [AddCommGroup.neg_neg] using cancel_middle (Y*A) (Y*B) (-Y : U K)

private theorem commute_product (x y z : U K) (xy : x*y = y*x) (xz : x*z = z*x) :
    x*(y*z) = y*z*x := by
  rw [← Semiring.mul_assoc,xy,Semiring.mul_assoc,xz,Semiring.mul_assoc y]

theorem h_commutes_value (t : Tag) : H*value t = value t*(H : U K) := by
  have ho : H*oddPart t.2.2.1 t.2.2.2 = oddPart t.2.2.1 t.2.2.2*(H : U K) := by
    unfold oddPart
    apply commute_product
    · cases t.2.2.1 <;> simp [hx, Semiring.one_mul,Semiring.mul_one]
    · cases t.2.2.2 <;> simp [hy, Semiring.one_mul,Semiring.mul_one]
  rw [value_factors]
  exact commute_product H _ _ (commute_product H _ _ (pow_commute H A ha _) ho)
    (pow_commute H B hb _)

variable [IsCharP K 0]

def adjoint (x : U K) : U K := V*x - x*V

omit [IsCharP K 0] in
theorem adjoint_add (x y : U K) : adjoint (x+y) = adjoint x+adjoint y := by
  unfold adjoint
  rw [Semiring.left_distrib,Semiring.right_distrib]
  grind only

omit [IsCharP K 0] in
theorem adjoint_scale (c : K) (x : U K) : adjoint (coeff c * x) = coeff c * adjoint x := by
  unfold adjoint
  rw [← Semiring.mul_assoc,← coeff_central _ c,Semiring.mul_assoc,Semiring.mul_assoc]
  simp [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]

omit [IsCharP K 0] in
private theorem adjoint_mul (x y : U K) : adjoint (x*y) = adjoint x*y+x*adjoint y := by
  unfold adjoint
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  have cancel {R : Type} [AddCommGroup R] (a b c : R) :
      a + -b = (a + -c) + (c + -b) := by
    rw [AddCommMonoid.add_assoc a,← AddCommMonoid.add_assoc (-c),
      AddCommGroup.neg_add_cancel,AddCommMonoid.zero_add]
  exact cancel (V*(x*y)) (x*(y*V)) (x*(V*y))

private theorem v_oddPart (e f : Bool) :
    adjoint (oddPart e f) = coeff (vWeight (K := K) e f) * H * (oddPart e f : U K) := by
  cases e <;> cases f <;>
    simp [oddPart,vWeight,adjoint,Semiring.one_mul,Semiring.mul_one,
      AddCommGroup.sub_self,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,
      AddCommMonoid.add_zero,AddCommMonoid.zero_add,Semiring.zero_mul,
      Semiring.mul_assoc,Ring.neg_mul,pair] <;> try rfl
  · have eq := quantum_pair_eta (K := K)
    rw [AddCommGroup.sub_eq_add_neg] at eq
    simpa [pair,Semiring.mul_assoc] using eq
  · have eq := quantum_pair_xi (K := K)
    rw [AddCommGroup.sub_eq_add_neg] at eq
    simpa [pair,Semiring.mul_assoc] using eq

omit [IsCharP K 0] in
private theorem adjoint_power_zero (z : U K) (hz : V*z=z*V) (r : Nat) :
    adjoint (z^r) = 0 := by
  unfold adjoint
  rw [pow_commute V z hz,AddCommGroup.sub_self]

theorem adjoint_value (t : Tag) :
    adjoint (value (K := K) t) = H * (coeff (vWeight t.2.2.1 t.2.2.2) * value t) := by
  rw [value_factors,adjoint_mul,adjoint_mul,
    adjoint_power_zero A av.symm,adjoint_power_zero B bv.symm,
    Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.mul_zero,
    AddCommMonoid.add_zero,v_oddPart]
  simp only [← Semiring.mul_assoc]
  have swap : (A : U K)^t.1 * coeff (vWeight t.2.2.1 t.2.2.2) * H =
      H * coeff (vWeight t.2.2.1 t.2.2.2) * A^t.1 := by
    rw [← coeff_central _ (vWeight _ _) (A^t.1),
      Semiring.mul_assoc (coeff _),← pow_commute H A ha,
      ← Semiring.mul_assoc (coeff _) H,coeff_central _ (vWeight _ _) H]
  rw [swap]

end GlOneOneOrderedAction

#print axioms GlOneOneOrderedAction.h_mul_value
#print axioms GlOneOneOrderedAction.adjoint_value
