import Lean

/-! The alternating square over a one-generator algebra is cyclic under
symmetric multiplication. The proof uses the identity for the difference
of two powers and makes the required scalar and spanning inputs explicit. -/
namespace TwoSheetCyclicity
open Lean.Grind

variable {A : Type} [CommRing A]

structure Swap (A : Type) [CommRing A] where
  run : A → A
  zero : run 0 = 0
  one : run 1 = 1
  add : ∀ x y, run (x+y)=run x+run y
  neg : ∀ x, run (-x)= -run x
  mul : ∀ x y, run (x*y)=run x*run y

variable (s : Swap A)

def Fixed (x : A) : Prop := s.run x=x
def Alternating (x : A) : Prop := s.run x= -x

private theorem swap_pow (x : A) (n : Nat) : s.run (x^n)=(s.run x)^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,s.one]
  | succ n ih => simp only [Semiring.pow_succ,s.mul,ih]

private theorem swap_sub (x y : A) : s.run (x-y)=s.run x-s.run y := by
  simp only [AddCommGroup.sub_eq_add_neg,s.add,s.neg]

inductive SymmetricGenerated (base : A → Prop) (u v : A) : A → Prop
  | zero : SymmetricGenerated base u v 0
  | one : SymmetricGenerated base u v 1
  | scalar {c} : base c → SymmetricGenerated base u v c
  | first : SymmetricGenerated base u v (u+v)
  | second : SymmetricGenerated base u v (u*v)
  | add {a b} : SymmetricGenerated base u v a → SymmetricGenerated base u v b →
      SymmetricGenerated base u v (a+b)
  | neg {a} : SymmetricGenerated base u v a → SymmetricGenerated base u v (-a)
  | mul {a b} : SymmetricGenerated base u v a → SymmetricGenerated base u v b →
      SymmetricGenerated base u v (a*b)

inductive TensorSpan (base : A → Prop) (u v : A) : A → Prop
  | zero : TensorSpan base u v 0
  | term {c} : base c → ∀ i j : Nat, TensorSpan base u v (c*(u^i*v^j))
  | add {x y} : TensorSpan base u v x → TensorSpan base u v y → TensorSpan base u v (x+y)

theorem generated_fixed {base : A → Prop} {u v x : A}
    (hu : s.run u=v) (hv : s.run v=u) (scalar : ∀ c, base c → Fixed s c)
    (hx : SymmetricGenerated base u v x) : Fixed s x := by
  unfold Fixed at *
  induction hx with
  | zero => exact s.zero
  | one => exact s.one
  | scalar h => exact scalar _ h
  | first => rw [s.add,hu,hv,AddCommMonoid.add_comm]
  | second => rw [s.mul,hu,hv,CommRing.mul_comm]
  | add _ _ h₁ h₂ => rw [s.add,h₁,h₂]
  | neg _ h => rw [s.neg,h]
  | mul _ _ h₁ h₂ => rw [s.mul,h₁,h₂]

private theorem generated_sub {base : A → Prop} {u v a b : A}
    (ha : SymmetricGenerated base u v a) (hb : SymmetricGenerated base u v b) :
    SymmetricGenerated base u v (a-b) := by
  rw [AddCommGroup.sub_eq_add_neg]
  exact .add ha (.neg hb)

private theorem generated_pow {base : A → Prop} {u v a : A}
    (ha : SymmetricGenerated base u v a) (n : Nat) :
    SymmetricGenerated base u v (a^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact .one
  | succ n ih => rw [Semiring.pow_succ]; exact .mul ih ha

/-- Complete homogeneous symmetric polynomials in two variables. -/
def complete (u v : A) : Nat → A
  | 0 => 1
  | 1 => u+v
  | n+2 => (u+v)*complete u v (n+1)-u*v*complete u v n

private theorem complete_generated (base : A → Prop) (u v : A) (n : Nat) :
    SymmetricGenerated base u v (complete u v n) := by
  have two : ∀ n, SymmetricGenerated base u v (complete u v n) ∧
      SymmetricGenerated base u v (complete u v (n+1)) := by
    intro n
    induction n with
    | zero => exact ⟨.one,.first⟩
    | succ n ih =>
      exact ⟨ih.2,generated_sub (.mul .first ih.2) (.mul .second ih.1)⟩
  exact (two n).1

private theorem difference_recurrence (u v : A) (n : Nat) :
    v^(n+2)-u^(n+2)=(u+v)*(v^(n+1)-u^(n+1))-u*v*(v^n-u^n) := by
  simp only [Semiring.pow_succ,AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib,Ring.mul_neg]
  grind

theorem difference_of_powers (u v : A) (n : Nat) :
    v^(n+1)-u^(n+1)=complete u v n*(v-u) := by
  let P := fun n => v^(n+1)-u^(n+1)=complete u v n*(v-u)
  have both : ∀ n, P n ∧ P (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · change v^1-u^1=(1:A)*(v-u)
        simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
      · change v^2-u^2=(u+v)*(v-u)
        simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,
          AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.mul_neg]
        grind
    | succ n ih =>
      have left : v^(n+1)-u^(n+1)=complete u v n*(v-u) := ih.1
      have right : v^(n+2)-u^(n+2)=complete u v (n+1)*(v-u) := ih.2
      refine ⟨right,?_⟩
      change v^(n+3)-u^(n+3)=complete u v (n+2)*(v-u)
      rw [difference_recurrence u v (n+1),right,left,complete]
      simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Semiring.mul_assoc,Ring.neg_mul]
  exact (both n).1

private theorem power_add (a : A) (i j : Nat) : a^(i+j)=a^i*a^j := by
  induction j with
  | zero => simp only [Nat.add_zero,Semiring.pow_zero,Semiring.mul_one]
  | succ j ih =>
    rw [Nat.add_succ,Semiring.pow_succ,Semiring.pow_succ,ih,Semiring.mul_assoc]

private theorem product_pow (u v : A) (i : Nat) : (u*v)^i=u^i*v^i := by
  induction i with
  | zero => simp only [Semiring.pow_zero,Semiring.one_mul]
  | succ i ih =>
    simp only [Semiring.pow_succ,ih]
    grind

theorem alternating_monomial (base : A → Prop) (u v : A) (i j : Nat) :
    ∃ a : A, SymmetricGenerated base u v a ∧ u^i*v^j-v^i*u^j=a*(v-u) := by
  have ordered (i j : Nat) (lt : i<j) :
      ∃ a : A, SymmetricGenerated base u v a ∧ u^i*v^j-v^i*u^j=a*(v-u) := by
    let r := j-i-1
    have length : j=i+(r+1) := by dsimp [r]; omega
    refine ⟨(u*v)^i*complete u v r,
      .mul (generated_pow .second i) (complete_generated base u v r),?_⟩
    calc
      _ = (u*v)^i*(v^(r+1)-u^(r+1)) := by
        rw [length,power_add v i,power_add u i,product_pow]
        simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]
        grind
      _ = _ := by rw [difference_of_powers,Semiring.mul_assoc]
  rcases Nat.lt_trichotomy i j with hij | equal | hji
  · exact ordered i j hij
  · subst j
    refine ⟨0,.zero,?_⟩
    rw [CommRing.mul_comm (u^i),AddCommGroup.sub_self,Semiring.zero_mul]
  · obtain ⟨a,ha,eq⟩ := ordered j i hji
    refine ⟨-a,.neg ha,?_⟩
    rw [Ring.neg_mul,← eq,AddCommGroup.neg_sub,CommRing.mul_comm (u^j),
      CommRing.mul_comm (v^j)]

private theorem alternating_difference {base : A → Prop} {u v x : A}
    (hu : s.run u=v) (hv : s.run v=u) (scalar : ∀ c, base c → Fixed s c)
    (hx : TensorSpan base u v x) :
    ∃ a, SymmetricGenerated base u v a ∧ x-s.run x=a*(v-u) := by
  induction hx with
  | zero =>
    exact ⟨0,.zero,by rw [s.zero,AddCommGroup.sub_self,Semiring.zero_mul]⟩
  | term hc i j =>
    rename_i c
    obtain ⟨a,ha,eq⟩ := alternating_monomial base u v i j
    refine ⟨c*a,.mul (.scalar hc) ha,?_⟩
    have sc : s.run c=c := scalar c hc
    rw [s.mul,s.mul,swap_pow,swap_pow,hu,hv,sc]
    calc
      _ = c*(u^i*v^j-v^i*u^j) := by
        simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]
      _ = _ := by rw [eq,Semiring.mul_assoc]

  | add _ _ ih₁ ih₂ =>
    obtain ⟨a,ha,eq₁⟩ := ih₁
    obtain ⟨b,hb,eq₂⟩ := ih₂
    refine ⟨a+b,.add ha hb,?_⟩
    rw [s.add,Semiring.right_distrib,← eq₁,← eq₂]
    grind

/-- Over a ring in which two is invertible, alternating tensors are
generated by the difference of the two coordinates. -/
theorem alternating_cyclic {base : A → Prop} {u v x half : A}
    (hu : s.run u=v) (hv : s.run v=u) (scalar : ∀ c, base c → Fixed s c)
    (half_scalar : base half) (inverse : half+half=1)
    (hx : TensorSpan base u v x) (anti : Alternating s x) :
    ∃ a, SymmetricGenerated base u v a ∧ x=a*(v-u) := by
  obtain ⟨a,ha,eq⟩ := alternating_difference s hu hv scalar hx
  refine ⟨half*a,.mul (.scalar half_scalar) ha,?_⟩
  change s.run x= -x at anti
  rw [Semiring.mul_assoc,← eq,anti,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_neg,
    Semiring.left_distrib,← Semiring.right_distrib,inverse,Semiring.one_mul]

theorem alternating_generator {u v : A} (hu : s.run u=v) (hv : s.run v=u) :
    Alternating s (v-u) := by
  unfold Alternating
  rw [swap_sub,hu,hv,AddCommGroup.neg_sub]

/-- Every endomorphism commuting with symmetric multiplication on the
alternating square is itself multiplication by a symmetric element. -/
theorem commutant_is_multiplication {base : A → Prop} {u v half : A}
    (hu : s.run u=v) (hv : s.run v=u) (scalar : ∀ c, base c → Fixed s c)
    (half_scalar : base half) (inverse : half+half=1) (span : ∀ x : A, TensorSpan base u v x)
    (F : A → A)
    (preserves : ∀ x, Alternating s x → Alternating s (F x))
    (commute : ∀ a x, SymmetricGenerated base u v a → Alternating s x → F (a*x)=a*F x) :
    ∃ a, SymmetricGenerated base u v a ∧ ∀ x, Alternating s x → F x=a*x := by
  have gen := alternating_generator s hu hv
  obtain ⟨a,ha,eq⟩ := alternating_cyclic s hu hv scalar half_scalar inverse
    (span (F (v-u))) (preserves _ gen)
  refine ⟨a,ha,?_⟩
  intro x hx
  obtain ⟨b,hb,ex⟩ := alternating_cyclic s hu hv scalar half_scalar inverse (span x) hx
  rw [ex,commute b _ hb gen,eq,← Semiring.mul_assoc,← Semiring.mul_assoc,CommRing.mul_comm b a]

end TwoSheetCyclicity

#print axioms TwoSheetCyclicity.difference_of_powers
#print axioms TwoSheetCyclicity.alternating_cyclic
#print axioms TwoSheetCyclicity.commutant_is_multiplication
