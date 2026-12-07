import RectangleCoordinateAlgebra
import MatrixSuperalgebra

/-! The two frozen Hamiltonian matrices of a quadratic symbol are the
dual multiplication and negative multiplication matrices once the
frozen pairing intertwines multiplication. Perfectness is proved from
the two coefficient bases and the invertible slope differences. -/
namespace SpectralOddMultiplication

open Lean.Grind
open RectangleCoordinateAlgebra (CoefficientMap)
open MatrixSuperalgebra (sumAdd sumPoint leftSum rightSum sumZeros)

variable {R A I : Type} [CommRing R] [CommRing A] [DecidableEq I]
variable (ρ : CoefficientMap R A)

structure Indices (I : Type) where
  entries : List I
  complete : ∀ i, i ∈ entries
  nodup : entries.Nodup

variable (E : Indices I)

def expand (b : I → A) (c : I → R) : A :=
  (E.entries.map (fun i => ρ.run (c i)*b i)).sum

structure Basis where
  entry : I → A
  read : A → I → R
  read_expansion : ∀ c, read (expand ρ E entry c)=c
  expansion_read : ∀ a, expand ρ E entry (read a)=a

namespace Basis
variable {ρ E} (B : Basis ρ E)

omit [DecidableEq I] in
theorem expansion_add (a b : I → R) :
    expand ρ E B.entry (fun i => a i+b i) =
      expand ρ E B.entry a+expand ρ E B.entry b := by
  simp only [expand,ρ.add,Semiring.right_distrib,sumAdd]

omit [DecidableEq I] in
theorem expansion_scale (c : R) (a : I → R) :
    expand ρ E B.entry (fun i => c*a i) = ρ.run c*expand ρ E B.entry a := by
  simp only [expand,ρ.mul,Semiring.mul_assoc,leftSum]

omit [DecidableEq I] in
theorem expansion_zero : expand ρ E B.entry (fun _ => 0) = 0 := by
  simp only [expand,ρ.zero,Semiring.zero_mul,sumZeros]

omit [DecidableEq I] in
theorem read_add (a b : A) : B.read (a+b) = fun i => B.read a i+B.read b i := by
  have eq := B.read_expansion (fun i => B.read a i+B.read b i)
  rwa [B.expansion_add,B.expansion_read,B.expansion_read] at eq

omit [DecidableEq I] in
theorem read_scale (c : R) (a : A) : B.read (ρ.run c*a) = fun i => c*B.read a i := by
  have eq := B.read_expansion (fun i => c*B.read a i)
  rwa [B.expansion_scale,B.expansion_read] at eq

omit [DecidableEq I] in
theorem read_zero : B.read 0 = fun _ => 0 := by
  have eq := B.read_expansion (fun _ => 0)
  rwa [B.expansion_zero] at eq

theorem read_entry (i : I) : B.read (B.entry i) = fun j => if j=i then 1 else 0 := by
  have eq := B.read_expansion (fun j => if j=i then 1 else 0)
  have simple : expand ρ E B.entry (fun j => if j=i then 1 else 0) = B.entry i := by
    unfold expand
    rw [List.map_congr_left (g := fun j => if j=i then B.entry i else 0)]
    · exact sumPoint E.entries i _ E.nodup (E.complete i)
    · intro j _
      by_cases h : j=i
      · subst j
        simp only [ite_true,ρ.one,Semiring.one_mul]
      · simp only [h,ite_false,ρ.zero,Semiring.zero_mul]
  rwa [simple] at eq

end Basis

/-- A functional linear over the coefficient ring (R). -/
structure Dual where
  run : A → R
  map_zero : run 0=0
  map_add : ∀ a b, run (a+b)=run a+run b
  map_scale : ∀ (c : R) a, run (ρ.run c*a)=c*run a

namespace Dual
variable {ρ} (ℓ : Dual ρ)

theorem extensional {u v : Dual ρ} (h : ∀ a, u.run a=v.run a) : u=v := by
  cases u
  cases v
  have eq := funext h
  subst_vars
  rfl

omit [DecidableEq I] in
theorem on_expansion {E : Indices I} (b : I → A) (c : I → R) :
    ℓ.run (expand ρ E b c) = (E.entries.map fun i => c i*ℓ.run (b i)).sum := by
  unfold expand
  induction E.entries with
  | nil => exact ℓ.map_zero
  | cons i ls ih =>
    simp only [List.map_cons,List.sum_cons,ℓ.map_add,ℓ.map_scale,ih]

omit [DecidableEq I] in
theorem from_basis {E : Indices I} (B : Basis ρ E) {u v : Dual ρ}
    (eq : ∀ i, u.run (B.entry i)=v.run (B.entry i)) : u=v := by
  apply extensional
  intro a
  rw [← B.expansion_read a,u.on_expansion,v.on_expansion]
  simp only [eq]

def fromValues {E : Indices I} (B : Basis ρ E) (c : I → R) : Dual ρ where
  run a := (E.entries.map (fun i => B.read a i*c i)).sum
  map_zero := by simp only [B.read_zero,Semiring.zero_mul,sumZeros]
  map_add a b := by simp only [B.read_add,Semiring.right_distrib,sumAdd]
  map_scale c a := by simp only [B.read_scale,Semiring.mul_assoc,leftSum]

theorem fromValues_entry {E : Indices I} (B : Basis ρ E) (c : I → R) (i : I) :
    (fromValues B c).run (B.entry i) = c i := by
  change (E.entries.map fun j => B.read (B.entry i) j*c j).sum=c i
  rw [B.read_entry]
  rw [List.map_congr_left (g := fun j => if j=i then c i else 0)]
  · exact sumPoint E.entries i _ E.nodup (E.complete i)
  · intro j _
    by_cases h : j=i
    · subst j
      simp only [ite_true,Semiring.one_mul]
    · simp only [h,ite_false,Semiring.zero_mul]

def dualMul (a : A) : Dual ρ where
  run x := ℓ.run (x*a)
  map_zero := by rw [Semiring.zero_mul,ℓ.map_zero]
  map_add x y := by rw [Semiring.right_distrib,ℓ.map_add]
  map_scale c x := by rw [Semiring.mul_assoc,ℓ.map_scale]

def neg : Dual ρ where
  run x := -ℓ.run x
  map_zero := by rw [ℓ.map_zero,AddCommGroup.neg_zero]
  map_add x y := by rw [ℓ.map_add,AddCommGroup.neg_add]
  map_scale c x := by rw [ℓ.map_scale,Ring.mul_neg]

end Dual

variable {ρ E} (B C : Basis ρ E) (δ : I → R)

def tau (ξ : Dual ρ) : A :=
  expand ρ E B.entry (fun i => δ i*ξ.run (C.entry i))

omit [DecidableEq I] in
theorem tau_neg (ξ : Dual ρ) : tau B C δ (Dual.neg ξ) = -tau B C δ ξ := by
  unfold tau
  have equality :
      (fun i => δ i*(Dual.neg ξ).run (C.entry i)) =
      (fun i => (-1 : R)*(δ i*ξ.run (C.entry i))) := by
    funext i
    change δ i*(-ξ.run (C.entry i)) = _
    rw [Ring.mul_neg,Ring.neg_mul,Semiring.one_mul]
  rw [equality,B.expansion_scale]
  have negOne : ρ.run (-1) = -(1 : A) := by
    unfold Neg.neg
    have eq := ρ.add (-1) 1
    rw [Ring.neg_add_cancel,ρ.zero,ρ.one] at eq
    grind only
  rw [negOne,Ring.neg_mul,Semiring.one_mul]

theorem tau_bijective (ι : I → R) (unit : ∀ i,δ i*ι i=1) :
    Function.Injective (tau B C δ) ∧ Function.Surjective (tau B C δ) := by
  constructor
  · intro x y same
    have values := congrArg B.read same
    unfold tau at values
    rw [B.read_expansion,B.read_expansion] at values
    apply Dual.from_basis C
    intro i
    have eq := congrFun values i
    change δ i*x.run (C.entry i)=δ i*y.run (C.entry i) at eq
    have cancel := congrArg (fun z => ι i*z) eq
    rw [← Semiring.mul_assoc,← Semiring.mul_assoc,CommSemiring.mul_comm (ι i) (δ i),
      unit i,Semiring.one_mul,Semiring.one_mul] at cancel
    exact cancel
  · intro z
    let x := Dual.fromValues C (fun i => ι i*B.read z i)
    refine ⟨x,?_⟩
    unfold tau
    have coords :
        (fun i => δ i*x.run (C.entry i)) = B.read z := by
      funext i
      change δ i*(Dual.fromValues C (fun i => ι i*B.read z i)).run (C.entry i)=_
      rw [Dual.fromValues_entry,← Semiring.mul_assoc,unit,Semiring.one_mul]
    rw [coords,B.expansion_read]

/-- Frozen quadratic action on the first odd space, in the coordinates
dual to the first product basis. -/
def positiveAction (q ξ : Dual ρ) : Dual ρ :=
  Dual.fromValues B (fun i => (E.entries.map (fun j =>
    (δ j*q.run (B.entry i*C.entry j))*ξ.run (B.entry j))).sum)

/-- Frozen quadratic action on the second odd space. The minus comes
from moving the odd variable through the first factor of the symbol. -/
def negativeAction (q η : Dual ρ) : Dual ρ :=
  Dual.fromValues C (fun j => -((E.entries.map (fun i =>
    (δ i*η.run (C.entry i))*q.run (B.entry i*C.entry j))).sum))

def Balanced : Prop :=
  ∀ (a : A) (ξ : Dual ρ), tau B C δ (ξ.dualMul a) = a*tau B C δ ξ

theorem positive_action_is_dual_mul (balanced : Balanced B C δ) (q ξ : Dual ρ) :
    positiveAction B C δ q ξ = ξ.dualMul (tau B C δ q) := by
  apply Dual.from_basis B
  intro i
  rw [positiveAction,Dual.fromValues_entry]
  change _ = ξ.run (B.entry i*tau B C δ q)
  rw [← balanced (B.entry i) q,tau,ξ.on_expansion]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  change (δ j*q.run (B.entry i*C.entry j))*ξ.run (B.entry j) =
    (δ j*q.run (C.entry j*B.entry i))*ξ.run (B.entry j)
  rw [CommSemiring.mul_comm (B.entry i) (C.entry j)]

theorem negative_action_formula (q η : Dual ρ) :
    negativeAction B C δ q η = Dual.neg (q.dualMul (tau B C δ η)) := by
  apply Dual.from_basis C
  intro j
  rw [negativeAction,Dual.fromValues_entry]
  change _ = -q.run (C.entry j*tau B C δ η)
  rw [CommSemiring.mul_comm (C.entry j),tau]
  have expandMul :
      expand ρ E B.entry (fun i => δ i*η.run (C.entry i))*C.entry j =
      (E.entries.map (fun i => ρ.run (δ i*η.run (C.entry i))*(B.entry i*C.entry j))).sum := by
    unfold expand
    rw [← rightSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Semiring.mul_assoc]
  rw [expandMul]
  have formSum (ls : List I) :
      q.run ((ls.map (fun i => ρ.run (δ i*η.run (C.entry i))*(B.entry i*C.entry j))).sum) =
        (ls.map (fun i => (δ i*η.run (C.entry i))*q.run (B.entry i*C.entry j))).sum := by
    induction ls with
    | nil => exact q.map_zero
    | cons i ls ih => simp only [List.map_cons,List.sum_cons,q.map_add,q.map_scale,ih]
  rw [formSum]

theorem negative_action_is_negative_mul (balanced : Balanced B C δ) (q η : Dual ρ) :
    tau B C δ (negativeAction B C δ q η) = -(tau B C δ q*tau B C δ η) := by
  rw [negative_action_formula,tau_neg,balanced,CommSemiring.mul_comm]

/-- Every multiplication is realized by one quadratic functional. -/
theorem every_multiplication_pair (ι : I → R) (unit : ∀ i,δ i*ι i=1)
    (balanced : Balanced B C δ) (b : A) :
    ∃ q : Dual ρ, (∀ ξ,positiveAction B C δ q ξ=ξ.dualMul b) ∧
      (∀ η,tau B C δ (negativeAction B C δ q η)=-(b*tau B C δ η)) := by
  obtain ⟨q,h⟩ := (tau_bijective B C δ ι unit).2 b
  refine ⟨q,?_,?_⟩
  · intro ξ
    rw [positive_action_is_dual_mul B C δ balanced,h]
  · intro η
    rw [negative_action_is_negative_mul B C δ balanced,h]

section BalanceGenerators

def BalancedAt (a : A) : Prop :=
  ∀ ξ : Dual ρ, tau B C δ (ξ.dualMul a)=a*tau B C δ ξ

private def dualAdd (u v : Dual ρ) : Dual ρ where
  run a := u.run a+v.run a
  map_zero := by rw [u.map_zero,v.map_zero,AddCommMonoid.zero_add]
  map_add a b := by rw [u.map_add,v.map_add]; grind only
  map_scale c a := by rw [u.map_scale,v.map_scale,Semiring.left_distrib]

omit [DecidableEq I] in
private theorem tau_add (u v : Dual ρ) :
    tau B C δ (dualAdd u v)=tau B C δ u+tau B C δ v := by
  unfold tau
  have coeff : (fun i => δ i*(dualAdd u v).run (C.entry i)) =
      (fun i => δ i*u.run (C.entry i)+δ i*v.run (C.entry i)) := by
    funext i
    exact Semiring.left_distrib _ _ _
  rw [coeff,B.expansion_add]

omit [DecidableEq I] in
theorem balancedAt_scalar (c : R) : BalancedAt B C δ (ρ.run c) := by
  intro ξ
  unfold tau
  have coeff : (fun i => δ i*(ξ.dualMul (ρ.run c)).run (C.entry i)) =
      (fun i => c*(δ i*ξ.run (C.entry i))) := by
    funext i
    change δ i*ξ.run (C.entry i*ρ.run c)=_
    rw [CommSemiring.mul_comm (C.entry i),ξ.map_scale]
    grind only
  rw [coeff,B.expansion_scale]

omit [DecidableEq I] in
theorem balancedAt_add {a b : A} (ha : BalancedAt B C δ a) (hb : BalancedAt B C δ b) :
    BalancedAt B C δ (a+b) := by
  intro ξ
  have eq : ξ.dualMul (a+b)=dualAdd (ξ.dualMul a) (ξ.dualMul b) := by
    apply Dual.extensional
    intro x
    change ξ.run (x*(a+b))=ξ.run (x*a)+ξ.run (x*b)
    rw [Semiring.left_distrib,ξ.map_add]
  rw [eq,tau_add,ha,hb,Semiring.right_distrib]

omit [DecidableEq I] in
theorem balancedAt_mul {a b : A} (ha : BalancedAt B C δ a) (hb : BalancedAt B C δ b) :
    BalancedAt B C δ (a*b) := by
  intro ξ
  have eq : ξ.dualMul (a*b)=(ξ.dualMul b).dualMul a := by
    apply Dual.extensional
    intro x
    change ξ.run (x*(a*b))=ξ.run ((x*a)*b)
    rw [Semiring.mul_assoc]
  rw [eq,ha,hb,Semiring.mul_assoc]

inductive Generated (lambda t : A) : A → Prop
  | scalar (c : R) : Generated lambda t (ρ.run c)
  | first : Generated lambda t lambda
  | second : Generated lambda t t
  | add {a b : A} : Generated lambda t a → Generated lambda t b → Generated lambda t (a+b)
  | mul {a b : A} : Generated lambda t a → Generated lambda t b → Generated lambda t (a*b)

omit [DecidableEq I] in
theorem balanced_from_two_generators (lambda t : A) (generates : ∀ a : A, Generated (ρ := ρ) lambda t a)
    (first : BalancedAt B C δ lambda) (second : BalancedAt B C δ t) :
    Balanced B C δ := by
  intro a
  induction generates a with
  | scalar c => exact balancedAt_scalar B C δ c
  | first => exact first
  | second => exact second
  | add _ _ h k => exact balancedAt_add B C δ h k
  | mul _ _ h k => exact balancedAt_mul B C δ h k

end BalanceGenerators
end SpectralOddMultiplication

#print axioms SpectralOddMultiplication.tau_bijective
#print axioms SpectralOddMultiplication.every_multiplication_pair

#print axioms SpectralOddMultiplication.balanced_from_two_generators
