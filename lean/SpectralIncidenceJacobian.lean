import DualNumbers

/-! Evaluation of the literal equations of the planar incidence family
and the Jacobian test for first-order lifts. -/
namespace SpectralIncidenceJacobian
open Lean.Grind DualNumbers
attribute [local instance] Semiring.natCast

structure Term (R : Type) where
  coefficient : R
  xDegree : Nat
  yDegree : Nat

abbrev Polynomial (R : Type) := List (Term R)

variable {R : Type} [CommRing R]

def evaluate (p : Polynomial R) (x y : R) : R :=
  (p.map fun a => a.coefficient*(x^a.xDegree*y^a.yDegree)).sum

def partialX (p : Polynomial R) (x y : R) : R :=
  (p.map fun a => a.coefficient*(Nat.cast a.xDegree*x^(a.xDegree-1)*y^a.yDegree)).sum

def partialY (p : Polynomial R) (x y : R) : R :=
  (p.map fun a => a.coefficient*(x^a.xDegree*(Nat.cast a.yDegree*y^(a.yDegree-1)))).sum

def evaluateDual (p : Polynomial R) (x y : Dual R) : Dual R :=
  (p.map fun a => constant a.coefficient*(x^a.xDegree*y^a.yDegree)).sum

private theorem dual_power_value (x u : R) (n : Nat) :
    ((⟨x,u⟩ : Dual R)^n).value=x^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,value_one]
  | succ n ih => simp only [Semiring.pow_succ,value_mul,ih]

private theorem dual_power_tangent (x u : R) (n : Nat) :
    ((⟨x,u⟩ : Dual R)^n).tangent=Nat.cast n*x^(n-1)*u := by
  induction n with
  | zero =>
    simp only [Semiring.pow_zero,tangent_one,Semiring.natCast_zero,Semiring.zero_mul]
  | succ n ih =>
    rw [Semiring.pow_succ (⟨x,u⟩ : Dual R),tangent_mul,dual_power_value,ih]
    change x^n*u+(Nat.cast (R := R) n*x^(n-1)*u)*x = Nat.cast (n+1)*x^n*u
    cases n with
    | zero =>
      simp only [Semiring.pow_zero,Semiring.natCast_one,Semiring.natCast_zero,Semiring.zero_mul,
        Semiring.one_mul,Semiring.add_zero,Nat.zero_add]
    | succ n =>
      have power : x^(n+1)=x^n*x := Semiring.pow_succ x n
      simp only [Nat.add_sub_cancel,Semiring.natCast_succ,power,Semiring.right_distrib]
      grind

theorem evaluate_dual (p : Polynomial R) (x y u v : R) :
    evaluateDual p ⟨x,u⟩ ⟨y,v⟩ =
      ⟨evaluate p x y,partialX p x y*u+partialY p x y*v⟩ := by
  induction p with
  | nil =>
    apply extensional <;> simp [evaluate,evaluateDual,partialX,partialY,
      Semiring.zero_mul,AddCommMonoid.zero_add]
  | cons a p ih =>
    unfold evaluateDual evaluate partialX partialY at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih]
    apply extensional
    · simp only [value_add,value_mul,dual_power_value]
      rfl
    · simp only [tangent_add,tangent_mul,value_mul,dual_power_value,dual_power_tangent]
      change _*_+0*(_*_) + (_*_+_*_) = _
      simp only [constant,Semiring.zero_mul,Semiring.add_zero,Semiring.left_distrib,Semiring.right_distrib]
      grind

/-- Adding the three free affine coefficients gives independent values
and independent first derivatives at any point. -/
def addAffine (p : Polynomial R) (c a b : R) : Polynomial R :=
  ⟨c,0,0⟩::⟨a,1,0⟩::⟨b,0,1⟩::p

theorem affine_values (p : Polynomial R) (x y c a b : R) :
    evaluate (addAffine p c a b) x y = c+a*x+b*y+evaluate p x y ∧
    partialX (addAffine p c a b) x y = a+partialX p x y ∧
    partialY (addAffine p c a b) x y = b+partialY p x y := by
  simp only [addAffine,evaluate,partialX,partialY,List.map_cons,List.sum_cons,
    Semiring.pow_zero,Semiring.pow_succ,Semiring.natCast_one,Semiring.natCast_zero,
    Semiring.zero_mul,Semiring.mul_zero,Semiring.one_mul,Semiring.mul_one,
    AddCommMonoid.zero_add,AddCommMonoid.add_assoc,Nat.sub_self, and_true]

/-- At each point, lower affine coefficients form exact coordinates
for the prescribed value and its two partial derivatives. -/
theorem arbitrary_first_jet (p : Polynomial R) (x y v dx dy : R) :
    ∃ c : R × R × R,
      (evaluate (addAffine p c.1 c.2.1 c.2.2) x y = v ∧
       partialX (addAffine p c.1 c.2.1 c.2.2) x y=dx ∧
       partialY (addAffine p c.1 c.2.1 c.2.2) x y=dy) ∧
      ∀ c' : R × R × R,
        (evaluate (addAffine p c'.1 c'.2.1 c'.2.2) x y=v ∧
         partialX (addAffine p c'.1 c'.2.1 c'.2.2) x y=dx ∧
         partialY (addAffine p c'.1 c'.2.1 c'.2.2) x y=dy) → c'=c := by
  let a := dx-partialX p x y
  let b := dy-partialY p x y
  let c := v-evaluate p x y-a*x-b*y
  refine ⟨(c,a,b),?_,?_⟩
  · have eq := affine_values p x y c a b
    change evaluate (addAffine p c a b) x y=v ∧
      partialX (addAffine p c a b) x y=dx ∧
      partialY (addAffine p c a b) x y=dy
    rw [eq.1,eq.2.1,eq.2.2]
    dsimp [a,b,c]
    grind
  · rintro ⟨c',a',b'⟩ test
    have eq := affine_values p x y c' a' b'
    rcases test with ⟨h₁,h₂,h₃⟩
    change evaluate (addAffine p c' a' b') x y=v at h₁
    change partialX (addAffine p c' a' b') x y=dx at h₂
    change partialY (addAffine p c' a' b') x y=dy at h₃
    rw [eq.1] at h₁
    rw [eq.2.1] at h₂
    rw [eq.2.2] at h₃
    have ea : a'=a := by dsimp [a]; grind
    have eb : b'=b := by dsimp [b]; grind
    have ec : c'=c := by rw [ea,eb] at h₁; dsimp [c]; grind
    exact Prod.ext ec (Prod.ext ea eb)

section Field
variable {K : Type} [Field K]

theorem two_point_values (p : Polynomial K) (x y x' y' z z' : K)
    (distinct : x≠x' ∨ y≠y') :
    ∃ c a b : K, evaluate (addAffine p c a b) x y=z ∧
      evaluate (addAffine p c a b) x' y'=z' := by
  let w := z-evaluate p x y
  let w' := z'-evaluate p x' y'
  rcases distinct with dx | dy
  · let a := (w'-w)/(x'-x)
    let c := w-a*x
    have ae : a*(x'-x)=w'-w :=
      Field.div_mul_cancel (by intro h; apply dx; grind)
    refine ⟨c,a,0, ?_⟩
    rw [(affine_values p x y c a 0).1,(affine_values p x' y' c a 0).1]
    constructor
    · dsimp [c,w]; grind
    · have h : a*x'-a*x=w'-w := by
        simpa only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg] using ae
      dsimp [c,w,w'] at h ⊢
      grind
  · let b := (w'-w)/(y'-y)
    let c := w-b*y
    have be : b*(y'-y)=w'-w :=
      Field.div_mul_cancel (by intro h; apply dy; grind)
    refine ⟨c,0,b,?_⟩
    rw [(affine_values p x y c 0 b).1,(affine_values p x' y' c 0 b).1]
    constructor
    · dsimp [c,w]; grind
    · have h : b*y'-b*y=w'-w := by
        simpa only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg] using be
      dsimp [c,w,w'] at h ⊢
      grind

theorem jacobian_zero_kernel (a b c d : K) :
    a*d-b*c ≠ 0 ↔
      ∀ u v : K, a*u+b*v=0 → c*u+d*v=0 → u=0 ∧ v=0 := by
  constructor
  · intro nonzero u v hx hy
    have eu : (a*d-b*c)*u=0 := by grind
    have ev : (a*d-b*c)*v=0 := by grind
    exact ⟨(Field.of_mul_eq_zero eu).resolve_left nonzero,
      (Field.of_mul_eq_zero ev).resolve_left nonzero⟩
  · intro test eq
    have left := test b (-a) (by grind) (by grind)
    have right := test d (-c) (by grind) (by grind)
    have z := test 1 0 (by grind) (by grind)
    exact (Ne.symm (Field.zero_ne_one (α := K))) z.1

theorem no_nontrivial_infinitesimal_lift (p q : Polynomial K) (x y : K)
    (hp : evaluate p x y=0) (hq : evaluate q x y=0) :
    partialX p x y*partialY q x y-partialY p x y*partialX q x y ≠ 0 ↔
      ∀ u v : K, evaluateDual p ⟨x,u⟩ ⟨y,v⟩=0 →
        evaluateDual q ⟨x,u⟩ ⟨y,v⟩=0 → u=0 ∧ v=0 := by
  rw [jacobian_zero_kernel]
  constructor
  · intro test u v pp qq
    apply test u v
    · rw [evaluate_dual] at pp
      exact congrArg Dual.tangent pp
    · rw [evaluate_dual] at qq
      exact congrArg Dual.tangent qq
  · intro test u v pp qq
    apply test u v <;> rw [evaluate_dual] <;> apply extensional
    · exact hp
    · exact pp
    · exact hq
    · exact qq

end Field

end SpectralIncidenceJacobian

#print axioms SpectralIncidenceJacobian.evaluate_dual
#print axioms SpectralIncidenceJacobian.arbitrary_first_jet
#print axioms SpectralIncidenceJacobian.two_point_values
#print axioms SpectralIncidenceJacobian.no_nontrivial_infinitesimal_lift
