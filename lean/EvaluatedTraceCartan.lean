import SugawaraLeadingSymbol
import LinearPBWAction

/-! The exact Cartan action on the evaluated coefficients, including the
lower PBW terms coming from right normal ordering. -/
namespace EvaluatedTraceCartan

open Lean.Grind TensorPresentation
open HamiltonianPBWComparison (U uGen)
open LinearPBWAction
open SugawaraLeadingSymbol
open CurrentSeriesOperators (translation apply_translation)

attribute [local instance] Semiring.natCast
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Index m n
local notation "𝒰" => U K m n
local notation "𝒫" => envelopingRelations (K := K) m n

def cartan (h : I) (x : 𝒰) : 𝒰 := adjoint (h,h) x

def weight (h i j : I) : K :=
  (if h=i then 1 else 0) - (if h=j then 1 else 0)

def scale (a : K) (x : 𝒰) : 𝒰 := (coeff a : 𝒰)*x

theorem cartan_commutator (h : I) (x : 𝒰) :
    cartan h x = uGen (h,h)*x - x*uGen (h,h) :=
  diagonal_adjoint_eq_commutator h x

theorem cartan_add (h : I) (x y : 𝒰) : cartan h (x+y) = cartan h x + cartan h y :=
  adjoint_add ((h,h) : Root m n) x y

theorem cartan_zero (h : I) : cartan h (0 : 𝒰)=0 :=
  adjoint_zero ((h,h) : Root m n)

theorem cartan_scale (h : I) (a : K) (x : 𝒰) :
    cartan h (scale a x)=scale a (cartan h x) :=
  adjoint_scale ((h,h) : Root m n) a x

theorem cartan_coeff (h : I) (a : K) : cartan h (coeff (S := 𝒫) a)=0 := by
  rw [cartan_commutator, ← TensorPresentation.coeff_central, AddCommGroup.sub_self]

theorem cartan_mul (h : I) (x y : 𝒰) :
    cartan h (x*y)=cartan h x*y+x*cartan h y := by
  simp only [cartan_commutator, AddCommGroup.sub_eq_add_neg, Semiring.left_distrib,
    Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc]
  grind

private theorem scale_prod (a b : K) (x y : 𝒰) :
    scale a x*y + x*scale b y = scale (a+b) (x*y) := by
  unfold scale
  rw [coeff_add, Semiring.right_distrib]
  have move : x*(coeff b*y)=coeff b*(x*y) := by
    rw [← Semiring.mul_assoc x, ← TensorPresentation.coeff_central _ b x, Semiring.mul_assoc]
  simp only [move, Semiring.mul_assoc]

private theorem scale_comm (a b : K) (x : 𝒰) :
    scale a (scale b x)=scale b (scale a x) := by
  unfold scale
  rw [← Semiring.mul_assoc,← coeff_mul,CommRing.mul_comm a b,coeff_mul,Semiring.mul_assoc]

theorem cartan_generator (h i j : I) :
    cartan h (uGen (i,j) : 𝒰) = scale (weight h i j) (uGen (i,j)) := by
  rw [cartan_commutator]
  have hu := CanonicalTensor.enveloping_matrix_unit_relations (K := K) h h i j
  have hp : rootParity ((h,h) : Root m n) = false := Bool.xor_self _
  change PBWSupercommutator.bracket (rootParity (h,h)) (rootParity (i,j))
    (uGen (h,h) : 𝒰) (uGen (i,j)) =
      (if h=i then uGen (h,j) else 0) -
        PBWSupercommutator.signed (rootParity (h,h) && rootParity (i,j))
          (if j=h then uGen (i,h) else 0) at hu
  rw [hp] at hu
  change uGen (h,h)*uGen (i,j) - uGen (i,j)*uGen (h,h) =
    (if h=i then uGen (h,j) else 0) - (if j=h then uGen (i,h) else 0) at hu
  rw [hu]
  by_cases a : h=i
  · subst i
    by_cases b : h=j
    · subst j
      simp only [weight, scale,eq_self,ite_true, AddCommGroup.sub_self,coeff_zero,Semiring.zero_mul]
    · have nb : j≠h := Ne.symm b
      have sub (x : 𝒰) : x-0=x := by grind
      have one : (1:K)-0=1 := by grind
      simp only [weight,scale,eq_self,ite_true,b,nb,ite_false,sub,one,coeff_one,Semiring.one_mul]
  · by_cases b : h=j
    · subst j
      have sub (x : 𝒰) : 0-x = -x := by grind
      have one : (0:K)-1 = -1 := by grind
      simp only [weight,scale,a,ite_false,eq_self,ite_true,sub,one,coeff_neg,coeff_one,
        Ring.neg_mul,Semiring.one_mul]
    · simp only [weight,scale,a,Ne.symm b,b,ite_false,AddCommGroup.sub_self,coeff_zero,Semiring.zero_mul]

private theorem weight_sum (h i j s : I) :
    weight (K := K) h i s + weight h s j = weight h i j := by
  unfold weight
  grind

private theorem cartan_neg (h : I) (x : 𝒰) : cartan h (-x)=-(cartan h x) := by
  have t := cartan_add h x (-x)
  rw [AddCommGroup.add_neg_cancel,cartan_zero] at t
  grind

private theorem cartan_signed (h : I) (bit : Bool) (x : 𝒰) :
    cartan h (PBWSupercommutator.signed bit x) =
      PBWSupercommutator.signed bit (cartan h x) := by
  cases bit
  · rfl
  · exact cartan_neg h x

private theorem signed_scale (bit : Bool) (a : K) (x : 𝒰) :
    PBWSupercommutator.signed bit (scale a x)=scale a (PBWSupercommutator.signed bit x) := by
  cases bit
  · rfl
  · exact (Ring.mul_neg _ _).symm

private theorem cartan_signed_unit (h i j : I) :
    cartan h (signedUnit (P := 𝒫) i j)=scale (weight h i j) (signedUnit (P := 𝒫) i j) := by
  change cartan h (PBWSupercommutator.signed _ (uGen (i,j))) =
    scale (weight h i j) (PBWSupercommutator.signed _ (uGen (i,j)))
  rw [cartan_signed,cartan_generator,signed_scale]

private theorem scale_add (c : K) (x y : 𝒰) :
    scale c (x+y) = scale c x + scale c y := Semiring.left_distrib _ _ _

private theorem cartan_sum_eigen {J : Type} (h : I) (a : K) (ls : List J)
    (f : J → 𝒰) (hf : ∀ j ∈ ls, cartan h (f j)=scale a (f j)) :
    cartan h (ls.map f).sum=scale a (ls.map f).sum := by
  induction ls with
  | nil => exact (cartan_zero h).trans (Semiring.mul_zero _).symm
  | cons j ls ih =>
    simp only [List.map_cons,List.sum_cons,cartan_add,hf j (by simp),scale_add]
    rw [ih (fun l hl => hf l (by simp [hl]))]

theorem coefficient_weight (mu : I → K) (h : I) (k d : Nat) (i j : I) :
    cartan h (quantumCoefficient mu k d i j) =
      scale (weight h i j) (quantumCoefficient mu k d i j) := by
  induction k generalizing d i j with
  | zero =>
    unfold quantumCoefficient
    rw [matrixCoefficient_zero]
    by_cases test : i=j ∧ d=0
    · obtain ⟨rfl,hd⟩ := test
      rw [ite_eq_left ⟨rfl,hd⟩]
      change cartan h (coeff (S := 𝒫) 1) = scale (weight h i i) 1
      rw [cartan_coeff]
      simp only [weight,AddCommGroup.sub_self,scale,coeff_zero,Semiring.zero_mul]
    · rw [ite_eq_right test,cartan_zero]
      exact (Semiring.mul_zero _).symm
  | succ k ih =>
    unfold quantumCoefficient at ih ⊢
    rw [matrixCoefficient_succ,apply_translation]
    simp only [cartan_add,scale_add]
    change cartan h (scale (mu i) (matrixCoefficient mu translation k d i j)) +
      cartan h (scale (Nat.cast (d-1)) (matrixCoefficient mu translation k (d-1) i j)) + _ =
      scale (weight h i j) (scale (mu i) (matrixCoefficient mu translation k d i j)) +
      scale (weight h i j) (scale (Nat.cast (d-1)) (matrixCoefficient mu translation k (d-1) i j)) + _
    rw [cartan_scale,cartan_scale,ih d i j,ih (d-1) i j, scale_comm (mu i),scale_comm (Nat.cast (d-1))]
    congr 1
    apply cartan_sum_eigen
    intro l _
    split
    · rw [cartan_mul,cartan_signed_unit,ih (d-1) l j,scale_prod,weight_sum]
    · rw [cartan_zero]
      exact (Semiring.mul_zero _).symm

theorem trace_commutes_cartan (mu : I → K) (k d : Nat) (h : I) :
    cartan h (quantumTraceCoefficient mu k d) = 0 := by
  unfold quantumTraceCoefficient
  have hsum := cartan_sum_eigen h (0 : K) (List.finRange (m+n))
    (fun i => PBWSupercommutator.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i)
      (quantumCoefficient mu k d i i)) (by
        intro i _
        rw [cartan_signed,coefficient_weight,signed_scale]
        simp only [weight, AddCommGroup.sub_self])
  exact hsum.trans (by simp only [scale,coeff_zero,Semiring.zero_mul])

end EvaluatedTraceCartan

#print axioms EvaluatedTraceCartan.coefficient_weight
#print axioms EvaluatedTraceCartan.trace_commutes_cartan
