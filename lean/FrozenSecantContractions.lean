import SpectralOddMultiplication

/-! The secant argument after application of an arbitrary right linear
functional. This proves the two multiplication balance equations
directly on the coefficient module and does not require a separate
construction of the tensor product of the two spectral factors. -/
namespace FrozenSecantContractions

open Lean.Grind
open RectangleCoordinateAlgebra (CoefficientMap)
open SpectralOddMultiplication (Dual)
open MatrixSuperalgebra (sumAdd sumNeg sumZeros leftSum rightSum)

variable {R A : Type} [CommRing R] [CommRing A] (ρ : CoefficientMap R A)

def sumOn {I : Type} (ls : List I) (f : I → A) : A := (ls.map f).sum

private theorem sum_sub {I : Type} (ls : List I) (f g : I → A) :
    sumOn ls (fun i => f i-g i)=sumOn ls f-sumOn ls g := by
  simp only [sumOn,Ring.sub_eq_add_neg,sumAdd,sumNeg]

private theorem sum_swap {I J : Type} (ls : List I) (rs : List J) (f : I → J → A) :
    sumOn ls (fun i => sumOn rs (f i))=sumOn rs (fun j => sumOn ls (fun i => f i j)) := by
  induction ls with
  | nil => simp only [sumOn,List.map_nil,List.sum_nil,sumZeros]
  | cons i ls ih =>
    simp only [sumOn,List.map_cons,List.sum_cons,sumAdd] at ih ⊢
    rw [ih]

private theorem scalar_sub (a b : R) : ρ.run (a-b)=ρ.run a-ρ.run b := by
  have eq := ρ.add (a-b) b
  rw [AddCommGroup.sub_add_cancel] at eq
  grind only

private theorem form_sub (ℓ : Dual ρ) (a b : A) : ℓ.run (a-b)=ℓ.run a-ℓ.run b := by
  have eq := ℓ.map_add (a-b) b
  rw [AddCommGroup.sub_add_cancel] at eq
  grind only

def pair (ℓ : Dual ρ) (a b : A) : A := a*ρ.run (ℓ.run b)

private theorem pair_right_add (ℓ : Dual ρ) (a b c : A) :
    pair ρ ℓ a (b+c)=pair ρ ℓ a b+pair ρ ℓ a c := by
  simp only [pair,ℓ.map_add,ρ.add,Semiring.left_distrib]

private theorem pair_right_sub (ℓ : Dual ρ) (a b c : A) :
    pair ρ ℓ a (b-c)=pair ρ ℓ a b-pair ρ ℓ a c := by
  simp only [pair,form_sub,scalar_sub]
  grind only

private theorem pair_right_scale (ℓ : Dual ρ) (c : R) (a b : A) :
    pair ρ ℓ a (ρ.run c*b)=ρ.run c*pair ρ ℓ a b := by
  rw [pair,ℓ.map_scale,ρ.mul,pair]
  grind only

private theorem pair_right_sum {I : Type} (ℓ : Dual ρ) (a : A) (ls : List I) (f : I → A) :
    pair ρ ℓ a (sumOn ls f)=sumOn ls (fun i => pair ρ ℓ a (f i)) := by
  induction ls with
  | nil => simp [sumOn,pair,ℓ.map_zero,ρ.zero,Semiring.mul_zero]
  | cons i ls ih =>
    change pair ρ ℓ a (f i+sumOn ls f)=pair ρ ℓ a (f i)+sumOn ls _
    rw [pair_right_add,ih]

def contraction {I : Type} (ls : List I) (u v : I → A) (ℓ : Dual ρ) : A :=
  sumOn ls (fun i => pair ρ ℓ (u i) (v i))

def weighted {I : Type} (ls : List I) (μ : I → R) (u v : I → A) (ℓ : Dual ρ) : A :=
  sumOn ls (fun i => ρ.run (μ i)*pair ρ ℓ (u i) (v i))

/-- The secant identity remains valid after applying a right
functional, with no division by a spectral-coordinate difference. -/
theorem one_block {I : Type} (ls : List I) (X : I → I → R)
    (μ : I → R) (u v : I → A) (lambda t : A) (ℓ : Dual ρ)
    (left : ∀ j, sumOn ls (fun i => u i*ρ.run (X i j)) = (lambda-t*ρ.run (μ j))*u j)
    (right : ∀ i, sumOn ls (fun j => ρ.run (X i j)*v j) = (lambda-t*ρ.run (μ i))*v i) :
    lambda*contraction ρ ls u v ℓ-contraction ρ ls u v (ℓ.dualMul lambda) =
      t*weighted ρ ls μ u v ℓ-weighted ρ ls μ u v (ℓ.dualMul t) := by
  have lhs :
      lambda*contraction ρ ls u v ℓ-t*weighted ρ ls μ u v ℓ =
      sumOn ls (fun j => sumOn ls (fun i => ρ.run (X i j)*pair ρ ℓ (u i) (v j))) := by
    unfold contraction weighted
    rw [show lambda*sumOn ls (fun i => pair ρ ℓ (u i) (v i)) =
        sumOn ls (fun i => lambda*pair ρ ℓ (u i) (v i)) by exact (leftSum _ _ _).symm,
      show t*sumOn ls (fun i => ρ.run (μ i)*pair ρ ℓ (u i) (v i)) =
        sumOn ls (fun i => t*(ρ.run (μ i)*pair ρ ℓ (u i) (v i))) by exact (leftSum _ _ _).symm,
      ← sum_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    have localEq :
        lambda*pair ρ ℓ (u j) (v j)-t*(ρ.run (μ j)*pair ρ ℓ (u j) (v j)) =
        pair ρ ℓ ((lambda-t*ρ.run (μ j))*u j) (v j) := by
      unfold pair
      grind only
    rw [localEq,← left]
    unfold pair sumOn
    rw [← rightSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    grind only
  have rhs :
      contraction ρ ls u v (ℓ.dualMul lambda)-weighted ρ ls μ u v (ℓ.dualMul t) =
        sumOn ls (fun i => sumOn ls (fun j => ρ.run (X i j)*pair ρ ℓ (u i) (v j))) := by
    unfold contraction weighted
    rw [← sum_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have val : (lambda-t*ρ.run (μ i))*v i =
        v i*lambda-ρ.run (μ i)*(v i*t) := by grind only
    have eq :
        pair ρ (ℓ.dualMul lambda) (u i) (v i) -
          ρ.run (μ i)*pair ρ (ℓ.dualMul t) (u i) (v i) =
        pair ρ ℓ (u i) ((lambda-t*ρ.run (μ i))*v i) := by
      rw [val,pair_right_sub,pair_right_scale]
      rfl
    rw [eq,← right,pair_right_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact pair_right_scale ρ ℓ _ _ _
  rw [sum_swap ls ls] at lhs
  grind only

section TwoBlocks
variable {I J : Type}

/-- Weighting the other block commutes with the secant contraction. -/
def double {I J : Type} (ls : List I) (rs : List J) (w : I → R) (z : J → R)
    (u v : I → A) (p q : J → A) (ℓ : Dual ρ) : A :=
  sumOn ls (fun i => sumOn rs (fun j =>
    ρ.run (w i*z j)*pair ρ ℓ (u i*p j) (v i*q j)))

private theorem double_column {I J : Type} (ls : List I) (rs : List J) (w : I → R) (z : J → R)
    (u v : I → A) (p q : J → A) (ℓ : Dual ρ) :
    double ρ ls rs w z u v p q ℓ =
      sumOn rs (fun j => (ρ.run (z j)*p j)*weighted ρ ls w u v (ℓ.dualMul (q j))) := by
  unfold double
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold weighted sumOn
  rw [← leftSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [ρ.mul]
  change ρ.run (w i)*ρ.run (z j)*((u i*p j)*ρ.run (ℓ.run (v i*q j))) =
    ρ.run (z j)*p j*(ρ.run (w i)*(u i*ρ.run (ℓ.run (v i*q j))))
  grind only

private theorem double_flip {I J : Type} (ls : List I) (rs : List J)
    (w : I → R) (z : J → R) (u v : I → A) (p q : J → A) (ℓ : Dual ρ) :
    double ρ ls rs w z u v p q ℓ=double ρ rs ls z w p q u v ℓ := by
  unfold double
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [CommSemiring.mul_comm (w i),CommSemiring.mul_comm (u i),CommSemiring.mul_comm (v i)]

private theorem weighted_one {I : Type} (ls : List I) (u v : I → A) (ℓ : Dual ρ) :
    weighted ρ ls (fun _ => 1) u v ℓ=contraction ρ ls u v ℓ := by
  simp only [contraction,weighted,ρ.one,Semiring.one_mul]

theorem double_first_secant {I J : Type} (ls : List I) (rs : List J)
    (X : I → I → R) (μ : I → R) (u v : I → A) (p q : J → A) (z : J → R)
    (lambda t : A) (ℓ : Dual ρ)
    (left : ∀ j, sumOn ls (fun i => u i*ρ.run (X i j)) = (lambda-t*ρ.run (μ j))*u j)
    (right : ∀ i, sumOn ls (fun j => ρ.run (X i j)*v j) = (lambda-t*ρ.run (μ i))*v i) :
    lambda*double ρ ls rs (fun _ => 1) z u v p q ℓ -
        double ρ ls rs (fun _ => 1) z u v p q (ℓ.dualMul lambda) =
      t*double ρ ls rs μ z u v p q ℓ-double ρ ls rs μ z u v p q (ℓ.dualMul t) := by
  simp only [double_column,weighted_one]
  rw [show lambda*sumOn rs _ = sumOn rs (fun i => lambda*((ρ.run (z i)*p i)*
      contraction ρ ls u v (ℓ.dualMul (q i)))) by exact (leftSum _ _ _).symm]
  rw [show t*sumOn rs _ = sumOn rs (fun i => t*((ρ.run (z i)*p i)*
      weighted ρ ls μ u v (ℓ.dualMul (q i)))) by exact (leftSum _ _ _).symm]
  rw [← sum_sub,← sum_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have commute (b : A) : (ℓ.dualMul b).dualMul (q i)=(ℓ.dualMul (q i)).dualMul b := by
    apply Dual.extensional
    intro x
    change ℓ.run ((x*q i)*b)=ℓ.run ((x*b)*q i)
    congr 1
    grind only
  rw [commute lambda,commute t]
  have secant := one_block ρ ls X μ u v lambda t (ℓ.dualMul (q i)) left right
  grind only

theorem double_second_secant {I J : Type} (ls : List I) (rs : List J)
    (X : J → J → R) (μ : J → R) (u v : I → A) (p q : J → A) (w : I → R)
    (lambda t : A) (ℓ : Dual ρ)
    (left : ∀ j, sumOn rs (fun i => p i*ρ.run (X i j)) = (lambda-t*ρ.run (μ j))*p j)
    (right : ∀ i, sumOn rs (fun j => ρ.run (X i j)*q j) = (lambda-t*ρ.run (μ i))*q i) :
    lambda*double ρ ls rs w (fun _ => 1) u v p q ℓ -
        double ρ ls rs w (fun _ => 1) u v p q (ℓ.dualMul lambda) =
      t*double ρ ls rs w μ u v p q ℓ-double ρ ls rs w μ u v p q (ℓ.dualMul t) := by
  simp only [double_flip ρ ls rs]
  exact double_first_secant ρ rs ls X μ p q u v w lambda t ℓ left right

def frozen {I J : Type} (ls : List I) (rs : List J) (μ : I → R) (ν : J → R)
    (u v : I → A) (p q : J → A) (ℓ : Dual ρ) : A :=
  sumOn ls (fun i => sumOn rs (fun j =>
    ρ.run (ν j-μ i)*pair ρ ℓ (u i*p j) (v i*q j)))

theorem frozen_difference {I J : Type} (ls : List I) (rs : List J) (μ : I → R) (ν : J → R)
    (u v : I → A) (p q : J → A) (ℓ : Dual ρ) :
    frozen ρ ls rs μ ν u v p q ℓ =
      double ρ ls rs (fun _ => 1) ν u v p q ℓ-double ρ ls rs μ (fun _ => 1) u v p q ℓ := by
  unfold frozen double
  rw [← sum_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← sum_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [Semiring.one_mul,Semiring.mul_one,scalar_sub]
  grind only

/-- Both balance equations hold for the two-block frozen kernel from
the four null-vector equations in the actual scalar algebra. -/
theorem frozen_balanced {I J : Type} (ls : List I) (rs : List J)
    (X : I → I → R) (Y : J → J → R) (μ : I → R) (ν : J → R)
    (u v : I → A) (p q : J → A) (lambda t : A) (ℓ : Dual ρ)
    (left0 : ∀ j, sumOn ls (fun i => u i*ρ.run (X i j)) = (lambda-t*ρ.run (μ j))*u j)
    (right0 : ∀ i, sumOn ls (fun j => ρ.run (X i j)*v j) = (lambda-t*ρ.run (μ i))*v i)
    (left1 : ∀ j, sumOn rs (fun i => p i*ρ.run (Y i j)) = (lambda-t*ρ.run (ν j))*p j)
    (right1 : ∀ i, sumOn rs (fun j => ρ.run (Y i j)*q j) = (lambda-t*ρ.run (ν i))*q i) :
    frozen ρ ls rs μ ν u v p q (ℓ.dualMul lambda) = lambda*frozen ρ ls rs μ ν u v p q ℓ ∧
      frozen ρ ls rs μ ν u v p q (ℓ.dualMul t) = t*frozen ρ ls rs μ ν u v p q ℓ := by
  have first := double_first_secant ρ ls rs X μ u v p q (fun _ => 1) lambda t ℓ left0 right0
  have second := double_second_secant ρ ls rs Y ν u v p q (fun _ => 1) lambda t ℓ left1 right1
  have weightedFirst := double_first_secant ρ ls rs X μ u v p q ν lambda t ℓ left0 right0
  have weightedSecond := double_second_secant ρ ls rs Y ν u v p q μ lambda t ℓ left1 right1
  simp only [frozen_difference]
  constructor <;> grind only

end TwoBlocks
end FrozenSecantContractions

#print axioms FrozenSecantContractions.one_block
#print axioms FrozenSecantContractions.frozen_balanced
