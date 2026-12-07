import SymmetricPoissonParity
import ClassicalCentralizer

/-!
The multiplicative supertranspose of the concrete symmetric
superalgebra. Its square is the parity automorphism.
-/
namespace SymmetricSupertranspose

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open SymmetricHamiltonian (twist twist_gen twist_mul twist_add twist_neg twist_coeff)
open PBWSupercommutator (wordParity)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n
local notation "sg" => PBWSpanning.signed
local notation "p" => MatrixSuperalgebra.coordinateParity (m := m) (n := n)

def transpose (a : Root m n) : Root m n := (a.2,a.1)

theorem transpose_transpose (a : Root m n) : transpose (transpose a) = a := by
  cases a
  rfl

theorem transpose_parity (a : Root m n) : rootParity (transpose a) = rootParity a :=
  Bool.xor_comm (p a.2) (p a.1)

def exponent (a : Root m n) : Bool := p a.1 && rootParity a

theorem exponent_transpose (a : Root m n) :
    xor (exponent a) (exponent (transpose a)) = rootParity a := by
  change xor (p a.1 && xor (p a.1) (p a.2)) (p a.2 && xor (p a.2) (p a.1)) =
    xor (p a.1) (p a.2)
  cases p a.1 <;> cases p a.2 <;> rfl

private theorem signs {A : Type} [Ring A] (a b : Bool) (x : A) :
    sg a (sg b x) = sg (xor a b) x := SuperTensorTrace.sign_composition a b x

private theorem sign_mul {A : Type} [Ring A] (a b : Bool) (x y : A) :
    sg a x * sg b y = sg (xor a b) (x*y) :=
  (SuperTensorTrace.sign_product a b x y).symm.trans (signs a b (x*y))

private theorem generator_swap (a b : Root m n) :
    gen (S := 𝒮) a * gen b =
      sg (rootParity a && rootParity b) (gen (S := 𝒮) b * gen a) := by
  have eq := defining_relation 𝒮 a b
  change _ = sg (rootParity a && rootParity b) (gen (S := 𝒮) b * gen a) + 0 at eq
  exact eq.trans (AddCommMonoid.add_zero _)

private def image (a : Root m n) : S K m n := sg (exponent a) (gen (transpose a))

private def model : Model 𝒮 (S K m n) where
  c := coeff
  g := image
  map_zero := coeff_zero _
  map_one := coeff_one _
  map_add := coeff_add _
  map_neg := coeff_neg _
  map_mul := coeff_mul _
  central := coeff_central _
  equations a b := by
    change image a * image b = sg (rootParity a && rootParity b) (image b * image a) + 0
    rw [AddCommMonoid.add_zero]
    unfold image
    rw [sign_mul,sign_mul,generator_swap (transpose a) (transpose b),
      transpose_parity,transpose_parity,signs,signs]
    congr 1
    cases exponent a <;> cases exponent b <;> cases rootParity a <;> cases rootParity b <;> rfl

/-- On a generator the supertranspose is the transposed unit times
(-1) to the exponent p_i (p_i+p_j). -/
def theta (x : S K m n) : S K m n := realize 𝒮 model x

theorem theta_gen (a : Root m n) :
    theta (sGen (K := K) a) = sg (exponent a) (sGen (transpose a)) := rfl

theorem theta_coeff (c : K) : theta (coeff (S := 𝒮) c) = coeff c := rfl

theorem theta_add (x y : S K m n) : theta (x+y) = theta x+theta y :=
  realize_add _ _ _ _

theorem theta_mul (x y : S K m n) : theta (x*y) = theta x*theta y :=
  realize_mul _ _ _ _

theorem theta_neg (x : S K m n) : theta (-x) = -theta x :=
  realize_neg _ _ _

theorem theta_sub (x y : S K m n) : theta (x-y) = theta x-theta y := by
  simp only [AddCommGroup.sub_eq_add_neg,theta_add,theta_neg]

theorem theta_sign (a : Bool) (x : S K m n) : theta (sg a x) = sg a (theta x) := by
  cases a
  · rfl
  · exact theta_neg x

theorem theta_scalar (c : K) (x : S K m n) :
    theta ((coeff c : S K m n)*x) = (coeff c : S K m n)*theta x := by
  rw [theta_mul,theta_coeff]

theorem theta_twist (a : Bool) (x : S K m n) : theta (twist a x) = twist a (theta x) := by
  refine Quot.inductionOn x ?_
  intro e
  change theta (twist a (mk (S := 𝒮) e)) = twist a (theta (mk e))
  induction e with
  | scalar c => rfl
  | generator b =>
    change theta (twist a (sGen (K := K) b)) = twist a (theta (sGen b))
    have move (d : Bool) (x : S K m n) : twist a (sg d x) = sg d (twist a x) := by
      cases d
      · rfl
      · exact twist_neg a x
    rw [show twist a (sGen (K := K) b) = sg (a && rootParity b) (sGen b) from twist_gen a b,
      theta_sign,theta_gen,move,
      show twist a (sGen (K := K) (transpose b)) = _ from twist_gen a (transpose b),
      transpose_parity,signs,signs,Bool.xor_comm]
    rfl
  | add x y hx hy => simp only [mk_add,twist_add,theta_add,hx,hy]
  | neg x hx => simp only [mk_neg,twist_neg,theta_neg,hx]
  | mul x y hx hy => simp only [mk_mul,twist_mul,theta_mul,hx,hy]

theorem theta_square (x : S K m n) : theta (theta x) = twist true x := by
  refine Quot.inductionOn x ?_
  intro e
  change theta (theta (mk (S := 𝒮) e)) = twist true (mk e)
  induction e with
  | scalar c => rfl
  | generator a =>
    change theta (theta (sGen (K := K) a)) = twist true (sGen a)
    rw [theta_gen,theta_sign,theta_gen,transpose_transpose,signs,exponent_transpose]
    exact (twist_gen true a).symm
  | add x y hx hy => simp only [mk_add,twist_add,theta_add,hx,hy]
  | neg x hx => simp only [mk_neg,twist_neg,theta_neg,hx]
  | mul x y hx hy => simp only [mk_mul,twist_mul,theta_mul,hx,hy]

theorem theta_diagonal (i : Fin (m+n)) : theta (sGen (K := K) (i,i)) = sGen (i,i) := by
  rw [theta_gen]
  simp [exponent,rootParity,transpose,PBWSpanning.signed]

theorem theta_pair (a : Root m n) :
    theta (sGen (K := K) a * sGen (transpose a)) = sGen a * sGen (transpose a) := by
  rw [theta_mul,theta_gen,theta_gen,sign_mul,transpose_transpose,exponent_transpose]
  have swap : sGen (K := K) (transpose a) * sGen a =
      sg (rootParity a) (sGen a*sGen (transpose a)) := by
    have eq := generator_swap (K := K) (transpose a) a
    change (sGen (K := K) (transpose a) * sGen a) = sg (rootParity (transpose a) && rootParity a)
      (sGen (K := K) a*sGen (transpose a)) at eq
    simpa [transpose_parity] using eq
  rw [swap]
  exact SuperTensorTrace.sign_involution _ _

def wordExponent : List (Root m n) → Bool
  | [] => false
  | a::w => xor (exponent a) (wordExponent w)

theorem theta_word (w : List (Root m n)) :
    theta (sWord (K := K) w) = sg (wordExponent w) (sWord (w.map transpose)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change theta (sGen (K := K) a * sWord w) =
      sg (xor (exponent a) (wordExponent w)) (sGen (transpose a)*sWord (w.map transpose))
    rw [theta_mul,theta_gen,ih,sign_mul]

theorem theta_word_degree (w : List (Root m n)) :
    ((w.map transpose).map ClassicalCentralizer.offDiagonalDegree).sum =
      (w.map ClassicalCentralizer.offDiagonalDegree).sum := by
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  show (if a.2=a.1 then 0 else 1) = (if a.1=a.2 then 0 else 1)
  by_cases eq : a.1 = a.2
  · simp [eq]
  · simp [eq,Ne.symm eq]

end SymmetricSupertranspose

#print axioms SymmetricSupertranspose.theta_square
#print axioms SymmetricSupertranspose.theta_pair
#print axioms SymmetricSupertranspose.theta_word
