import MatrixTraceAtPoint
import AffinePoissonPencil

/-! Exact values of the genuine Hamiltonian vector fields of shifted
supertraces on even scalar matrices. The frozen pencil reduces this
calculation to one ordinary matrix coordinate derivative. -/
namespace TraceTangentAtPoint

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open MatrixTraceAtPoint SymmetricCoordinateDetection
open SymmetricPoissonPencil SymmetricPoissonLaws SymmetricPoissonParity
open PoissonShiftCommutation
open SymmetricTranslation (Offset evenOffset shift shift_coeff shift_gen shift_add shift_mul
  shift_neg shift_compose diagonalOffset even_diagonalOffset)
open SugawaraLeadingSymbol (matrixPower)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "𝒮" => symmetricRelations (K := K) m n

def opposite (b : Root m n) : Root m n := (b.2,b.1)

theorem opposite_parity (b : Root m n) : rootParity (opposite b)=rootParity b := Bool.xor_comm _ _

def difference (mu : I → K) (b : Root m n) : K :=
  usigned (coordinateParity b.1) (mu b.1-mu b.2)

private theorem bracketConstant_delta (mu : I → K) (b a : Root m n) :
    SymmetricTranslation.bracketConstant (diagonalOffset mu) b a =
      if a=opposite b then difference mu b else 0 := by
  rcases b with ⟨i,j⟩
  rcases a with ⟨u,v⟩
  by_cases h₁ : j=u <;> by_cases h₂ : v=i
  · subst u
    subst v
    simp only [opposite,eq_self,ite_true]
    exact SymmetricTranslation.diagonal_frozen_opposite mu i j
  · simp [SymmetricTranslation.bracketConstant,even_diagonalOffset,diagonalOffset,h₁,h₂,Ne.symm h₂,
      opposite,PBWSpanning.signed,AddCommGroup.neg_zero,AddCommMonoid.zero_add]
  · simp [SymmetricTranslation.bracketConstant,even_diagonalOffset,diagonalOffset,h₁,h₂,Ne.symm h₁,
      opposite,PBWSpanning.signed,AddCommGroup.neg_zero,AddCommMonoid.zero_add]
  · have ne : (u,v)≠((j,i) : Root m n) := fun e => h₂ (congrArg Prod.snd e)
    simp [SymmetricTranslation.bracketConstant,h₁,h₂,opposite,ne,PBWSpanning.signed,
      AddCommGroup.neg_zero,AddCommMonoid.zero_add]

private theorem derivative_neg (a : Root m n) (x : S K m n) :
    derivative a (-x)=-derivative a x :=
  Quot.inductionOn x (fun _ => rfl)

private theorem frozen_linear_neg (c : Offset K m n) (a : Root m n) (x : S K m n) :
    SymmetricTranslation.frozen c a (-x) = -SymmetricTranslation.frozen c a x := by
  have h := SymmetricTranslation.frozen_add c a x (-x)
  rw [AddCommGroup.add_neg_cancel] at h
  have z : SymmetricTranslation.frozen c a (0 : S K m n)=0 :=
    SymmetricTranslation.frozen_coeff c a (0 : K)
  rw [z] at h
  grind

/-- For an even matrix unit the frozen Hamiltonian is an ordinary
partial derivative in the opposite coordinate, with the exact gap. -/
theorem frozen_even_matrix_unit (mu : I → K) (b : Root m n) (even : rootParity b=false)
    (x : S K m n) :
    SymmetricTranslation.frozen (diagonalOffset mu) b x =
      (coeff (difference mu b) : S K m n)*derivative (opposite b) x := by
  let c := diagonalOffset mu
  let w := difference mu b
  have oe : rootParity (opposite b)=false := (opposite_parity b).trans even
  refine Quot.inductionOn x ?_
  intro e
  change SymmetricTranslation.frozen c b (mk (S := 𝒮) e) =
    (coeff w : S K m n)*derivative (opposite b) (mk (S := 𝒮) e)
  induction e with
  | scalar k =>
    rw [mk_scalar,SymmetricTranslation.frozen_coeff,derivative_coeff,Semiring.mul_zero]
  | generator a =>
    change SymmetricTranslation.frozen c b (sGen a) =
      (coeff w : S K m n)*derivative (opposite b) (sGen a)
    have h : SymmetricTranslation.frozen c b (sGen (K := K) a) =
        coeff (SymmetricTranslation.bracketConstant c b a) :=
      SymmetricTranslation.frozen_generator _ _ _
    rw [h,derivative_gen _ _ oe]
    unfold c
    rw [bracketConstant_delta]
    by_cases same : a=opposite b <;> simp [same,w,coeff_zero,coeff_one,Semiring.mul_zero,Semiring.mul_one]
  | add x y hx hy =>
    rw [mk_add,SymmetricTranslation.frozen_add,derivative_add,hx,hy,Semiring.left_distrib]
  | neg x hx =>
    rw [mk_neg,frozen_linear_neg,derivative_neg,hx,Ring.mul_neg]
  | mul x y hx hy =>
    rw [mk_mul,SymmetricTranslation.frozen_leibniz,even,SymmetricHamiltonian.twist_even,
      derivative_mul,hx,hy,Semiring.left_distrib,Semiring.mul_assoc]
    rw [← Semiring.mul_assoc (mk (S := 𝒮) x),← coeff_central _ w,Semiring.mul_assoc]

theorem derivative_shift (a : Root m n) (c : Offset K m n) (x : S K m n) :
    derivative a (shift c x)=shift c (derivative a x) := by
  refine Quot.inductionOn x ?_
  intro e
  change derivative a (shift c (mk (S := 𝒮) e))=shift c (derivative a (mk (S := 𝒮) e))
  induction e with
  | scalar k =>
    simp only [mk_scalar,shift_coeff,derivative_coeff]
    exact (shift_coeff _ (0 : K)).symm
  | generator b =>
    change derivative a (shift c (sGen (K := K) b))=shift c (derivative a (sGen b))
    have h : shift c (sGen (K := K) b)=sGen b+coeff (evenOffset c b) := shift_gen _ _
    have d : derivative a (sGen (K := K) b)=coeff (evenOffset (QuasiderivativeSymbols.coordinateOffset a) b) :=
      SymmetricDirectionalDerivative.differentiate_gen _ _
    rw [h,derivative_add,derivative_coeff,AddCommMonoid.add_zero,d,shift_coeff]
  | add x y hx hy =>
    simp only [mk_add,shift_add,derivative_add,hx,hy]
  | neg x hx =>
    simp only [mk_neg,shift_neg,derivative_neg,hx]
  | mul x y hx hy =>
    simp only [mk_mul,shift_mul,derivative_mul,shift_add,hx,hy]

theorem point_shift (c d : Offset K m n) (x : S K m n) :
    point c (shift d x)=point (fun i => c i+d i) x := by
  have h := valueAt_eq_point c (shift d x)
  have e := valueAt_eq_point (fun i => c i+d i) x
  unfold SymmetricAffineSliceDetection.valueAt at h e
  rw [shift_compose] at h
  have eq := congrArg (point c) (h.symm.trans e)
  simpa only [point_coeff] using eq

variable [IsCharP K 0]

noncomputable def shiftedTrace (mu : I → K) (t : K) (k : Nat) : S K m n :=
  shift (fun i => t*diagonalOffset mu i) (FiniteSupertraceCenter.classicalCasimir k)

/-- The Hamiltonian applied to an even linear coordinate, at any
even point, is exactly the corresponding entry of a shifted matrix
power multiplied by the gap and the power. -/
theorem shifted_trace_tangent (mu : I → K) (t : K) (k : Nat) (c : Offset K m n)
    (b : Root m n) (even : rootParity b=false) :
    point c (poisson (shiftedTrace mu t (k+1)) (sGen b)) =
      (t*difference mu b)*(((k+1 : Nat) : K)*
      matrixPower (matrixAt (fun a => c a+t*diagonalOffset mu a)) k b.1 b.2) := by
  let X := shiftedTrace mu t (k+1)
  let c' : Offset K m n := fun i => t*diagonalOffset mu i
  let Y := FiniteSupertraceCenter.classicalCasimir (F := K) (m := m) (n := n) (k+1)
  have zero : translated c' (sGen b) X=0 := shifted_invariant_right c' false
    (classical_supertrace_homogeneous (k+1))
    (fun a => FiniteSupertraceCenter.classical_hamiltonian_casimir a (k+1)) (sGen b)
  rw [AffinePoissonPencil.affine_pencil t (diagonalOffset mu) _ _] at zero
  have hX : Homogeneous false X := homogeneous_shift c' false (classical_supertrace_homogeneous (k+1))
  have hb : Homogeneous false (sGen (K := K) b) := even ▸ homogeneous_generator b
  have sign : poisson X (sGen b) = -(poisson (sGen b) X) := poisson_super_skew false false hX hb
  have matchSign : poisson X (sGen b)= (coeff t : S K m n)*frozen (diagonalOffset mu) (sGen b) X := by
    rw [sign]
    grind
  have coordinateEval : derivative (opposite b) X=shift c' (derivative (opposite b) Y) :=
    derivative_shift _ _ _
  rw [show shiftedTrace mu t (k+1)=X from rfl,matchSign,frozen_generator_left,
    frozen_even_matrix_unit mu b even,coordinateEval,point_mul,point_mul,point_coeff,point_coeff,point_shift,
    coordinate_derivative_casimir_at _ _ ((opposite_parity b).trans even) k]
  rw [Semiring.mul_assoc]
  rfl

end TraceTangentAtPoint

#print axioms TraceTangentAtPoint.frozen_even_matrix_unit
#print axioms TraceTangentAtPoint.shifted_trace_tangent
