import EnvelopingTranspose
import SymmetricKernelCommutativity

/-! On zero-weight words the ordinary order-reversing transpose agrees
with the multiplicative supertranspose. The two signs are the parity
of the number of downward odd letters and the Koszul sign of full
reversal, respectively. -/
namespace SymmetricOrdinaryTranspose

open Lean.Grind TensorPresentation HamiltonianPBWComparison PBWFiltration
open EnvelopingTranspose
open SymmetricSupertranspose
open SymmetricOffDiagonal (RootList sWord_cons sWord_append)
open ClassicalCentralizer (parityDown parityUp)
open PBWSupercommutator (wordParity)
open ShiftCentralizerAssembly (ClassicalKernel)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "p" => MatrixSuperalgebra.coordinateParity (m := m) (n := n)
local notation "sg" => PBWSpanning.signed

private theorem parity_count_iff {A : Type} (odd : A → Bool) (w : List A) :
    PBWDeletion.wordParity odd w = true ↔ w.countP odd % 2 = 1 := by
  induction w with
  | nil => simp [PBWDeletion.wordParity]
  | cons a w ih =>
    cases ha : odd a <;> cases hw : PBWDeletion.wordParity odd w <;>
      simp [PBWDeletion.wordParity,ha,hw] at ih ⊢ <;> omega

private theorem parity_count {A : Type} (odd : A → Bool) (w : List A) :
    PBWDeletion.wordParity odd w = decide (w.countP odd % 2 = 1) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact parity_count_iff odd w

private theorem parity_mixed_count (w : RootList m n) :
    w.countP (@rootParity m n) = w.countP (parityUp p) + w.countP (parityDown p) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.countP_cons,ih]
    unfold rootParity parityDown parityUp
    cases p a.1 <;> cases p a.2 <;> simp <;> omega

private theorem exponent_down (a : Root m n) : exponent a = parityDown p a := by
  unfold exponent parityDown rootParity
  cases p a.1 <;> cases p a.2 <;> rfl

private theorem wordExponent_count (w : RootList m n) :
    wordExponent w = decide (w.countP (parityDown p) % 2 = 1) := by
  have eq : wordExponent w = PBWDeletion.wordParity (parityDown p) w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [wordExponent,PBWDeletion.wordParity,exponent_down,ih]
  exact eq.trans (parity_count _ _)

private theorem wordParity_map_transpose (w : RootList m n) :
    wordParity (w.map transpose) = wordParity w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,wordParity,PBWDeletion.wordParity,transpose_parity]
    exact congrArg (xor (rootParity a)) ih

private def reversalBit (r : Nat) : Bool := decide (2 ≤ r % 4)

private theorem reversal_bit_step (odd : Bool) (r : Nat) :
    xor (reversalBit r) (odd && decide (r % 2 = 1)) =
      reversalBit (r + if odd then 1 else 0) := by
  cases odd with
  | false => simp
  | true =>
    rw [Bool.eq_iff_iff]
    by_cases hr : 2 ≤ r % 4 <;> by_cases hp : r % 2 = 1 <;>
      simp [reversalBit,hr,hp] <;> omega

private theorem word_mul_gen (w : RootList m n) (a : Root m n) :
    sWord (K := K) w * sGen a = sg (rootParity a && wordParity w) (sGen a * sWord w) := by
  have eq := SymmetricHamiltonian.generator_twist_commutes a (sWord (K := K) w)
  have change_twist := SymmetricPoissonParity.twist_word (K := K) (rootParity a) w
  change sGen (K := K) a * SymmetricHamiltonian.twist (rootParity a) (sWord w) =
    sWord w * sGen a at eq
  change SymmetricHamiltonian.twist (rootParity a) (sWord (K := K) w) =
    sg (rootParity a && wordParity w) (sWord w) at change_twist
  rw [change_twist] at eq
  cases h : rootParity a && wordParity w <;>
    rw [h] at eq <;> simpa [PBWSpanning.signed,Ring.mul_neg] using eq.symm

private theorem transposition_word_signed (w : RootList m n) :
    transposition false (sWord (K := K) w) =
      sg (reversalBit (w.countP rootParity)) (sWord (w.map transpose)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have unit : transposition false (sGen (K := K) a) = sGen (transpose a) := transpose_unit false a
    change transposition false (sGen (K := K) a * sWord w) =
      sg (reversalBit ((a::w).countP rootParity)) (sGen (transpose a)*sWord (w.map transpose))
    rw [transpose_mul,unit,ih]
    have pull (bit : Bool) (x y : S K m n) : sg bit x * y = sg bit (x*y) := by
      cases bit <;> simp [PBWSpanning.signed,Ring.neg_mul]
    have combine (a b : Bool) (x : S K m n) : sg a (sg b x) = sg (xor a b) x :=
      SuperTensorTrace.sign_composition a b x
    rw [pull,word_mul_gen,combine,transpose_parity,wordParity_map_transpose,List.countP_cons]
    have count : wordParity w = decide (w.countP rootParity % 2 = 1) := parity_count _ _
    rw [count,reversal_bit_step]

theorem transposition_eq_theta_of_balanced (w : RootList m n)
    (balanced : w.countP (parityUp p) = w.countP (parityDown p)) :
    transposition false (sWord (K := K) w) = theta (sWord w) := by
  rw [transposition_word_signed,theta_word,wordExponent_count,parity_mixed_count,balanced]
  congr 1
  unfold reversalBit
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

variable [IsCharP K 0]

theorem transpose_classicalKernel_fixed (mu : I → K) (simple : Function.Injective mu)
    {x : S K m n} (kernel : ClassicalKernel mu x) : transposition false x = x := by
  suffices compared : transposition false x = theta x from
    compared.trans (SymmetricKernelCommutativity.theta_fixed_kernel mu simple kernel)
  obtain ⟨xs,distinct,value⟩ := PBWBasisCoordinates.finite_combination false x
  have hk : ClassicalKernel mu (combination false xs) := value ▸ kernel
  have balanced (t : K × RootWord m n) (mem : t ∈ xs) (nz : t.1 ≠ 0) :
      t.2.val.countP (parityUp p) = t.2.val.countP (parityDown p) :=
    SymmetricKernelOddBalance.kernel_coefficients_balanced mu simple xs distinct hk mem nz
  rw [← value]
  clear hk kernel value distinct
  induction xs with
  | nil => exact (transpose_coeff false (0 : K)).trans (theta_coeff (0 : K)).symm
  | cons t xs ih =>
    change transposition false ((coeff t.1 : S K m n)*sWord t.2.val + combination false xs) =
      theta ((coeff t.1 : S K m n)*sWord t.2.val + combination false xs)
    rw [transpose_add,transpose_scale,theta_add,theta_scalar,
      ih (fun u hu => balanced u (List.mem_cons_of_mem _ hu))]
    by_cases zero : t.1 = 0
    · simp [zero,coeff_zero,Semiring.zero_mul]
    · rw [transposition_eq_theta_of_balanced _ (balanced t List.mem_cons_self zero)]

end SymmetricOrdinaryTranspose

#print axioms SymmetricOrdinaryTranspose.transposition_eq_theta_of_balanced
#print axioms SymmetricOrdinaryTranspose.transpose_classicalKernel_fixed
