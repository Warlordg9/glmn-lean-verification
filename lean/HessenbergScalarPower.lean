import HessenbergPowerProfiles
import HessenbergTangent
import SugawaraLeadingSymbol

/-! Exact matrix-power interpretation of the constructive consecutive
spectral profiles, at the regular nilpotent Hessenberg point. -/
namespace HessenbergScalarPower

open Lean.Grind
open HessenbergPowerProfiles
open MatrixSuperalgebra (mAdd mMul add_mMul)
open BerezinianReduction (diagonal diagonal_mul_entry identity)
open SugawaraLeadingSymbol (matrixPower)

variable {K : Type} [Field K]

def entry (nu : Nat → K) (t : K) : Nat → Nat → Nat → K
  | 0,i,j => if i=j then 1 else 0
  | k+1,i,j => (t*nu i)*entry nu t k i j + entry nu t k (i+1) j

theorem entry_below (nu : Nat → K) (t : K) (k i j : Nat) (lt : j<i) :
    entry nu t k i j=0 := by
  induction k generalizing i j with
  | zero => simp [entry,show i≠j by omega]
  | succ k ih =>
    rw [entry,ih i j lt,ih (i+1) j (by omega),Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem profile_diagonal (nu : Nat → K) (i d : Nat) :
    profile nu i 0 d=nu i ^ d := by
  change homogeneous [nu i] d=nu i^d
  induction d with
  | zero => rw [homogeneous_zero,Semiring.pow_zero]
  | succ d ih =>
    rw [homogeneous_cons,ih,show homogeneous ([] : List K) (d+1)=0 by rw [homogeneous]]
    rw [AddCommMonoid.add_zero,Semiring.pow_succ,CommSemiring.mul_comm]

private theorem profile_cons (nu : Nat → K) (i r s : Nat) :
    profile nu i (r+1) (s+1) =
      nu i * profile nu i (r+1) s+profile nu (i+1) r (s+1) := by
  unfold profile
  change homogeneous (nu i::window nu (i+1) (r+1)) (s+1)=_
  rw [homogeneous_cons]
  rfl

theorem entry_profile (nu : Nat → K) (t : K) (k i r : Nat) :
    entry nu t k i (i+r) =
      if r≤k then t^(k-r)*profile nu i r (k-r) else 0 := by
  induction k generalizing i r with
  | zero =>
    cases r with
    | zero => simp [entry,profile_zero,Semiring.pow_zero,Semiring.one_mul]
    | succ r => simp [entry]
  | succ k ih =>
    cases r with
    | zero =>
      rw [entry]
      simp only [Nat.add_zero]
      rw [entry_below nu t k (i+1) i (by omega)]
      have prev := ih i 0
      simp only [Nat.add_zero,Nat.zero_le,ite_true,Nat.sub_zero,profile_diagonal] at prev ⊢
      rw [prev,AddCommMonoid.add_zero,Semiring.pow_succ,Semiring.pow_succ]
      grind
    | succ r =>
      have j : i+(r+1)=i+1+r := by omega
      rw [entry]
      have tail : entry nu t k (i+1) (i+(r+1)) =
          if r≤k then t^(k-r)*profile nu (i+1) r (k-r) else 0 := by rw [j,ih]
      rw [ih i (r+1),tail]
      by_cases over : k<r
      · simp only [show ¬r+1≤k by omega,show ¬r≤k by omega,show ¬r+1≤k+1 by omega,
          ite_false,Semiring.mul_zero,AddCommMonoid.zero_add]
      · by_cases eq : r=k
        · subst r
          simp only [show ¬k+1≤k by omega,Nat.le_refl,Nat.sub_self,ite_true,ite_false,
            Semiring.mul_zero,AddCommMonoid.zero_add,profile_zero,Semiring.pow_zero]
        · have lt : r<k := by omega
          simp only [Nat.succ_le_of_lt lt,Nat.le_of_lt lt,Nat.le_succ_of_le (Nat.succ_le_of_lt lt),
            ite_true]
          let d := k-(r+1)
          have same₁ : k-r=d+1 := by dsimp [d]; omega
          have same₂ : k+1-(r+1)=d+1 := by dsimp [d]; omega
          change t*nu i*(t^d*profile nu i (r+1) d) + t^(k-r)*profile nu (i+1) r (k-r) =
            t^(k+1-(r+1))*profile nu i (r+1) (k+1-(r+1))
          rw [same₁,same₂,profile_cons,Semiring.pow_succ]
          grind

def bidiagonal (nu : Nat → K) (t : K) (n : Nat) : HessenbergTangent.Mat n K :=
  mAdd (diagonal fun i => t*nu i.val) (HessenbergTangent.shift n)

theorem matrix_power_entry (nu : Nat → K) (t : K) (n k : Nat) (i j : Fin n) :
    matrixPower (bidiagonal nu t n) k i j = entry nu t k i.val j.val := by
  induction k generalizing i j with
  | zero =>
    change (if i=j then (1 : K) else 0) = if i.val=j.val then 1 else 0
    by_cases h : i=j
    · simp [h]
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [h,h']
  | succ k ih =>
    change mMul (mAdd (diagonal (m := n) (n := 0) (fun i : Fin n => t*nu i.val)) (HessenbergTangent.shift n))
      (matrixPower (bidiagonal nu t n) k) i j=_
    rw [add_mMul]
    change mMul (diagonal (m := n) (n := 0) (fun i : Fin n => t*nu i.val)) (matrixPower (bidiagonal nu t n) k) i j +
      mMul (HessenbergTangent.shift n) (matrixPower (bidiagonal nu t n) k) i j=_
    rw [diagonal_mul_entry,HessenbergTangent.shift_mul_entry,ih,entry]
    by_cases next : i.val+1<n
    · rw [dite_eq_left next,ih]
    · rw [dite_eq_right next,entry_below nu t k (i.val+1) j.val (by have valid := j.isLt; omega)]

/-- True powers of the finite upper bidiagonal matrix recover the
polynomial profile on every upper band over the whole field. -/
theorem matrix_upper_band (nu : Nat → K) (t : K) (n k : Nat) (i j : Fin n) (hi : i.val≤j.val) :
    let r := j.val-i.val
    matrixPower (bidiagonal nu t n) k i j =
      if r≤k then t^(k-r)*profile nu i.val r (k-r) else 0 := by
  dsimp only
  rw [matrix_power_entry]
  let r := j.val-i.val
  have eq : j.val=i.val+r := by dsimp [r]; omega
  change entry nu t k i.val j.val = if r≤k then t^(k-r)*profile nu i.val r (k-r) else 0
  rw [eq,entry_profile]

end HessenbergScalarPower

#print axioms HessenbergScalarPower.entry_profile
#print axioms HessenbergScalarPower.matrix_upper_band
