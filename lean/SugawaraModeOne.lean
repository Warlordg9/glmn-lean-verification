import ManinTwoCopies
import ModeOneContraction

/-! Critical mode-one singularity of the affine trace powers.
The super-Leibniz expansion supplies one term per split. The summed
Manin relation transports the flipped contractions to an ordinary
commutator, after which reversal of the split cancels the residue. -/
namespace SugawaraModeOne

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open ExtendedAffineVacuum
open ModeOneCurrent
open ModeOneContraction
open AffineTranslation (Extended mode currentMatrix currentSupertrace)
open AffineManinRelations (Index entryParity coordinateParity maninSign)
open MatrixSuperalgebra (Matrix mMul leftSum rightSum sumPoint sumAdd sumNeg sumZeros)
open OrdinaryMatrixRing (Square entry_add entry_mul entry_zero entry_one)
open SugawaraZeroMode (Covariant supertrace signed_sum)
open ManinResolventSymmetry (pow_mul_comm sum_fin_rev)

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒱" => Extended K m n
local notation "𝑀" => Matrix m n 𝒱
local notation "𝒮" => Square m n 𝒱
local notation "sg" => PBWSupercommutator.signed
local notation "ε" => entryParity
local notation "π" => coordinateParity
local notation "𝓛" => List.finRange (m+n)

private theorem parity_path (i a j : Index m n) : xor (ε i a) (ε a j)=ε i j := by
  change xor (xor (π i) (π a)) (xor (π a) (π j))=xor (π i) (π j)
  cases π i <;> cases π a <;> cases π j <;> rfl

private theorem signed_mul_signs (a b : Bool) (x y : 𝒱) :
    sg a x*sg b y=sg (xor a b) (x*y) := by
  cases a <;> cases b <;>
    simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

private def twist (q : Bool) (A : 𝒮) : 𝒮 :=
  ⟨fun i j => sg (q && ε i j) (A.entry i j)⟩

private theorem twist_mul (q : Bool) (A B : 𝒮) : twist q (A*B)=twist q A*twist q B := by
  ext i j
  unfold twist
  simp only [entry_mul, mMul, ← signed_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [signed_mul_signs]
  have h : xor (q && ε i a) (q && ε a j)=(q && ε i j) := by
    rw [← parity_path i a j]
    cases q <;> rfl
  rw [h]

private theorem twist_one (q : Bool) : twist q (1 : 𝒮)=1 := by
  ext i j
  unfold twist
  by_cases h : i=j
  · subst j
    simp [show ε i i=false from Bool.xor_self _, PBWSupercommutator.signed]
  · simp [h, signed_zero]

private def adjoint (q : Bool) (x : 𝒱) (A : 𝒮) : 𝒮 :=
  ⟨fun i j => bracket q (ε i j) x (A.entry i j)⟩

private theorem adjoint_mul (q : Bool) (x : 𝒱) (A B : 𝒮) :
    adjoint q x (A*B)=adjoint q x A*B + twist q A*adjoint q x B := by
  ext i j
  unfold adjoint twist
  simp only [entry_add, entry_mul, mMul, CriticalAffineVacuum.bracket_sum_right, ← sumAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [← parity_path i a j, PBWSupercommutator.bracket_product_right, signed_mul_left]

private theorem adjoint_pow (q : Bool) (x : 𝒱) (A : 𝒮) (r : Nat) :
    adjoint q x (A^(r+1)) =
      ((List.finRange (r+1)).map (fun a =>
        twist q (A^a.val)*adjoint q x A*A^(r-a.val))).sum := by
  induction r with
  | zero =>
    simp [List.finRange_succ, Semiring.pow_succ, Semiring.pow_zero, twist_one,
      Semiring.one_mul, Semiring.mul_one, Semiring.add_zero]
  | succ r ih =>
    rw [Semiring.pow_succ, pow_mul_comm, adjoint_mul, ih, List.finRange_succ (n := r+1),
      List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, Nat.sub_zero, Semiring.pow_zero, twist_one, Semiring.one_mul]
    rw [← leftSum, List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have exponent : r+1-(a.val+1)=r-a.val := by omega
    have tw : twist q (A^(a.val+1)) = twist q A * twist q (A^a.val) := by
      rw [Semiring.pow_succ, pow_mul_comm, twist_mul]
    change twist q A*(twist q (A^a.val)*adjoint q x A*A^(r-a.val)) =
      twist q (A^(a.val+1))*adjoint q x A*A^(r+1-(a.val+1))
    rw [exponent, tw]
    simp only [Semiring.mul_assoc]

private def tr (A : 𝒮) : 𝒱 := supertrace A.entry

private theorem tr_add (A B : 𝒮) : tr (A+B)=tr A+tr B := by
  unfold tr supertrace
  simp only [entry_add, signed_add, sumAdd]

private theorem tr_sum {D : Type} (ls : List D) (f : D → 𝒮) :
    tr (ls.map f).sum = (ls.map (fun d => tr (f d))).sum := by
  induction ls with
  | nil =>
    unfold tr supertrace
    simp only [List.map_nil, List.sum_nil, entry_zero, signed_zero, sumZeros]
  | cons a ls ih => simp only [List.map_cons, List.sum_cons, tr_add, ih]

private theorem tr_adjoint (q : Bool) (x : 𝒱) (A : 𝒮) :
    tr (adjoint q x A) = bracket q false x (tr A) := by
  unfold tr adjoint supertrace
  rw [CriticalAffineVacuum.bracket_sum_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [bracket_signed_right, show ε i i=false from Bool.xor_self _]

private theorem tr_contract (u v : Index m n) (A B T : 𝒮) :
    tr (twist (ε u v) A * adjoint (ε u v) (mode (u,v) 1) T * B) =
      let D := fun j l => bracket (ε u v) (ε j l) (mode (u,v) 1) (T.entry j l)
      contraction u v A.entry (mMul D B.entry) := by
  rw [Semiring.mul_assoc]
  unfold tr supertrace contraction doubleSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [entry_mul, mMul, ← signed_sum, twist, adjoint, signed_mul_left, signed_signed, traceSign]

private def T : 𝒮 := ⟨currentMatrix⟩
private abbrev Pow (r : Nat) : 𝑀 := SugawaraLeadingSymbol.matrixPower (currentMatrix (K := K)) r

private theorem pow_entry (r : Nat) : ((T (K := K) (m := m) (n := n))^r).entry = Pow r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Semiring.pow_succ, pow_mul_comm]
    funext i j
    rw [entry_mul, ih]
    rfl

private theorem pow_product (a b : Nat) : mMul (Pow (K := K) (m := m) (n := n) a) (Pow b) = Pow (a+b) := by
  rw [← pow_entry, ← pow_entry, ← pow_entry, Semiring.pow_add]
  rfl

private theorem pow_product_comm (a b : Nat) :
    mMul (Pow (K := K) (m := m) (n := n) a) (Pow b) = mMul (Pow b) (Pow a) := by
  rw [pow_product, pow_product, Nat.add_comm]

private theorem covariant_power (r : Nat) :
    ∀ x y : Index m n, Covariant (mode (K := K) (x,y) 0) x y (Pow r) := by
  intro x y
  apply SugawaraZeroMode.covariant_power
  exact SugawaraZeroMode.covariant_add _ _ _ _ _
    (SugawaraZeroMode.covariant_scalar_diagonal _ _ _ _ (AffineTranslation.tau_zero_mode_commutes x y))
    (AffineTranslation.covariant_modeMatrix x y (-1))

theorem modeOne_trace_expansion (u v : Index m n) (r : Nat) :
    bracket (ε u v) false (mode (K := K) (u,v) 1) (currentSupertrace (r+1)) =
      ((List.finRange (r+1)).map (fun a =>
        contraction u v (Pow a.val) (mMul (modeDerivative u v) (Pow (r-a.val))))).sum := by
  change bracket (ε u v) false (mode (u,v) 1) (tr (⟨Pow (r+1)⟩ : 𝒮)) = _
  rw [← pow_entry, ← tr_adjoint, adjoint_pow, tr_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [tr_contract, pow_entry, pow_entry]
  rfl

private theorem sum_swap {I J R : Type} [Ring R] (ls : List I) (ms : List J) (f : I → J → R) :
    (ls.map (fun i => (ms.map (f i)).sum)).sum =
      (ms.map (fun j => (ls.map (fun i => f i j)).sum)).sum := by
  induction ls with
  | nil => simp only [List.map_nil, List.sum_nil, sumZeros]
  | cons i ls ih => simp only [List.map_cons, List.sum_cons, ih, sumAdd]

private theorem flip_swap_flag (u v i : Index m n) :
    xor (traceSign u v i v) (ε i v && ε u i)=π v := by
  change xor (xor (π i) (xor (π u) (π v) && xor (π i) (π v)))
    (xor (π i) (π v) && xor (π u) (π i))=π v
  cases π u <;> cases π v <;> cases π i <;> rfl

private theorem flip_difference (u v : Index m n) (A B : 𝑀) :
    flipped u v A B-sg (π v) (mMul B A u v) =
      ((𝓛).map (fun i => sg (traceSign u v i v)
        (bracket (ε i v) (ε u i) (A i v) (B u i)))).sum := by
  unfold flipped mMul
  rw [← signed_sum]
  have term (i : Index m n) :
      sg (traceSign u v i v) (bracket (ε i v) (ε u i) (A i v) (B u i)) =
        sg (traceSign u v i v) (A i v*B u i)-sg (π v) (B u i*A i v) := by
    unfold bracket
    rw [signed_sub, signed_signed, flip_swap_flag]
  simp only [term, AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg]

private theorem manin_flip_sign (u v i : Index m n) (x : 𝒱) :
    sg (traceSign u v i v) (sg (maninSign i v u) x) =
      sg (π v) (sg (π i) x) := by
  rw [signed_signed, signed_signed]
  change sg (xor (xor (π i) (xor (π u) (π v) && xor (π i) (π v)))
    (maninSign i v u)) x=sg (xor (π v) (π i)) x
  unfold maninSign
  cases π u <;> cases π v <;> cases π i <;> rfl

variable [IsCharP K 0] in
private theorem flip_sum (u v : Index m n) (r : Nat) :
    ((List.finRange (r+1)).map (fun a =>
      flipped u v (Pow (K := K) a.val) (Pow (r-a.val))-
        sg (π v) (mMul (Pow a.val) (Pow (r-a.val)) u v))).sum =
      ((List.finRange (r+1)).map (fun a =>
        sg (π v) (bracket (ε u v) false (Pow a.val u v) (supertrace (Pow (r-a.val)))))).sum := by
  have point (a : Fin (r+1)) :
      flipped u v (Pow (K := K) a.val) (Pow (r-a.val))-
        sg (π v) (mMul (Pow a.val) (Pow (r-a.val)) u v) =
        ((𝓛).map (fun i => sg (traceSign u v i v)
          (bracket (ε i v) (ε u i) (Pow a.val i v) (Pow (r-a.val) u i)))).sum := by
    rw [pow_product_comm, flip_difference]
  rw [List.map_congr_left (fun a _ => point a), sum_swap]
  simp only [signed_sum]
  have localEq (i : Index m n) :
      sg (traceSign u v i v) (((List.finRange (r+1)).map (fun a =>
        bracket (ε i v) (ε u i) (Pow (K := K) a.val i v) (Pow (r-a.val) u i)))).sum =
      sg (π v) (sg (π i) (((List.finRange (r+1)).map (fun a =>
        bracket (ε u v) (ε i i) (Pow a.val u v) (Pow (r-a.val) i i)))).sum) := by
    have h := ManinTwoCopies.affine_powers_manin (K := K) r i v u i
    dsimp only at h
    rw [h, manin_flip_sign]
  rw [List.map_congr_left (fun i _ => localEq i)]
  simp only [← signed_sum, ← sum_swap (List.finRange (r+1)) (𝓛)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold supertrace
  rw [CriticalAffineVacuum.bracket_sum_right]
  simp only [bracket_signed_right, show ∀ i : Index m n, ε i i=false from fun _ => Bool.xor_self _]
  rw [signed_sum]

private def residue (u v : Index m n) (A B : 𝑀) : 𝒱 :=
  ((flipped u v A B-sg (π v) (mMul A B u v))-sg (π v) (A u v*supertrace B))+
    sg (π v) (supertrace A*B u v)

private theorem commutator_cancels (q p : Bool) (x y z : 𝒱) :
    sg p (bracket q false x y)-sg p (x*y)+sg p z=sg p (z-y*x) := by
  unfold bracket
  simp only [Bool.and_false, PBWSupercommutator.signed, Bool.false_eq_true, ite_false,
    AddCommGroup.sub_eq_add_neg]
  cases p <;> simp [AddCommGroup.neg_add] <;> grind

variable [IsCharP K 0] in
private theorem sum_residue_zero (u v : Index m n) (r : Nat) :
    ((List.finRange (r+1)).map (fun a =>
      residue u v (Pow (K := K) a.val) (Pow (r-a.val)))).sum = 0 := by
  let A (a : Fin (r+1)) : 𝑀 := Pow a.val
  let B (a : Fin (r+1)) : 𝑀 := Pow (r-a.val)
  let ys := List.finRange (r+1)
  have changeFlip :
      (ys.map (fun a => residue u v (A a) (B a))).sum =
        (ys.map (fun a => sg (π v) (bracket (ε u v) false (A a u v) (supertrace (B a))) -
          sg (π v) (A a u v * supertrace (B a)) + sg (π v) (supertrace (A a)*B a u v))).sum := by
    unfold residue
    rw [sumAdd, sumAdd]
    simp only [AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg]
    have h := flip_sum (K := K) u v r
    simp only [AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg] at h
    rw [h]
  change (ys.map (fun a => residue u v (A a) (B a))).sum = 0
  rw [changeFlip]
  simp only [commutator_cancels]
  simp only [signed_sub]
  simp only [AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg]
  have mirror :
      (ys.map (fun a => sg (π v) (supertrace (A a)*B a u v))).sum =
        (ys.map (fun a => sg (π v) (supertrace (B a)*A a u v))).sum := by
    rw [← sum_fin_rev r (fun a => sg (π v) (supertrace (A a)*B a u v))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have rev : a.rev.val = r-a.val := by
      change r+1-(a.val+1)=r-a.val
      omega
    have diff : r-(r-a.val)=a.val := by have := a.isLt; omega
    unfold A B
    rw [rev, diff]
  rw [mirror, AddCommGroup.add_neg_cancel]

variable [IsCharP K 0] in
/-- The order-one current kills every positive trace power in the
extended critical vacuum, for arbitrary even and odd ranks. -/
theorem firstMode_trace_in_ideal (u v : Index m n) (r : Nat) :
    VacuumIdeal (mode (K := K) (u,v) 1 * currentSupertrace (r+1)) := by
  have norm := mod_sum (List.finRange (r+1))
    (fun a => contraction u v (Pow (K := K) a.val) (mMul (modeDerivative u v) (Pow (r-a.val))))
    (fun a => residue u v (Pow a.val) (Pow (r-a.val)))
    (fun a _ => modeOne_contraction u v _ _ (covariant_power (r-a.val)))
  rw [← modeOne_trace_expansion, sum_residue_zero] at norm
  have hb := (mod_zero_iff _).1 norm
  have he := VacuumIdeal.add hb
    (.leftMul (currentSupertrace (K := K) (m := m) (n := n) (r+1)) (.generator (u,v) 1 (by decide)))
  simpa only [bracket, Bool.and_false, PBWSupercommutator.signed, Bool.false_eq_true,
    ite_false, AddCommGroup.sub_add_cancel] using he

end SugawaraModeOne

#print axioms SugawaraModeOne.modeOne_trace_expansion

#print axioms SugawaraModeOne.firstMode_trace_in_ideal
