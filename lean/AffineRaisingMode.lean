import PresentationDerivation
import SugawaraModeReduction

/-! The operator (t^2\partial_t) on the actual critical vacuum module,
and reduction from degree-one modes on stable families. -/
namespace AffineRaisingMode

open Lean.Grind TensorPresentation CriticalAffineVacuum
open PBWSupercommutator (bracket)

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSimpArgs false

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒱" => Affine K m n
local notation "𝒫" => CriticalAffineVacuum.relations K m n
local notation "sg" => PBWSupercommutator.signed

private def shiftMode (degree : Int) (a : Mode m n) : 𝒱 :=
  coeff (Int.cast (R := K) a.2) * current a.1 (a.2+degree)

private theorem scale_sub (c : K) (x y : 𝒱) :
    coeff c*(x-y)=coeff c*x-coeff c*y := by
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]

private theorem scale_signed (c : K) (q : Bool) (x : 𝒱) :
    coeff c*sg q x=sg q (coeff c*x) := by
  cases q <;> simp [PBWSupercommutator.signed,Ring.mul_neg]

private theorem derive_if (degree : Int) (q : Prop) [Decidable q] (a : Root m n) (r : Int) :
    PresentationDerivation.onExpr 𝒫 (shiftMode degree)
      (if q then .generator (a,r) else .scalar (0:K)) =
      coeff (Int.cast (R := K) r) * (if q then current a (r+degree) else 0) := by
  by_cases h : q
  · simp [h,PresentationDerivation.onExpr,shiftMode]
  · simp [h,PresentationDerivation.onExpr,Semiring.mul_zero]

private theorem mk_if (q : Prop) [Decidable q] (a : Root m n) (r : Int) :
    mk (S := 𝒫) (if q then .generator (a,r) else .scalar (0:K)) =
      (if q then current a r else 0) := by by_cases h : q <;> simp [h,current,gen]

private theorem mk_signed (q : Bool) (x : Expr K (Mode m n)) :
    mk (S := 𝒫) (TensorPresentation.signed q x)=sg q (mk x) := by cases q <;> rfl

private theorem derive_signed (degree : Int) (q : Bool) (x : Expr K (Mode m n)) :
    PresentationDerivation.onExpr 𝒫 (shiftMode degree) (TensorPresentation.signed q x)=
      sg q (PresentationDerivation.onExpr 𝒫 (shiftMode degree) x) := by cases q <;> rfl

private theorem derive_loop (degree : Int) (a b : Root m n) (r t : Int) :
    PresentationDerivation.onExpr 𝒫 (shiftMode degree) (loopBracket (a,r) (b,t)) =
      coeff (Int.cast (R := K) (r+t))*mk (loopBracket (a,r+degree) (b,t)) := by
  unfold loopBracket
  simp only [PresentationDerivation.onExpr,derive_if,derive_signed,mk_add,mk_signed,mk_if]
  have modes : r+t+degree=r+degree+t := by omega
  rw [modes,Semiring.left_distrib,scale_signed]

private theorem next_bracket (degree : Int) (a b : Root m n) (r t : Int) :
    loopBracket (K := K) (a,r+degree) (b,t)=loopBracket (a,r) (b,t+degree) := by
  have eq : r+degree+t=r+(t+degree) := by omega
  simp only [loopBracket,eq]

/-- The cocycle is invariant under the loop derivation (t^{d+1}\partial_t).
Its derivative is concentrated on (r+s+d=0), where the two coefficients cancel. -/
theorem cocycle_loop_invariant (degree : Int) (a b : Root m n) (r t : Int) :
    Int.cast (R := K) r*cocycle K (a,r+degree) (b,t)+
      Int.cast (R := K) t*cocycle K (a,r) (b,t+degree)=0 := by
  by_cases h : r+degree+t=0
  · have h' : r+(t+degree)=0 := by omega
    unfold cocycle
    simp only [h,h',ite_true]
    have hsum : r+degree+t=0 := h
    have hc : Int.cast (R := K) (r+degree)+Int.cast (R := K) t=0 := by
      rw [← Ring.intCast_add,hsum,Ring.intCast_zero]
    grind
  · have h' : r+(t+degree)≠0 := by omega
    simp [cocycle,h,h',Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem shift_compatible (degree : Int) : PresentationDerivation.Compatible 𝒫 (shiftMode degree) := by
  intro am bm
  obtain ⟨a,r⟩ := am
  obtain ⟨b,t⟩ := bm
  change bracket (rootParity a) (rootParity b) (coeff (Int.cast (R := K) r)*current a (r+degree)) (current b t) +
    bracket (rootParity a) (rootParity b) (current a r) (coeff (Int.cast (R := K) t)*current b (t+degree)) =
      PresentationDerivation.onExpr 𝒫 (shiftMode degree) (.add (loopBracket (a,r) (b,t)) (.scalar (cocycle K (a,r) (b,t))))
  rw [PBWSupercommutator.bracket_central_left _ _ _ _ _ (coeff_central 𝒫 (Int.cast (R := K) r)),
    PBWSupercommutator.bracket_central_right _ _ _ _ _ (coeff_central 𝒫 (Int.cast (R := K) t)),
    bracket_current,bracket_current]
  change coeff (Int.cast (R := K) r) * (mk (S := 𝒫) (loopBracket (a,r+degree) (b,t))+_) +
    coeff (Int.cast (R := K) t) * (mk (S := 𝒫) (loopBracket (a,r) (b,t+degree))+_) =
      PresentationDerivation.onExpr 𝒫 (shiftMode degree) (loopBracket (a,r) (b,t))+0
  rw [derive_loop,Semiring.add_zero,← next_bracket]
  simp only [Semiring.left_distrib,← coeff_mul,Ring.intCast_add,coeff_add,Semiring.right_distrib]
  have h : coeff (S := 𝒫) (Int.cast (R := K) r*cocycle K (a,r+degree) (b,t))+
      coeff (Int.cast (R := K) t*cocycle K (a,r) (b,t+degree))=0 := by
    rw [← coeff_add,cocycle_loop_invariant,coeff_zero]
  grind

/-- The even derivation (t^{d+1}\partial_t) on the affine presentation. -/
def loopDerivation (d : Int) : 𝒱 → 𝒱 :=
  PresentationDerivation.apply 𝒫 (shiftMode d) (shift_compatible d)

theorem loop_current (d : Int) (a : Root m n) (r : Int) :
    loopDerivation d (current (K := K) a r)=coeff (Int.cast (R := K) r)*current a (r+d) := rfl
theorem loop_mul (d : Int) (x y : 𝒱) :
    loopDerivation d (x*y)=loopDerivation d x*y+x*loopDerivation d y :=
  PresentationDerivation.map_mul _ _ _ _ _
theorem loop_add (d : Int) (x y : 𝒱) :
    loopDerivation d (x+y)=loopDerivation d x+loopDerivation d y :=
  PresentationDerivation.map_add _ _ _ _ _
theorem loop_neg (d : Int) (x : 𝒱) :
    loopDerivation d (-x)= -loopDerivation d x :=
  PresentationDerivation.map_neg _ _ _ _
theorem loop_sub (d : Int) (x y : 𝒱) :
    loopDerivation d (x-y)=loopDerivation d x-loopDerivation d y := by
  simp only [AddCommGroup.sub_eq_add_neg,loop_add,loop_neg]
@[simp] theorem loop_coeff (d : Int) (v : K) :
    loopDerivation d (coeff (S := 𝒫) v)=0 := rfl
@[simp] theorem loop_zero (d : Int) : loopDerivation d (0 : 𝒱)=0 := rfl

theorem loop_preserves_vacuum_ideal (d : Int) (hd : -1≤d) {x : 𝒱} (hx : VacuumIdeal x) :
    VacuumIdeal (loopDerivation d x) := by
  induction hx with
  | zero => exact .zero
  | generator a r hr =>
    rw [loop_current]
    by_cases hz : r=0
    · simp only [hz,Ring.intCast_zero,coeff_zero,Semiring.zero_mul]
      exact .zero
    · exact .leftMul _ (.generator _ _ (by omega))
  | add hx hy ix iy =>
    rw [loop_add]
    exact .add ix iy
  | neg hx ih =>
    rw [loop_neg]
    exact .neg ih
  | leftMul c hx ih =>
    rw [loop_mul]
    exact .add (.leftMul _ hx) (.leftMul _ ih)

private theorem loop_coeff_mul (d : Int) (c : K) (x : 𝒱) :
    loopDerivation d (coeff c*x)=coeff c*loopDerivation d x := by
  rw [loop_mul,loop_coeff,Semiring.zero_mul,AddCommMonoid.zero_add]

/-- Witt commutator for the derivations of the actual affine algebra. -/
theorem loop_witt (d e : Int) (x : 𝒱) :
    loopDerivation d (loopDerivation e x)-loopDerivation e (loopDerivation d x) =
      coeff (Int.cast (R := K) (e-d))*loopDerivation (d+e) x := by
  let F (x : 𝒱) := loopDerivation d (loopDerivation e x)-loopDerivation e (loopDerivation d x)
  let G (x : 𝒱) := coeff (Int.cast (R := K) (e-d))*loopDerivation (d+e) x
  change F x=G x
  refine Quot.inductionOn x ?_
  intro w
  induction w with
  | scalar c =>
    change F (coeff c)=G (coeff c)
    simp only [F,G,loop_coeff,loop_zero,AddCommGroup.sub_self,Semiring.mul_zero]
  | generator a =>
    rcases a with ⟨a,r⟩
    change F (current a r)=G (current a r)
    simp only [F,G]
    rw [loop_current e,loop_current d,loop_current (d+e),loop_coeff_mul,loop_coeff_mul,
      loop_current d,loop_current e]
    have h₁ : r+e+d=r+(d+e) := by omega
    have h₂ : r+d+e=r+(d+e) := by omega
    rw [h₁,h₂]
    simp only [← Semiring.mul_assoc,← coeff_mul]
    have eq : Int.cast (R := K) r*Int.cast (R := K) (r+e)-
        Int.cast (R := K) r*Int.cast (R := K) (r+d) =
        Int.cast (R := K) (e-d)*Int.cast (R := K) r := by
      simp only [Ring.intCast_add,Ring.intCast_sub]
      grind
    have result := congrArg (fun scalar : K => coeff scalar*current (K := K) a (r+(d+e))) eq
    simpa only [AddCommGroup.sub_eq_add_neg,coeff_add,coeff_neg,Semiring.right_distrib,Ring.neg_mul]
      using result
  | add y z hy hz =>
    change F (mk y+mk z)=G (mk y+mk z)
    change F (mk y)=G (mk y) at hy
    change F (mk z)=G (mk z) at hz
    simp only [F,G,loop_add,Semiring.left_distrib] at hy hz ⊢
    grind
  | neg y hy =>
    change F (-mk y)=G (-mk y)
    change F (mk y)=G (mk y) at hy
    simp only [F,G,loop_neg,Ring.mul_neg] at hy ⊢
    grind
  | mul y z hy hz =>
    change F (mk y*mk z)=G (mk y*mk z)
    change F (mk y)=G (mk y) at hy
    change F (mk z)=G (mk z) at hz
    simp only [F,G,loop_mul,loop_add,Semiring.left_distrib,Semiring.right_distrib,
      Semiring.mul_assoc,AddCommGroup.sub_eq_add_neg,Ring.neg_mul,Ring.mul_neg] at hy hz ⊢
    have move : mk (S := 𝒫) y*coeff (Int.cast (R := K) (e + -d))=
        coeff (Int.cast (R := K) (e + -d))*mk y := (coeff_central _ _ _).symm
    have hy' := congrArg (· * mk (S := 𝒫) z) hy
    have hz' := congrArg (mk (S := 𝒫) y * ·) hz
    simp only [Semiring.right_distrib,Semiring.left_distrib,Ring.neg_mul,Ring.mul_neg,
      Semiring.mul_assoc] at hy' hz'
    rw [← Semiring.mul_assoc (mk (S := 𝒫) y),move,Semiring.mul_assoc] at hz'
    grind

/-- The raising derivation (L_1=t^2\partial_t). -/
abbrev raiseMode : 𝒱 → 𝒱 := loopDerivation 1

theorem cocycle_raising_invariant (a b : Root m n) (r t : Int) :
    Int.cast (R := K) r*cocycle K (a,r+1) (b,t)+
      Int.cast (R := K) t*cocycle K (a,r) (b,t+1)=0 :=
  cocycle_loop_invariant 1 a b r t

theorem raise_current (a : Root m n) (r : Int) :
    raiseMode (current (K := K) a r)=coeff (Int.cast (R := K) r)*current a (r+1) :=
  loop_current 1 a r

theorem raise_mul (x y : 𝒱) :
    raiseMode (x*y)=raiseMode x*y+x*raiseMode y := loop_mul 1 x y

theorem raise_add (x y : 𝒱) :
    raiseMode (x+y)=raiseMode x+raiseMode y := loop_add 1 x y

theorem raise_neg (x : 𝒱) : raiseMode (-x)= -raiseMode x := loop_neg 1 x

theorem raise_sub (x y : 𝒱) : raiseMode (x-y)=raiseMode x-raiseMode y := loop_sub 1 x y

@[simp] theorem raise_coeff (v : K) : raiseMode (coeff (S := 𝒫) v)=0 := rfl
@[simp] theorem raise_zero : raiseMode (0 : 𝒱)=0 := rfl

/-- The raising derivation preserves the vacuum left ideal. -/
theorem raises_vacuum_ideal {x : 𝒱} (hx : VacuumIdeal x) :
    VacuumIdeal (raiseMode x) := loop_preserves_vacuum_ideal 1 (by decide) hx

/-- The resulting operator on the actual vacuum quotient. -/
def raiseVacuum : Vacuum K m n → Vacuum K m n :=
  Quotient.lift (fun x => vacuumClass (raiseMode x)) fun x y h => by
    apply Quotient.sound
    change VacuumIdeal (raiseMode x-raiseMode y)
    rw [← raise_sub]
    exact raises_vacuum_ideal h

theorem raise_vacuumClass (x : 𝒱) : raiseVacuum (vacuumClass x)=vacuumClass (raiseMode x) := rfl

private theorem cast_succ_nonzero {F : Type} [Field F] [IsCharP F 0] (r : Nat) :
    Int.cast (R := F) (Int.ofNat (r+1))≠0 := by
  intro h
  have hz := (IsCharP.intCast_eq_zero_iff (α := F) (p := 0) _).1 h
  change (Int.ofNat (r+1)) % (0 : Int)=0 at hz
  rw [Int.emod_zero] at hz
  have bad : r+1=0 := Int.ofNat.inj hz
  omega

/-- The positive mode of degree (r+1) vanishes on (x) if the degree
(r) mode vanishes both on (x) and on its raising derivative. -/
theorem kills_succ {F : Type} [Field F] [IsCharP F 0] (a : Root m n) (r : Nat)
    (x : Affine F m n)
    (base : SugawaraModeReduction.Kills (current a (Int.ofNat (r+1))) x)
    (upper : SugawaraModeReduction.Kills (current a (Int.ofNat (r+1))) (raiseMode x)) :
    SugawaraModeReduction.Kills (current a (Int.ofNat (r+2))) x := by
  let i : F := Int.cast (R := F) (Int.ofNat (r+1))
  have lift := raises_vacuum_ideal base
  rw [raise_mul,raise_current] at lift
  have he : Int.ofNat (r+1)+1=Int.ofNat (r+2) := rfl
  rw [he,Semiring.mul_assoc] at lift
  change VacuumIdeal (coeff i*(current a (Int.ofNat (r+2))*x)+
    current a (Int.ofNat (r+1))*raiseMode x) at lift
  have sub := VacuumIdeal.add lift (VacuumIdeal.neg upper)
  rw [← AddCommGroup.sub_eq_add_neg,AddCommGroup.add_sub_cancel] at sub
  have scaled := VacuumIdeal.leftMul (coeff i⁻¹) sub
  change VacuumIdeal (coeff i⁻¹*(coeff i*(current a (Int.ofNat (r+2))*x))) at scaled
  have one : i⁻¹*i=1 := Field.inv_mul_cancel (cast_succ_nonzero r)
  rw [← Semiring.mul_assoc,← coeff_mul,one,coeff_one,Semiring.one_mul] at scaled
  exact scaled

/-- A positive-mode reduction in all ranks. Stability under the actual
raising derivation replaces the nonzero-superdimension assumption. -/
theorem singular_of_raise_stable {F : Type} [Field F] [IsCharP F 0]
    (family : Affine F m n → Prop)
    (stable : ∀ x, family x → family (raiseMode x))
    (zero : ∀ x, family x → ∀ a : Root m n, SugawaraModeReduction.Kills (current a 0) x)
    (one : ∀ x, family x → ∀ a : Root m n, SugawaraModeReduction.Kills (current a 1) x)
    (x : Affine F m n) (hx : family x) :
    Singular (vacuumClass x) := by
  have positive (r : Nat) : ∀ x, family x → ∀ a : Root m n,
      SugawaraModeReduction.Kills (current a (Int.ofNat (r+1))) x := by
    induction r with
    | zero => exact one
    | succ r ih =>
      intro y hy a
      exact kills_succ a r y (ih y hy a) (ih _ (stable y hy) a)
  intro a r hr
  apply (SugawaraModeReduction.kills_iff _ _).1
  cases r with
  | negSucc r => omega
  | ofNat r =>
    cases r with
    | zero => exact zero x hx a
    | succ r => exact positive r x hx a

end AffineRaisingMode

#print axioms AffineRaisingMode.loop_witt
#print axioms AffineRaisingMode.cocycle_raising_invariant
#print axioms AffineRaisingMode.raises_vacuum_ideal
#print axioms AffineRaisingMode.kills_succ
#print axioms AffineRaisingMode.singular_of_raise_stable
