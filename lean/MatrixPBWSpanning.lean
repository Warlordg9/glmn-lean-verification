import TensorPresentation
import PBWSpanning

/-! Ordered words span both concrete presentations over the coefficient
field, with the original word-length bound. This is the spanning half of
super PBW; it does not assert linear independence. -/
namespace MatrixPBWSpanning

open Lean.Grind TensorPresentation
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K]
variable {m n : Nat}

def position (a : Root m n) : Nat := a.1.val * (m+n) + a.2.val

theorem position_injective : Function.Injective (position (m := m) (n := n)) := by
  intro a b h
  have hc := congrArg (fun x => x % (m+n)) h
  simp only [position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2.isLt,
    Nat.mod_eq_of_lt b.2.isLt] at hc
  have hr : a.1.val * (m+n) = b.1.val * (m+n) := by
    apply Nat.add_right_cancel (m := a.2.val)
    simpa only [position, ← hc] using h
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt a.1.isLt) hr))
    (Fin.ext hc)

private abbrev relations (K : Type) [Field K] (m n : Nat) (q : Bool) :
    Presentation K (Root m n) :=
  ⟨rootParity, fun a b => if q then bracketOfUnits m n a b else .scalar 0⟩

abbrev MatAlgebra (K : Type) [Field K] (m n : Nat) (q : Bool) :=
  Algebra (relations K m n q)

example : MatAlgebra K m n true = Enveloping K m n := rfl
example : MatAlgebra K m n false = Symmetric K m n := rfl

def scalarImage (q : Bool) (x : MatAlgebra K m n q) : Prop :=
  ∃ c : K, coeff c = x

private theorem scalarImage_central (q : Bool) (x : MatAlgebra K m n q) :
    scalarImage q x → PBWSpanning.ScalarCentral x := by
  intro ⟨c, hc⟩
  rw [← hc]
  exact coeff_central _ c

def unit (q : Bool) (a : Root m n) : MatAlgebra K m n q := gen a

private def commutatorTerms (q : Bool) (a b : Root m n) :
    List (MatAlgebra K m n q × Root m n) :=
  if q then
    [(coeff (if a.2 = b.1 then (1 : K) else 0), (a.1,b.2)),
     (coeff (if b.2 = a.1 then if rootParity a && rootParity b then (1 : K) else -1
       else 0), (b.1,a.2))]
  else []

private theorem commutatorTerms_scalar (q : Bool) (a b : Root m n)
    (t : MatAlgebra K m n q × Root m n) (h : t ∈ commutatorTerms q a b) :
    scalarImage q t.1 := by
  cases q
  · simp [commutatorTerms] at h
  · simp [commutatorTerms] at h
    rcases h with ha | hb
    · subst t
      exact ⟨_, rfl⟩
    · subst t
      exact ⟨_, rfl⟩

private theorem commutatorTerms_value (q : Bool) (a b : Root m n) :
    PBWSpanning.linearValue (unit q) (commutatorTerms q a b) =
      mk ((relations K m n q).bracket a b) := by
  cases q
  · rfl
  · by_cases hab : a.2 = b.1 <;> by_cases hba : b.2 = a.1 <;>
      cases hpa : rootParity a <;> cases hpb : rootParity b <;>
      simp [PBWSpanning.linearValue, commutatorTerms, relations, bracketOfUnits,
        TensorPresentation.signed, hab, hba, hpa, hpb, unit, gen,
        AddCommMonoid.add_zero, AddCommMonoid.zero_add, AddCommGroup.neg_zero] <;>
      (first | rfl | simp only [Ring.neg_mul, Semiring.one_mul, Semiring.zero_mul,
        AddCommMonoid.add_zero, AddCommMonoid.zero_add])

variable [IsCharP K 0]

theorem odd_square_zero (q : Bool) (a : Root m n) (h : rootParity a = true) :
    unit (K := K) q a * unit q a = 0 := by
  have hidx : a.1 ≠ a.2 := by
    intro he
    unfold rootParity at h
    rw [he] at h
    simp at h
  have hrel := defining_relation (relations K m n q) a a
  change unit q a * unit q a =
    (if rootParity a && rootParity a then -(unit q a * unit q a) else unit q a * unit q a) +
      mk ((relations K m n q).bracket a a) at hrel
  have hbr : mk ((relations K m n q).bracket a a) = (0 : MatAlgebra K m n q) := by
    cases q <;>
      simp [relations, bracketOfUnits, TensorPresentation.signed, Ne.symm hidx,
        h, AddCommMonoid.add_zero] <;> rfl
  have htwo : ((1 : K)+1) ≠ 0 := by
    have hchar := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at hchar
    intro hz
    have := hchar.mp hz
    exact (by decide : ¬ (2 % 0 = 0)) this
  have hinv := Field.mul_inv_cancel htwo
  have hleft : ((1 : K)+1)⁻¹ * (1+1) = 1 := by
    rw [CommSemiring.mul_comm]
    exact hinv
  exact PBWSpanning.odd_square_zero_from_signed_relation _ (coeff (((1 : K)+1)⁻¹))
    (by rw [← coeff_one (S := relations K m n q), ← coeff_add, ← coeff_mul, hleft])
    (by simpa [h, hbr, PBWSpanning.signed, AddCommMonoid.add_zero] using hrel)

theorem word_spans (q : Bool) (w : List (Root m n)) (d : Nat) (h : w.length ≤ d) :
    PBWSpanning.InOrderedSpan (scalarImage (K := K) q) (unit q) position rootParity d
      (PBWSpanning.wordValue (unit q) w) := by
  apply PBWSpanning.ordered_words_span (scalarImage q) (scalarImage_central q) (unit q)
    position position_injective rootParity (commutatorTerms q) (fun _ => [])
    (commutatorTerms_scalar q) (by simp) _ _ d w h
  · intro a b _
    rw [commutatorTerms_value]
    exact defining_relation _ a b
  · intro a ha
    rw [odd_square_zero q a ha]
    rfl

/-- Syntactic degree on expressions induces an exhaustive span
filtration on the quotient. Products of stages add their bounds. -/
def expressionDegree : Expr K (Root m n) → Nat
  | .scalar _ => 0
  | .generator _ => 1
  | .add a b => max (expressionDegree a) (expressionDegree b)
  | .neg a => expressionDegree a
  | .mul a b => expressionDegree a + expressionDegree b

theorem expression_spans (q : Bool) (e : Expr K (Root m n)) :
    PBWSpanning.InOrderedSpan (scalarImage (K := K) q) (unit q) position rootParity
      (expressionDegree e) (mk e) := by
  induction e with
  | scalar c =>
    have h : PBWSpanning.InOrderedSpan (scalarImage q) (unit q) position rootParity 0
          ((coeff (S := relations K m n q) c) * PBWSpanning.wordValue (unit q) []) :=
      .smul (⟨c, rfl⟩ : scalarImage q (coeff c)) (word_spans q [] 0 (Nat.le_refl _))
    simpa only [expressionDegree, mk_scalar, PBWSpanning.wordValue, Semiring.mul_one] using h
  | generator a =>
    have h := word_spans (K := K) q [a] 1 (Nat.le_refl _)
    simpa only [expressionDegree, unit, gen, PBWSpanning.wordValue, Semiring.mul_one] using h
  | add a b ha hb =>
    rw [mk_add]
    exact .add (ha.mono (Nat.le_max_left _ _)) (hb.mono (Nat.le_max_right _ _))
  | neg a ha =>
    rw [mk_neg]
    exact .neg ha
  | mul a b ha hb =>
    rw [mk_mul]
    exact PBWSpanning.ordered_span_mul (scalarImage_central q) ha hb
      (fun w h => word_spans q w _ h)

theorem exhaustive (q : Bool) (x : MatAlgebra K m n q) :
    ∃ d, PBWSpanning.InOrderedSpan (scalarImage q) (unit q) position rootParity d x := by
  refine Quot.inductionOn x ?_
  intro e
  exact ⟨expressionDegree e, expression_spans q e⟩

end MatrixPBWSpanning

#print axioms MatrixPBWSpanning.position_injective
#print axioms MatrixPBWSpanning.word_spans
#print axioms MatrixPBWSpanning.expression_spans
#print axioms MatrixPBWSpanning.exhaustive
