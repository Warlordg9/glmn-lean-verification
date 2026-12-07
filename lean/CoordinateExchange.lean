import ConcreteShiftMatrices

/-! Concrete interchange for the two matrix-difference copies, proved through
 the exact right-generator recurrence of their coefficient operators. -/
namespace CoordinateExchange
open Lean.Grind TensorPresentation EnvelopingParity ConcreteShiftMatrices
open EnvelopingDifferentials (delta delta_add delta_coeff delta_coeff_mul rootSign)
open QuantumDefect (signed)
open SuperTensorTrace (summation)

variable {K : Type} [CommRing K] {m n : Nat}
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
abbrev degree (i j : I m n) := xor (p i) (p j)
abbrev E (a : Root m n) : ConcreteShiftMatrices.U K m n := EnvelopingDifferentials.E a

private theorem delta_zero (i j : I m n) : delta (0 : ConcreteShiftMatrices.U K m n) i j=0 := delta_coeff 0 i j
private theorem delta_sub (x y : ConcreteShiftMatrices.U K m n) (i j : I m n) :
    delta (x-y) i j=delta x i j-delta y i j :=
  (QuantumDefect.Additive.mk (fun z => delta z i j) (fun u v => delta_add u v i j)).map_sub _ _
private theorem delta_neg (x : ConcreteShiftMatrices.U K m n) (i j : I m n) :
    delta (-x) i j= -delta x i j := by
  have h := delta_add (-x) x i j
  rw [Ring.neg_add_cancel,delta_zero] at h
  grind
private theorem delta_signed (bit : Bool) (x : ConcreteShiftMatrices.U K m n) (i j : I m n) :
    delta (signed bit x) i j=signed bit (delta x i j) := by
  cases bit <;> first | rfl | exact delta_neg x i j

/-- The entrywise tensor covariance, expressed directly on coefficients. -/
theorem delta_parity (x : ConcreteShiftMatrices.U K m n) (i j : I m n) :
    delta (parityAutomorphism x) i j = signed (degree i j) (parityAutomorphism (delta x i j)) := by
  have h := tensorParity_difference x
  have d := congrArg (fun y : Tensor K m n => y.entries i j) h
  exact d.symm

theorem delta_power (bit : Bool) (x : ConcreteShiftMatrices.U K m n) (i j : I m n) :
    delta (parityPower bit x) i j=signed (bit && degree i j) (parityPower bit (delta x i j)) := by
  cases bit with
  | false => rfl
  | true => exact delta_parity x i j

private theorem signed_sub {R : Type} [Ring R] (q : Bool) (x y : R) : signed q (x-y)=signed q x-signed q y := by
  cases q <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte] <;> grind
private theorem signed_add {R : Type} [Ring R] (q : Bool) (x y : R) : signed q (x+y)=signed q x+signed q y := by
  cases q <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte] <;> grind
private theorem signed_mul_right {R : Type} [Ring R] (q : Bool) (x y : R) : signed q (x*y)=signed q x*y := by
  cases q <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte,Ring.neg_mul]
private theorem signed_commute {R : Type} [Ring R] (q r : Bool) (x : R) :
    signed q (signed r x)=signed r (signed q x) := by
  rw [SuperTensorTrace.sign_composition,SuperTensorTrace.sign_composition,Bool.xor_comm]
private theorem power_sub (q : Bool) (x y : ConcreteShiftMatrices.U K m n) :
    parityPower q (x-y)=parityPower q x-parityPower q y := by
  cases q with
  | false => rfl
  | true => exact (QuantumDefect.Additive.mk _ parity_add).map_sub _ _
private theorem power_zero (q : Bool) : parityPower q (0 : ConcreteShiftMatrices.U K m n)=0 := by
  cases q <;> rfl
private theorem power_signed (q r : Bool) (x : ConcreteShiftMatrices.U K m n) :
    parityPower q (signed r x)=signed r (parityPower q x) := by
  cases q <;> cases r <;> first | rfl | exact parity_neg x

/-- The exact correction, including the first-order contraction in the recurrence. -/
def tail (b : Root m n) (i j : I m n) (x : ConcreteShiftMatrices.U K m n) : ConcreteShiftMatrices.U K m n :=
  if j=b.1 then signed (rootSign b) (parityPower (rootParity b) ((if i=b.2 then x else 0)-delta x i b.2)) else 0

theorem delta_append (b : Root m n) (i j : I m n) (x : ConcreteShiftMatrices.U K m n) :
    delta (x*E b) i j=delta x i j*E b+tail b i j x := by
  rw [EnvelopingDifferentials.delta_mul_gen]
  unfold tail
  by_cases a : j=b.1 <;> by_cases v : i=b.2
  · simp only [a,v,eq_self,and_self,ite_true,power_sub,signed_sub]; grind
  · simp only [a,v,eq_self,and_false,ite_true,ite_false,power_sub,signed_sub,power_zero,
      SuperTensorTrace.signed_zero]; grind
  · simp only [a,false_and,ite_false]; grind
  · simp only [a,false_and,ite_false]; grind

/-- Supercommutation of all raw matrix-difference coefficients at one input. -/
def ExchangeAt (x : ConcreteShiftMatrices.U K m n) : Prop :=
  ∀ i j u v : I m n, delta (delta x u v) i j=
    signed (degree i j && degree u v) (delta (delta x i j) u v)

private theorem tail_boolean {R : Type} [Ring R] (a v k l : Bool) (x y : R)
    (hit : Prop) [Decidable hit] (eq : hit → v=l) :
    signed ((xor k l) && a) ((if hit then x else 0)-signed (a && xor v l) y) =
      signed (a && xor v k) ((if hit then x else 0)-y) := by
  by_cases h : hit
  · have hl := eq h
    subst l
    cases a <;> cases v <;> cases k <;>
      simp only [h,QuantumDefect.signed,Bool.xor,Bool.false_eq_true,↓reduceIte,
        Bool.false_and,Bool.true_and] <;> grind
  · cases a <;> cases v <;> cases k <;> cases l <;>
      simp only [h,QuantumDefect.signed,Bool.xor,Bool.false_eq_true,↓reduceIte,
        Bool.false_and,Bool.true_and] <;> grind

/-- Two signs arise when a derivative crosses the tail term, and combine to
 the standard supercommutation sign. -/
theorem delta_tail (b : Root m n) (i j u v : I m n) (x : ConcreteShiftMatrices.U K m n)
    (exchange : ExchangeAt x) :
    delta (tail b u v x) i j=signed (degree i j && degree u v) (tail b u v (delta x i j)) := by
  unfold tail
  by_cases on : v=b.1
  · subst v
    simp only [ite_true,eq_self,delta_signed,delta_power,delta_sub,exchange i j u b.2]
    have choose : delta (if u=b.2 then x else 0) i j = (if u=b.2 then delta x i j else 0) := by
      by_cases h : u=b.2 <;> simp only [h,ite_true,ite_false,delta_zero]
    rw [choose]
    rw [← power_signed (rootParity b) (rootParity b && degree i j),
      signed_commute (degree i j && degree u b.1) (rootSign b),
      ← power_signed (rootParity b) (degree i j && degree u b.1)]
    apply congrArg (fun y => signed (rootSign b) (parityPower (rootParity b) y))
    exact tail_boolean (degree i j) (p u) (p b.1) (p b.2) (delta x i j)
      (delta (delta x i j) u b.2) (u=b.2) (congrArg p)
  · simp only [on,ite_false,delta_zero,SuperTensorTrace.signed_zero]

private theorem exchange_append (x : ConcreteShiftMatrices.U K m n) (hx : ExchangeAt x) (b : Root m n) :
    ExchangeAt (x*E b) := by
  intro i j u v
  rw [delta_append b u v,delta_append b i j,delta_add,delta_add,
    delta_append b i j,delta_append b u v,delta_tail b i j u v x hx,delta_tail b u v i j x hx,
    hx i j u v]
  rw [Bool.and_comm (degree u v) (degree i j)]
  simp only [signed_add,signed_mul_right,SuperTensorTrace.sign_involution]
  grind

private theorem exchange_scalar (a : K) : ExchangeAt (coeff (S := envelopingRelations m n) a) := by
  intro i j u v
  simp only [delta_coeff,delta_zero,SuperTensorTrace.signed_zero]

/-- Every word in the concrete enveloping algebra has interchanging coordinate differences. -/
theorem exchange_word (w : List (Root m n)) : ExchangeAt (EnvelopingDifferentials.wordValue (K := K) w) := by
  have reverse : ∀ w' : List (Root m n), ExchangeAt (EnvelopingDifferentials.wordValue (K := K) w'.reverse) := by
    intro w'
    induction w' with
    | nil => exact exchange_scalar 1
    | cons b ws ih =>
      rw [List.reverse_cons,EnvelopingDifferentials.wordValue_append_gen]
      exact exchange_append _ ih b
  simpa only [List.reverse_reverse] using reverse w.reverse

private theorem exchange_add (x y : ConcreteShiftMatrices.U K m n) (hx : ExchangeAt x) (hy : ExchangeAt y) :
    ExchangeAt (x+y) := by
  intro i j u v
  rw [delta_add,delta_add,delta_add,delta_add,hx i j u v,hy i j u v,signed_add]
private theorem exchange_neg (x : ConcreteShiftMatrices.U K m n) (hx : ExchangeAt x) : ExchangeAt (-x) := by
  intro i j u v
  rw [delta_neg,delta_neg,delta_neg,delta_neg,hx i j u v]
  cases (degree i j && degree u v) <;> rfl
private theorem exchange_scale (a : K) (x : ConcreteShiftMatrices.U K m n) (hx : ExchangeAt x) :
    ExchangeAt (coeff a*x) := by
  intro i j u v
  rw [delta_coeff_mul,delta_coeff_mul,delta_coeff_mul,delta_coeff_mul,hx i j u v]
  cases (degree i j && degree u v) <;>
    simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte,Ring.mul_neg]

section Field

variable {F : Type} [Field F]

private theorem exchange_stage {d : Nat} {x : ConcreteShiftMatrices.U F m n}
    (hx : EnvelopingDifferentials.Stage F m n d x) : ExchangeAt x := by
  induction hx with
  | zero => exact exchange_scalar 0
  | word w _ _ => exact exchange_word w
  | add _ _ h₁ h₂ => exact exchange_add _ _ h₁ h₂
  | neg _ ih => exact exchange_neg _ ih
  | smul hc _ ih =>
    obtain ⟨a,rfl⟩ := hc
    exact exchange_scale a _ ih

variable [IsCharP F 0] in
/-- The actual two copies of the coordinate differences supercommute on
all elements of the given enveloping presentation. -/
theorem exchange_all (x : ConcreteShiftMatrices.U F m n) : ExchangeAt x := by
  have h : ∃ d, EnvelopingDifferentials.Stage F m n d x := MatrixPBWSpanning.exhaustive true x
  obtain ⟨d,hx⟩ := h
  exact exchange_stage hx

private theorem diag_sign (i : I m n) : rootSign (i,i)=false := by
  change (p i && !p i)=false
  cases p i <;> rfl

/-- Express `Dμ` using raw diagonal entries. The dual sign is zero on the diagonal. -/
theorem directional_raw (mu : I m n → F) (x : ConcreteShiftMatrices.U F m n) :
    QuadraticShiftSymbols.directional mu x = summation (List.finRange (m+n))
      (fun i => coeff (signed (p i) (mu i))*delta x i i) := by
  unfold QuadraticShiftSymbols.directional EnvelopingDifferentials.coordinate summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [diag_sign]
  rfl

private theorem delta_sum (ls : List (I m n)) (f : I m n → ConcreteShiftMatrices.U F m n) (i j : I m n) :
    delta (summation ls f) i j=summation ls (fun k => delta (f k) i j) := by
  induction ls with
  | nil => exact delta_zero i j
  | cons k ls ih =>
    change delta (f k+summation ls f) i j=delta (f k) i j+summation ls (fun a => delta (f a) i j)
    rw [delta_add,ih]

private theorem parity_sum (ls : List (I m n)) (f : I m n → ConcreteShiftMatrices.U F m n) :
    parityAutomorphism (summation ls f)=summation ls (fun k => parityAutomorphism (f k)) := by
  induction ls with
  | nil => rfl
  | cons k ls ih =>
    change parityAutomorphism (f k+summation ls f)=parityAutomorphism (f k)+summation ls (fun a => parityAutomorphism (f a))
    rw [parity_add,ih]

variable [IsCharP F 0] in
/-- Taking the weighted derivative commutes with each actual matrix-difference coefficient. -/
theorem directional_delta (mu : I m n → F) (x : ConcreteShiftMatrices.U F m n) (i j : I m n) :
    QuadraticShiftSymbols.directional mu (delta x i j)=delta (QuadraticShiftSymbols.directional mu x) i j := by
  rw [directional_raw,directional_raw,delta_sum]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [delta_coeff_mul,exchange_all x i j k k]
  have q : degree k k=false := Bool.xor_self _
  simp only [q,Bool.and_false,QuantumDefect.signed,Bool.false_eq_true,↓reduceIte]

/-- Weighted differentiation preserves the parity eigenspaces. -/
theorem directional_parity (mu : I m n → F) (x : ConcreteShiftMatrices.U F m n) :
    QuadraticShiftSymbols.directional mu (parityAutomorphism x)=
      parityAutomorphism (QuadraticShiftSymbols.directional mu x) := by
  rw [directional_raw,directional_raw,parity_sum]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [parity_mul,parity_coeff,delta_parity]
  have q : degree k k=false := Bool.xor_self _
  rw [q]
  rfl

end Field

end CoordinateExchange

#print axioms CoordinateExchange.delta_parity
#print axioms CoordinateExchange.delta_tail
#print axioms CoordinateExchange.exchange_word
#print axioms CoordinateExchange.exchange_all
#print axioms CoordinateExchange.directional_delta
#print axioms CoordinateExchange.directional_parity
