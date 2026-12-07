import CurrentSeriesOperators
import SugawaraLeadingSymbol

/-! Bilateral coefficient sequences for the one-point differential
operator. The existing series-operator ring is reused by an exact
reindexing. Ordinary power series extend by zero in negative degree. -/
namespace LaurentCurrentOperators

open Lean.Grind TensorPresentation CurrentSeriesOperators
attribute [local instance] Semiring.natCast Ring.intCast

variable {K I : Type} [CommRing K] {P : Presentation K I}
local notation "𝒱" => Algebra P
local notation "𝒪" => Operator P
local notation "𝒮" => Series P

private def encode : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private def decode (n : Nat) : Int :=
  if n%2=0 then Int.ofNat (n/2) else Int.negSucc (n/2)

@[simp] private theorem decode_encode (d : Int) : decode (encode d)=d := by
  cases d with
  | ofNat n =>
    have h : (2*n)%2=0 := by omega
    have e : (2*n)/2=n := by omega
    simp [encode,decode,h,e]
  | negSucc n =>
    have e : (2*n+1)/2=n := by omega
    simp [encode,decode,e]

@[simp] private theorem encode_decode (q : Nat) : encode (decode q)=q := by
  unfold decode
  by_cases h : q%2=0
  · simp only [h,ite_true,encode]
    omega
  · simp only [h,ite_false,encode]
    omega

/-- Operator multiplying a Laurent sequence by a signed integral
monomial with left coefficient. -/
def monomial (r : Int) (a : 𝒱) : 𝒪 where
  apply f q := a*f (encode (decode q-r))
  zero q := Semiring.mul_zero _
  add f g q := Semiring.left_distrib _ _ _
  scale c f q := by
    change a*(coeff c*f (encode (decode q-r)))=
      coeff c*(a*f (encode (decode q-r)))
    rw [← Semiring.mul_assoc,← coeff_central,Semiring.mul_assoc]

/-- The derivative (-\partial_z=w^2\partial_w) in bilateral coordinates. -/
def translation : 𝒪 where
  apply f q := coeff (Int.cast (R := K) (decode q-1))*f (encode (decode q-1))
  zero q := Semiring.mul_zero _
  add f g q := Semiring.left_distrib _ _ _
  scale c f q := by
    rw [← Semiring.mul_assoc,coeff_central P,Semiring.mul_assoc]

theorem constant_eq (a : 𝒱) : monomial 0 a=CurrentSeriesOperators.constant a := by
  apply Operator.ext
  intro f q
  change a*f (encode (decode q-0))=a*f q
  rw [Int.sub_zero,encode_decode]

theorem monomial_add (r : Int) (a b : 𝒱) : monomial r (a+b)=monomial r a+monomial r b := by
  apply Operator.ext
  intro f q
  exact Semiring.right_distrib _ _ _

theorem monomial_neg (r : Int) (a : 𝒱) : monomial r (-a)= -monomial r a := by
  apply Operator.ext
  intro f q
  exact Ring.neg_mul _ _

theorem monomial_zero (r : Int) : monomial r (0 : 𝒱)=0 := by
  apply Operator.ext
  intro f q
  change (0:𝒱)*f _=(0:𝒱)*f _
  simp only [Semiring.zero_mul]

theorem monomial_mul (r s : Int) (a b : 𝒱) : monomial r a*monomial s b=monomial (r+s) (a*b) := by
  apply Operator.ext
  intro f q
  change a*(b*f (encode (decode (encode (decode q-r))-s)))=(a*b)*f (encode (decode q-(r+s)))
  rw [decode_encode,Semiring.mul_assoc]
  have h : decode q-r-s=decode q-(r+s) := by omega
  rw [h]

theorem translation_monomial (r : Int) (a : 𝒱) :
    translation*monomial r a-monomial r a*translation=monomial (r+1) (coeff (Int.cast (R := K) r)*a) := by
  apply Operator.ext
  intro f q
  change coeff (Int.cast (R := K) (decode q-1))*(a*f (encode (decode (encode (decode q-1))-r))) -
      a*(coeff (Int.cast (R := K) (decode (encode (decode q-r))-1))*f (encode (decode (encode (decode q-r))-1))) =
      (coeff (Int.cast (R := K) r)*a)*f (encode (decode q-(r+1)))
  simp only [decode_encode]
  have sa : decode q-1-r=decode q-(r+1) := by omega
  have sb : decode q-r-1=decode q-(r+1) := by omega
  rw [sa,sb,← Semiring.mul_assoc a,← coeff_central P (Int.cast (R := K) (decode q-(r+1))),Semiring.mul_assoc,
    Semiring.mul_assoc]
  have h : Int.cast (R := K) (decode q-1)-Int.cast (R := K) (decode q-(r+1))=Int.cast (R := K) r := by
    rw [← Ring.intCast_sub,show decode q-1-(decode q-(r+1))=r by omega]
  have move (x y : K) (v : 𝒱) :
      coeff x*v-coeff y*v=coeff (x-y)*v := by
    simp only [AddCommGroup.sub_eq_add_neg,coeff_add,coeff_neg,Semiring.right_distrib,Ring.neg_mul]
  rw [move,h]

/-- Restricting the Laurent coefficients to nonnegative exponents. -/
def restrict (f : 𝒮) : Nat → 𝒱 := fun q => f (encode (Int.ofNat q))

/-- The zero-extension of a genuine power series. -/
def extend (f : Nat → 𝒱) : 𝒮 :=
  fun q => if 0≤decode q then f (decode q).toNat else 0

@[simp] theorem restrict_extend (f : 𝒮) (q : Nat) : restrict (extend f) q=f q := by
  unfold restrict extend
  rw [decode_encode]
  simp

def Agrees (laurent ordinary : 𝒪) : Prop :=
  ∀ f, laurent.apply (extend f)=extend (ordinary.apply f)

theorem agrees_add {A B C D : 𝒪} (h : Agrees A C) (h' : Agrees B D) :
    Agrees (A+B) (C+D) := by
  intro f
  funext q
  simp only [apply_add,congrFun (h f),congrFun (h' f),extend]
  by_cases hp : 0≤decode q <;> simp [hp,AddCommMonoid.zero_add]

theorem agrees_neg {A B : 𝒪} (h : Agrees A B) : Agrees (-A) (-B) := by
  intro f
  funext q
  simp only [apply_neg,congrFun (h f),extend]
  by_cases hp : 0≤decode q <;> simp [hp,AddCommGroup.neg_zero]

theorem agrees_mul {A B C D : 𝒪} (h : Agrees A C) (h' : Agrees B D) :
    Agrees (A*B) (C*D) := by
  intro f
  change A.apply (B.apply (extend f))=extend (C.apply (D.apply f))
  rw [h',h]

theorem agrees_monomial (r : Nat) (a : 𝒱) :
    Agrees (monomial ((r : Int)) a) (CurrentSeriesOperators.monomial r a) := by
  intro f
  funext q
  change a*(if 0≤decode (encode (decode q-(r : Int))) then f (decode (encode (decode q-(r : Int)))).toNat else 0)=
    if 0≤decode q then (if r≤(decode q).toNat then a*f ((decode q).toNat-r) else 0) else 0
  rw [decode_encode]
  by_cases h : 0≤decode q
  · have eq : r≤(decode q).toNat ↔ 0≤decode q-(r : Int) := by omega
    by_cases hr : r≤(decode q).toNat
    · have hq : (decode q-(r : Int)).toNat=(decode q).toNat-r := by omega
      simp only [h,hr,eq.mp hr,ite_true,hq]
    · have hn : ¬ (0≤decode q-(r : Int)) := fun hn => hr (eq.mpr hn)
      simp only [h,hr,hn,ite_true,ite_false,Semiring.mul_zero]
  · have hn : ¬ (0≤decode q-(r : Int)) := by omega
    simp only [h,hn,ite_false,Semiring.mul_zero]

theorem agrees_translation :
    Agrees (translation (P := P)) CurrentSeriesOperators.translation := by
  intro f
  funext q
  change coeff (Int.cast (R := K) (decode q-1))*
    (if 0≤decode (encode (decode q-1)) then f (decode (encode (decode q-1))).toNat else 0)=
    if 0≤decode q then coeff (Nat.cast (R := K) ((decode q).toNat-1))*
      f ((decode q).toNat-1) else 0
  rw [decode_encode]
  by_cases h : 0≤decode q
  · by_cases hpos : 1≤decode q
    · have hn : 0≤decode q-1 := by omega
      have hq : (decode q-1).toNat=(decode q).toNat-1 := by omega
      have cast : Int.cast (R := K) (decode q-1)=Nat.cast (R := K) ((decode q).toNat-1) := by
        have he : decode q-1=(((decode q).toNat-1 : Nat) : Int) := by omega
        rw [he,Ring.intCast_natCast]
      simp only [h,hn,ite_true,hq,cast]
    · have hn : ¬ (0≤decode q-1) := by omega
      have hz : (decode q).toNat-1=0 := by omega
      simp only [h,hn,ite_true,ite_false,hz,Semiring.natCast_zero,coeff_zero,
        Semiring.mul_zero,Semiring.zero_mul]
  · have hn : ¬ (0≤decode q-1) := by omega
    simp only [h,hn,ite_false,Semiring.mul_zero]

theorem agrees_vacuum {A B : 𝒪} (h : Agrees A B) (q : Nat) :
    restrict (A.apply (extend CurrentSeriesOperators.vacuum)) q=
      B.apply CurrentSeriesOperators.vacuum q := by
  rw [h,restrict_extend]

section EvaluatedMatrix

open MatrixSuperalgebra (Matrix mAdd mMul)
open BerezinianReduction (diagonal)
open SugawaraLeadingSymbol (Index matrixPower)
variable {F : Type} [Field F] {m n : Nat}
local notation "𝒪f" => Operator (envelopingRelations (K := F) m n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

def operatorMatrix (mu : Index m n → F) : Matrix m n 𝒪f :=
  mAdd (diagonal fun i => constant (coeff (mu i))+translation)
    (fun i j => monomial 1 (PBWSupercommutator.signed (p j) (gen (i,j))))

def traceOperator (mu : Index m n → F) (k : Nat) : 𝒪f :=
  ((List.finRange (m+n)).map (fun i =>
    PBWSupercommutator.signed (p i) (matrixPower (operatorMatrix mu) k i i))).sum

private theorem agrees_zero : Agrees (0 : 𝒪f) 0 := by
  have h := agrees_monomial (P := envelopingRelations (K := F) m n) 0 0
  change Agrees (monomial 0 0) (CurrentSeriesOperators.monomial 0 0) at h
  rw [monomial_zero,CurrentSeriesOperators.monomial_zero] at h
  exact h
private theorem agrees_one : Agrees (1 : 𝒪f) 1 := by
  have h := agrees_monomial (P := envelopingRelations (K := F) m n) 0 1
  change Agrees (monomial 0 1) 1 at h
  rw [constant_eq] at h
  exact h

theorem agrees_entry (mu : Index m n → F) (i j : Index m n) :
    Agrees (operatorMatrix mu i j)
      (SugawaraLeadingSymbol.operatorMatrix mu CurrentSeriesOperators.translation i j) := by
  unfold operatorMatrix SugawaraLeadingSymbol.operatorMatrix mAdd diagonal
  apply agrees_add
  · by_cases h : i=j
    · simp only [h,ite_true]
      have hconst := agrees_monomial (P := envelopingRelations (K := F) m n) 0 (coeff (mu j))
      change Agrees (monomial 0 (coeff (mu j))) (constant (coeff (mu j))) at hconst
      rw [constant_eq] at hconst
      exact agrees_add hconst agrees_translation
    · simp only [h,ite_false]
      exact agrees_zero
  · exact agrees_monomial 1 _

private theorem agrees_sum {J : Type} (ls : List J) (f g : J → 𝒪f)
    (h : ∀ j ∈ ls, Agrees (f j) (g j)) : Agrees (ls.map f).sum (ls.map g).sum := by
  induction ls with
  | nil => exact agrees_zero
  | cons j ls ih =>
    exact agrees_add (h j (by simp)) (ih (fun l hl => h l (List.mem_cons_of_mem _ hl)))

theorem agrees_power (mu : Index m n → F) (k : Nat) (i j : Index m n) :
    Agrees (matrixPower (operatorMatrix mu) k i j)
      (matrixPower (SugawaraLeadingSymbol.operatorMatrix mu CurrentSeriesOperators.translation) k i j) := by
  induction k generalizing i j with
  | zero =>
    change Agrees (if i=j then 1 else 0) (if i=j then 1 else 0)
    by_cases h : i=j
    · simp only [h,ite_true]
      exact agrees_one
    · simp only [h,ite_false]
      exact agrees_zero
  | succ k ih =>
    unfold matrixPower mMul
    exact agrees_sum _ _ _ (fun j _ => agrees_mul (agrees_entry mu i j) (ih j _))

private theorem agrees_signed (b : Bool) {A B : 𝒪f} (h : Agrees A B) :
    Agrees (PBWSupercommutator.signed b A) (PBWSupercommutator.signed b B) := by
  cases b
  · exact h
  · exact agrees_neg h

theorem agrees_trace (mu : Index m n → F) (k : Nat) :
    Agrees (traceOperator mu k)
      (((List.finRange (m+n)).map (fun i => PBWSupercommutator.signed (p i)
        (matrixPower (SugawaraLeadingSymbol.operatorMatrix mu CurrentSeriesOperators.translation) k i i))).sum) := by
  apply agrees_sum
  intro i _
  exact agrees_signed (p i) (agrees_power mu k i i)

theorem trace_coefficient (mu : Index m n → F) (k d : Nat) :
    restrict ((traceOperator mu k).apply (extend CurrentSeriesOperators.vacuum)) d=
      SugawaraLeadingSymbol.quantumTraceCoefficient mu k d := by
  rw [agrees_vacuum (agrees_trace mu k)]
  unfold SugawaraLeadingSymbol.quantumTraceCoefficient SugawaraLeadingSymbol.quantumCoefficient
    SugawaraLeadingSymbol.matrixCoefficient CurrentSeriesOperators.noDerivative
  generalize List.finRange (m+n)=ls
  induction ls with
  | nil =>
    change (0 : Enveloping F m n)*_ = 0
    exact Semiring.zero_mul _
  | cons i ls ih =>
    simp only [List.map_cons,List.sum_cons,CurrentSeriesOperators.apply_add]
    rw [ih]
    congr 1
    let A : 𝒪f := matrixPower (SugawaraLeadingSymbol.operatorMatrix mu CurrentSeriesOperators.translation) k i i
    change (PBWSupercommutator.signed (p i) A).apply vacuum d =
      PBWSupercommutator.signed (p i) (A.apply vacuum d)
    cases p i <;> rfl

end EvaluatedMatrix

end LaurentCurrentOperators

#print axioms LaurentCurrentOperators.translation_monomial
#print axioms LaurentCurrentOperators.agrees_translation

#print axioms LaurentCurrentOperators.trace_coefficient
