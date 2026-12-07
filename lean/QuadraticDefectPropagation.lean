import CoordinateExchange
import QuadraticDefectSeed

/-! Concrete propagation of the weighted defect. The double-copy trace
cancellation is proved in its two nonzero numerical matrix entries. -/
namespace QuadraticDefectPropagation

open Lean.Grind TensorPresentation EnvelopingParity ConcreteShiftMatrices
open QuadraticDefectSeed (E Tr numeric diff_generator)
open QuadraticShiftSymbols (directional T offDiagonal)
open QuantumDefect (diff signed bracket dualParity)
open SuperTensorTrace (summation diagonalEmbedding)

variable {K : Type} [Field K] {m n : Nat}
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev deg (i j : I m n) := xor (p i) (p j)
private abbrev c (a : K) : ConcreteShiftMatrices.U K m n := coeff a
private def w (mu : I m n → K) (i j : I m n) : K := signed (p i) (mu j)
private def y (i j : I m n) : K := signed (dualParity (p i) (p j)) 1

private theorem coeff_signed (a : K) (z : Bool) :
    c (m := m) (n := n) (signed z a)=signed z (c a) := by cases z <;> first | rfl | exact coeff_neg _ a
private theorem signed_mul_left {R : Type} [Ring R] (q : Bool) (x z : R) : signed q (x*z)=signed q x*z := by
  cases q <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte,Ring.neg_mul]
private theorem signed_mul_right {R : Type} [Ring R] (q : Bool) (x z : R) : signed q (x*z)=x*signed q z := by
  cases q <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte,Ring.mul_neg]
private theorem signed_mulOne {R : Type} [Ring R] (q : Bool) (x : R) : signed q x=signed q (1:R)*x := by
  rw [← signed_mul_left,Semiring.one_mul]
private theorem signComm {R : Type} [Ring R] (q r : Bool) (x : R) : signed q (signed r x)=signed r (signed q x) := by
  rw [SuperTensorTrace.sign_composition,SuperTensorTrace.sign_composition,Bool.xor_comm]
private theorem parityPower_mul (q : Bool) (x y : ConcreteShiftMatrices.U K m n) :
    parityPower q (x*y)=parityPower q x*parityPower q y := by cases q <;> first | rfl | exact parity_mul x y
private theorem power_eigen (q r : Bool) (x : ConcreteShiftMatrices.U K m n)
    (eig : parityAutomorphism x=signed r x) : parityPower q x=signed (q && r) x := by
  cases q <;> first | rfl | exact eig

private theorem tr_add (mu : I m n → K) (x z : Tensor K m n) : Tr mu (x+z)=Tr mu x+Tr mu z :=
  (partialTrace mu).additive.map_add x z
private theorem tr_sub (mu : I m n → K) (x z : Tensor K m n) : Tr mu (x-z)=Tr mu x-Tr mu z :=
  (partialTrace mu).additive.map_sub x z
private theorem tr_left (mu : I m n → K) (a : ConcreteShiftMatrices.U K m n) (x : Tensor K m n) :
    Tr mu (embedding.apply a*x)=a*Tr mu x := (partialTrace mu).map_left a x
private theorem tr_right (mu : I m n → K) (x : Tensor K m n) (a : ConcreteShiftMatrices.U K m n) :
    Tr mu (x*embedding.apply a)=Tr mu x*a := (partialTrace mu).map_right x a
private theorem tr_signed (mu : I m n → K) (b : Bool) (x : Tensor K m n) :
    Tr mu (signed b x)=signed b (Tr mu x) := by
  cases b
  · rfl
  · have h := (partialTrace mu).additive.map_sub (0 : Tensor K m n) x
    rw [(partialTrace mu).additive.map_zero] at h
    change Tr mu (-x) = -(Tr mu x)
    have eq {R : Type} [Ring R] (a : R) : 0-a = -a := by grind
    simpa only [eq] using h

private theorem sumZero (ls : List (I m n)) : summation ls (fun _ => (0 : ConcreteShiftMatrices.U K m n))=0 := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    change 0+summation ls (fun _ => (0 : ConcreteShiftMatrices.U K m n))=0
    rw [ih,AddCommMonoid.zero_add]
private theorem sumPoint (ls : List (I m n)) (i : I m n) (x : ConcreteShiftMatrices.U K m n)
    (unique : ls.Nodup) (inList : i ∈ ls) : summation ls (fun j => if j=i then x else 0)=x := by
  induction ls with
  | nil => simp at inList
  | cons j ls ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp unique
    by_cases h : j=i
    · subst j
      have hz : summation ls (fun j => if j=i then x else 0)=0 := by
        unfold summation
        rw [List.map_congr_left (g := fun _ => 0)]
        · exact sumZero _
        · intro j hj
          have ne : j ≠ i := fun e => hn (e ▸ hj)
          simp only [ne,ite_false]
      change (if i=i then x else 0)+summation ls (fun j => if j=i then x else 0)=x
      simp only [ite_true,hz,Semiring.add_zero]
    · have htail : i ∈ ls := by simpa [List.mem_cons,Ne.symm h] using inList
      change (if j=i then x else 0)+summation ls (fun j => if j=i then x else 0)=x
      simp only [h,ite_false,AddCommMonoid.zero_add,ih hu htail]

private theorem numeric_degree (i j : I m n) : HasDegree (deg i j) (numeric (K := K) i j).entries := by
  intro r s
  by_cases h : i=r ∧ j=s
  · obtain ⟨rfl,rfl⟩ := h
    have one : parityAutomorphism (1 : ConcreteShiftMatrices.U K m n)=1 := rfl
    simp only [numeric,MatrixSuperalgebra.matrixUnit,eq_self,and_self,one,
      SuperTensorTrace.coefficientParity,Bool.xor_self,QuantumDefect.signed,Bool.false_eq_true,↓reduceIte]
  · have zero : parityAutomorphism (0 : ConcreteShiftMatrices.U K m n)=0 := rfl
    simp only [numeric,MatrixSuperalgebra.matrixUnit,h,ite_false,zero,SuperTensorTrace.signed_zero]

private theorem tensor_numeric_mul (i j : I m n) : numeric (K := K) j i * numeric i j=numeric j j := by
  ext r s
  rw [entry_mul,arbitraryProduct_homogeneous _ _ _ (numeric_degree j i)]
  change SuperTensorTrace.tensorProduct (deg j i) (MatrixSuperalgebra.matrixUnit j i)
      (MatrixSuperalgebra.matrixUnit i j) r s=MatrixSuperalgebra.matrixUnit j j r s
  rw [SuperTensorTrace.tensor_left_unit]
  by_cases h : r=j <;> simp [MatrixSuperalgebra.matrixUnit,h,eq_comm (a := j) (b := r)]

private theorem numeric_right_entries (x : Tensor K m n) (i j a b : I m n) :
    (x*numeric i j).entries a b=if b=j then parityPower (deg i j) (x.entries a i) else 0 := by
  by_cases h : b=j
  · subst b
    rw [ite_eq_left rfl,entry_mul,arbitraryProduct,← sumPoint (List.finRange (m+n)) i
      (parityPower (deg i j) (x.entries a i)) (List.nodup_finRange _) (List.mem_finRange i)]
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    by_cases ht : t=i
    · subst t
      simp only [numeric,MatrixSuperalgebra.matrixUnit,eq_self,and_self,ite_true,Semiring.mul_one]
    · simp [numeric,MatrixSuperalgebra.matrixUnit,ht,Ne.symm ht,Semiring.mul_zero]
  · rw [ite_eq_right h,entry_mul,arbitraryProduct,← sumZero (List.finRange (m+n))]
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    simp [numeric,MatrixSuperalgebra.matrixUnit,Ne.symm h,Semiring.mul_zero]

private theorem tr_unit_left (mu : I m n → K) (i j : I m n) (x : Tensor K m n) :
    Tr mu (numeric i j*x)=c (w mu i i)*x.entries j i := by
  change SuperTensorTrace.weightedTrace _ (arbitraryProduct (numeric i j).entries x.entries)=_
  rw [arbitraryProduct_homogeneous _ _ _ (numeric_degree i j)]
  have h := SuperTensorTrace.trace_left_unit (fun t => c (mu t)) i j x.entries
  change _ = _ at h
  rw [signed_mul_left,← coeff_signed] at h
  exact h

private theorem tr_unit_right (mu : I m n → K) (i j : I m n) (x : Tensor K m n) :
    Tr mu (x*numeric i j)=c (w mu j j)*parityPower (deg i j) (x.entries j i) := by
  unfold Tr partialTrace SuperTensorTrace.weightedTrace
  rw [← sumPoint (List.finRange (m+n)) j (c (w mu j j)*parityPower (deg i j) (x.entries j i))
    (List.nodup_finRange _) (List.mem_finRange j)]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [numeric_right_entries]
  by_cases h : t=j
  · subst t
    simp only [ite_true,eq_self,w,signed_mul_left,coeff_signed]
  · simp only [h,ite_false,Semiring.mul_zero,SuperTensorTrace.signed_zero]

private theorem tr_mu_diff (mu : I m n → K) (a : ConcreteShiftMatrices.U K m n) :
    Tr mu (diff embedding shifted a)=directional mu a := directional_matches mu a

private theorem diff_E (i j : I m n) : diff embedding shifted (E (K := K) i j)=embedding.apply (c (y i j))*numeric j i := by
  rw [diff_generator]
  ext a b
  change (signed (dualParity (p i) (p j)) (numeric j i)).entries a b =
    arbitraryProduct (diagonalEmbedding (c (y i j))) (numeric j i).entries a b
  rw [left_diag]
  have fix (bit : Bool) : parityPower bit (c (m := m) (n := n) (y (K := K) i j))=c (y i j) := by cases bit <;> rfl
  rw [fix]
  have sig (q : Bool) : (QuantumDefect.signed q (numeric (K := K) j i)).entries a b =
      QuantumDefect.signed q ((numeric (K := K) j i).entries a b) := by cases q <;> rfl
  rw [sig,y,coeff_signed]
  have one : c (1 : K) = (1:ConcreteShiftMatrices.U K m n) := rfl
  rw [one,← signed_mul_left,Semiring.one_mul]

private theorem D_product (mu : I m n → K) (a b : ConcreteShiftMatrices.U K m n) :
    directional mu (a*b)=directional mu a*b+a*directional mu b-
      Tr mu (diff embedding shifted a*diff embedding shifted b) := by
  rw [← tr_mu_diff,QuantumDefect.diff_mul,tr_sub,tr_add,tr_right,tr_left,tr_mu_diff,tr_mu_diff]

private theorem D_off (mu : I m n → K) (i j : I m n) (h : i≠j) : directional mu (E i j)=0 := by
  rw [← tr_mu_diff,diff_E,tr_left]
  rw [← Semiring.mul_one (numeric (K := K) j i),tr_unit_left]
  change c (y i j)*(c (w mu j j)*diagonalEmbedding (c 1) i j)=0
  simp only [diagonalEmbedding,h,ite_false,Semiring.mul_zero]

private theorem D_left (mu : I m n → K) (i j : I m n) (h : i≠j) (x : ConcreteShiftMatrices.U K m n) :
    directional mu (E i j*x)=E i j*directional mu x-
      c (y i j*w mu j j)*EnvelopingDifferentials.delta x i j := by
  rw [D_product,D_off mu i j h,Semiring.zero_mul,AddCommMonoid.zero_add,diff_E,Semiring.mul_assoc,tr_left,tr_unit_left]
  change E i j*directional mu x-c (y i j)*(c (w mu j j)*EnvelopingDifferentials.delta x i j)=_
  rw [← Semiring.mul_assoc,← coeff_mul]

private theorem D_right (mu : I m n → K) (i j : I m n) (h : i≠j) (x : ConcreteShiftMatrices.U K m n)
    (eig : parityAutomorphism x=signed (deg i j) x) :
    directional mu (x*E i j)=directional mu x*E i j-
      c (y i j*w mu i i)*EnvelopingDifferentials.delta x i j := by
  rw [D_product,D_off mu i j h,Semiring.mul_zero,Semiring.add_zero,diff_E]
  have ccomm : diff embedding shifted x*embedding.apply (c (y i j)) =
      embedding.apply (c (y i j))*diff embedding shifted x := by
    symm
    apply embedded_even_central
    · exact parity_coeff _
    · exact fun a => coeff_central _ _ a
  rw [← Semiring.mul_assoc,ccomm,Semiring.mul_assoc,tr_left,tr_unit_right]
  have parityQ : parityAutomorphism (EnvelopingDifferentials.delta x i j)=EnvelopingDifferentials.delta x i j := by
    have eq := CoordinateExchange.delta_parity x i j
    rw [eig] at eq
    have sign_map (a : Bool) : EnvelopingDifferentials.delta (signed a x) i j =
        signed a (EnvelopingDifferentials.delta x i j) := by
      cases a with
      | false => rfl
      | true =>
        have this₀ := EnvelopingDifferentials.delta_add (-x) x i j
        have z : EnvelopingDifferentials.delta (0 : ConcreteShiftMatrices.U K m n) i j=0 :=
          EnvelopingDifferentials.delta_coeff 0 i j
        rw [Ring.neg_add_cancel,z] at this₀
        change EnvelopingDifferentials.delta (-x) i j = -EnvelopingDifferentials.delta x i j
        grind
    rw [sign_map] at eq
    have result := congrArg (QuantumDefect.signed (deg i j)) eq
    simpa only [SuperTensorTrace.sign_involution] using result.symm
  have pwr : parityPower (deg j i) (EnvelopingDifferentials.delta x i j)=EnvelopingDifferentials.delta x i j := by
    by_cases hd : deg j i
    · simpa only [parityPower,hd,ite_true] using parityQ
    · simp only [parityPower,hd,Bool.false_eq_true,↓reduceIte]
  change directional mu x*E i j-
    c (y i j)*(c (w mu i i)*parityPower (deg j i) (EnvelopingDifferentials.delta x i j))=_
  rw [pwr,← Semiring.mul_assoc,← coeff_mul]

private theorem trBracket_add (mu : I m n → K) (A B F : Tensor K m n) :
    Tr mu (bracket (A+B) F)=Tr mu (bracket A F)+Tr mu (bracket B F) := by
  unfold QuantumDefect.bracket
  simp only [Semiring.left_distrib,Semiring.right_distrib]
  have fact {R : Type} [Ring R] (a b c d : R) : a+b-(c+d)=(a-c)+(b-d) := by grind
  rw [fact,tr_add]

private theorem trBracket_sub (mu : I m n → K) (A B F : Tensor K m n) :
    Tr mu (bracket (A-B) F)=Tr mu (bracket A F)-Tr mu (bracket B F) := by
  unfold QuantumDefect.bracket
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.neg_mul,Ring.mul_neg]
  have fact {R : Type} [Ring R] (a b c d : R) : a+-b+ -(c+-d)=(a+-c)+ -(b+-d) := by grind
  rw [fact]
  exact tr_sub mu _ _

private theorem trBracket_sign (mu : I m n → K) (q : Bool) (A F : Tensor K m n) :
    Tr mu (bracket (signed q A) F)=signed q (Tr mu (bracket A F)) := by
  have h : bracket (signed q A) F=signed q (bracket A F) := by
    cases q <;> simp only [QuantumDefect.bracket,QuantumDefect.signed,Bool.false_eq_true,↓reduceIte,
      Ring.neg_mul,Ring.mul_neg] <;> grind
  rw [h,tr_signed]

private theorem swap_weight (mu : I m n → K) (i j k : I m n) (x : ConcreteShiftMatrices.U K m n) :
    c (w mu j k)*signed (deg i j) x=c (w mu i k)*x := by
  rw [← signed_mul_right,signed_mul_left,← coeff_signed]
  unfold w
  rw [SuperTensorTrace.sign_composition]
  have b (a q : Bool) : (xor (xor a q) q)=a := by cases a <;> cases q <;> rfl
  rw [b]

private theorem trace_left_pair (mu : I m n → K) (i j : I m n) (F : Tensor K m n)
    (he : HasDegree false F.entries) :
    Tr mu (bracket (numeric j i*embedding.apply (E j i)) F) =
      c (w mu i j)*(E j i*F.entries i j)-c (w mu j i)*(F.entries i j*E j i) := by
  unfold QuantumDefect.bracket
  rw [tr_sub,Semiring.mul_assoc,← Semiring.mul_assoc F,tr_unit_left,tr_right,tr_unit_right]
  change c (w mu j j)*arbitraryProduct (diagonalEmbedding (E j i)) F.entries i j -
      c (w mu i i)*parityPower (deg j i) (F.entries i j)*E j i = _
  rw [left_diag]
  have pF : parityAutomorphism (F.entries i j)=signed (deg i j) (F.entries i j) := by
    simpa only [SuperTensorTrace.coefficientParity,Bool.false_xor] using he i j
  have swap : deg i j=deg j i := Bool.xor_comm _ _
  have pE : parityAutomorphism (E (K := K) j i)=signed (deg i j) (E j i) := by
    rw [swap]
    exact parity_gen (j,i)
  have powE : parityPower (deg i j) (E (K := K) j i)=signed (deg i j) (E j i) := by
    simpa only [Bool.and_self] using power_eigen (deg i j) _ _ pE
  have powF : parityPower (deg j i) (F.entries i j)=signed (deg j i) (F.entries i j) := by
    rw [← swap]
    simpa only [Bool.and_self] using power_eigen (deg i j) _ _ pF
  change c (w mu j j)*(parityPower (deg i j) (E j i)*F.entries i j)-
      c (w mu i i)*parityPower (deg j i) (F.entries i j)*E j i=_
  rw [powE,powF,← Semiring.mul_assoc (c (w mu j j)),swap_weight mu i j j,
    swap_weight mu j i i,Semiring.mul_assoc,Semiring.mul_assoc]

private theorem trace_right_pair (mu : I m n → K) (i j : I m n) (F : Tensor K m n)
    (he : HasDegree false F.entries) :
    Tr mu (bracket (embedding.apply (E i j)*numeric i j) F) =
      c (w mu i i)*(E i j*F.entries j i)-c (w mu j j)*(F.entries j i*E i j) := by
  unfold QuantumDefect.bracket
  rw [tr_sub,Semiring.mul_assoc,← Semiring.mul_assoc F,tr_left,tr_unit_left,tr_unit_right]
  change E i j*(c (w mu i i)*F.entries j i)-
      c (w mu j j)*parityPower (deg i j) (arbitraryProduct F.entries (diagonalEmbedding (E i j)) j i)=_
  rw [right_diag,parityPower_mul]
  have pF : parityAutomorphism (F.entries j i)=signed (deg i j) (F.entries j i) := by
    simpa only [SuperTensorTrace.coefficientParity,Bool.false_xor,Bool.xor_comm (p j) (p i)] using he j i
  have pE : parityAutomorphism (E (K := K) i j)=signed (deg i j) (E i j) := parity_gen (i,j)
  rw [power_eigen _ _ _ pF,power_eigen _ _ _ pE,Bool.and_self,← SuperTensorTrace.sign_product,
    SuperTensorTrace.sign_involution,← Semiring.mul_assoc,← coeff_central _ (w mu i i),Semiring.mul_assoc]

private theorem trace_numeric_diag (mu : I m n → K) (i : I m n) (F : Tensor K m n) :
    Tr mu (bracket (numeric i i) F)=0 := by
  have d : deg i i=false := Bool.xor_self _
  rw [QuantumDefect.bracket,tr_sub,tr_unit_left,tr_unit_right,d]
  exact AddCommGroup.sub_self _

/-- The four non-scalar contributions of an opposite-root product to the weighted defect. -/
def pairNormal (mu : I m n → K) (i j : I m n) (F : Tensor K m n) : ConcreteShiftMatrices.U K m n :=
  c (y i j*w mu i j)*(E j i*F.entries i j)-c (y i j*w mu j i)*(F.entries i j*E j i) +
  (c (y j i*w mu i i)*(E i j*F.entries j i)-c (y j i*w mu j j)*(F.entries j i*E i j))

private theorem signed_sub {R : Type} [Ring R] (q : Bool) (a b : R) : signed q (a-b)=signed q a-signed q b := by
  cases q <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte] <;> grind

private theorem sign_scalar_product (q : Bool) (a : K) (x : ConcreteShiftMatrices.U K m n) :
    signed q (c a*x)=c (signed q (1:K)*a)*x := by
  rw [signed_mul_left,← coeff_signed,signed_mulOne]

/-- The exact one-copy form of the weighted defect summand, for any even difference tensor. -/
theorem pair_defect_form (mu : I m n → K) (i j : I m n) (F : Tensor K m n)
    (even : HasDegree false F.entries) :
    Tr mu (bracket (diff embedding shifted (E (K := K) i j*E j i)) F)=pairNormal mu i j F := by
  rw [QuantumDefect.diff_generator_product embedding shifted (p i) (p j) (E i j) (E j i)
    (numeric j i) (numeric i j) (numeric j j) (diff_generator i j) (diff_generator j i) (tensor_numeric_mul i j),
    trBracket_sub,trBracket_add,trBracket_sign,trBracket_sign,trBracket_sign,
    trace_left_pair mu i j F even,trace_right_pair mu i j F even,trace_numeric_diag,
    SuperTensorTrace.signed_zero]
  simp only [pairNormal,y,signed_sub,sign_scalar_product]
  grind

private theorem D_zero (mu : I m n → K) : directional mu 0=0 := by
  rw [← tr_mu_diff,QuantumDefect.diff_zero]
  exact (partialTrace mu).additive.map_zero

private theorem D_sub (mu : I m n → K) (x y : ConcreteShiftMatrices.U K m n) :
    directional mu (x-y)=directional mu x-directional mu y :=
  (QuantumDefect.Additive.mk _ (QuadraticShiftSymbols.directional_add mu)).map_sub _ _

private theorem w_square (mu : I m n → K) (i j k : I m n) : w mu i j*w mu i k=mu j*mu k := by
  unfold w
  rw [← SuperTensorTrace.sign_product,SuperTensorTrace.sign_involution]

private theorem first_products (mu : I m n → K) (i j : I m n) :
    c (m := m) (n := n) (y i j*w mu i j)*c (y j i*w mu i i)=
      c (y i j*w mu j i)*c (y j i*w mu j j) := by
  have h : (y i j*w mu i j)*(y j i*w mu i i)=(y i j*w mu j i)*(y j i*w mu j j) := calc
    _ = (y i j*y j i)*(w mu i j*w mu i i) := by grind
    _ = (y i j*y j i)*(w mu j i*w mu j j) := by rw [w_square,w_square,CommSemiring.mul_comm (mu j) (mu i)]
    _ = _ := by grind
  calc
    _ = c ((y i j*w mu i j)*(y j i*w mu i i)) := (coeff_mul _ _ _).symm
    _ = c ((y i j*w mu j i)*(y j i*w mu j j)) := congrArg (c (m := m) (n := n)) h
    _ = _ := coeff_mul _ _ _

private theorem second_products (mu : I m n → K) (i j : I m n) :
    c (m := m) (n := n) (y j i*w mu i i)*c (y i j*w mu j j)=
      c (y j i*w mu j j)*c (y i j*w mu i i) := by
  have h : (y j i*w mu i i)*(y i j*w mu j j)=(y j i*w mu j j)*(y i j*w mu i i) := by grind
  calc
    _ = c ((y j i*w mu i i)*(y i j*w mu j j)) := (coeff_mul _ _ _).symm
    _ = c ((y j i*w mu j j)*(y i j*w mu i i)) := congrArg (c (m := m) (n := n)) h
    _ = _ := coeff_mul _ _ _

private theorem cancel_four {R : Type} [Ring R] (a b c d e f g h A B C D X Y : R)
    (first : a*e=b*f) (second : c*g=d*h) :
    a*(A-e*X)-b*(B-f*X)+(c*(C-g*Y)-d*(D-h*Y))=a*A-b*B+(c*C-d*D) := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]
  rw [← Semiring.mul_assoc a e,← Semiring.mul_assoc b f,← Semiring.mul_assoc c g,← Semiring.mul_assoc d h,
    first,second]
  grind

variable [IsCharP K 0] in
/-- The extra double-difference terms in the derivative of each pair defect
cancel in two pairs. This is the two-copy cyclicity calculation in coordinates. -/
theorem pairNormal_stable (mu : I m n → K) (i j : I m n) (off : i≠j)
    (x : ConcreteShiftMatrices.U K m n) (even : parityAutomorphism x=x) :
    directional mu (pairNormal mu i j (diff embedding shifted x)) =
      pairNormal mu i j (diff embedding shifted (directional mu x)) := by
  let f := EnvelopingDifferentials.delta x i j
  let g := EnvelopingDifferentials.delta x j i
  have xEven := difference_even x even
  have ef : parityAutomorphism f=signed (deg j i) f := by
    change parityAutomorphism ((diff embedding shifted x).entries i j)=
      signed (deg j i) ((diff embedding shifted x).entries i j)
    have degEq : deg i j=deg j i := Bool.xor_comm _ _
    rw [← degEq]
    simpa only [SuperTensorTrace.coefficientParity,Bool.false_xor] using xEven i j
  have eg : parityAutomorphism g=signed (deg i j) g := by
    change parityAutomorphism ((diff embedding shifted x).entries j i)=
      signed (deg i j) ((diff embedding shifted x).entries j i)
    have degEq : deg j i=deg i j := Bool.xor_comm _ _
    rw [← degEq]
    simpa only [SuperTensorTrace.coefficientParity,Bool.false_xor] using xEven j i
  have df : directional mu f=EnvelopingDifferentials.delta (directional mu x) i j :=
    CoordinateExchange.directional_delta mu x i j
  have dg : directional mu g=EnvelopingDifferentials.delta (directional mu x) j i :=
    CoordinateExchange.directional_delta mu x j i
  change directional mu (c (y i j*w mu i j)*(E j i*f)-c (y i j*w mu j i)*(f*E j i)+
    (c (y j i*w mu i i)*(E i j*g)-c (y j i*w mu j j)*(g*E i j)))=_
  rw [QuadraticShiftSymbols.directional_add,D_sub,D_sub]
  simp only [QuadraticShiftSymbols.directional_coeff_mul]
  rw [D_left mu j i off.symm f,D_right mu j i off.symm f ef,
    D_left mu i j off g,D_right mu i j off g eg]
  rw [cancel_four _ _ _ _ _ _ _ _ _ _ _ _ _ _ (first_products mu i j) (second_products mu i j)]
  rw [df,dg]
  rfl

variable [IsCharP K 0] in
/-- The weighted defect summand commutes with the directional derivative. -/
theorem pair_defect_stable (mu : I m n → K) (i j : I m n) (off : i≠j)
    (x : ConcreteShiftMatrices.U K m n) (even : parityAutomorphism x=x) :
    let A := diff embedding shifted (E (K := K) i j*E j i)
    directional mu (Tr mu (bracket A (diff embedding shifted x))) =
      Tr mu (bracket A (diff embedding shifted (directional mu x))) := by
  dsimp only
  rw [pair_defect_form mu i j _ (difference_even x even)]
  have nextEven : parityAutomorphism (directional mu x)=directional mu x := by
    rw [← CoordinateExchange.directional_parity,even]
  rw [pair_defect_form mu i j _ (difference_even _ nextEven)]
  exact pairNormal_stable mu i j off x even

private abbrev s (i : I m n) : K := signed (p i) 1
private def qCoeff (mu : I m n → K) (i j : I m n) : K := (s i*s j)/(mu i-mu j)

private def traceDefect (mu : I m n → K) (F : Tensor K m n) (x : ConcreteShiftMatrices.U K m n) :
    ConcreteShiftMatrices.U K m n := Tr mu (bracket (diff embedding shifted x) F)

private theorem traceDefect_add (mu : I m n → K) (F : Tensor K m n) (x z : ConcreteShiftMatrices.U K m n) :
    traceDefect mu F (x+z)=traceDefect mu F x+traceDefect mu F z := by
  unfold traceDefect
  rw [QuantumDefect.diff_add,trBracket_add]

private theorem traceDefect_scale (mu : I m n → K) (F : Tensor K m n) (a : K)
    (x : ConcreteShiftMatrices.U K m n) : traceDefect mu F (c a*x)=c a*traceDefect mu F x := by
  unfold traceDefect
  have dq : diff embedding shifted (c (m := m) (n := n) a)=0 := by
    change embedding.apply (c a)-embedding.apply (c a)=0
    exact AddCommGroup.sub_self _
  rw [QuantumDefect.diff_mul,dq,Semiring.zero_mul,AddCommMonoid.zero_add]
  have sub0 (X : Tensor K m n) : X-0=X := by grind
  rw [Semiring.zero_mul,sub0]
  let C := (embedding (m := m) (n := n)).apply (c a)
  let X := diff embedding shifted x
  change Tr mu (bracket (C*X) F)=c a*Tr mu (bracket X F)
  have h : bracket (C*X) F=C*bracket X F := by
    unfold QuantumDefect.bracket
    rw [Semiring.mul_assoc,← Semiring.mul_assoc F C]
    have comm : C*F=F*C := embedded_even_central (c a) F (parity_coeff a) (coeff_central _ a)
    rw [← comm,Semiring.mul_assoc]
    simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]
  rw [h]
  exact tr_left mu _ _

private theorem traceDefect_sum (mu : I m n → K) (F : Tensor K m n) (ls : List (I m n))
    (f : I m n → ConcreteShiftMatrices.U K m n) :
    traceDefect mu F (summation ls f)=summation ls (fun j => traceDefect mu F (f j)) := by
  induction ls with
  | nil =>
    unfold traceDefect QuantumDefect.bracket
    change Tr mu (diff embedding shifted (0 : ConcreteShiftMatrices.U K m n)*F-
      F*diff embedding shifted (0 : ConcreteShiftMatrices.U K m n))=0
    rw [QuantumDefect.diff_zero,Semiring.zero_mul,Semiring.mul_zero,AddCommGroup.sub_self]
    exact (partialTrace mu).additive.map_zero
  | cons j ls ih =>
    change traceDefect mu F (f j+summation ls f)=traceDefect mu F (f j)+
      summation ls (fun k => traceDefect mu F (f k))
    rw [traceDefect_add,ih]

private theorem defect_sum (mu : I m n → K) (i : I m n) (x : ConcreteShiftMatrices.U K m n) :
    defect mu i x=summation (offDiagonal i) (fun j => c (qCoeff mu i j)*traceDefect mu
      (diff embedding shifted x) (E i j*E j i)) := by
  let term (j : I m n) : ConcreteShiftMatrices.U K m n := c (qCoeff mu i j)*(E i j*E j i)
  have quad : T mu i=summation (offDiagonal i) term := rfl
  change traceDefect mu (diff embedding shifted x) (T mu i)=_
  rw [quad,traceDefect_sum]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold term
  exact traceDefect_scale mu _ _ _

private theorem D_sum (mu : I m n → K) (ls : List (I m n)) (f : I m n → ConcreteShiftMatrices.U K m n) :
    directional mu (summation ls f)=summation ls (fun j => directional mu (f j)) := by
  induction ls with
  | nil => exact D_zero mu
  | cons j ls ih =>
    change directional mu (f j+summation ls f)=directional mu (f j)+
      summation ls (fun k => directional mu (f k))
    rw [QuadraticShiftSymbols.directional_add,ih]

variable [IsCharP K 0] in
/-- The actual weighted defect is stable under the actual weighted quasiderivative. -/
theorem concrete_defect_stable (mu : I m n → K) (i : I m n) (x : ConcreteShiftMatrices.U K m n)
    (even : parityAutomorphism x=x) : directional mu (defect mu i x)=defect mu i (directional mu x) := by
  rw [defect_sum,defect_sum,D_sum]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have off : j≠i := _root_.of_decide_eq_true (List.mem_filter.mp hj).2
  rw [QuadraticShiftSymbols.directional_coeff_mul]
  apply congrArg (c (qCoeff mu i j)* ·)
  exact pair_defect_stable mu i j off.symm x even

variable [IsCharP K 0] in
/-- For a simple diagonal parameter, every iteration of the concrete
quasiderivative applied to an even central element commutes with the
actual ordered quadratic Hamiltonian. -/
theorem central_iterates_commute (mu : I m n → K) (simple : Function.Injective mu) (i : I m n)
    (z : ConcreteShiftMatrices.U K m n) (even : parityAutomorphism z=z)
    (central : ∀ a : ConcreteShiftMatrices.U K m n, z*a=a*z) (r : Nat) :
    bracket (T mu i) (QuantumDefect.iterate (directional mu) z r)=0 := by
  have all : ∀ r, let x := QuantumDefect.iterate (directional mu) z r
      parityAutomorphism x=x ∧ bracket (T mu i) x=0 ∧ defect mu i x=0 := by
    intro count
    induction count with
    | zero =>
      refine ⟨even, ?_, QuadraticDefectSeed.concrete_defect_seed mu simple i z even central⟩
      change T mu i*z-z*T mu i=0
      rw [central (T mu i),AddCommGroup.sub_self]
    | succ k ih =>
      let x := QuantumDefect.iterate (directional mu) z k
      change parityAutomorphism x=x ∧ bracket (T mu i) x=0 ∧ defect mu i x=0 at ih
      change parityAutomorphism (directional mu x)=directional mu x ∧
        bracket (T mu i) (directional mu x)=0 ∧ defect mu i (directional mu x)=0
      refine ⟨?_,?_,?_⟩
      · rw [← CoordinateExchange.directional_parity,ih.1]
      · have step := directional_bracket_T mu i x
        rw [ih.2.1,D_zero,ih.2.2] at step
        grind
      · rw [← concrete_defect_stable mu i x ih.1,ih.2.2,D_zero]
  exact (all r).2.1

end QuadraticDefectPropagation

#print axioms QuadraticDefectPropagation.D_product
#print axioms QuadraticDefectPropagation.D_left
#print axioms QuadraticDefectPropagation.D_right
#print axioms QuadraticDefectPropagation.pair_defect_form
#print axioms QuadraticDefectPropagation.pairNormal_stable
#print axioms QuadraticDefectPropagation.pair_defect_stable
#print axioms QuadraticDefectPropagation.concrete_defect_stable
#print axioms QuadraticDefectPropagation.central_iterates_commute
