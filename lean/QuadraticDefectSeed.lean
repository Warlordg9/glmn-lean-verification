import ConcreteShiftMatrices

/-! Concrete seed of the weighted defect at an even central element. -/
namespace QuadraticDefectSeed

open Lean.Grind TensorPresentation EnvelopingParity ConcreteShiftMatrices
open QuantumDefect (diff bracket dualParity signed)
open SuperTensorTrace (summation diagonalEmbedding)

variable {K : Type} [Field K] {m n : Nat}

private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
abbrev E (i j : I m n) : ConcreteShiftMatrices.U K m n := EnvelopingDifferentials.E (i,j)
private abbrev c (a : K) : ConcreteShiftMatrices.U K m n := coeff a
abbrev Tr (mu : I m n → K) (x : Tensor K m n) : ConcreteShiftMatrices.U K m n :=
  (partialTrace mu).additive.apply x

/-- Numerical matrix units in the same tensor ring as the concrete difference. -/
def numeric (i j : I m n) : Tensor K m n := ⟨MatrixSuperalgebra.matrixUnit i j⟩

private theorem numeric_degree (i j : I m n) : HasDegree (xor (p i) (p j)) (numeric (K := K) i j).entries := by
  intro r s
  by_cases h : i=r ∧ j=s
  · obtain ⟨rfl,rfl⟩ := h
    have one : parityAutomorphism (1 : ConcreteShiftMatrices.U K m n) = 1 := rfl
    simp only [numeric,MatrixSuperalgebra.matrixUnit,eq_self,and_self,one,
      SuperTensorTrace.coefficientParity,Bool.xor_self, QuantumDefect.signed,Bool.false_eq_true,↓reduceIte]
  · have zero : parityAutomorphism (0 : ConcreteShiftMatrices.U K m n) = 0 := rfl
    simp only [numeric,MatrixSuperalgebra.matrixUnit,h,ite_false,zero,SuperTensorTrace.signed_zero]

private theorem signEntries (b : Bool) (x : Tensor K m n) (i j : I m n) :
    (signed b x).entries i j = signed b (x.entries i j) := by cases b <;> rfl

private theorem sub_distribute {R : Type} [Ring R] (p : Bool) (a b : R) :
    signed p (a-b) = signed p a-signed p b := by
  cases p <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte] <;> grind

private theorem sign_left {R : Type} [Ring R] (p : Bool) (a b : R) :
    signed p (a*b) = a*signed p b := by
  cases p <;> simp only [QuantumDefect.signed,Bool.false_eq_true,↓reduceIte,Ring.mul_neg]

private theorem trace_sign (mu : I m n → K) (b : Bool) (x : Tensor K m n) :
    Tr mu (signed b x) = signed b (Tr mu x) := by
  cases b
  · rfl
  · have h := (partialTrace mu).additive.map_sub (0 : Tensor K m n) x
    rw [(partialTrace mu).additive.map_zero] at h
    change Tr mu (-x) = -(Tr mu x)
    have eq {R : Type} [Ring R] (a : R) : 0-a = -a := by grind
    simpa only [eq] using h

/-- The concrete matrix difference of a generator is its signed transpose matrix unit. -/
theorem diff_generator (i j : I m n) :
    diff embedding shifted (E (K := K) i j) = signed (dualParity (p i) (p j)) (numeric j i) := by
  ext r s
  rw [signEntries]
  change diagonalEmbedding (E i j) r s -
    (diagonalEmbedding (E i j) r s - signed (dualParity (p i) (p j))
      (MatrixSuperalgebra.matrixUnit j i r s)) =
    signed (dualParity (p i) (p j)) (MatrixSuperalgebra.matrixUnit j i r s)
  grind

private theorem opposite_numeric_mul (i j : I m n) :
    numeric (K := K) j i * numeric i j = numeric j j := by
  ext r s
  rw [entry_mul, arbitraryProduct_homogeneous _ _ _ (numeric_degree j i)]
  change SuperTensorTrace.tensorProduct (xor (p j) (p i)) (MatrixSuperalgebra.matrixUnit j i)
      (MatrixSuperalgebra.matrixUnit i j) r s = MatrixSuperalgebra.matrixUnit j j r s
  rw [SuperTensorTrace.tensor_left_unit]
  by_cases h : r=j <;> simp [MatrixSuperalgebra.matrixUnit, h, eq_comm (a := j) (b := r)]

private theorem trace_left_numeric (mu : I m n → K) (i j : I m n) (x : Tensor K m n) :
    Tr mu (numeric i j*x) = signed (p i) (c (mu i)*x.entries j i) := by
  change SuperTensorTrace.weightedTrace _ (arbitraryProduct (numeric i j).entries x.entries) = _
  rw [arbitraryProduct_homogeneous _ _ _ (numeric_degree i j)]
  exact SuperTensorTrace.trace_left_unit _ i j x.entries

private theorem trace_right_numeric (mu : I m n → K) (i j : I m n) (x : Tensor K m n)
    (even : HasDegree false x.entries) :
    Tr mu (x*numeric i j) = signed (p i) (c (mu j)*x.entries j i) := by
  change SuperTensorTrace.weightedTrace _ (arbitraryProduct x.entries (numeric i j).entries) = _
  rw [arbitraryProduct_homogeneous _ _ _ even]
  change SuperTensorTrace.weightedTrace (fun t => c (mu t))
    (SuperTensorTrace.tensorProduct false x.entries (MatrixSuperalgebra.matrixUnit i j)) = _
  rw [SuperTensorTrace.trace_right_unit]
  rfl

private theorem tr_add (mu : I m n → K) (x y : Tensor K m n) :
    Tr mu (x+y) = Tr mu x+Tr mu y := (partialTrace mu).additive.map_add x y

private theorem tr_sub (mu : I m n → K) (x y : Tensor K m n) :
    Tr mu (x-y) = Tr mu x-Tr mu y := (partialTrace mu).additive.map_sub x y

private theorem tr_left (mu : I m n → K) (a : ConcreteShiftMatrices.U K m n) (x : Tensor K m n) :
    Tr mu (embedding.apply a*x) = a*Tr mu x := (partialTrace mu).map_left a x

private theorem tr_right (mu : I m n → K) (x : Tensor K m n) (a : ConcreteShiftMatrices.U K m n) :
    Tr mu (x*embedding.apply a) = Tr mu x*a := (partialTrace mu).map_right x a

/-- Weighted commutator with a numerical matrix unit, in the concrete trace. -/
theorem trace_numeric_bracket (mu : I m n → K) (i j : I m n) (x : Tensor K m n)
    (even : HasDegree false x.entries) :
    Tr mu (bracket (numeric i j) x) = (c (mu i)-c (mu j)) * Tr (fun _ => 1) (numeric i j*x) := by
  rw [QuantumDefect.bracket, tr_sub,
    trace_left_numeric, trace_right_numeric mu i j x even, trace_left_numeric]
  have one : c (1 : K) = (1 : ConcreteShiftMatrices.U K m n) := rfl
  rw [one, Semiring.one_mul]
  have fact : c (mu i)*x.entries j i-c (mu j)*x.entries j i = (c (mu i)-c (mu j))*x.entries j i := by
    simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
  rw [← sub_distribute, fact, sign_left]

/-- Reduction of a concrete weighted defect summand to the two scalar spectral gaps. -/
theorem seed_local (mu : I m n → K) (i j : I m n) (z : ConcreteShiftMatrices.U K m n)
    (even : parityAutomorphism z = z) (central : ∀ a : ConcreteShiftMatrices.U K m n, z*a = a*z) :
    let Fz := diff embedding shifted z
    Tr mu (bracket (diff embedding shifted (E i j*E j i)) Fz) =
      signed (dualParity (p i) (p j)) (((c (mu j)-c (mu i)) * Tr (fun _ => 1) (numeric j i*Fz)) * E j i) +
      signed (dualParity (p j) (p i)) (E i j * ((c (mu i)-c (mu j)) * Tr (fun _ => 1) (numeric i j*Fz))) := by
  dsimp only
  let Fz := diff embedding shifted z
  have hEven := difference_even z even
  have hcomm (a : ConcreteShiftMatrices.U K m n) : bracket (shifted.apply a) Fz = 0 := by
    rw [QuantumDefect.bracket, central_difference_commutes_shifted z a even central, AddCommGroup.sub_self]
  have split := QuantumDefect.seed_quadratic_commutator embedding shifted (p i) (p j) (E i j) (E j i)
    (numeric j i) (numeric i j) (numeric j j) Fz (diff_generator i j) (diff_generator j i)
    (opposite_numeric_mul i j) (hcomm _) (hcomm _)
  change Tr mu (bracket (diff embedding shifted (E i j*E j i)) Fz) = _
  rw [split, tr_add, trace_sign, trace_sign, tr_right, tr_left,
    trace_numeric_bracket mu j i Fz hEven, trace_numeric_bracket mu i j Fz hEven]

private abbrev s (i : I m n) : K := signed (p i) 1
private def qCoeff (mu : I m n → K) (i j : I m n) : K := (s i * s j)/(mu i-mu j)

private theorem coeff_sub (a b : K) : c (m := m) (n := n) (a-b) = c a-c b := by
  change coeff (S := envelopingRelations m n) (a-b) = coeff a - coeff b
  simp only [Ring.sub_eq_add_neg, coeff_add, coeff_neg]

private theorem coeff_sign (a : K) (q : Bool) :
    c (m := m) (n := n) (signed q a) = signed q (c a) := by
  cases q with
  | false => rfl
  | true => exact coeff_neg _ a

private theorem sign_term (p q : Bool) (x y u v : ConcreteShiftMatrices.U K m n) :
    signed (xor p q) (signed (dualParity q p) (x * signed p v) -
      signed (dualParity p q) (signed q u*y)) =
      signed (xor (p && q) (xor p q)) (x*v-u*y) := by
  cases p <;> cases q <;> simp only [QuantumDefect.signed,dualParity,Bool.xor,
    Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,
    Ring.neg_mul,Ring.mul_neg] <;> grind

/-- The summand of the diagonal commutator with `E₀`. -/
def canonicalSummand (i j : I m n) (F : Tensor K m n) : ConcreteShiftMatrices.U K m n :=
  signed (xor (p i && p j) (xor (p i) (p j))) (E i j*F.entries j i-F.entries i j*E j i)

/-- The normalization in `Tᵢ` cancels the spectral gaps exactly. -/
theorem normalized_seed_local (mu : I m n → K) (i j : I m n) (gap : mu i ≠ mu j)
    (z : ConcreteShiftMatrices.U K m n) (even : parityAutomorphism z = z)
    (central : ∀ a : ConcreteShiftMatrices.U K m n, z*a = a*z) :
    let Fz := diff embedding shifted z
    c (qCoeff mu i j) * Tr mu (bracket (diff embedding shifted (E i j*E j i)) Fz) =
      canonicalSummand i j Fz := by
  dsimp only
  rw [seed_local mu i j z even central]
  let Fz := diff embedding shifted z
  have opposite : c (mu j)-c (mu i) = -(c (mu i)-c (mu j) : ConcreteShiftMatrices.U K m n) := by grind
  rw [opposite]
  have main : c (qCoeff mu i j) * (c (mu i)-c (mu j)) =
      signed (xor (p i) (p j)) (1 : ConcreteShiftMatrices.U K m n) := by
    have nz : mu i-mu j ≠ 0 := by grind
    rw [← coeff_sub]
    change coeff (S := envelopingRelations m n) (qCoeff mu i j) * coeff (mu i-mu j) = _
    rw [← coeff_mul]
    have equation : qCoeff mu i j*(mu i-mu j) = signed (xor (p i) (p j)) (1 : K) := by
      unfold qCoeff
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm ((mu i-mu j)⁻¹),
        Field.mul_inv_cancel nz, Semiring.mul_one]
      rw [← SuperTensorTrace.sign_product, SuperTensorTrace.sign_composition, Semiring.mul_one]
    rw [equation]
    exact coeff_sign 1 _
  have centralGap (a : ConcreteShiftMatrices.U K m n) : a*(c (mu i)-c (mu j)) =
      (c (mu i)-c (mu j))*a := by
    rw [← coeff_sub]
    exact (coeff_central _ _ a).symm
  rw [QuantumDefect.normalize_seed_trace (p i) (p j) (E i j) (E j i)
    (Tr (fun _ => 1) (numeric j i*Fz)) (Tr (fun _ => 1) (numeric i j*Fz))
    (c (qCoeff mu i j)) (c (mu i)-c (mu j)) centralGap main]
  have one : c (1 : K) = (1 : ConcreteShiftMatrices.U K m n) := rfl
  rw [trace_left_numeric, trace_left_numeric, one, Semiring.one_mul, Semiring.one_mul]
  exact sign_term (p i) (p j) (E i j) (E j i) (Fz.entries i j) (Fz.entries j i)

private theorem sumSub (ls : List (I m n)) (f g : I m n → ConcreteShiftMatrices.U K m n) :
    summation ls f-summation ls g = summation ls (fun j => f j-g j) := by
  induction ls with
  | nil => exact AddCommGroup.sub_self _
  | cons j ls ih =>
    change (f j+summation ls f)-(g j+summation ls g) = (f j-g j)+summation ls (fun k => f k-g k)
    rw [← ih]
    grind

private theorem cross_sign_term (p q : Bool) (x y u v : ConcreteShiftMatrices.U K m n) :
    signed (xor p q) (signed (p && q) x * v) - signed (xor p q) (u*signed (q && p) y) =
      signed (xor (p && q) (xor p q)) (x*v-u*y) := by
  cases p <;> cases q <;> simp only [QuantumDefect.signed,Bool.xor,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,↓reduceIte,Ring.neg_mul,Ring.mul_neg] <;> grind

/-- The diagonal of the full canonical commutator is the sum of its raw matrix contributions. -/
theorem invariant_bracket_diagonal (i : I m n) (F : Tensor K m n) (even : HasDegree false F.entries) :
    (bracket (invariant : Tensor K m n) F).entries i i =
      summation (List.finRange (m+n)) (fun j => canonicalSummand i j F) := by
  have invariantEven : HasDegree false (invariant : Tensor K m n).entries := canonical_tensor_even
  unfold QuantumDefect.bracket
  rw [entry_sub, entry_mul, entry_mul,
    arbitraryProduct_homogeneous _ _ _ invariantEven,
    arbitraryProduct_homogeneous _ _ _ even]
  simp only [SuperTensorTrace.tensorProduct]
  rw [sumSub]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  change signed (SuperTensorTrace.coefficientParity false (p i) (p j) && xor (p j) (p i))
      (signed (p i && p j) (E i j)*F.entries j i) -
    signed (SuperTensorTrace.coefficientParity false (p i) (p j) && xor (p j) (p i))
      (F.entries i j*signed (p j && p i) (E j i)) = _
  simp only [SuperTensorTrace.coefficientParity,Bool.false_xor,Bool.xor_comm (p j) (p i),Bool.and_self]
  exact cross_sign_term (p i) (p j) (E i j) (E j i) (F.entries i j) (F.entries j i)

private theorem scalar_tensor_commutes (a : K) (x : Tensor K m n) :
    embedding.apply (c a)*x = x*embedding.apply (c a) := by
  ext i j
  change arbitraryProduct (diagonalEmbedding (c a)) x.entries i j =
    arbitraryProduct x.entries (diagonalEmbedding (c a)) i j
  rw [left_diag,right_diag]
  have fix (b : Bool) : parityPower b (c (m := m) (n := n) a) = c a := by cases b <;> rfl
  rw [fix]
  exact coeff_central _ a _

private theorem delta_scalar (a : K) : diff embedding shifted (c (m := m) (n := n) a) = 0 := by
  change embedding.apply (c a)-embedding.apply (c a)=0
  exact AddCommGroup.sub_self _

private theorem delta_scalar_mul (a : K) (x : ConcreteShiftMatrices.U K m n) :
    diff embedding shifted (c a*x) = embedding.apply (c a)*diff embedding shifted x := by
  rw [QuantumDefect.diff_mul,delta_scalar,Semiring.zero_mul,AddCommMonoid.zero_add]
  grind

private def traceDefect (mu : I m n → K) (Fz : Tensor K m n) (x : ConcreteShiftMatrices.U K m n) :
    ConcreteShiftMatrices.U K m n := Tr mu (bracket (diff embedding shifted x) Fz)

private theorem traceDefect_zero (mu : I m n → K) (Fz : Tensor K m n) : traceDefect mu Fz 0=0 := by
  unfold traceDefect QuantumDefect.bracket
  rw [QuantumDefect.diff_zero,Semiring.zero_mul,Semiring.mul_zero,AddCommGroup.sub_self]
  exact (partialTrace mu).additive.map_zero

private theorem traceDefect_add (mu : I m n → K) (Fz : Tensor K m n) (x y : ConcreteShiftMatrices.U K m n) :
    traceDefect mu Fz (x+y)=traceDefect mu Fz x+traceDefect mu Fz y := by
  unfold traceDefect QuantumDefect.bracket
  rw [QuantumDefect.diff_add]
  simp only [Semiring.left_distrib, Semiring.right_distrib]
  have eq {R : Type} [Ring R] (a b c d : R) : a+b-(c+d)=(a-c)+(b-d) := by grind
  rw [eq,tr_add]

private theorem traceDefect_scale (mu : I m n → K) (Fz : Tensor K m n) (a : K)
    (x : ConcreteShiftMatrices.U K m n) : traceDefect mu Fz (c a*x)=c a*traceDefect mu Fz x := by
  unfold traceDefect
  rw [delta_scalar_mul]
  let C := (embedding (m := m) (n := n)).apply (c a)
  let X := diff embedding shifted x
  change Tr mu (bracket (C*X) Fz)=c a*Tr mu (bracket X Fz)
  have h : bracket (C*X) Fz=C*bracket X Fz := by
    unfold QuantumDefect.bracket
    rw [Semiring.mul_assoc,← Semiring.mul_assoc Fz C]
    have comm : C*Fz=Fz*C := scalar_tensor_commutes a Fz
    rw [← comm,Semiring.mul_assoc]
    simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]
  rw [h]
  exact tr_left mu _ _

private theorem traceDefect_sum (mu : I m n → K) (Fz : Tensor K m n) (ls : List (I m n))
    (f : I m n → ConcreteShiftMatrices.U K m n) :
    traceDefect mu Fz (summation ls f) = summation ls (fun j => traceDefect mu Fz (f j)) := by
  induction ls with
  | nil => exact traceDefect_zero mu Fz
  | cons j ls ih =>
    change traceDefect mu Fz (f j+summation ls f) = traceDefect mu Fz (f j)+
      summation ls (fun k => traceDefect mu Fz (f k))
    rw [traceDefect_add,ih]

private theorem summation_drop_zero (ls : List (I m n)) (i : I m n) (f : I m n → ConcreteShiftMatrices.U K m n)
    (zero : f i=0) : summation (ls.filter (fun j => decide (j≠i))) f=summation ls f := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    by_cases h : j=i
    · subst j
      change summation ((i::ls).filter (fun j => decide (j≠i))) f=f i+summation ls f
      have no : decide (i ≠ i) = false := decide_eq_false (fun h => h rfl)
      simp only [List.filter_cons, no, Bool.false_eq_true, ite_false, zero,AddCommMonoid.zero_add,ih]
    · change summation ((j::ls).filter (fun j => decide (j≠i))) f=f j+summation ls f
      have yes : decide (j≠i)=true := decide_eq_true h
      simp only [List.filter_cons,yes,ite_true,← ih]
      rfl

private theorem diagonal_slice_zero (i : I m n) (z : ConcreteShiftMatrices.U K m n)
    (even : parityAutomorphism z=z) (central : ∀ x : ConcreteShiftMatrices.U K m n, z*x=x*z) :
    canonicalSummand i i (diff embedding shifted z)=0 := by
  let Fz := diff embedding shifted z
  have hEven : HasDegree false Fz.entries := difference_even z even
  have ld : dualParity (p i) (p i)=false := by cases p i <;> rfl
  have de := diff_generator (K := K) i i
  rw [ld] at de
  change embedding.apply (E i i)-shifted.apply (E i i)=numeric i i at de
  have eq : shifted.apply (E (K := K) i i)=embedding.apply (E i i)-numeric i i := by grind
  have h := central_difference_commutes_shifted z (E i i) even central
  change shifted.apply (E i i)*Fz=Fz*shifted.apply (E i i) at h
  rw [eq] at h
  simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Semiring.left_distrib,Ring.neg_mul,Ring.mul_neg] at h
  have d := congrArg (fun x : Tensor K m n => x.entries i i) h
  simp only [entry_add,entry_neg,entry_mul] at d
  change arbitraryProduct (diagonalEmbedding (E i i)) Fz.entries i i +
      -arbitraryProduct (numeric i i).entries Fz.entries i i =
    arbitraryProduct Fz.entries (diagonalEmbedding (E i i)) i i +
      -arbitraryProduct Fz.entries (numeric i i).entries i i at d
  rw [left_diag,right_diag,Bool.xor_self] at d
  have unitEven : HasDegree false (numeric (K := K) i i).entries := by
    simpa only [Bool.xor_self] using numeric_degree (K := K) i i
  rw [arbitraryProduct_homogeneous _ _ _ unitEven,arbitraryProduct_homogeneous _ _ _ hEven] at d
  have shift : parityPower false (E (K := K) i i)=E i i := rfl
  have ul : SuperTensorTrace.tensorProduct false (numeric (K := K) i i).entries Fz.entries i i=Fz.entries i i := by
    change SuperTensorTrace.tensorProduct false (MatrixSuperalgebra.matrixUnit i i) Fz.entries i i=Fz.entries i i
    have hl := SuperTensorTrace.tensor_left_unit i i i i Fz.entries
    simpa only [Bool.xor_self,ite_true] using hl
  have ur : SuperTensorTrace.tensorProduct false Fz.entries (numeric (K := K) i i).entries i i=Fz.entries i i := by
    change SuperTensorTrace.tensorProduct false Fz.entries (MatrixSuperalgebra.matrixUnit i i) i i=Fz.entries i i
    have hr := SuperTensorTrace.tensor_right_unit false i i i i Fz.entries
    simpa only [ite_true,Bool.xor_self,Bool.and_false,QuantumDefect.signed,Bool.false_eq_true,↓reduceIte] using hr
  rw [shift,ul,ur] at d
  have commute : E i i*Fz.entries i i=Fz.entries i i*E i i := by grind
  unfold canonicalSummand
  rw [commute,AddCommGroup.sub_self,SuperTensorTrace.signed_zero]

/-- The actual weighted quadratic defect vanishes on an even central element.
This is the seed of Appendix A for a diagonal shift with pairwise distinct entries. -/
theorem concrete_defect_seed (mu : I m n → K) (simple : Function.Injective mu) (i : I m n)
    (z : ConcreteShiftMatrices.U K m n) (even : parityAutomorphism z=z)
    (central : ∀ x : ConcreteShiftMatrices.U K m n, z*x=x*z) : defect mu i z=0 := by
  let Fz := diff embedding shifted z
  let term (j : I m n) : ConcreteShiftMatrices.U K m n := c (qCoeff mu i j)*(E i j*E j i)
  have quantumSum : QuadraticShiftSymbols.T mu i = summation (QuadraticShiftSymbols.offDiagonal i) term := rfl
  change traceDefect mu Fz (QuadraticShiftSymbols.T mu i)=0
  rw [quantumSum,traceDefect_sum]
  have sumNormalized : summation (QuadraticShiftSymbols.offDiagonal i)
      (fun j => traceDefect mu Fz (term j)) =
    summation (QuadraticShiftSymbols.offDiagonal i) (fun j => canonicalSummand i j Fz) := by
    unfold summation
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have off : j≠i := _root_.of_decide_eq_true (List.mem_filter.mp hj).2
    unfold term
    rw [traceDefect_scale]
    exact normalized_seed_local mu i j (fun eq => off (simple eq).symm) z even central
  rw [sumNormalized]
  unfold QuadraticShiftSymbols.offDiagonal
  rw [summation_drop_zero _ i _ (diagonal_slice_zero i z even central),
    ← invariant_bracket_diagonal i Fz (difference_even z even)]
  have comm := central_difference_commutes_invariant z even central
  have eq : bracket invariant Fz=0 := by
    rw [QuantumDefect.bracket, ← comm,AddCommGroup.sub_self]
  rw [eq]
  change (if i=i then c (0 : K) else 0)=0
  simp only [ite_true,coeff_zero]

end QuadraticDefectSeed

#print axioms QuadraticDefectSeed.diff_generator
#print axioms QuadraticDefectSeed.trace_numeric_bracket
#print axioms QuadraticDefectSeed.seed_local
#print axioms QuadraticDefectSeed.normalized_seed_local
#print axioms QuadraticDefectSeed.invariant_bracket_diagonal
#print axioms QuadraticDefectSeed.concrete_defect_seed
