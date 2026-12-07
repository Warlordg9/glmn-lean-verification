import ConcreteShiftMatrices
import LinearPBWAction
import SymmetricTranslation
import SugawaraLeadingSymbol

/-! Central supertraces in the finite enveloping algebra, using the
actual invariant tensor and the contragredient coproduct evaluation. -/
namespace FiniteSupertraceCenter
open Lean.Grind TensorPresentation EnvelopingParity ConcreteShiftMatrices

variable {K : Type} [CommRing K] {m n : Nat}

private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev signed {R : Type} [Ring R] := @QuantumDefect.signed R _
private abbrev trace (x : Tensor K m n) := (partialTrace (fun _ => (1 : K))).additive.apply x

def power : Nat → Tensor K m n
  | 0 => 1
  | k+1 => invariant * power k

private theorem product_even (x y : Tensor K m n) (hx : HasDegree false x.entries)
    (hy : HasDegree false y.entries) : HasDegree false (x*y).entries := by
  intro i j
  have fix (x : Tensor K m n) (h : HasDegree false x.entries) : tensorParity x = x := by
    ext i j
    change signed (xor (p i) (p j)) (parityAutomorphism (x.entries i j)) = x.entries i j
    rw [h i j]
    simp only [SuperTensorTrace.coefficientParity, Bool.false_xor]
    change signed (xor (p i) (p j)) (signed (xor (p i) (p j)) (x.entries i j)) = x.entries i j
    exact SuperTensorTrace.sign_involution _ _
  have e := congrArg (fun z : Tensor K m n => z.entries i j)
    (show tensorParity (x*y) = x*y by rw [tensorParity_mul, fix x hx, fix y hy])
  change signed (xor (p i) (p j)) (parityAutomorphism ((x*y).entries i j)) = (x*y).entries i j at e
  have t := congrArg (signed (xor (p i) (p j))) e
  change QuantumDefect.signed _ (QuantumDefect.signed _ _) = _ at t
  rw [SuperTensorTrace.sign_involution] at t
  simpa only [SuperTensorTrace.coefficientParity, Bool.false_xor] using t

theorem power_even (k : Nat) : HasDegree false (power (K := K) (m := m) (n := n) k).entries := by
  induction k with
  | zero =>
    intro i j
    change parityAutomorphism (if i=j then (1 : Enveloping K m n) else 0) =
      signed (SuperTensorTrace.coefficientParity false (p i) (p j))
        (if i=j then (1 : Enveloping K m n) else 0)
    by_cases h : i = j
    · subst j
      simp only [eq_self, ite_true, SuperTensorTrace.coefficientParity, Bool.xor_self]
      rfl
    · simp only [h, ite_false, SuperTensorTrace.signed_zero]
      rfl
  | succ k ih =>
    exact product_even invariant (power k) canonical_tensor_even ih

theorem shifted_commutes_power (x : Enveloping K m n) (k : Nat) :
    shifted.apply x * power k = power k * shifted.apply x := by
  induction k with
  | zero => simp [power, Semiring.one_mul, Semiring.mul_one]
  | succ k ih =>
    change shifted.apply x * (invariant * power k) = (invariant * power k) * shifted.apply x
    rw [← Semiring.mul_assoc, shifted_commutes_invariant,
      Semiring.mul_assoc, ih, ← Semiring.mul_assoc]

def casimir (k : Nat) : Enveloping K m n := trace (power k)

private theorem trace_unit_cycle (i j : I m n) (x : Tensor K m n)
    (hx : HasDegree false x.entries) :
    let unit : Tensor K m n := ⟨MatrixSuperalgebra.matrixUnit i j⟩
    trace (unit*x) = trace (x*unit) := by
  let unit : Tensor K m n := ⟨MatrixSuperalgebra.matrixUnit i j⟩
  have hu : HasDegree (xor (p i) (p j)) unit.entries := by
    intro k l
    change parityAutomorphism (if i=k ∧ j=l then (1 : Enveloping K m n) else 0) =
      signed (SuperTensorTrace.coefficientParity (xor (p i) (p j)) (p k) (p l))
        (if i=k ∧ j=l then (1 : Enveloping K m n) else 0)
    by_cases h : i=k ∧ j=l
    · obtain ⟨rfl,rfl⟩ := h
      simp only [eq_self, and_self, ite_true, SuperTensorTrace.coefficientParity, Bool.xor_self]
      rfl
    · simp only [h, ite_false, SuperTensorTrace.signed_zero]
      rfl
  change SuperTensorTrace.weightedTrace (fun _ => (1 : Enveloping K m n)) (arbitraryProduct unit.entries x.entries) =
    SuperTensorTrace.weightedTrace (fun _ => 1) (arbitraryProduct x.entries unit.entries)
  rw [arbitraryProduct_homogeneous _ _ _ hu, arbitraryProduct_homogeneous _ _ _ hx]
  exact SuperTensorTrace.trace_even_matrix_unit_cyclic i j _

theorem casimir_commutes_generator (k : Nat) (a : Root m n) :
    gen (S := envelopingRelations m n) a * casimir (K := K) k = casimir k * gen a := by
  let g : Enveloping K m n := gen a
  let unit : Tensor K m n := ⟨MatrixSuperalgebra.matrixUnit a.2 a.1⟩
  let c := QuantumDefect.dualParity (p a.1) (p a.2)
  have he : embedding.apply g = shifted.apply g + signed c unit := by
    ext i j
    have hu : (signed c unit).entries i j = signed c (unit.entries i j) := by cases c <;> rfl
    rw [entry_add, hu]
    change SuperTensorTrace.diagonalEmbedding g i j =
      (SuperTensorTrace.diagonalEmbedding g i j - signed c (unit.entries i j)) + signed c (unit.entries i j)
    grind
  have hc : (signed c unit)*power k = signed c (unit*power k) := by
    cases c <;> simp [QuantumDefect.signed, Ring.neg_mul]
  have hr : power k * signed c unit = signed c (power k*unit) := by
    cases c <;> simp [QuantumDefect.signed, Ring.mul_neg]
  change g * trace (power k) = trace (power k) * g
  let tr := partialTrace (K := K) (fun _ : I m n => 1)
  have hs : ∀ (c : Bool) (x : Tensor K m n), tr.additive.apply (signed c x) = signed c (tr.additive.apply x) := by
    intro q x
    cases q
    · rfl
    · let f := tr.additive.apply
      have zero : f 0 = 0 := tr.additive.map_zero
      have e := tr.additive.map_add x (-x)
      change f (x + -x) = f x + f (-x) at e
      rw [AddCommGroup.add_neg_cancel, zero] at e
      change f (-x) = -f x
      grind
  rw [← tr.map_left g (power k), ← tr.map_right (power k) g, he,
    Semiring.right_distrib, Semiring.left_distrib, tr.additive.map_add,
    tr.additive.map_add, shifted_commutes_power, hc, hr, hs, hs]
  change trace (power k * shifted.apply g) + signed c (trace (unit * power k)) =
    trace (power k * shifted.apply g) + signed c (trace (power k * unit))
  rw [trace_unit_cycle _ _ _ (power_even k)]

theorem casimir_central (k : Nat) (x : Enveloping K m n) : x * casimir k = casimir k * x := by
  refine Quot.inductionOn x ?_
  intro e
  change mk (S := envelopingRelations m n) e * casimir k = casimir k * mk e
  induction e with
  | scalar c => exact coeff_central _ c _
  | generator a => exact casimir_commutes_generator k a
  | add a b ha hb => rw [mk_add, Semiring.right_distrib, Semiring.left_distrib, ha, hb]
  | neg a ha => rw [mk_neg, Ring.neg_mul, Ring.mul_neg, ha]
  | mul a b ha hb => rw [mk_mul, Semiring.mul_assoc, hb, ← Semiring.mul_assoc, ha, Semiring.mul_assoc]


theorem casimir_even (k : Nat) :
    parityAutomorphism (casimir (K := K) (m := m) (n := n) k) = casimir k := by
  let t := power (K := K) (m := m) (n := n) k
  change parityAutomorphism (SuperTensorTrace.weightedTrace (fun _ => 1) t.entries) =
    SuperTensorTrace.weightedTrace (fun _ => 1) t.entries
  unfold SuperTensorTrace.weightedTrace SuperTensorTrace.summation
  simp only [Semiring.one_mul]
  have fixed (i : I m n) : parityAutomorphism (signed (p i) (t.entries i i)) =
      signed (p i) (t.entries i i) := by
    have e := power_even (K := K) k i i
    change parityAutomorphism (t.entries i i) = _ at e
    simp only [SuperTensorTrace.coefficientParity, Bool.xor_self, QuantumDefect.signed,
      Bool.false_eq_true, ite_false] at e
    cases p i <;> simp [QuantumDefect.signed, parity_neg, e] <;> rfl
  generalize List.finRange (m+n) = ids
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.map_cons, List.sum_cons, parity_add, fixed, ih]

section Symbols

variable {F : Type} [Field F] [IsCharP F 0]

open HamiltonianPBWComparison PBWFiltration
open MatrixSuperalgebra (mMul Matrix)

private def agrees (d : Nat) (x : Enveloping F m n) (y : Symmetric F m n) : Prop :=
  ∃ h : Span true d x, σ d x h = y

private theorem agrees_add {d : Nat} {u u' : Enveloping F m n} {s s' : Symmetric F m n}
    (a : agrees d u s) (b : agrees d u' s') : agrees d (u+u') (s+s') := by
  obtain ⟨hu,eu⟩ := a
  obtain ⟨hv,ev⟩ := b
  exact ⟨.add hu hv, (symbol_add hu hv).trans (by rw [eu,ev])⟩

private theorem agrees_signed (bit : Bool) {d : Nat} {u : Enveloping F m n} {s : Symmetric F m n}
    (a : agrees d u s) : agrees d (signed bit u) (signed bit s) := by
  obtain ⟨hu,eu⟩ := a
  cases bit
  · exact ⟨hu,eu⟩
  · exact ⟨.neg hu,(symbol_neg hu).trans (congrArg Neg.neg eu)⟩

private theorem agrees_mul {d e : Nat} {u u' : Enveloping F m n} {s s' : Symmetric F m n}
    (a : agrees d u s) (b : agrees e u' s') : agrees (d+e) (u*u') (s*s') := by
  obtain ⟨hu,eu⟩ := a
  obtain ⟨hv,ev⟩ := b
  exact ⟨span_mul true hu hv, (symbol_mul_at hu hv rfl _).trans (by rw [eu,ev])⟩

private theorem agrees_sum {I : Type} (indices : List I) (d : Nat)
    (u : I → Enveloping F m n) (s : I → Symmetric F m n)
    (h : ∀ i ∈ indices, agrees d (u i) (s i)) :
    agrees d (SuperTensorTrace.summation indices u) (SuperTensorTrace.summation indices s) := by
  induction indices with
  | nil => exact ⟨.zero,symbol_zero d⟩
  | cons i indices ih =>
    exact agrees_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

def classicalMatrix : Matrix m n (Symmetric F m n) :=
  fun i j => signed (p j) (sGen (i,j))

def classicalCasimir (k : Nat) : Symmetric F m n :=
  SuperTensorTrace.weightedTrace (fun _ => 1) (SugawaraLeadingSymbol.matrixPower classicalMatrix k)

omit [IsCharP F 0] in
private theorem invariant_untwist (i j : I m n) :
    untwistAll (invariant (K := F) (m := m) (n := n)).entries i j =
      signed (p j) (uGen (i,j)) := by
  change parityPower (p j) (signed (p i && p j) (gen (i,j))) = _
  generalize ha : p i = a
  generalize hb : p j = b
  cases b
  · simp [QuantumDefect.signed, parityPower]
    rfl
  · cases a <;>
      simp only [Bool.false_and, Bool.true_and, QuantumDefect.signed, Bool.false_eq_true,
        ite_true, ite_false, parityPower, parity_neg, parity_gen, rootParity, ha, hb,
        Bool.false_xor, Bool.true_xor, Bool.not_true, uGen]

private theorem agrees_untwist_power (k : Nat) (i j : I m n) :
    agrees k (untwistAll (power (K := F) (m := m) (n := n) k).entries i j)
      (SugawaraLeadingSymbol.matrixPower classicalMatrix k i j) := by
  induction k generalizing i j with
  | zero =>
    change agrees 0
      (parityPower (p j) (if i=j then (1 : Enveloping F m n) else 0))
      (if i=j then (1 : Symmetric F m n) else 0)
    by_cases h : i=j
    · simp only [h, ite_true]
      have r : parityPower (p j) (1 : Enveloping F m n) = 1 := by cases p j <;> rfl
      rw [r]
      exact ⟨coeff_span_zero 1,symbol_constant 1⟩
    · simp only [h, ite_false]
      have r : parityPower (p j) (0 : Enveloping F m n) = 0 := by cases p j <;> rfl
      rw [r]
      exact ⟨.zero,symbol_zero 0⟩
  | succ k ih =>
    change agrees (k+1) (untwistAll
      (arbitraryProduct (invariant (K := F)).entries (power k).entries) i j)
      (mMul classicalMatrix (SugawaraLeadingSymbol.matrixPower classicalMatrix k) i j)
    rw [untwistAll_product, mMul, mMul]
    apply agrees_sum
    intro l _
    rw [invariant_untwist]
    have h := agrees_mul
      (agrees_signed (p l) ⟨uGen_span (K := F) (i,l), symbol_generator (K := F) (i,l)⟩)
      (ih l j)
    simpa only [Nat.add_comm 1 k, classicalMatrix] using h

/-- All classical supertraces have central lifts with their exact PBW
symbols. The lifts are themselves finite enveloping supertraces. -/
theorem casimir_symbol (k : Nat) :
    ∃ h : Span true k (casimir (K := F) (m := m) (n := n) k),
      σ k _ h = classicalCasimir k := by
  change agrees k _ _
  unfold classicalCasimir casimir
  change agrees k (SuperTensorTrace.weightedTrace (fun _ => 1) (power k).entries)
    (SuperTensorTrace.weightedTrace (fun _ => 1) (SugawaraLeadingSymbol.matrixPower classicalMatrix k))
  simp only [SuperTensorTrace.weightedTrace, Semiring.one_mul]
  apply agrees_sum
  intro i _
  apply agrees_signed
  have h := agrees_untwist_power (F := F) k i i
  have hp := power_even (K := F) k i i
  have diag : untwistAll (power (K := F) (m := m) (n := n) k).entries i i = (power k).entries i i := by
    change parityPower (p i) ((power k).entries i i) = _
    change parityAutomorphism ((power k).entries i i) = _ at hp
    simp only [SuperTensorTrace.coefficientParity, Bool.xor_self, QuantumDefect.signed,
      Bool.false_eq_true, ite_false] at hp
    cases p i
    · rfl
    · exact hp
  rwa [diag] at h


theorem classical_hamiltonian_casimir (a : Root m n) (k : Nat) :
    SymmetricHamiltonian.hamiltonian a (classicalCasimir (F := F) k) = 0 := by
  obtain ⟨h,hs⟩ := casimir_symbol (F := F) (m := m) (n := n) k
  have top := LinearPBWAction.adjoint_symbol a h
  have commute : LinearPBWAction.adjoint a (casimir (K := F) k) = 0 := by
    unfold LinearPBWAction.adjoint
    have e (b : Bool) : parityPower b (casimir (K := F) (m := m) (n := n) k) = casimir k := by
      cases b
      · rfl
      · exact casimir_even k
    rw [e, casimir_central, AddCommGroup.sub_self]
  calc
    _ = SymmetricHamiltonian.hamiltonian a (σ k _ h) := congrArg _ hs.symm
    _ = σ k _ (LinearPBWAction.adjoint_span a h) := top.symm
    _ = 0 := (symbol_congr (LinearPBWAction.adjoint_span a h) .zero commute).trans (symbol_zero k)


/-- Translated classical trace powers are killed by all transported
linear Hamiltonians at the matching parameter. -/
theorem shifted_hamiltonian_casimir (c : SymmetricTranslation.Offset F m n)
    (t : F) (a : Root m n) (k : Nat) :
    let scaled := fun i => t*c i
    SymmetricTranslation.transported scaled a
      (SymmetricTranslation.shift scaled (classicalCasimir k)) = 0 := by
  dsimp only
  unfold SymmetricTranslation.transported
  rw [SymmetricTranslation.shift_compose]
  have zero : (fun i => -(t*c i) + t*c i) = (fun _ => (0 : F)) := by
    funext i
    exact AddCommGroup.neg_add_cancel _
  rw [zero, SymmetricTranslation.shift_zero, classical_hamiltonian_casimir]
  exact SymmetricTranslation.shift_coeff _ 0

end Symbols

end FiniteSupertraceCenter

#print axioms FiniteSupertraceCenter.power_even
#print axioms FiniteSupertraceCenter.casimir_central
#print axioms FiniteSupertraceCenter.casimir_even
#print axioms FiniteSupertraceCenter.casimir_symbol
#print axioms FiniteSupertraceCenter.classical_hamiltonian_casimir
#print axioms FiniteSupertraceCenter.shifted_hamiltonian_casimir
