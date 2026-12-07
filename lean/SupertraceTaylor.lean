import QuasiderivativeShiftAlgebra

/-! Taylor's formula for the same coefficient family on both the evaluated
current and differentiated finite-supertrace sides. -/
namespace SupertraceTaylor

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open SymmetricDirectionalDerivative SymmetricTranslation
open SugawaraLeadingSymbol

attribute [local instance] Semiring.natCast

set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n
local notation "D[" mu "]" => differentiate (diagonalOffset mu)

private def scale (a : K) (x : Symmetric K m n) : Symmetric K m n := coeff a * x

private theorem scale_zero (a : K) : scale a (0 : Symmetric K m n) = 0 :=
  Semiring.mul_zero _

private theorem scale_add (a : K) (x y : Symmetric K m n) :
    scale a (x+y) = scale a x + scale a y := Semiring.left_distrib _ _ _

private theorem add_scale (a b : K) (x : Symmetric K m n) :
    scale (a+b) x = scale a x + scale b x := by
  simp only [scale, coeff_add, Semiring.right_distrib]

private theorem scale_mul (a : K) (x y : Symmetric K m n) :
    x * scale a y = scale a (x*y) := by
  unfold scale
  rw [← Semiring.mul_assoc, ← TensorPresentation.coeff_central, Semiring.mul_assoc]

private theorem scale_assoc (a b : K) (x : Symmetric K m n) :
    scale a (scale b x) = scale (a*b) x := by simp [scale, Semiring.mul_assoc]

private theorem d_scale (mu : Index m n → K) (a : K) (x : Symmetric K m n) :
    D[mu] (scale a x) = scale a (D[mu] x) := by
  simp only [scale, differentiate_mul, differentiate_coeff, Semiring.zero_mul, AddCommMonoid.zero_add]

private theorem d_diag (mu : Index m n → K) (i j : Index m n) :
    D[mu] (signedUnit (P := 𝒮) i j) = if i=j then coeff (mu i) else 0 := by
  change D[mu] (PBWSupercommutator.signed
    (MatrixSuperalgebra.coordinateParity (m := m) (n := n) j) (gen (i,j))) = _
  have neg (x : Symmetric K m n) : D[mu] (-x) = -(D[mu] x) := by
    have h := differentiate_add (diagonalOffset mu) x (-x)
    rw [AddCommGroup.add_neg_cancel] at h
    change (0 : Symmetric K m n) = _ at h
    grind
  unfold PBWSupercommutator.signed
  split
  · have hh : MatrixSuperalgebra.coordinateParity (m := m) (n := n) j = true := by assumption
    rw [neg, differentiate_gen, even_diagonalOffset, diagonalOffset]
    by_cases h : i=j
    · subst j
      simp only [ite_true, hh, PBWSpanning.signed, coeff_neg, AddCommGroup.neg_neg]
    · simp [h, coeff_zero, AddCommGroup.neg_zero]
  · have hh : MatrixSuperalgebra.coordinateParity (m := m) (n := n) j = false := by
      cases h : MatrixSuperalgebra.coordinateParity (m := m) (n := n) j <;> simp_all
    rw [differentiate_gen, even_diagonalOffset, diagonalOffset]
    by_cases h : i=j
    · subst j
      simp [hh, PBWSpanning.signed]
    · simp [h]

private def entry (_mu : Index m n → K) (i j : Index m n) : Symmetric K m n :=
  signedUnit (P := 𝒮) i j

private def sumEntries (f : Index m n → Symmetric K m n) :=
  SuperTensorTrace.summation (List.finRange (m+n)) f

private theorem entry_sum_map (f g : Index m n → Symmetric K m n) :
    sumEntries (fun i => f i+g i)=sumEntries f + sumEntries g := by
  unfold sumEntries SuperTensorTrace.summation
  generalize List.finRange (m+n) = ids
  induction ids with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i ids ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind

private theorem sum_scale (a : K) (f : Index m n → Symmetric K m n) :
    sumEntries (fun i => scale a (f i))=scale a (sumEntries f) := by
  unfold sumEntries SuperTensorTrace.summation
  generalize List.finRange (m+n) = ids
  induction ids with
  | nil => exact (scale_zero a).symm
  | cons i ids ih => simp only [List.map_cons,List.sum_cons,ih,scale_add]

private theorem d_sum (mu : Index m n → K) (f : Index m n → Symmetric K m n) :
    D[mu] (sumEntries f)=sumEntries (fun i => D[mu] (f i)) := by
  unfold sumEntries SuperTensorTrace.summation
  generalize List.finRange (m+n) = ids
  induction ids with
  | nil => exact differentiate_coeff _ 0
  | cons i ids ih => simp only [List.map_cons,List.sum_cons, differentiate_add,ih]

private theorem sum_map_zero {A : Type} (ls : List A) :
    (ls.map (fun _ => (0 : Symmetric K m n))).sum = 0 := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp only [List.map_cons,List.sum_cons,ih,AddCommMonoid.zero_add]

private theorem sum_diag (a : Index m n) (x : Symmetric K m n) :
    sumEntries (fun b => if a=b then x else 0) = x := by
  unfold sumEntries
  have mem : a ∈ List.finRange (m+n) := List.mem_finRange a
  have distinct := List.nodup_finRange (m+n)
  generalize List.finRange (m+n) = ids at mem distinct ⊢
  induction ids with
  | nil => cases mem
  | cons b ids ih =>
    rw [SuperTensorTrace.summation, List.map_cons,List.sum_cons]
    by_cases e : a=b
    · subst b
      have nmem := (List.nodup_cons.mp distinct).1
      have zeros : List.map (fun b => if a=b then x else 0) ids = List.map (fun _ => 0) ids :=
        List.map_congr_left (fun b hb => ite_eq_right (fun (h : a=b) => nmem (h.symm ▸ hb)))
      rw [ite_eq_left rfl, zeros, sum_map_zero, AddCommMonoid.add_zero]
    · rw [ite_eq_right e, AddCommMonoid.zero_add]
      exact ih ((List.mem_cons.mp mem).resolve_left e) (List.nodup_cons.mp distinct).2

private abbrev coefficient (mu : Index m n → K) (k d : Nat) (i j : Index m n) : Symmetric K m n :=
  classicalCoefficient mu k d i j

theorem coefficient_zero_order (mu : Index m n → K) (k : Nat) (i j : Index m n) :
    coefficient mu (k+1) 0 i j = scale (mu i) (coefficient mu k 0 i j) := by
  unfold coefficient classicalCoefficient
  rw [matrixCoefficient_succ, apply_zero]
  simp [scale, Nat.not_le_of_lt (by decide : 0 < 1), sum_map_zero, AddCommMonoid.add_zero]

theorem coefficient_succ_order (mu : Index m n → K) (k d : Nat) (i j : Index m n) :
    coefficient mu (k+1) (d+1) i j =
      scale (mu i) (coefficient mu k (d+1) i j) +
      sumEntries (fun b => entry mu i b * coefficient mu k d b j) := by
  unfold coefficient classicalCoefficient
  rw [matrixCoefficient_succ, apply_zero]
  simp only [AddCommMonoid.add_zero, Nat.le_add_left 1 d, Nat.add_sub_cancel, ite_true]
  rfl

private theorem d_coefficient_zero_order (mu : Index m n → K) (k : Nat) (i j : Index m n) :
    D[mu] (coefficient mu k 0 i j) = 0 := by
  induction k with
  | zero =>
    unfold coefficient classicalCoefficient
    rw [matrixCoefficient_zero]
    split <;> rfl
  | succ k ih => rw [coefficient_zero_order, d_scale, ih, scale_zero]

private theorem d_side_sum (mu : Index m n → K) (k d : Nat) (i j : Index m n) :
    D[mu] (sumEntries (fun b => entry mu i b * coefficient mu k d b j)) =
      scale (mu i) (coefficient mu k d i j) +
      sumEntries (fun b => entry mu i b * D[mu] (coefficient mu k d b j)) := by
  rw [d_sum]
  simp only [differentiate_mul, entry_sum_map]
  apply congrArg (· + _)
  have he (b : Index m n) :
      D[mu] (entry mu i b) * coefficient mu k d b j =
        if i=b then scale (mu i) (coefficient mu k d i j) else 0 := by
    unfold entry
    rw [d_diag]
    split
    · next eq => cases eq; rfl
    · exact Semiring.zero_mul _
  simp only [he, sum_diag]

theorem derivative_coefficient (mu : Index m n → K) (k d : Nat) (i j : Index m n) :
    D[mu] (coefficient mu k (d+1) i j) =
      scale ((k : K) - (d : K)) (coefficient mu k d i j) := by
  induction k generalizing d i j with
  | zero =>
    have hz : coefficient mu 0 (d+1) i j = 0 := by
      unfold coefficient classicalCoefficient
      rw [matrixCoefficient_zero]
      simp
    rw [hz]
    change 0 = _
    cases d with
    | zero => simp [scale, Semiring.natCast_zero, AddCommGroup.sub_self, Semiring.zero_mul]
    | succ d =>
      unfold coefficient classicalCoefficient
      rw [matrixCoefficient_zero]
      simp [scale_zero]
  | succ k ih =>
    rw [coefficient_succ_order mu k d i j, differentiate_add, d_scale, ih d i j,
      d_side_sum mu k d i j]
    cases d with
    | zero =>
      simp only [d_coefficient_zero_order, Semiring.mul_zero, sumEntries,
        SuperTensorTrace.summation, sum_map_zero, AddCommMonoid.add_zero]
      rw [coefficient_zero_order mu k i j]
      simp only [Semiring.natCast_zero, Semiring.natCast_succ,
        scale_assoc, ← add_scale]
      apply congrArg (fun c => scale c (coefficient mu k 0 i j))
      grind
    | succ d =>
      rw [coefficient_succ_order mu k d i j]
      simp only [ih d, scale_mul, sum_scale, scale_add]
      have h : (Nat.cast (k+1) : K) - Nat.cast (d+1) = (k : K) - (d : K) := by
        simp only [Semiring.natCast_succ]
        grind
      have h' : (k : K) - (d+1 : Nat) + 1 = (k : K) - (d : K) := by
        simp only [Semiring.natCast_succ]
        grind
      have hscale : (mu i) * ((k : K) - (d+1 : Nat)) + mu i = ((k : K) - (d : K)) * mu i := by
        rw [CommRing.mul_comm _ (mu i), ← h', Semiring.left_distrib, Semiring.mul_one]
      simp only [h, ← AddCommMonoid.add_assoc, scale_assoc, ← add_scale, hscale]


theorem coefficient_above (mu : Index m n → K) (k d : Nat) (i j : Index m n)
    (degree : k < d) : coefficient mu k d i j = 0 := by
  induction k generalizing d i j with
  | zero =>
    unfold coefficient classicalCoefficient
    rw [matrixCoefficient_zero]
    simp [Nat.ne_of_gt degree]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [coefficient_succ_order, ih (d+1) i j (by omega), scale_zero]
      have h (b : Index m n) : coefficient mu k d b j = 0 := ih d b j (by omega)
      simp only [h, Semiring.mul_zero, sumEntries, SuperTensorTrace.summation, sum_map_zero,
        AddCommMonoid.zero_add]

private theorem coefficient_top (mu : Index m n → K) (k : Nat) (i j : Index m n) :
    coefficient mu k k i j = matrixPower FiniteSupertraceCenter.classicalMatrix k i j := by
  induction k generalizing i j with
  | zero =>
    unfold coefficient classicalCoefficient
    rw [matrixCoefficient_zero]
    simp only [eq_self, and_true]
    rfl
  | succ k ih =>
    rw [coefficient_succ_order, coefficient_above mu k (k+1) i j (by omega), scale_zero,
      AddCommMonoid.zero_add, matrixPower, MatrixSuperalgebra.mMul]
    simp only [ih, sumEntries, SuperTensorTrace.summation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    rfl

private abbrev sign := @PBWSupercommutator.signed
private abbrev parity (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i

private theorem scale_sign (a : K) (bit : Bool) (x : Symmetric K m n) :
    sign bit (scale a x) = scale a (sign bit x) := by
  cases bit
  · rfl
  · exact (Ring.mul_neg _ _).symm

private theorem derivative_sign (mu : Index m n → K) (bit : Bool) (x : Symmetric K m n) :
    D[mu] (sign bit x) = sign bit (D[mu] x) := by
  cases bit
  · rfl
  · have h := differentiate_add (diagonalOffset mu) x (-x)
    rw [AddCommGroup.add_neg_cancel] at h
    change (0 : Symmetric K m n) = _ at h
    change D[mu] (-x) = -(D[mu] x)
    grind

theorem derivative_trace_coefficient (mu : Index m n → K) (k d : Nat) :
    D[mu] (classicalTraceCoefficient mu k (d+1)) =
      scale ((k : K) - (d : K)) (classicalTraceCoefficient mu k d) := by
  change D[mu] (sumEntries (fun i => sign (parity i) (coefficient mu k (d+1) i i))) =
     scale _ (sumEntries (fun i => sign (parity i) (coefficient mu k d i i)))
  simp only [d_sum, derivative_sign, derivative_coefficient, scale_sign, sum_scale]

theorem trace_coefficient_top (mu : Index m n → K) (k : Nat) :
    classicalTraceCoefficient mu k k = FiniteSupertraceCenter.classicalCasimir k := by
  change sumEntries (fun i => sign (parity i) (coefficient mu k k i i)) =
    SuperTensorTrace.weightedTrace (fun _ => 1) (matrixPower FiniteSupertraceCenter.classicalMatrix k)
  simp only [coefficient_top, SuperTensorTrace.weightedTrace, Semiring.one_mul, sumEntries]
  apply congrArg (SuperTensorTrace.summation (List.finRange (m+n)))
  funext i
  change sign (parity i) _ = QuantumDefect.signed (parity i) _
  cases parity i <;> rfl

/-- Iteration gives the factorial times the coefficient of the scalar
shift in the trace, with coefficient indexed by its remaining degree. -/
theorem derivative_taylor (mu : Index m n → K) (d r : Nat) :
    QuasiderivativeShiftAlgebra.classicalIterate mu d r =
      scale (Nat.cast (PBWDeletion.factorial r)) (classicalTraceCoefficient mu (d+r) d) := by
  induction r generalizing d with
  | zero =>
    change FiniteSupertraceCenter.classicalCasimir d = scale (Nat.cast 1) (classicalTraceCoefficient mu d d)
    rw [trace_coefficient_top]
    simp [scale, Semiring.natCast_one, Semiring.one_mul]
  | succ r ih =>
    have h : d+(r+1) = (d+1)+r := by omega
    calc
      _ = D[mu] (QuasiderivativeShiftAlgebra.classicalIterate mu (d+1) r) := by
        unfold QuasiderivativeShiftAlgebra.classicalIterate
        rw [QuantumDefect.iterate, h]
        rfl
      _ = _ := by
        rw [ih (d+1), d_scale, derivative_trace_coefficient, scale_assoc, ← h]
        have hr : ((Nat.cast (d+(r+1)) : K) - Nat.cast d) = Nat.cast (r+1) := by
          simp only [Semiring.natCast_add]
          grind
        rw [hr, CommRing.mul_comm, PBWDeletion.factorial, Semiring.natCast_mul]

variable [IsCharP K 0]

theorem quantum_taylor_symbol (mu : Index m n → K) (d r : Nat) :
    ∃ h : PBWFiltration.Span true d
        (QuasiderivativeShiftAlgebra.quantumIterate mu (FiniteSupertraceCenter.casimir (d+r)) r),
      σ d _ h = scale (Nat.cast (PBWDeletion.factorial r)) (classicalTraceCoefficient mu (d+r) d) := by
  obtain ⟨hb,hs⟩ := FiniteSupertraceCenter.casimir_symbol (F := K) (m := m) (n := n) (d+r)
  obtain ⟨h,hh⟩ := QuasiderivativeSymbols.directional_iterate mu r d _ hb
  refine ⟨h,?_⟩
  exact hh.trans ((congrArg (fun x => QuantumDefect.iterate (D[mu]) x r) hs).trans
    (derivative_taylor mu d r))


private theorem factorial_nonzero (r : Nat) : PBWDeletion.factorial r ≠ 0 := by
  induction r with
  | zero => decide
  | succ r ih => exact Nat.mul_ne_zero (Nat.succ_ne_zero r) ih

/-- All trace coefficients occurring on the one-point side admit
quasiderivative lifts with exactly the same PBW symbol. -/
theorem one_point_symbol_lift (mu : Index m n → K) (d r : Nat) :
    ∃ (x : Enveloping K m n) (h : PBWFiltration.Span true d x),
      QuasiderivativeShiftAlgebra.QuantumGenerated mu x ∧
        σ d x h = classicalTraceCoefficient mu (d+r) d := by
  have generated := QuasiderivativeShiftAlgebra.ClassicalGenerated.differentiate (mu := mu) d r
  let f : K := Nat.cast (PBWDeletion.factorial r)
  have fne : f ≠ 0 := Field.natCast_ne_zero (factorial_nonzero r)
  have prod := QuasiderivativeShiftAlgebra.ClassicalGenerated.mul
    (.scalar (mu := mu) (f⁻¹)) generated
  rw [Nat.zero_add] at prod
  rw [derivative_taylor] at prod
  have normalized : (coeff (f⁻¹) : Symmetric K m n) *
      scale f (classicalTraceCoefficient mu (d+r) d) =
      classicalTraceCoefficient mu (d+r) d := by
    change scale (f⁻¹) (scale f _) = _
    rw [scale_assoc, Field.inv_mul_cancel fne]
    exact Semiring.one_mul _
  rw [normalized] at prod
  exact QuasiderivativeShiftAlgebra.lift_classical_generated mu prod

end SupertraceTaylor

#print axioms SupertraceTaylor.derivative_coefficient
#print axioms SupertraceTaylor.derivative_taylor
#print axioms SupertraceTaylor.quantum_taylor_symbol
#print axioms SupertraceTaylor.one_point_symbol_lift
