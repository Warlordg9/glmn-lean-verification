import EvaluatedTraceCartan
import TraceMomentsAssembly
import FilteredCentralizer

/-! The concrete one-point filtered algebra. Lifting its Cartan and
quadratic generators needs no assumption of affine centrality. -/
namespace EvaluatedTraceAlgebra

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open EvaluatedTraceCartan (cartan scale weight cartan_add cartan_zero cartan_scale
  cartan_coeff cartan_mul cartan_generator cartan_commutator)
open ShiftCentralizerAssembly QuasiderivativeShiftAlgebra
open SugawaraLeadingSymbol (Index quantumTraceCoefficient quantumTraceCoefficient_span
  quantumTraceCoefficient_symbol classicalTraceCoefficient)
open PBWBasisCoordinates (sumAt)

attribute [local instance] Semiring.natCast
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Index m n
local notation "𝒰" => U K m n
local notation "𝒮" => S K m n

private abbrev combinationU (xs : List (K × RootWord m n)) : 𝒰 := combination true xs

private abbrev wordU (w : List (Root m n)) : 𝒰 := uWord w

inductive Generated (mu : I → K) : 𝒰 → Prop
  | scalar (a : K) : Generated mu (coeff a)
  | trace (k d : Nat) : Generated mu (quantumTraceCoefficient mu k d)
  | add {x y : 𝒰} : Generated mu x → Generated mu y → Generated mu (x+y)
  | mul {x y : 𝒰} : Generated mu x → Generated mu y → Generated mu (x*y)

omit [IsCharP K 0] in
theorem generated_scale (mu : I → K) (a : K) {x : 𝒰} (hx : Generated mu x) :
    Generated mu (scale a x) := .mul (.scalar a) hx

omit [IsCharP K 0] in
theorem generated_sub (mu : I → K) {x y : 𝒰} (hx : Generated mu x) (hy : Generated mu y) :
    Generated mu (x-y) := by
  have neg := generated_scale mu (-1) hy
  change Generated mu ((coeff (-1 : K) : 𝒰)*y) at neg
  rw [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul] at neg
  rw [AddCommGroup.sub_eq_add_neg]
  exact .add hx neg

omit [IsCharP K 0] in
theorem neutral (mu : I → K) {x : 𝒰} (hx : Generated mu x) (h : I) : cartan h x=0 := by
  induction hx with
  | scalar a => exact cartan_coeff h a
  | trace k d => exact EvaluatedTraceCartan.trace_commutes_cartan mu k d h
  | add _ _ ax ay => rw [cartan_add,ax,ay,AddCommMonoid.zero_add]
  | mul _ _ ax ay => rw [cartan_mul,ax,ay,Semiring.zero_mul,Semiring.mul_zero,
      AddCommMonoid.zero_add]

theorem lift_classical (mu : I → K) {d : Nat} {s : 𝒮}
    (hs : ClassicalGenerated mu d s) :
    ∃ (x : 𝒰) (hx : Span true d x), Generated mu x ∧ σ d x hx=s := by
  induction hs with
  | scalar a => exact ⟨coeff a,coeff_span_zero a,.scalar a,symbol_constant a⟩
  | differentiate d r =>
    let a : K := Nat.cast (PBWDeletion.factorial r)
    let y := quantumTraceCoefficient mu (d+r) d
    have hb : Span true d y := quantumTraceCoefficient_span mu (d+r) d
    have ht : σ d y hb = classicalTraceCoefficient mu (d+r) d :=
      quantumTraceCoefficient_symbol mu (d+r) d
    refine ⟨scale a y,.smul ⟨a,rfl⟩ hb,generated_scale mu a (.trace _ _),?_⟩
    exact (symbol_scale a hb).trans ((congrArg (fun c : 𝒮 => (coeff a : 𝒮)*c) ht).trans
      (SupertraceTaylor.derivative_taylor mu d r).symm)
  | add _ _ ix iy =>
    obtain ⟨x,hx,gx,sx⟩ := ix
    obtain ⟨y,hy,gy,sy⟩ := iy
    exact ⟨x+y,.add hx hy,.add gx gy,(symbol_add hx hy).trans (by rw [sx,sy])⟩
  | mul _ _ ix iy =>
    obtain ⟨x,hx,gx,sx⟩ := ix
    obtain ⟨y,hy,gy,sy⟩ := iy
    exact ⟨x*y,span_mul true hx hy,.mul gx gy,(symbol_mul_at hx hy rfl _).trans (by rw [sx,sy])⟩

omit [IsCharP K 0] in
private theorem scalar_combination (xs : List (K × RootWord m n))
    (lengths : ∀ t ∈ xs, t.2.val.length=0) :
    ∃ c : K, combinationU xs=coeff c := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons t xs ih =>
    obtain ⟨c,hc⟩ := ih (fun u hu => lengths u (by simp [hu]))
    have short : t.2.val=[] := List.length_eq_zero_iff.1 (lengths t (by simp))
    refine ⟨t.1+c,?_⟩
    change scale t.1 (wordU t.2.val)+combinationU xs=_
    rw [short]
    change scale t.1 1+combinationU xs=_
    unfold scale
    rw [Semiring.mul_one,hc,coeff_add]

omit [IsCharP K 0] in
private theorem scalar_of_zeroth {x : 𝒰} (bound : Span true 0 x) :
    ∃ c : K, x=coeff c := by
  obtain ⟨xs,lengths,eq⟩ := (span_iff_combination true 0 x).1 bound
  obtain ⟨c,he⟩ := scalar_combination xs (fun t ht => Nat.eq_zero_of_le_zero (lengths t ht))
  exact ⟨c,eq.symm.trans he⟩

theorem contains_diagonal (mu : I → K) (simple : Function.Injective mu) (i : I) :
    Generated mu (uGen (i,i) : 𝒰) := by
  obtain ⟨x,hx,gx,ex⟩ := lift_classical mu (TraceMomentsAssembly.diagonal_generated mu simple i)
  have he : σ 1 (uGen (i,i) : 𝒰) (uGen_span _) = σ 1 x hx :=
    (symbol_generator (i,i)).trans ex.symm
  have b : Span true 0 (uGen (i,i)-x) :=
    difference_below_of_symbol_eq 1 _ _ (uGen_span _) hx he
  obtain ⟨c,hc⟩ := scalar_of_zeroth b
  have sum : uGen (i,i)=x+coeff c := by grind
  rw [sum]
  exact .add gx (.scalar c)

private theorem bounded_distinct_combination {x : 𝒰} (bound : Span true 1 x) :
    ∃ xs : List (K × RootWord m n), (xs.map Prod.snd).Nodup ∧
      (∀ a ∈ xs, a.2.val.length≤1) ∧ combinationU xs=x := by
  obtain ⟨zs,distinct,eq⟩ := PBWBasisCoordinates.finite_combination true x
  let keep := fun w : RootWord m n => decide (w.val.length ≤ 1)
  let xs := zs.filter (fun t => keep t.2)
  have hz : Below true 2 (combination true zs) := eq.symm ▸ bound
  have high := (PBWBasisCoordinates.below_combination_iff_sumAt true
    (MatrixPBWTheorem.independent true) 2 zs).1 hz
  refine ⟨xs,(List.filter_sublist.map Prod.snd).nodup distinct,?_ ,?_⟩
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.1 ha).2
  · rw [← eq]
    apply (PBWBasisCoordinates.combination_eq_iff_sumAt true (MatrixPBWTheorem.independent true) _ _).2
    intro w
    change sumAt (zs.filter (fun t => keep t.2)) w=_
    rw [PBWBasisCoordinates.sumAt_filter]
    by_cases small : w.val.length ≤ 1
    · simp [keep,small]
    · have h := high w (by omega)
      simp [keep,small,h]

private def shortWeight (h : I) (w : List (Root m n)) : K :=
  match w with
  | [a] => weight h a.1 a.2
  | _ => 0

omit [IsCharP K 0] in
private theorem cartan_short_word (h : I) (w : List (Root m n)) (small : w.length≤1) :
    cartan h (wordU (K := K) w) = scale (shortWeight h w) (wordU w) := by
  cases w with
  | nil =>
    change cartan h (coeff (1 : K) : 𝒰)=scale 0 1
    rw [cartan_coeff]
    exact (Semiring.zero_mul _).symm
  | cons a t =>
    cases t with
    | nil =>
      simp only [wordU,uWord,MatrixPBWSpanning.unit,PBWFiltration.wordValue,PBWSpanning.wordValue,
        Semiring.mul_one,shortWeight]
      exact cartan_generator h a.1 a.2
    | cons b t => simp at small

private def weightedEntries (h : I) (xs : List (K × RootWord m n)) :=
  xs.map (fun x => (x.1*shortWeight h x.2.val,x.2))

omit [IsCharP K 0] in
private theorem cartan_combination (h : I) (xs : List (K × RootWord m n))
    (small : ∀ t ∈ xs, t.2.val.length≤1) :
    cartan h (combinationU xs)=combinationU (weightedEntries h xs) := by
  induction xs with
  | nil => exact cartan_zero h
  | cons a xs ih =>
    change cartan h (scale a.1 (wordU (K := K) a.2.val)+combinationU xs) =
      scale (a.1*shortWeight h a.2.val) (wordU a.2.val)+combinationU (weightedEntries h xs)
    rw [cartan_add,cartan_scale,cartan_short_word h _ (small a (by simp)),
      ih (fun t ht => small t (by simp [ht]))]
    simp only [scale,coeff_mul,Semiring.mul_assoc]

theorem generated_of_low_neutral (mu : I → K) (simple : Function.Injective mu) {x : 𝒰}
    (bound : Span true 1 x) (zeroWeight : ∀ h : I, cartan h x=0) : Generated mu x := by
  obtain ⟨xs,distinct,small,eq⟩ := bounded_distinct_combination bound
  have kills (h : I) (t : K × RootWord m n) (ht : t∈xs) :
      t.1*shortWeight h t.2.val=0 := by
    have e : combinationU (weightedEntries h xs)=0 :=
      (cartan_combination h xs small).symm.trans (eq ▸ zeroWeight h)
    have dz : ((weightedEntries h xs).map Prod.snd).Nodup := by
      simpa only [weightedEntries,List.map_map,Function.comp_def] using distinct
    have mem : (t.1*shortWeight h t.2.val,t.2) ∈ weightedEntries h xs :=
      List.mem_map.2 ⟨t,ht,rfl⟩
    have hz := (PBWBasisCoordinates.combination_eq_zero_iff_sumAt true
      (MatrixPBWTheorem.independent true) _).1 e t.2
    rwa [PBWBasisCoordinates.sumAt_distinct_entry _ _ dz mem] at hz
  have term (t : K × RootWord m n) (ht : t ∈ xs) :
      Generated mu (scale t.1 (wordU t.2.val)) := by
    have size := small t ht
    cases ew : t.2.val with
    | nil =>
      change Generated mu ((coeff t.1 : 𝒰)*1)
      rw [Semiring.mul_one]
      exact .scalar t.1
    | cons a tail =>
      have tailEmpty : tail=[] := by
        rw [ew,List.length_cons] at size
        exact List.length_eq_zero_iff.1 (by omega)
      subst tail
      change Generated mu (scale t.1 ((uGen a : 𝒰) * 1))
      rw [Semiring.mul_one]
      by_cases diag : a.1=a.2
      · have ae : a=(a.1,a.1) := Prod.ext rfl diag.symm
        exact generated_scale mu t.1 (ae ▸ (contains_diagonal mu simple a.1))
      · have hc := kills a.1 t ht
        rw [ew] at hc
        have sub : (1:K)-0=1 := by grind
        simp only [shortWeight,weight,eq_self,ite_true,diag,ite_false,sub,Semiring.mul_one] at hc
        rw [hc]
        change Generated mu ((coeff (0 : K) : 𝒰)*(uGen a : 𝒰))
        rw [coeff_zero,Semiring.zero_mul]
        exact .scalar 0
  rw [← eq]
  clear eq bound zeroWeight distinct small kills x
  induction xs with
  | nil => exact .scalar 0
  | cons a xs ih =>
    change Generated mu (scale a.1 (wordU a.2.val)+combinationU xs)
    exact .add (term a (by simp)) (ih fun t ht => term t (by simp [ht]))

theorem contains_T (mu : I → K) (simple : Function.Injective mu) (i : I) :
    Generated mu (QuadraticShiftSymbols.T mu i) := by
  let a : K := QuantumDefect.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) (1 : K)
  have g : ClassicalGenerated mu 2 ((coeff a : 𝒮)*QuadraticShiftSymbols.G mu i) := by
    have h := ClassicalGenerated.mul (.scalar (mu := mu) a) (TraceMomentsAssembly.quadratic_generated mu simple i)
    simpa only [Nat.zero_add] using h
  obtain ⟨x,hx,hgx,hxs⟩ := lift_classical mu g
  let T := QuadraticShiftSymbols.T mu i
  have top : σ 2 T (QuadraticShiftSymbols.T_degree mu i)=σ 2 x hx :=
    (QuadraticShiftSymbols.T_gradedSymbol mu i).trans hxs.symm
  have lower : Span true 1 (T-x) :=
    difference_below_of_symbol_eq 2 _ _ (QuadraticShiftSymbols.T_degree mu i) hx top
  have hneutral (h : I) : cartan h (T-x)=0 := by
    change LinearPBWAction.adjoint (h,h) (T-x)=0
    rw [LinearPBWAction.adjoint_sub]
    change cartan h T - cartan h x=0
    rw [neutral _ hgx,cartan_commutator]
    have t : T*uGen (h,h)-uGen (h,h)*T=0 :=
      QuadraticShiftCommutativity.T_commutes_cartan mu i h
    grind
  have d := generated_of_low_neutral mu simple lower hneutral
  have add := Generated.add d hgx
  have eq : T-x+x=T := by grind
  rwa [eq] at add


def TraceCommutation (mu : I → K) : Prop :=
  ∀ k d l e, quantumTraceCoefficient mu k d * quantumTraceCoefficient mu l e =
    quantumTraceCoefficient mu l e * quantumTraceCoefficient mu k d

omit [IsCharP K 0] in
private theorem generated_commutes_with (mu : I → K) (z : 𝒰)
    (commutes_trace : ∀ k d, z*quantumTraceCoefficient mu k d=quantumTraceCoefficient mu k d*z)
    {x : 𝒰} (hx : Generated mu x) : z*x=x*z := by
  induction hx with
  | scalar a => exact (TensorPresentation.coeff_central _ a z).symm
  | trace k d => exact commutes_trace k d
  | add _ _ ax ay => simp only [Semiring.left_distrib,Semiring.right_distrib,ax,ay]
  | mul _ _ ax ay => rw [← Semiring.mul_assoc,ax,Semiring.mul_assoc,ay,← Semiring.mul_assoc]

omit [IsCharP K 0] in
theorem commutative (mu : I → K) (h : TraceCommutation mu)
    {x y : 𝒰} (hx : Generated mu x) (hy : Generated mu y) : x*y=y*x := by
  exact generated_commutes_with mu x (fun k d =>
    (generated_commutes_with mu _ (h k d) hx).symm) hy

theorem inside_quantum_kernel (mu : I → K) (simple : Function.Injective mu)
    (h : TraceCommutation mu) {x : 𝒰} (hx : Generated mu x) : QuantumKernel mu x :=
  fun i => commutative mu h (contains_T mu simple i) hx

def HomogeneousClassicalEquality (mu : I → K) : Prop :=
  ∀ d (s : 𝒮), SymmetricHomogeneousPieces.Homogeneous d s →
    ClassicalKernel mu s → ClassicalGenerated mu d s

theorem eq_quantum_kernel (mu : I → K) (simple : Function.Injective mu)
    (written_classical : HomogeneousClassicalEquality mu) (commute : TraceCommutation mu) :
    ∀ x : 𝒰, Generated mu x ↔ QuantumKernel mu x :=
  eq_of_homogeneous_lifts mu (Generated mu) (fun _ _ => .add)
    (fun _ => inside_quantum_kernel mu simple commute)
    (fun d s homogeneous kernel => lift_classical mu (written_classical d s homogeneous kernel))

/-- The two concrete generated algebras and the entire ordinary
commutant are identified as soon as the classical generation and
evaluated trace commutativity inputs have been supplied. -/
theorem equality_and_maximality (mu : I → K) (simple : Function.Injective mu)
    (written_classical : HomogeneousClassicalEquality mu) (commute : TraceCommutation mu) :
    (∀ x : 𝒰, QuantumGenerated mu x ↔ Generated mu x) ∧
    (∀ x : 𝒰, Generated mu x ↔ QuantumKernel mu x) ∧
    (∀ (B : 𝒰 → Prop), (∀ x, Generated mu x → B x) →
      (∀ a b, B a → B b → a*b=b*a) → ∀ x, B x → Generated mu x) := by
  have evaluated := eq_quantum_kernel mu simple written_classical commute
  have quasi := QuasiderivativeShiftAlgebra.eq_quantum_kernel mu simple written_classical
  exact ⟨fun x => (quasi x).trans (evaluated x).symm,evaluated,
    FilteredCentralizer.maximal_of_eq_commutant _ _ (contains_T mu simple) evaluated⟩

end EvaluatedTraceAlgebra

#print axioms EvaluatedTraceAlgebra.lift_classical
#print axioms EvaluatedTraceAlgebra.contains_diagonal
#print axioms EvaluatedTraceAlgebra.generated_of_low_neutral
#print axioms EvaluatedTraceAlgebra.contains_T
#print axioms EvaluatedTraceAlgebra.equality_and_maximality
