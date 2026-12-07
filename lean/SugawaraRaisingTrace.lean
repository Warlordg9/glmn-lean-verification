import MatrixPowerCommutator
import SugawaraRaisingContraction
import WittVacuumSeries
import SingularVacuumClosure
import SugawaraNormalGrouping

/-! Raising an affine supertrace yields combinations of traces of
strictly lower powers, up to series whose coefficients lie in the
vacuum ideal. -/
namespace SugawaraRaisingTrace

open Lean.Grind TensorPresentation
open MatrixSuperalgebra (Matrix mMul mMul_assoc sumAdd sumNeg leftSum rightSum)
open CurrentSeriesOperators (Operator Series constant vacuum monomial)
open CriticalAffineVacuum (Affine current VacuumIdeal)
open SingularVacuumClosure (SingularRep)
open SugawaraLeadingSymbol (matrixPower)
open SugawaraZeroMode (supertrace Covariant)
open AffineTranslation (Extended mode modeMatrix includeAffine currentMatrix currentSupertrace tau)
open WittVacuumSeries (tauAction energyAction raiseAction)
open MatrixPowerCommutator (comm entrywise cuts)

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSimpArgs false

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒱" => Affine K m n
local notation "𝒳" => Extended K m n
local notation "𝒫" => CriticalAffineVacuum.relations K m n
local notation "𝒪" => Operator 𝒫
local notation "𝒮" => Series 𝒫
local notation "𝓛" => List.finRange (m+n)
private abbrev I (m n : Nat) := Fin (m+n)
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev sg {R : Type} [Ring R] := @PBWSupercommutator.signed R _
private abbrev plainEval := QuantumDefect.Evaluation 𝒳 𝒪

/-- The extension is represented on affine coefficient sequences with
translation acting by the concrete Witt translation operator. -/
structure Realization where
  model : plainEval (K := K) (m := m) (n := n)
  scalar : ∀ a : K, model.apply (coeff a)=constant (coeff a)
  tau : model.apply AffineTranslation.tau=tauAction
  current : ∀ (a : Root m n) (r : Int), model.apply (mode a r)=constant (CriticalAffineVacuum.current a r)

private theorem map_zero (M : Realization (K := K) (m := m) (n := n)) : M.model.apply 0=0 := by
  have h := M.model.map_add 0 0
  rw [Semiring.add_zero] at h
  grind

private theorem map_neg (M : Realization (K := K) (m := m) (n := n)) (x : 𝒳) :
    M.model.apply (-x)= -M.model.apply x := by
  have h := M.model.map_add x (-x)
  rw [AddCommGroup.add_neg_cancel,map_zero] at h
  grind

private theorem map_sub (M : Realization (K := K) (m := m) (n := n)) (x y : 𝒳) :
    M.model.apply (x-y)=M.model.apply x-M.model.apply y := by
  simp only [AddCommGroup.sub_eq_add_neg,M.model.map_add,map_neg]

private theorem map_sign (M : Realization (K := K) (m := m) (n := n)) (b : Bool) (x : 𝒳) :
    M.model.apply (sg b x)=sg b (M.model.apply x) := by cases b <;> first | rfl | exact map_neg M x

private theorem map_sum (M : Realization (K := K) (m := m) (n := n))
    {J : Type} (ls : List J) (f : J → 𝒳) :
    M.model.apply (ls.map f).sum=(ls.map (fun j => M.model.apply (f j))).sum := by
  induction ls with
  | nil => exact map_zero M
  | cons j ls ih =>
    simp only [List.map_cons,List.sum_cons,M.model.map_add,ih]

def matrix (M : Realization (K := K) (m := m) (n := n)) (B : Matrix m n 𝒳) : Matrix m n 𝒪 :=
  fun i j => M.model.apply (B i j)

theorem matrix_mul (M : Realization (K := K) (m := m) (n := n)) (B C : Matrix m n 𝒳) :
    matrix M (mMul B C)=mMul (matrix M B) (matrix M C) := by
  funext i j
  unfold matrix mMul
  rw [map_sum]
  simp only [M.model.map_mul]

theorem matrix_power (M : Realization (K := K) (m := m) (n := n)) (B : Matrix m n 𝒳) (k : Nat) :
    matrix M (matrixPower B k)=matrixPower (matrix M B) k := by
  induction k with
  | zero =>
    funext i j
    change M.model.apply (if i=j then 1 else 0)=if i=j then 1 else 0
    by_cases h : i=j <;> simp only [h,ite_true,ite_false,M.model.map_one,map_zero]
  | succ k ih =>
    simp only [matrixPower,matrix_mul,ih]

theorem matrix_trace (M : Realization (K := K) (m := m) (n := n)) (B : Matrix m n 𝒳) :
    M.model.apply (supertrace B)=supertrace (matrix M B) := by
  unfold supertrace matrix
  rw [map_sum]
  simp only [map_sign]

def PreservesIdeal (F : 𝒪) : Prop :=
  ∀ f : 𝒮, (∀ q, VacuumIdeal (f q)) → ∀ q, VacuumIdeal (F.apply f q)

def PreservesSingular (F : 𝒪) : Prop :=
  ∀ f : 𝒮, (∀ q, SingularRep (f q)) → ∀ q, SingularRep (F.apply f q)

abbrev HasIdealVacuum (F : 𝒪) : Prop := ∀ q, VacuumIdeal (F.apply vacuum q)
abbrev HasSingularVacuum (F : 𝒪) : Prop := ∀ q, SingularRep (F.apply vacuum q)

private theorem ideal_zero : PreservesIdeal (0 : 𝒪) :=
  fun _ _ _ => by
    change VacuumIdeal ((0:𝒱)*_)
    rw [Semiring.zero_mul]
    exact .zero
private theorem ideal_add {X Y : 𝒪} (x : PreservesIdeal X) (y : PreservesIdeal Y) :
    PreservesIdeal (X+Y) := fun f hf q => .add (x f hf q) (y f hf q)
private theorem ideal_neg {X : 𝒪} (x : PreservesIdeal X) :
    PreservesIdeal (-X) := fun f hf q => .neg (x f hf q)
private theorem ideal_mul {X Y : 𝒪} (x : PreservesIdeal X) (y : PreservesIdeal Y) :
    PreservesIdeal (X*Y) := fun f hf q => x _ (y f hf) q

private theorem ideal_constant (a : 𝒱) : PreservesIdeal (constant a) :=
  fun _ h q => .leftMul _ (h q)

theorem model_preservesIdeal (M : Realization (K := K) (m := m) (n := n)) (x : 𝒳) :
    PreservesIdeal (M.model.apply x) := by
  refine Quot.inductionOn x ?_
  intro e
  change PreservesIdeal (M.model.apply (mk e))
  induction e with
  | scalar a =>
    change PreservesIdeal (M.model.apply (coeff a))
    rw [M.scalar]
    exact ideal_constant _
  | generator a =>
    cases a with
    | none =>
      change PreservesIdeal (M.model.apply tau)
      rw [M.tau]
      exact WittVacuumSeries.tau_preserves_ideal
    | some a =>
      rcases a with ⟨a,r⟩
      change PreservesIdeal (M.model.apply (mode a r))
      rw [M.current]
      exact ideal_constant _
  | add a b ha hb =>
    rw [mk_add,M.model.map_add]
    exact ideal_add ha hb
  | neg a ha =>
    rw [mk_neg,map_neg]
    exact ideal_neg ha
  | mul a b ha hb =>
    rw [mk_mul,M.model.map_mul]
    exact ideal_mul ha hb

private theorem ideal_vacuum_add {A B : 𝒪} (ha : HasIdealVacuum A) (hb : HasIdealVacuum B) :
    HasIdealVacuum (A+B) := fun _ => .add (ha _) (hb _)
private theorem ideal_vacuum_neg {A : 𝒪} (ha : HasIdealVacuum A) :
    HasIdealVacuum (-A) := fun _ => .neg (ha _)
private theorem ideal_vacuum_zero : HasIdealVacuum (0:𝒪) := fun _ => by
  change VacuumIdeal ((0:𝒱)*_)
  rw [Semiring.zero_mul]
  exact .zero

private theorem ideal_vacuum_sum {J : Type} (ls : List J) (f : J → 𝒪)
    (h : ∀ j ∈ ls, HasIdealVacuum (f j)) : HasIdealVacuum (ls.map f).sum := by
  induction ls with
  | nil => exact ideal_vacuum_zero
  | cons j ls ih =>
    exact ideal_vacuum_add (h j (by simp)) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem ideal_vacuum_signed {A : 𝒪} (h : HasIdealVacuum A) (bit : Bool) :
    HasIdealVacuum (sg bit A) := by cases bit <;> first | exact h | exact ideal_vacuum_neg h

private theorem ideal_vacuum_mul {A B : 𝒪} (ha : PreservesIdeal A) (hb : HasIdealVacuum B) :
    HasIdealVacuum (A*B) := fun q => ha _ hb q

private theorem singular_of_ideal {A : 𝒪} (h : HasIdealVacuum A) : HasSingularVacuum A :=
  fun q _ _ _ => .leftMul _ (h q)
private theorem singular_vacuum_add {A B : 𝒪} (h : HasSingularVacuum A) (h' : HasSingularVacuum B) :
    HasSingularVacuum (A+B) := fun q => SingularVacuumClosure.add_singular (h q) (h' q)
private theorem singular_vacuum_neg {A : 𝒪} (h : HasSingularVacuum A) :
    HasSingularVacuum (-A) := fun q => SingularVacuumClosure.neg_singular (h q)
private theorem singular_vacuum_sub {A B : 𝒪} (h : HasSingularVacuum A) (h' : HasSingularVacuum B) :
    HasSingularVacuum (A-B) := by
  rw [AddCommGroup.sub_eq_add_neg]
  exact singular_vacuum_add h (singular_vacuum_neg h')

private theorem singular_vacuum_sum {J : Type} (ls : List J) (f : J → 𝒪)
    (h : ∀ j ∈ ls, HasSingularVacuum (f j)) : HasSingularVacuum (ls.map f).sum := by
  induction ls with
  | nil => exact singular_of_ideal ideal_vacuum_zero
  | cons j ls ih =>
    exact singular_vacuum_add (h j (by simp)) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem singular_constant {x : 𝒱} (hx : SingularRep x) :
    PreservesSingular (constant x) :=
  fun _ hf q => SingularVacuumClosure.mul_singular hx (hf q)

private theorem singular_vacuum_product {A B : 𝒪} (h : PreservesSingular A) (h' : HasSingularVacuum B) :
    HasSingularVacuum (A*B) := fun q => h _ h' q

private theorem preserved_singular_mul {X Y : 𝒪} (x : PreservesSingular X) (y : PreservesSingular Y) :
    PreservesSingular (X*Y) := fun f hf q => x _ (y f hf) q
private theorem preserved_singular_add {X Y : 𝒪} (x : PreservesSingular X) (y : PreservesSingular Y) :
    PreservesSingular (X+Y) :=
  fun f hf q => SingularVacuumClosure.add_singular (x f hf q) (y f hf q)
private theorem preserved_singular_sum {J : Type} (ls : List J) (f : J → 𝒪)
    (h : ∀ j ∈ ls, PreservesSingular (f j)) : PreservesSingular (ls.map f).sum := by
  induction ls with
  | nil => exact singular_constant (SingularVacuumClosure.coeff_singular 0)
  | cons j ls ih =>
    exact preserved_singular_add (h j (by simp)) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

private theorem singular_tau : PreservesSingular (tauAction : 𝒪) := by
  intro f hf q
  rw [WittVacuumSeries.tauAction_apply,AddCommGroup.sub_eq_add_neg]
  apply SingularVacuumClosure.add_singular
  · by_cases h : 1≤q
    · simpa only [h,ite_true] using hf (q-1)
    · simp only [h,ite_false]
      exact SingularVacuumClosure.coeff_singular 0
  · exact SingularVacuumClosure.neg_singular
      (WittVacuumSeries.loop_preserves_singular (-1) (by decide) (hf q))

private theorem singular_one : PreservesSingular (1 : 𝒪) :=
  singular_constant (SingularVacuumClosure.coeff_singular 1)

private theorem singular_tau_power (q : Nat) : PreservesSingular ((tauAction : 𝒪)^q) := by
  induction q with
  | zero =>
    rw [Semiring.pow_zero]
    exact singular_one
  | succ q ih =>
    rw [Semiring.pow_succ]
    exact preserved_singular_mul ih singular_tau

private theorem affine_evaluation (M : Realization (K := K) (m := m) (n := n)) (x : 𝒱) :
    M.model.apply (includeAffine x)=constant x := by
  refine Quot.inductionOn x ?_
  intro e
  change M.model.apply (includeAffine (mk e))=constant (mk e)
  induction e with
  | scalar c =>
    change M.model.apply (includeAffine (coeff c))=constant (coeff c)
    rw [AffineTranslation.includeAffine_coeff,M.scalar]
  | generator a =>
    rcases a with ⟨a,r⟩
    change M.model.apply (includeAffine (current a r))=constant (current a r)
    rw [AffineTranslation.includeAffine_mode,M.current]
  | add a b ha hb =>
    rw [mk_add,AffineTranslation.includeAffine_add,M.model.map_add,ha,hb]
    exact (CurrentSeriesOperators.monomial_add 0 _ _).symm
  | neg a ha =>
    rw [mk_neg,AffineTranslation.includeAffine_neg,map_neg,ha]
    exact (CurrentSeriesOperators.monomial_neg 0 _).symm
  | mul a b ha hb =>
    rw [mk_mul,AffineTranslation.includeAffine_mul,M.model.map_mul,ha,hb]
    exact CurrentSeriesOperators.monomial_mul 0 0 _ _

private theorem evaluate_power (M : Realization (K := K) (m := m) (n := n)) (x : 𝒳) (q : Nat) :
    M.model.apply (x^q)=M.model.apply x^q := by
  induction q with
  | zero => simp only [Semiring.pow_zero,M.model.map_one]
  | succ q ih => simp only [Semiring.pow_succ,M.model.map_mul,ih]

/-- If all normal coefficients of a trace are singular, its series
operator sends every series of singular coefficients to singular coefficients. -/
theorem evaluation_preservesSingular (M : Realization (K := K) (m := m) (n := n)) (k : Nat)
    (h : ∀ q ≤ k, SingularRep (SugawaraNormalEnergy.vacuumCoefficient (K := K) (m := m) (n := n) k q)) :
    PreservesSingular (M.model.apply (currentSupertrace k)) := by
  rw [SugawaraNormalGrouping.affine_trace_grouped,map_sum]
  apply preserved_singular_sum
  intro q hq
  rw [M.model.map_mul,affine_evaluation,evaluate_power,M.tau]
  exact preserved_singular_mul (singular_constant (h q (by have := List.mem_range.mp hq; omega)))
    (singular_tau_power q)

private theorem diagonal_current (M : Realization (K := K) (m := m) (n := n)) (i j : I m n) :
    matrix M currentMatrix i j =
      (if i=j then tauAction else 0)+sg (p j) (constant (current (i,j) (-1))) := by
  change M.model.apply ((if i=j then tau else 0)+sg (p j) (mode (i,j) (-1)))=_
  rw [M.model.map_add,map_sign,M.current]
  by_cases h : i=j <;> simp only [h,ite_true,ite_false,M.tau,map_zero]

private theorem zero_current (M : Realization (K := K) (m := m) (n := n)) (i j : I m n) :
    matrix M (modeMatrix 0) i j=sg (p j) (constant (current (i,j) 0)) := by
  change M.model.apply (sg (p j) (mode (i,j) 0))=_
  rw [map_sign,M.current]

private theorem comm_sign (x y : 𝒪) (q : Bool) : comm x (sg q y)=sg q (comm x y) := by
  cases q
  · rfl
  · exact PBWSupercommutator.bracket_neg_right false false _ _

private theorem comm_zero (x : 𝒪) : comm x 0=0 :=
  PBWSupercommutator.bracket_zero_right false false x

private theorem neg_one_op : constant (coeff (S := 𝒫) ((-1 : Int) : K))= -(1 : 𝒪) := by
  rw [Ring.intCast_neg,Ring.intCast_one,coeff_neg,coeff_one]
  exact CurrentSeriesOperators.monomial_neg 0 _

private theorem energy_currentMatrix (M : Realization (K := K) (m := m) (n := n)) (i j : I m n) :
    comm energyAction (matrix M currentMatrix i j)= -matrix M currentMatrix i j := by
  rw [diagonal_current,MatrixPowerCommutator.comm_add,comm_sign]
  have h : comm energyAction (constant (current (K := K) (i,j) (-1)))=
      -constant (current (i,j) (-1)) := by
    change energyAction*constant (current (K := K) (i,j) (-1))-
      constant (current (i,j) (-1))*energyAction=_
    rw [WittVacuumSeries.energy_current,neg_one_op,Ring.neg_mul,Semiring.one_mul]
  rw [h]
  cases hp : p j <;> by_cases he : i=j <;>
    simp only [he,ite_true,ite_false,comm_zero,hp,PBWSupercommutator.signed,
      Bool.false_eq_true,↓reduceIte,AddCommGroup.neg_zero,AddCommMonoid.zero_add,
      AddCommGroup.neg_add,AddCommGroup.neg_neg] <;> try rfl
  all_goals rw [show comm (energyAction : 𝒪) tauAction= -tauAction from WittVacuumSeries.energy_tau]

private theorem two_action (A : 𝒪) : constant (coeff (S := 𝒫) (2:K))*A=A+A := by
  have two : (2:K)=(1:K)+1 := by exact Semiring.ofNat_succ 1
  rw [two,coeff_add,coeff_one]
  change monomial 0 ((1:𝒱)+1)*A=A+A
  rw [CurrentSeriesOperators.monomial_add]
  change ((1:𝒪)+1)*A=A+A
  rw [Semiring.right_distrib,Semiring.one_mul]

private theorem raising_currentMatrix (M : Realization (K := K) (m := m) (n := n)) :
    entrywise raiseAction (matrix M currentMatrix)=fun i j =>
      BerezinianReduction.diagonal (fun _ => (energyAction : 𝒪)) i j+
      BerezinianReduction.diagonal (fun _ => (energyAction : 𝒪)) i j-matrix M (modeMatrix 0) i j := by
  funext i j
  change comm raiseAction (matrix M currentMatrix i j)=_
  rw [diagonal_current,zero_current,MatrixPowerCommutator.comm_add,comm_sign]
  have h : comm raiseAction (constant (current (K := K) (i,j) (-1)))=
      -constant (current (i,j) 0) := by
    change raiseAction*constant (current (K := K) (i,j) (-1))-
      constant (current (i,j) (-1))*raiseAction=_
    rw [WittVacuumSeries.raise_current,neg_one_op,Ring.neg_mul,Semiring.one_mul]
    rfl
  have ht : comm (raiseAction : 𝒪) tauAction=energyAction+energyAction := by
    change raiseAction*tauAction-tauAction*raiseAction=_
    rw [WittVacuumSeries.raise_tau,two_action]
  rw [h]
  unfold BerezinianReduction.diagonal
  cases hp : p j <;> by_cases he : i=j <;>
    simp only [he,ite_true,ite_false,ht,comm_zero,hp,PBWSupercommutator.signed,
      Bool.false_eq_true,↓reduceIte,AddCommGroup.neg_zero,AddCommMonoid.zero_add,
      AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_neg]

private theorem left_to_right_add (A B C : Matrix m n 𝒪) :
    mMul A (fun i j => B i j+C i j)=fun i j => mMul A B i j+mMul A C i j := by
  funext i j
  unfold mMul
  simp only [Semiring.left_distrib,sumAdd]

private theorem left_to_right_sub (A B C : Matrix m n 𝒪) :
    mMul A (fun i j => B i j-C i j)=fun i j => mMul A B i j-mMul A C i j := by
  funext i j
  unfold mMul
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,sumAdd,sumNeg]

private theorem mul_on_right_add (A B C : Matrix m n 𝒪) :
    mMul (fun i j => A i j+B i j) C=fun i j => mMul A C i j+mMul B C i j := by
  funext i j
  unfold mMul
  simp only [Semiring.right_distrib,sumAdd]

private theorem mul_on_right_sub (A B C : Matrix m n 𝒪) :
    mMul (fun i j => A i j-B i j) C=fun i j => mMul A C i j-mMul B C i j := by
  funext i j
  unfold mMul
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul,sumAdd,sumNeg]

private theorem insertion_split (A B C D E : Matrix m n 𝒪) :
    supertrace (mMul A (mMul (fun i j => C i j+D i j-E i j) B)) =
      supertrace (mMul A (mMul C B))+supertrace (mMul A (mMul D B))-
        supertrace (mMul A (mMul E B)) := by
  rw [mul_on_right_sub,mul_on_right_add,left_to_right_sub,left_to_right_add,
    MatrixPowerCommutator.trace_entries_sub,MatrixPowerCommutator.trace_entries_add]

private theorem ideal_zero_current (M : Realization (K := K) (m := m) (n := n)) (i j : I m n) :
    HasIdealVacuum (M.model.apply (mode (i,j) 0)) := by
  rw [M.current]
  intro q
  rw [CurrentSeriesOperators.apply_constant]
  by_cases h : q=0
  · subst q
    change VacuumIdeal (current (i,j) 0*1)
    rw [Semiring.mul_one]
    exact .generator _ _ (by decide)
  · have eq : (vacuum (P := 𝒫)) q=0 := ite_eq_right h
    rw [eq,Semiring.mul_zero]
    exact .zero

private theorem right_zero_ideal (M : Realization (K := K) (m := m) (n := n))
    (B : Matrix m n 𝒳) (i j : I m n) :
    HasIdealVacuum (M.model.apply (SugawaraRaisingContraction.rightZeroModes B i j)) := by
  unfold SugawaraRaisingContraction.rightZeroModes
  rw [map_sum]
  apply ideal_vacuum_sum
  intro l _
  rw [map_sign,map_sign,M.model.map_mul]
  apply ideal_vacuum_signed
  apply ideal_vacuum_signed
  exact ideal_vacuum_mul (model_preservesIdeal M _) (ideal_zero_current M i l)

private theorem trace_zero_remainder_ideal (M : Realization (K := K) (m := m) (n := n))
    (A B : Matrix m n 𝒳) :
    HasIdealVacuum (M.model.apply (supertrace (mMul A (SugawaraRaisingContraction.rightZeroModes B)))) := by
  unfold supertrace mMul
  rw [map_sum]
  apply ideal_vacuum_sum
  intro i _
  rw [map_sign,map_sum]
  apply ideal_vacuum_signed
  apply ideal_vacuum_sum
  intro j _
  rw [M.model.map_mul]
  exact ideal_vacuum_mul (model_preservesIdeal M _) (right_zero_ideal M B j i)

private theorem vacuum_singular (q : Nat) : SingularRep ((vacuum (P := 𝒫)) q) := by
  unfold vacuum
  by_cases h : q=0
  · simp only [h,ite_true]
    exact SingularVacuumClosure.coeff_singular 1
  · simp only [h,ite_false]
    exact SingularVacuumClosure.coeff_singular 0

def traceOp (M : Realization (K := K) (m := m) (n := n)) (k : Nat) : 𝒪 :=
  M.model.apply (currentSupertrace k)

private theorem traceOp_power (M : Realization (K := K) (m := m) (n := n)) (k : Nat) :
    traceOp M k=supertrace (matrixPower (matrix M currentMatrix) k) := by
  unfold traceOp currentSupertrace
  rw [matrix_trace,matrix_power]

private theorem nat_constant (r : Nat) :
    Nat.cast (R := 𝒪) r=constant (coeff (Nat.cast (R := K) r)) := rfl

private theorem energy_right_ideal (M : Realization (K := K) (m := m) (n := n)) (a : Nat) :
    HasIdealVacuum (traceOp M a*energyAction) := by
  apply ideal_vacuum_mul (model_preservesIdeal M _)
  intro q
  rw [WittVacuumSeries.energy_vacuum]
  exact .zero

private theorem energy_insertion_singular (M : Realization (K := K) (m := m) (n := n)) (a b : Nat)
    (low : PreservesSingular (traceOp M (a+b))) :
    HasSingularVacuum (supertrace (mMul (matrixPower (matrix M currentMatrix) a)
      (mMul (BerezinianReduction.diagonal fun _ => (energyAction : 𝒪))
      (matrixPower (matrix M currentMatrix) b)))) := by
  rw [MatrixPowerCommutator.contracted_energy_trace _ _ (energy_currentMatrix M),← traceOp_power,nat_constant]
  apply singular_vacuum_add
  · apply singular_vacuum_neg
    apply singular_vacuum_product (singular_constant (SingularVacuumClosure.coeff_singular _))
    exact fun q => low vacuum vacuum_singular q
  · exact singular_of_ideal (energy_right_ideal M _)

private theorem zero_insertion_singular (M : Realization (K := K) (m := m) (n := n)) (a b : Nat)
    (lowa : PreservesSingular (traceOp M a)) (lowb : PreservesSingular (traceOp M b))
    (lowab : PreservesSingular (traceOp M (a+b))) :
    HasSingularVacuum (supertrace (mMul (matrixPower (matrix M currentMatrix) a)
      (mMul (matrix M (modeMatrix 0)) (matrixPower (matrix M currentMatrix) b)))) := by
  let A := matrixPower (currentMatrix (K := K) (m := m) (n := n)) a
  let B := matrixPower (currentMatrix (K := K) (m := m) (n := n)) b
  have action (i j : I m n) : Covariant (mode (i,j) 0) i j B := by
    apply SugawaraZeroMode.covariant_power
    exact SugawaraZeroMode.covariant_add _ _ _ _ _
      (SugawaraZeroMode.covariant_scalar_diagonal _ _ _ _ (AffineTranslation.tau_zero_mode_commutes i j))
      (AffineTranslation.covariant_modeMatrix i j (-1))
  have expanded := congrArg M.model.apply (SugawaraRaisingContraction.contracted_zero_modes_trace A B action)
  rw [M.model.map_add,map_sub,M.model.map_mul,M.model.map_mul,M.scalar,
    MatrixPowerCommutator.power_add] at expanded
  have l : M.model.apply (supertrace (mMul A (mMul (modeMatrix 0) B))) =
      supertrace (mMul (matrixPower (matrix M currentMatrix) a)
        (mMul (matrix M (modeMatrix 0)) (matrixPower (matrix M currentMatrix) b))) := by
    rw [matrix_trace,matrix_mul,matrix_mul]
    unfold A B
    rw [matrix_power,matrix_power]
  rw [← l,expanded]
  change HasSingularVacuum
    ((constant (coeff (Nat.cast (R := K) m-Nat.cast (R := K) n))*traceOp M (a+b) -
      traceOp M a*traceOp M b) + M.model.apply (supertrace (mMul A (SugawaraRaisingContraction.rightZeroModes B))))
  apply singular_vacuum_add
  · apply singular_vacuum_sub
    · exact singular_vacuum_product (singular_constant (SingularVacuumClosure.coeff_singular _))
        (fun q => lowab vacuum vacuum_singular q)
    · exact singular_vacuum_product lowa (fun q => lowb vacuum vacuum_singular q)
  · exact singular_of_ideal (trace_zero_remainder_ideal M A B)

/-- A raised trace is singular on the vacuum once every lower trace
preserves the space of singular coefficient series. -/
theorem raised_trace_singular (M : Realization (K := K) (m := m) (n := n)) (k : Nat)
    (low : ∀ l < k, PreservesSingular (traceOp M l)) :
    HasSingularVacuum (raiseAction * traceOp M k) := by
  have pure : HasIdealVacuum (traceOp M k*raiseAction) := by
    apply ideal_vacuum_mul (model_preservesIdeal M _)
    intro q
    rw [WittVacuumSeries.raise_vacuum]
    exact .zero
  have hh : HasSingularVacuum (comm raiseAction (traceOp M k)) := by
    rw [traceOp_power,MatrixPowerCommutator.comm_power_trace,raising_currentMatrix]
    apply singular_vacuum_sum
    intro ab hab
    obtain ⟨a,b⟩ := ab
    have cutoff : a+b+1=k := MatrixPowerCommutator.cuts_degree k (a,b) hab
    simp only [Prod.fst,Prod.snd]
    rw [insertion_split]
    have en := energy_insertion_singular M a b (low _ (by omega))
    exact singular_vacuum_sub (singular_vacuum_add en en)
      (zero_insertion_singular M a b (low _ (by omega)) (low _ (by omega)) (low _ (by omega)))
  have eq : raiseAction*traceOp M k=comm raiseAction (traceOp M k)+traceOp M k*raiseAction := by
    change _ = _-_ + _
    rw [AddCommGroup.sub_add_cancel]
  rw [eq]
  exact singular_vacuum_add hh (singular_of_ideal pure)

end SugawaraRaisingTrace

#print axioms SugawaraRaisingTrace.evaluation_preservesSingular

#print axioms SugawaraRaisingTrace.raised_trace_singular
