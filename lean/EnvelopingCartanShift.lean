import QuadraticDefectSeed

/-! A diagonal Cartan generator commutes with the quasiderivative as
an adjoint operator. Thus all iterates of every central element have
zero Cartan weight as well as commuting with the quadratic operators. -/

namespace EnvelopingCartanShift

open Lean.Grind TensorPresentation EnvelopingParity ConcreteShiftMatrices
open QuadraticDefectSeed (E Tr numeric diff_generator)
open QuadraticShiftSymbols (directional)
open QuantumDefect (bracket diff dualParity iterate)
open SuperTensorTrace (summation)

variable {K : Type} [Field K] {m n : Nat}
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev c (a : K) : U K m n := coeff a

private theorem delta_diagonal (i : I m n) :
    diff embedding shifted (E (K := K) i i)=numeric i i := by
  rw [diff_generator]
  have h : dualParity (p i) (p i)=false := by cases p i <;> rfl
  rw [h]
  rfl

private theorem numeric_diagonal_degree (i : I m n) : HasDegree false (numeric (K := K) i i).entries := by
  intro r s
  by_cases h : i=r ∧ i=s
  · obtain ⟨rfl,rfl⟩ := h
    have one : parityAutomorphism (1 : U K m n)=1 := rfl
    simp only [numeric,MatrixSuperalgebra.matrixUnit,eq_self,and_self,one,
      SuperTensorTrace.coefficientParity,Bool.xor_self,
      QuantumDefect.signed,Bool.false_eq_true,↓reduceIte]
  · have zero : parityAutomorphism (0 : U K m n)=0 := rfl
    simp only [numeric,MatrixSuperalgebra.matrixUnit,h,ite_false,zero,SuperTensorTrace.signed_zero]

private theorem numeric_diagonal_trace (mu : I m n → K) (i : I m n) :
    Tr mu (numeric i i)=c (QuantumDefect.signed (p i) (mu i)) := by
  rw [← Semiring.mul_one (numeric i i)]
  change SuperTensorTrace.weightedTrace _ (arbitraryProduct (numeric i i).entries (1 : Tensor K m n).entries)=_
  rw [arbitraryProduct_homogeneous _ _ _ (numeric_diagonal_degree i)]
  change SuperTensorTrace.weightedTrace (fun j => c (mu j))
    (SuperTensorTrace.tensorProduct false (MatrixSuperalgebra.matrixUnit i i) (1 : Tensor K m n).entries)=_
  have traceUnit := SuperTensorTrace.trace_left_unit (fun j => c (mu j)) i i
    (1 : Tensor K m n).entries
  rw [Bool.xor_self] at traceUnit
  rw [traceUnit]
  have entryOne : (1 : Tensor K m n).entries i i=1 := by
    change SuperTensorTrace.diagonalEmbedding (c (1 : K)) i i=1
    simp only [SuperTensorTrace.diagonalEmbedding,eq_self,ite_true]
    rfl
  rw [entryOne]
  change QuantumDefect.signed (p i) (c (mu i)*(1:U K m n))=_
  rw [Semiring.mul_one]
  cases p i <;> first | rfl | exact (coeff_neg _ _).symm

private theorem cyclic_diagonal (mu : I m n → K) (i : I m n) (x : Tensor K m n) :
    Tr mu (numeric i i*x)=Tr mu (x*numeric i i) := by
  change SuperTensorTrace.weightedTrace _ (arbitraryProduct (numeric i i).entries x.entries) =
    SuperTensorTrace.weightedTrace _ (arbitraryProduct x.entries (numeric i i).entries)
  unfold SuperTensorTrace.weightedTrace summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg (fun y : U K m n => QuantumDefect.signed (p j) (c (mu j)*y))
  unfold arbitraryProduct summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change parityPower (xor (p t) (p j)) (if i=j ∧ i=t then (1 : U K m n) else 0)*x.entries t j =
    parityPower (xor (p t) (p j)) (x.entries j t)*(if i=t ∧ i=j then 1 else 0)
  by_cases h : i=j ∧ i=t
  · obtain ⟨rfl,rfl⟩ := h
    simp only [eq_self,and_self,Bool.xor_self,parityPower,Bool.false_eq_true,
      ↓reduceIte,Semiring.one_mul,Semiring.mul_one]
  · have hs : ¬ (i=t ∧ i=j) := fun e => h ⟨e.2,e.1⟩
    have hz (q : Bool) : parityPower q (0 : U K m n)=0 := by cases q <;> rfl
    simp only [h,hs,ite_false,hz,Semiring.zero_mul,Semiring.mul_zero]

/-- Diagonal adjoint operators commute with the actual directional quasiderivative
on every enveloping element, without a parity assumption on the operand. -/
theorem directional_cartan_bracket (mu : I m n → K) (i : I m n) (x : U K m n) :
    directional mu (bracket (E i i) x)=bracket (E i i) (directional mu x) := by
  simp only [← directional_matches]
  have dc : bracket (QuantumDefect.directional shifted (partialTrace mu) (E i i)) x=0 := by
    change bracket (Tr mu (diff embedding shifted (E i i))) x=0
    rw [delta_diagonal,numeric_diagonal_trace,bracket,coeff_central,AddCommGroup.sub_self]
  rw [QuantumDefect.directional_bracket shifted (partialTrace mu) (E i i) x dc]
  have hz : QuantumDefect.defect shifted (partialTrace mu) (E i i) x=0 := by
    change Tr mu (bracket (diff embedding shifted (E i i)) (diff embedding shifted x))=0
    rw [delta_diagonal,bracket]
    change (partialTrace mu).additive.apply
      (numeric i i*diff embedding shifted x-diff embedding shifted x*numeric i i)=0
    rw [(partialTrace mu).additive.map_sub]
    change Tr mu (numeric i i*diff embedding shifted x)-Tr mu (diff embedding shifted x*numeric i i)=0
    rw [cyclic_diagonal,AddCommGroup.sub_self]
  rw [hz]
  grind

theorem central_iterates_commute_cartan (mu : I m n → K) (i : I m n)
    (z : U K m n) (central : ∀ a : U K m n, z*a=a*z) (r : Nat) :
    bracket (E i i) (iterate (directional mu) z r)=0 := by
  induction r with
  | zero =>
    change E i i*z-z*E i i=0
    rw [central (E i i),AddCommGroup.sub_self]
  | succ r ih =>
    change bracket (E i i) (directional mu (iterate (directional mu) z r))=0
    rw [← directional_cartan_bracket,ih,← directional_matches]
    exact QuantumDefect.directional_zero _ _

end EnvelopingCartanShift

#print axioms EnvelopingCartanShift.directional_cartan_bracket
#print axioms EnvelopingCartanShift.central_iterates_commute_cartan
