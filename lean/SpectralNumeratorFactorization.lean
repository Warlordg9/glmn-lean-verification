import HessenbergAdjugateOperator
import QuadraticBerezinianCorrection

/-! The two Hessenberg adjugates factor on the common zero locus.
The trace numerator is the product of two explicit odd linear
contractions, in their original multiplication order. -/
namespace SpectralNumeratorFactorization

open Lean.Grind
open QuadraticBerezinianCorrection (Matrix mul trace Central mul_assoc trace_cycle)
open HessenbergAdjugateOperator (adjugateAction unitVector leftVector leftFunctional)
open SpectralBezoutian (continuant)
open SuperTensorTrace (summation)

variable {A : Type} [Ring A]

def column {m : Nat} (v : Fin m → A) : Matrix A m 1 := fun i _ => v i

def row {m : Nat} (u : Fin m → A) : Matrix A 1 m := fun _ j => u j

def rankOne {m : Nat} (v u : Fin m → A) : Matrix A m m :=
  mul (column v) (row u)

def contraction {m n : Nat} (u : Fin m → A) (b : Matrix A m n) (v : Fin n → A) :
    A := mul (row u) (mul b (column v)) 0 0

private theorem singleton_sum (f : Fin 1 → A) :
    summation (List.finRange 1) f = f 0 := by
  have eq : List.finRange 1 = [0] := by decide
  rw [eq]
  simp [summation, AddCommMonoid.add_zero]

theorem rankOne_entry {m : Nat} (v u : Fin m → A) (i j : Fin m) :
    rankOne v u i j = v i * u j := by
  simp only [rankOne, mul, column, row, singleton_sum]

theorem contraction_expansion {m n : Nat} (u : Fin m → A) (b : Matrix A m n)
    (v : Fin n → A) :
    contraction u b v = summation (List.finRange m)
      (fun i => u i * summation (List.finRange n) (fun j => b i j * v j)) := rfl

theorem trace_rankOne_product {m n : Nat}
    (v₀ u₀ : Fin m → A) (v₁ u₁ : Fin n → A)
    (b : Matrix A m n) (c : Matrix A n m)
    (central : ∀ i x, v₀ i * x = x * v₀ i) :
    trace (mul (rankOne v₀ u₀) (mul b (mul (rankOne v₁ u₁) c))) =
      contraction u₀ b v₁ * contraction u₁ c v₀ := by
  unfold rankOne
  simp only [mul_assoc]
  have colCentral : Central (column v₀) := fun i _ => central i
  rw [trace_cycle _ _ colCentral]
  calc
    _ = trace (mul (mul (row u₀) (mul b (column v₁))) (mul (row u₁) (mul c (column v₀)))) := by
      simp only [mul_assoc]
    _ = _ := by
      unfold trace contraction mul
      rw [singleton_sum]
      congr 1
      rw [singleton_sum]

section Specialization

variable {R : Type} [CommRing R]

def adjugate (lower : Nat → Nat → R) (last : Nat) : Matrix R (last+1) (last+1) :=
  fun i j => adjugateAction lower last (unitVector j.val) i.val

def rightCoordinates (lower : Nat → Nat → R) (last : Nat) (i : Fin (last+1)) : R :=
  continuant lower i.val

def leftCoordinates (lower : Nat → Nat → R) (last : Nat) (i : Fin (last+1)) : R :=
  leftVector lower last i.val

theorem adjugate_factors {last : Nat} (lower : Nat → Nat → R)
    (root : HessenbergDeterminant.determinant lower (last+1) = 0) :
    adjugate lower last = rankOne (rightCoordinates lower last) (leftCoordinates lower last) := by
  funext i j
  rw [rankOne_entry]
  change adjugateAction lower last (unitVector j.val) i.val =
    continuant lower i.val * leftFunctional lower last (unitVector j.val)
  rw [HessenbergAdjugateOperator.adjugate_at_spectral_root lower last root]
  exact CommSemiring.mul_comm _ _

/-- On a common spectral zero, the numerator equals `β γ`, with
`β = u₀ᵀ B v₁` and `γ = u₁ᵀ C v₀`. A multiplicative central
embedding allows the odd entries to belong to a larger noncommutative
ring. -/
theorem hessenberg_numerator_factors {m n : Nat}
    (p q : Nat → Nat → R)
    (pRoot : HessenbergDeterminant.determinant p (m+1) = 0)
    (qRoot : HessenbergDeterminant.determinant q (n+1) = 0)
    (embed : R → A) (embedMul : ∀ x y, embed (x * y) = embed x * embed y)
    (central : ∀ (x : R) (a : A), embed x * a = a * embed x)
    (b : Matrix A (m+1) (n+1)) (c : Matrix A (n+1) (m+1)) :
    trace (mul (fun i j => embed (adjugate p m i j))
      (mul b (mul (fun i j => embed (adjugate q n i j)) c))) =
      contraction (embed ∘ leftCoordinates p m) b (embed ∘ rightCoordinates q n) *
        contraction (embed ∘ leftCoordinates q n) c (embed ∘ rightCoordinates p m) := by
  have embedFactors {last : Nat} (lower : Nat → Nat → R)
      (root : HessenbergDeterminant.determinant lower (last+1) = 0) :
      (fun i j => embed (adjugate lower last i j)) =
        rankOne (embed ∘ rightCoordinates lower last) (embed ∘ leftCoordinates lower last) := by
    funext i j
    rw [adjugate_factors lower root, rankOne_entry, rankOne_entry, embedMul]
    rfl
  rw [embedFactors p pRoot, embedFactors q qRoot]
  exact trace_rankOne_product _ _ _ _ b c (fun i x => central (rightCoordinates p m i) x)

end Specialization

end SpectralNumeratorFactorization

#print axioms SpectralNumeratorFactorization.trace_rankOne_product
#print axioms SpectralNumeratorFactorization.adjugate_factors
#print axioms SpectralNumeratorFactorization.hessenberg_numerator_factors
