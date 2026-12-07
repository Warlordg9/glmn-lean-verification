import SugawaraNormalEnergy

/-! The finite Ore list can be collected into its translation powers.
This ties the negative-energy vacuum coefficients to the actual
critical affine trace before normal ordering. -/
namespace SugawaraNormalGrouping

open Lean.Grind TensorPresentation
open AffineTranslation (Extended includeAffine includeNegative includeAffine_mode includeAffine_coeff
  includeAffine_add includeAffine_mul includeAffine_zero includeAffine_one includeNegative_tau
  includeNegative_mode includeNegative_add includeNegative_mul includeNegative_zero includeNegative_one
  currentSupertrace tau)
open SugawaraNormalEnergy (NormalTerm termValue normalValue traceNormalForm traceNormalForm_degree
  traceNormalForm_value vacuumCoefficient)
open MatrixSuperalgebra (sumAdd sumPoint)
open CriticalAffineVacuum (Affine)
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}

local notation "𝒱" => Extended K m n
local notation "𝒜" => Affine K m n
local notation "𝒩" => NegativeCurrentEvaluation.Source K m n

private def sourceTau : 𝒩 := gen none

private def sourceWord (xs : List (AffineNegativeEnergy.Letter m n)) : 𝒩 :=
  PBWSpanning.wordValue (fun x => gen (some x)) xs

private theorem includeNegative_word (xs : List (AffineNegativeEnergy.Letter m n)) :
    includeNegative (sourceWord (K := K) xs) = includeAffine (AffineNegativeEnergy.word xs) := by
  induction xs with
  | nil => exact includeNegative_one.trans includeAffine_one.symm
  | cons a xs ih =>
    change includeNegative (gen (some a)* sourceWord xs) =
      includeAffine (AffineNegativeEnergy.letter a * AffineNegativeEnergy.word xs)
    rw [includeNegative_mul, includeAffine_mul, ih, AffineNegativeEnergy.letter,
      includeAffine_mode]
    exact congrArg (· * includeAffine (AffineNegativeEnergy.word xs)) (includeNegative_mode a.1 a.2)

private theorem includeNegative_power (q : Nat) :
    includeNegative ((sourceTau (K := K) (m := m) (n := n))^q) = (tau : 𝒱)^q := by
  induction q with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, includeNegative_one]
  | succ q ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ, includeNegative_mul, ih]
    rfl

private theorem includeNegative_term (t : NormalTerm K m n) :
    includeNegative (termValue t) =
      includeAffine (coeff t.scalar * AffineNegativeEnergy.word t.letters) * tau ^ t.power := by
  change includeNegative (coeff t.scalar * (sourceWord t.letters * sourceTau ^ t.power)) = _
  rw [includeNegative_mul, includeNegative_mul, includeNegative_word, includeNegative_power,
    includeAffine_mul, includeAffine_coeff, Semiring.mul_assoc]
  rfl

private theorem includeNegative_values (ts : List (NormalTerm K m n)) :
    includeNegative (normalValue ts) =
      (ts.map (fun t => includeAffine (coeff t.scalar * AffineNegativeEnergy.word t.letters) *
        tau ^ t.power)).sum := by
  induction ts with
  | nil => exact includeNegative_zero
  | cons t ts ih =>
    simp only [normalValue, List.map_cons, List.sum_cons, includeNegative_add, includeNegative_term] at ih ⊢
    rw [ih]

private def affineTerm (t : NormalTerm K m n) : 𝒜 :=
  coeff t.scalar * AffineNegativeEnergy.word t.letters

private def bucket (ts : List (NormalTerm K m n)) (q : Nat) : 𝒜 :=
  (((ts.filter (fun t => decide (t.power=q))).map affineTerm)).sum

private theorem bucket_cons (a : NormalTerm K m n) (ts : List (NormalTerm K m n)) (q : Nat) :
    bucket (a::ts) q = (if a.power=q then affineTerm a else 0)+bucket ts q := by
  by_cases h : a.power=q <;>
    simp [bucket, h, AddCommMonoid.zero_add]

private theorem bucket_group (ts : List (NormalTerm K m n)) (k : Nat)
    (h : ∀ t ∈ ts, t.power ≤ k) :
    (ts.map (fun t => includeAffine (affineTerm t) * (tau : 𝒱)^t.power)).sum =
      ((List.range (k+1)).map (fun q => includeAffine (bucket ts q) * tau^q)).sum := by
  induction ts with
  | nil =>
    change 0 = ((List.range (k+1)).map (fun q => includeAffine (0 : 𝒜) * (tau : 𝒱)^q)).sum
    simp only [includeAffine_zero, Semiring.zero_mul, MatrixSuperalgebra.sumZeros]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, bucket_cons, includeAffine_add,
      Semiring.right_distrib, sumAdd]
    rw [← ih (fun a ha => h a (by simp [ha]))]
    congr 1
    have single (q : Nat) : includeAffine (if t.power=q then affineTerm t else 0)*tau^q =
        if q=t.power then includeAffine (affineTerm t)*(tau : 𝒱)^t.power else 0 := by
      by_cases he : q=t.power
      · subst q
        simp
      · simp [he, Ne.symm he, includeAffine_zero, Semiring.zero_mul]
    rw [List.map_congr_left (fun q _ => single q)]
    symm
    exact sumPoint _ _ _ (List.nodup_range) (List.mem_range.2 (by have := h t (by simp); omega))

/-- The order-`k` trace, written as the sum of its explicit
vacuum coefficients times powers of the translation on the right. -/
theorem affine_trace_grouped (k : Nat) :
    currentSupertrace (K := K) (m := m) (n := n) k =
      ((List.range (k+1)).map (fun q => includeAffine (vacuumCoefficient k q) * tau^q)).sum := by
  rw [← AffineTranslation.includeNegative_currentSupertrace, ← traceNormalForm_value,
    includeNegative_values]
  change ((traceNormalForm k).map (fun t => includeAffine (affineTerm t) * (tau : 𝒱)^t.power)).sum =
      ((List.range (k+1)).map (fun q => includeAffine (bucket (traceNormalForm k) q) * tau^q)).sum
  apply bucket_group
  intro t ht
  have hd := traceNormalForm_degree k t ht
  unfold NormalTerm.degree at hd
  omega

end SugawaraNormalGrouping

#print axioms SugawaraNormalGrouping.affine_trace_grouped
