import Lean

/-! Polynomial minor nonvanishing along a one-parameter contraction.
Coefficients are given in ascending order. The proof uses synthetic
division and a root bound, rather than a topological rank argument. -/

namespace PlanarSpecialization
open Lean.Grind

variable {K : Type} [Field K]

def evaluate (x : K) : List K → K
  | [] => 0
  | a :: tail => a + x * evaluate x tail

/-- Coefficients of the divided difference at the fixed point c. -/
def dividedDifference (c : K) : List K → List K
  | [] => []
  | [_] => []
  | _ :: b :: tail => evaluate c (b :: tail) :: dividedDifference c (b :: tail)

theorem length_dividedDifference (c : K) (coeffs : List K) :
    (dividedDifference c coeffs).length = coeffs.length - 1 := by
  induction coeffs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      simp only [dividedDifference, List.length_cons, ih]
      omega

theorem evaluate_sub_at (c x : K) (coeffs : List K) :
    evaluate x coeffs - evaluate c coeffs =
      (x - c) * evaluate x (dividedDifference c coeffs) := by
  induction coeffs with
  | nil => simp only [evaluate, dividedDifference, Semiring.mul_zero]; grind
  | cons a tail ih =>
    cases tail with
    | nil => simp only [evaluate, dividedDifference, Semiring.mul_zero, Semiring.add_zero]; grind
    | cons b rest =>
      rw [dividedDifference]
      change (a + x * evaluate x (b :: rest)) - (a + c * evaluate c (b :: rest)) =
        (x - c) * (evaluate c (b :: rest) + x * evaluate x (dividedDifference c (b :: rest)))
      have h := ih
      grind

def addCoefficients : List K → List K → List K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addCoefficients p q

theorem evaluate_addCoefficients (x : K) (p q : List K) :
    evaluate x (addCoefficients p q) = evaluate x p + evaluate x q := by
  induction p generalizing q with
  | nil => simp only [addCoefficients, evaluate, AddCommMonoid.zero_add]
  | cons a rest ih =>
    cases q with
    | nil => simp only [addCoefficients, evaluate, Semiring.add_zero]
    | cons b tail =>
      simp only [addCoefficients, evaluate, ih]
      grind

theorem evaluate_scaledCoefficients (x a : K) (p : List K) :
    evaluate x (p.map (a * ·)) = a * evaluate x p := by
  induction p with
  | nil => simp only [List.map_nil, evaluate, Semiring.mul_zero]
  | cons c rest ih =>
    simp only [List.map_cons, evaluate, ih]
    grind

def multiplyCoefficients (q : List K) : List K → List K
  | [] => []
  | a :: p => addCoefficients (q.map (a * ·)) (0 :: multiplyCoefficients q p)

theorem evaluate_multiplyCoefficients (x : K) (p q : List K) :
    evaluate x (multiplyCoefficients q p) = evaluate x p * evaluate x q := by
  induction p with
  | nil => simp only [multiplyCoefficients, evaluate, Semiring.zero_mul]
  | cons a rest ih =>
    simp only [multiplyCoefficients, evaluate_addCoefficients, evaluate_scaledCoefficients,
      evaluate, ih, AddCommMonoid.zero_add]
    grind

def productCoefficients : List (List K) → List K
  | [] => [1]
  | p :: rest => multiplyCoefficients p (productCoefficients rest)

theorem evaluate_productCoefficients (x : K) (factors : List (List K)) :
    evaluate x (productCoefficients factors) = (factors.map (evaluate x)).prod := by
  induction factors with
  | nil => simp only [productCoefficients, evaluate, Semiring.mul_zero,
      Semiring.add_zero, List.map_nil, List.prod_nil]
  | cons p rest ih =>
    simp only [productCoefficients, evaluate_multiplyCoefficients, ih, List.map_cons,
      List.prod_cons]
    apply CommSemiring.mul_comm

/-- Polynomial coefficients of a finite, scalar-weighted determinant
expansion. The input specifies the permutation products and their signs. -/
def determinantExpansion : List (K × List (List K)) → List K
  | [] => []
  | (sign, factors) :: rest =>
    addCoefficients ((productCoefficients factors).map (sign * ·)) (determinantExpansion rest)

theorem evaluate_determinantExpansion (x : K) (terms : List (K × List (List K))) :
    evaluate x (determinantExpansion terms) =
      (terms.map (fun p => p.1 * (p.2.map (evaluate x)).prod)).sum := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨sign, factors⟩
    simp only [determinantExpansion, evaluate_addCoefficients, evaluate_scaledCoefficients,
      evaluate_productCoefficients, ih, List.map_cons, List.sum_cons]

private theorem product_zero_of_left_ne_zero (a b : K) (ha : a ≠ 0) (h : a * b = 0) :
    b = 0 := by
  have hi := Field.mul_inv_cancel ha
  calc
    b = (a * a⁻¹) * b := by rw [hi, Semiring.one_mul]
    _ = a⁻¹ * (a * b) := by grind
    _ = 0 := by rw [h, Semiring.mul_zero]

/-- A polynomial of coefficient-list length at most n, vanishing on
n distinct scalars, has zero evaluation everywhere. -/
theorem evaluate_zero_of_many_roots (n : Nat) (coeffs roots : List K)
    (degreeBound : coeffs.length ≤ n) (rootCount : n ≤ roots.length)
    (distinct : roots.Nodup) (zeroOnRoots : ∀ c ∈ roots, evaluate c coeffs = 0) :
    ∀ x, evaluate x coeffs = 0 := by
  induction n generalizing coeffs roots with
  | zero =>
    have hlen : coeffs.length = 0 := by omega
    rw [List.eq_nil_of_length_eq_zero hlen]
    exact fun _ => rfl
  | succ n ih =>
    cases roots with
    | nil => simp at rootCount
    | cons c tail =>
      have hc := zeroOnRoots c (by simp)
      have hrest := List.nodup_cons.mp distinct
      have more := ih (dividedDifference c coeffs) tail
        (by rw [length_dividedDifference]; omega)
        (by simp only [List.length_cons] at rootCount; omega) hrest.2 ?_
      · intro x
        have h := evaluate_sub_at c x coeffs
        rw [hc, more x, Semiring.mul_zero] at h
        grind
      · intro d hd
        have hne : d - c ≠ 0 := by
          intro heq
          have deq : d = c := by grind
          exact hrest.1 (deq ▸ hd)
        have hz := zeroOnRoots d (by simp [hd])
        have h := evaluate_sub_at c d coeffs
        rw [hz, hc] at h
        exact product_zero_of_left_ne_zero _ _ hne (by grind)

/-- A nonzero value at the contracted point persists at some nonzero
scalar. The sample input witnesses an adequate supply of scalars. -/
theorem minor_survives {coeffs samples : List K}
    (adequate : coeffs.length ≤ samples.length) (distinct : samples.Nodup)
    (nonzeroSamples : ∀ c ∈ samples, c ≠ 0)
    (atOrigin : evaluate 0 coeffs ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ evaluate c coeffs ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro h
  apply atOrigin
  apply evaluate_zero_of_many_roots coeffs.length coeffs samples (Nat.le_refl _) adequate distinct
  intro c hc
  apply Classical.byContradiction
  intro hz
  exact h ⟨c, nonzeroSamples c hc, hz⟩

/-- The surviving minor witnesses any rank lower bound it certifies
on the nonzero part of the contraction. Isomorphic nonzero fibers
transport that rank bound to every other nonzero parameter. -/
theorem rank_bound_of_contracted_minor {coeffs samples : List K}
    (adequate : coeffs.length ≤ samples.length) (distinct : samples.Nodup)
    (nonzeroSamples : ∀ c ∈ samples, c ≠ 0)
    (atOrigin : evaluate 0 coeffs ≠ 0) (rankBound : K → Prop)
    (minorCertifies : ∀ c, c ≠ 0 → evaluate c coeffs ≠ 0 → rankBound c)
    (transport : ∀ c d, c ≠ 0 → d ≠ 0 → rankBound c → rankBound d) :
    ∀ d, d ≠ 0 → rankBound d := by
  obtain ⟨c, hc, hminor⟩ := minor_survives adequate distinct nonzeroSamples atOrigin
  exact fun d hd => transport c d hc hd (minorCertifies c hc hminor)

/-- Polynomial determinant expansions obey the contraction bound over
any field with a sequence of pairwise distinct nonzero elements. The
determinant-to-rank criterion and invariance under the specific fiber
identifications are explicit inputs. -/
theorem rank_bound_of_contracted_determinant (terms : List (K × List (List K)))
    (scalars : Nat → K) (injective : ∀ i j, scalars i = scalars j → i = j)
    (nonzero : ∀ n, scalars n ≠ 0)
    (atOrigin : (terms.map (fun p => p.1 * (p.2.map (evaluate 0)).prod)).sum ≠ 0)
    (rankBound : K → Prop)
    (minorCertifies : ∀ c, c ≠ 0 →
      (terms.map (fun p => p.1 * (p.2.map (evaluate c)).prod)).sum ≠ 0 → rankBound c)
    (transport : ∀ c d, c ≠ 0 → d ≠ 0 → rankBound c → rankBound d) :
    ∀ d, d ≠ 0 → rankBound d := by
  let samples := (List.range (determinantExpansion terms).length).map scalars
  have enough : (determinantExpansion terms).length ≤ samples.length := by
    simp [samples]
  have distinct : samples.Nodup :=
    List.Pairwise.map scalars (fun i j hne heq => hne (injective i j heq)) List.nodup_range
  have allNonzero : ∀ c ∈ samples, c ≠ 0 := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact nonzero i
  exact rank_bound_of_contracted_minor enough distinct allNonzero
    (by simpa only [evaluate_determinantExpansion] using atOrigin) rankBound
    (fun c hc hm => minorCertifies c hc (by simpa only [evaluate_determinantExpansion] using hm))
    transport

end PlanarSpecialization

#print axioms PlanarSpecialization.evaluate_sub_at
#print axioms PlanarSpecialization.evaluate_determinantExpansion
#print axioms PlanarSpecialization.evaluate_zero_of_many_roots
#print axioms PlanarSpecialization.minor_survives
#print axioms PlanarSpecialization.rank_bound_of_contracted_minor
#print axioms PlanarSpecialization.rank_bound_of_contracted_determinant
