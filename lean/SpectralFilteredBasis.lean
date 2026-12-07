import SpectralFilteredLifting
import RectangleCoordinateAlgebra

/-!
# Basis lifting for a two-equation degree filtration

Leading spanning and independence are imposed on the homogeneous
calculation only. Descending reduction and leading cancellation give
unique coordinates in the actual inhomogeneous ideal quotient.
-/
namespace SpectralFilteredBasis

open Lean.Grind
open SpectralFilteredLifting (DegreeFiltration TwoEquations)
open RectangleCoordinateAlgebra (CoefficientMap)
open MatrixSuperalgebra (sumAdd sumZeros)

variable {R A I : Type} [CommRing R] [CommRing A] {F : DegreeFiltration A}

structure Candidates (F : DegreeFiltration A) (R I : Type) [CommRing R] where
  indices : List I
  complete : ∀ i : I, i ∈ indices
  scalar : CoefficientMap R A
  scalarBound : ∀ c, F.bound 0 (scalar.run c)
  scalarTop : ∀ c, F.top 0 (scalar.run c) = scalar.run c
  lift : I → A
  weight : I → Nat
  liftBound : ∀ i, F.bound (weight i) (lift i)

namespace Candidates

variable (B : Candidates F R I)

def evaluate (c : I → R) : A :=
  (B.indices.map (fun i => B.scalar.run (c i) * B.lift i)).sum

def leading (d : Nat) (c : I → R) : A :=
  (B.indices.map (fun i => if B.weight i = d then
    B.scalar.run (c i) * F.top d (B.lift i) else 0)).sum

def Supported (d : Nat) (c : I → R) : Prop :=
  ∀ i, d < B.weight i → c i = 0

def SupportedAt (d : Nat) (c : I → R) : Prop :=
  ∀ i, B.weight i ≠ d → c i = 0

def SpansLeading (E : TwoEquations F) : Prop :=
  ∀ (d : Nat) (f : A), F.bound d f →
    ∃ (c : I → R) (a b : A), B.SupportedAt d c ∧
      F.bound ((d : Int)-E.dp) a ∧ F.bound ((d : Int)-E.dq) b ∧
      F.top d f = B.leading d c +
        (F.top ((d : Int)-E.dp) a * F.top E.dp E.p +
          F.top ((d : Int)-E.dq) b * F.top E.dq E.q)

def IndependentLeading (E : TwoEquations F) : Prop :=
  ∀ (d : Nat) (c : I → R) (a b : A),
    F.bound ((d : Int)-E.dp) a → F.bound ((d : Int)-E.dq) b →
    B.leading d c =
        F.top ((d : Int)-E.dp) a * F.top E.dp E.p +
          F.top ((d : Int)-E.dq) b * F.top E.dq E.q →
      ∀ i, B.weight i = d → c i = 0

private theorem top_zero (d : Int) : F.top d 0 = 0 := (F.drop (F.zero d)).2 (F.zero _)

private theorem term_bound (d : Nat) (c : I → R) (support : B.Supported d c) (i : I) :
    F.bound d (B.scalar.run (c i) * B.lift i) := by
  by_cases large : d < B.weight i
  · rw [support i large, B.scalar.zero, Semiring.zero_mul]
    exact F.zero d
  · have mulBound := F.mul (B.scalarBound (c i)) (B.liftBound i)
    exact F.mono (by omega) mulBound

private theorem supported_sum_bound (d : Int) (f : I → A) (ls : List I)
    (bound : ∀ i, F.bound d (f i)) : F.bound d ((ls.map f).sum) := by
  induction ls with
  | nil => exact F.zero d
  | cons i ls ih => exact F.add (bound i) ih

theorem evaluate_bound (d : Nat) (c : I → R) (support : B.Supported d c) :
    F.bound d (B.evaluate c) :=
  supported_sum_bound d _ _ (B.term_bound d c support)

private theorem top_sum (d : Int) (f : I → A) (ls : List I)
    (bound : ∀ i, F.bound d (f i)) :
    F.top d ((ls.map f).sum) = (ls.map (fun i => F.top d (f i))).sum := by
  induction ls with
  | nil => exact top_zero d
  | cons i ls ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [F.top_add (bound i) (supported_sum_bound d f ls bound), ih]

theorem top_evaluate (d : Nat) (c : I → R) (support : B.Supported d c) :
    F.top d (B.evaluate c) = B.leading d c := by
  unfold evaluate leading
  rw [top_sum _ _ _ (B.term_bound d c support)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases exactDegree : B.weight i = d
  · have eq := F.top_mul (B.scalarBound (c i)) (B.liftBound i)
    rw [B.scalarTop, Int.zero_add, exactDegree] at eq
    simpa only [exactDegree, ite_true] using eq
  · rw [ite_eq_right exactDegree]
    apply (F.drop (B.term_bound d c support i)).2
    by_cases large : d < B.weight i
    · rw [support i large, B.scalar.zero, Semiring.zero_mul]
      exact F.zero _
    · have h := F.mul (B.scalarBound (c i)) (B.liftBound i)
      exact F.mono (by omega) h

theorem evaluate_add (c d : I → R) :
    B.evaluate (fun i => c i+d i) = B.evaluate c+B.evaluate d := by
  simp only [evaluate, B.scalar.add, Semiring.right_distrib, sumAdd]

theorem evaluate_zero : B.evaluate (fun _ => 0) = 0 := by
  simp only [evaluate, B.scalar.zero, Semiring.zero_mul, sumZeros]

theorem evaluate_sub (c d : I → R) :
    B.evaluate (fun i => c i-d i) = B.evaluate c-B.evaluate d := by
  have eq := B.evaluate_add (fun i => c i-d i) d
  have point : (fun i => c i-d i+d i) = c := funext (fun _ => AddCommGroup.sub_add_cancel)
  rw [point] at eq
  grind only

theorem evaluate_scale (c : I → R) (a : R) :
    B.evaluate (fun i => a*c i) = B.scalar.run a * B.evaluate c := by
  simp only [evaluate, B.scalar.mul, Semiring.mul_assoc, MatrixSuperalgebra.leftSum]

variable (E : TwoEquations F)

def quotientCoordinates (c : I → R) : E.SpectralFactor :=
  E.project (B.evaluate c)

theorem coordinates_add (c d : I → R) :
    B.quotientCoordinates E (fun i => c i+d i) =
      B.quotientCoordinates E c+B.quotientCoordinates E d := by
  exact congrArg E.project (B.evaluate_add c d)

theorem coordinates_scale (a : R) (c : I → R) :
    B.quotientCoordinates E (fun i => a*c i) =
      E.project (B.scalar.run a) * B.quotientCoordinates E c := by
  exact congrArg E.project (B.evaluate_scale c a)

private theorem reduce_to_lifts (span : B.SpansLeading E) (d : Nat) (f : A)
    (hf : F.bound d f) :
    ∃ c : I → R, B.quotientCoordinates E c = E.project f := by
  obtain ⟨c,a,b,hc,ha,hb,topEq⟩ := span d f hf
  have cSupport : B.Supported d c := fun i hl => hc i (by omega)
  let r := f-B.evaluate c-(a*E.p+b*E.q)
  have fMinus := F.sub hf (B.evaluate_bound d c cSupport)
  have idealBound := F.add (E.product_p_bound ha) (E.product_q_bound hb)
  have hr : F.bound d r := F.sub fMinus idealBound
  have rLow : F.bound ((d : Int)-1) r := by
    apply (F.drop hr).1
    change F.top d (f-B.evaluate c-(a*E.p+b*E.q)) = 0
    rw [F.top_sub fMinus idealBound, F.top_sub hf (B.evaluate_bound d c cSupport),
      F.top_add (E.product_p_bound ha) (E.product_q_bound hb),
      E.top_product_p ha, E.top_product_q hb, B.top_evaluate d c cSupport, topEq]
    grind only
  cases d with
  | zero =>
    have zero := F.negative (by omega : (0 : Int)-1 < 0) rLow
    refine ⟨c,(E.project_eq_iff _ _).2 ⟨-a,-b,?_⟩⟩
    change f-B.evaluate c-(a*E.p+b*E.q) = 0 at zero
    grind only
  | succ k =>
    have rBound : F.bound k r := by
      have idx : ((k+1 : Nat) : Int)-1 = (k : Int) := by omega
      rwa [idx] at rLow
    obtain ⟨rest,hrest⟩ := reduce_to_lifts span k r rBound
    have qeq := (E.project_eq_iff _ _).1 hrest
    obtain ⟨aRest,bRest,eq⟩ := qeq
    refine ⟨fun i => c i+rest i,(E.project_eq_iff _ _).2 ⟨aRest-a,bRest-b,?_⟩⟩
    rw [B.evaluate_add]
    change B.evaluate rest-(f-B.evaluate c-(a*E.p+b*E.q)) = aRest*E.p+bRest*E.q at eq
    grind only
termination_by d

theorem coordinate_surjective (span : B.SpansLeading E) :
    Function.Surjective (B.quotientCoordinates E) := by
  intro x
  obtain ⟨a,rfl⟩ := TwoSidedIdealQuotient.mk_surjective E.equationsIdeal x
  obtain ⟨d,h⟩ := F.exhaustive a
  exact B.reduce_to_lifts E span d a h

private theorem coeff_zero_of_zero (indep : B.IndependentLeading E)
    (d : Nat) (c : I → R) (h : B.Supported d c)
    (zero : B.quotientCoordinates E c = 0) : ∀ i, c i = 0 := by
  obtain ⟨a,b,ha,hb,eq⟩ := E.bounded_ideal_presentation d (B.evaluate c)
    (B.evaluate_bound d c h) zero
  have lead : B.leading d c = F.top ((d : Int)-E.dp) a * F.top E.dp E.p +
        F.top ((d : Int)-E.dq) b * F.top E.dq E.q := by
    rw [← B.top_evaluate d c h, eq, F.top_add (E.product_p_bound ha) (E.product_q_bound hb),
      E.top_product_p ha, E.top_product_q hb]
  have sep := indep d c a b ha hb lead
  cases d with
  | zero =>
    intro i
    by_cases equal : B.weight i = 0
    · exact sep i equal
    · exact h i (by omega)
  | succ d =>
    have low : B.Supported d c := by
      intro i hi
      by_cases equal : B.weight i = d+1
      · exact sep i equal
      · exact h i (by omega)
    exact coeff_zero_of_zero indep d c low zero
termination_by d

private theorem index_bound (ls : List I) (i : I) (hi : i ∈ ls) :
    B.weight i ≤ (ls.map B.weight).foldr max 0 := by
  induction ls with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | inRest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih inRest) (Nat.le_max_right _ _)

theorem coordinate_injective (indep : B.IndependentLeading E) :
    Function.Injective (B.quotientCoordinates E) := by
  intro c d h
  let difference : I → R := fun i => c i-d i
  have differenceZero : B.quotientCoordinates E difference = 0 := by
    change E.project (B.evaluate (fun i => c i-d i)) = 0
    rw [B.evaluate_sub, TwoEquations.project, TwoSidedIdealQuotient.mk_sub]
    change E.project (B.evaluate c)-E.project (B.evaluate d) = 0
    change E.project (B.evaluate c) = E.project (B.evaluate d) at h
    rw [h]
    exact AddCommGroup.sub_self _
  let maxDegree := (B.indices.map B.weight).foldr max 0
  have bound : B.Supported maxDegree difference := by
    intro i hi
    have h := B.index_bound B.indices i (B.complete i)
    change maxDegree < B.weight i at hi
    change B.weight i ≤ maxDegree at h
    omega
  have zero := B.coeff_zero_of_zero E indep maxDegree difference bound differenceZero
  funext i
  have eq := zero i
  change c i-d i = 0 at eq
  grind only

/-- Unique, scalar-linear coordinates in the actual quotient ring. -/
theorem coordinate_basis (span : B.SpansLeading E) (indep : B.IndependentLeading E) :
    Function.Injective (B.quotientCoordinates E) ∧
      Function.Surjective (B.quotientCoordinates E) :=
  ⟨B.coordinate_injective E indep, B.coordinate_surjective E span⟩

end Candidates
end SpectralFilteredBasis

#print axioms SpectralFilteredBasis.Candidates.coordinate_basis
#print axioms SpectralFilteredBasis.Candidates.coordinates_scale
