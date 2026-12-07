import SpectralAlgebraBasis
import HessenbergAdjugateOperator

/-! Spectral equations and leading coordinates of right continuant
vectors for the literal normalized Hessenberg pencil over an arbitrary
commutative scalar algebra. -/
namespace HessenbergSpectralFactor

open Lean.Grind
open RectangleCoordinateAlgebra (CoefficientMap)
open BivariateTotalDegree
open SpectralAlgebraIdeal
open MatrixSuperalgebra (sumPoint)

variable {K R : Type} [Field K] [CommRing R] (φ : CoefficientMap K R)

def initialSlopes (slope : Nat → K) (r : Nat) : List K := (List.range r).map slope

omit [Field K] in
@[simp] theorem initialSlopes_length (slope : Nat → K) (r : Nat) :
    (initialSlopes slope r).length=r := by simp [initialSlopes]

theorem leadingForm_append (a b : List K) :
    leadingForm φ (a++b) = leadingForm φ a*leadingForm φ b := by
  induction a with
  | nil =>
    change leadingForm φ b=(1 : Poly R)*leadingForm φ b
    rw [Semiring.one_mul]
  | cons u a ih =>
    rw [List.cons_append,leadingForm,leadingForm,ih,Semiring.mul_assoc]

noncomputable def lower (slope : Nat → K) (entries : Nat → Nat → R) (i j : Nat) : Poly R :=
  if i=j then spectralLine (φ.run (slope i))-scalar (entries i j) else -scalar (entries i j)

noncomputable def pencil (slope : Nat → K) (entries : Nat → Nat → R) (r : Nat) : Poly R :=
  HessenbergDeterminant.determinant (lower φ slope entries) r

private theorem low_raise {a : Poly R} {d e : Int} (h : Low d a) (le : d≤e) :
    Low e a :=
  fun p hp => h p (by omega)

private theorem lower_bound (slope : Nat → K) (entries : Nat → Nat → R) (i j : Nat) :
    Low (if i=j then 1 else 0) (lower φ slope entries i j) := by
  by_cases same : i=j
  · rw [lower,ite_eq_left same,ite_eq_left same]
    exact low_sub (pure_bound (spectralLine_pure _))
      (low_raise (pure_bound (scalar_pure _)) (by omega))
  · rw [lower,ite_eq_right same,ite_eq_right same]
    exact low_neg (pure_bound (scalar_pure _))

private theorem lower_diagonal_leading (slope : Nat → K) (entries : Nat → Nat → R) (i : Nat) :
    layer 1 (lower φ slope entries i i) = spectralLine (φ.run (slope i)) := by
  simp only [lower,ite_true,layer_sub]
  rw [spectralLine_pure]
  have low : Low 0 (scalar (entries i i)) := pure_bound (scalar_pure _)
  have lower : Low ((1 : Int)-1) (scalar (entries i i)) := low
  have zero := (lower_iff (d := 1) (low_raise low (by omega))).2 lower
  rw [zero]
  grind only

private theorem low_sum {I : Type} (ls : List I) (d : Int) (f : I → Poly R)
    (bound : ∀ i ∈ ls, Low d (f i)) : Low d ((ls.map f).sum) := by
  induction ls with
  | nil => exact filtration.zero _
  | cons i ls ih =>
    exact low_add (bound i List.mem_cons_self) (ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)))

private theorem layer_sum {I : Type} (ls : List I) (d : Int) (f : I → Poly R) :
    layer d ((ls.map f).sum) = (ls.map fun i => layer d (f i)).sum := by
  induction ls with
  | nil => exact pure_zero d
  | cons i ls ih => simp only [List.map_cons,List.sum_cons,layer_add,ih]

theorem pencil_bound (slope : Nat → K) (entries : Nat → Nat → R) (r : Nat) :
    Low r (pencil φ slope entries r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero =>
      rw [pencil,HessenbergDeterminant.determinant_eq_continuant,SpectralBezoutian.continuant_zero]
      exact pure_bound (scalar_pure (1 : R))
    | succ r =>
      unfold pencil
      rw [HessenbergDeterminant.determinant_succ]
      apply low_sum
      intro i _
      have bound := low_mul (lower_bound φ slope entries r i.val) (ih i.val i.isLt)
      apply low_raise bound
      split <;> omega

/-- The actual Hessenberg determinant has the prescribed product of
its spectral lines as its leading homogeneous component. -/
theorem pencil_leading (slope : Nat → K) (entries : Nat → Nat → R) (r : Nat) :
    layer r (pencil φ slope entries r) = leadingForm φ (initialSlopes slope r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero =>
      rw [pencil,HessenbergDeterminant.determinant_eq_continuant,SpectralBezoutian.continuant_zero]
      exact scalar_pure (1 : R)
    | succ r =>
      have expansion := HessenbergDeterminant.determinant_succ (lower φ slope entries) r
      change pencil φ slope entries (r+1) =
        ((List.finRange (r+1)).map fun k => lower φ slope entries r k.val*pencil φ slope entries k.val).sum at expansion
      rw [expansion,layer_sum]
      have last :
          layer ((r+1 : Nat) : Int) (lower φ slope entries r r*pencil φ slope entries r) =
            spectralLine (φ.run (slope r))*leadingForm φ (initialSlopes slope r) := by
        have hLower : Low 1 (lower φ slope entries r r) := by
          simpa only [ite_true] using lower_bound φ slope entries r r
        have eq := layer_mul hLower (pencil_bound φ slope entries r)
        rw [lower_diagonal_leading,ih r (by omega)] at eq
        rwa [show (1 : Int)+(r : Int)=((r+1 : Nat) : Int) by omega] at eq
      let value := spectralLine (φ.run (slope r))*leadingForm φ (initialSlopes slope r)
      have terms (i : Fin (r+1)) :
          layer ((r+1 : Nat) : Int) (lower φ slope entries r i.val*pencil φ slope entries i.val) =
            if i=Fin.last r then value else 0 := by
        by_cases same : i=Fin.last r
        · subst i
          simpa only [Fin.val_last,ite_true] using last
        · rw [ite_eq_right same]
          have ne : r≠i.val := fun h => same (Fin.ext h.symm)
          have b : Low 0 (lower φ slope entries r i.val) := by
            simpa only [ne,ite_false] using lower_bound φ slope entries r i.val
          have low := low_mul b (pencil_bound φ slope entries i.val)
          have more : Low (((r+1 : Nat) : Int)-1)
              (lower φ slope entries r i.val*pencil φ slope entries i.val) :=
            low_raise low (by have := i.isLt; omega)
          exact (lower_iff (low_raise more (by omega))).2 more
      rw [List.map_congr_left (g := fun i => if i=Fin.last r then value else 0)
        (fun i _ => terms i)]
      rw [sumPoint _ (Fin.last r) value (List.nodup_finRange _) (List.mem_finRange _)]
      unfold initialSlopes
      rw [List.range_succ,List.map_append,leadingForm_append]
      change spectralLine (φ.run (slope r))*leadingForm φ ((List.range r).map slope) =
        leadingForm φ ((List.range r).map slope)*(spectralLine (φ.run (slope r))*1)
      rw [Semiring.mul_one,CommSemiring.mul_comm]

theorem right_coordinate_leading (slope : Nat → K) (entries : Nat → Nat → R) (j : Nat) :
    layer j (SpectralBezoutian.continuant (lower φ slope entries) j) =
      leadingForm φ (initialSlopes slope j) := by
  have eq := pencil_leading φ slope entries j
  rwa [pencil,HessenbergDeterminant.determinant_eq_continuant] at eq

omit [Field K] in
theorem initialSlopes_take (slope : Nat → K) (j r : Nat) (bound : j≤r) :
    (initialSlopes slope r).take j = initialSlopes slope j := by
  unfold initialSlopes
  rw [← List.map_take,List.take_range,Nat.min_eq_left bound]

/-- The actual pair of spectral determinants satisfies all inputs of
the rank-(mn) product basis over the coefficient algebra. -/
noncomputable def spectralData (m n : Nat)
    (μ ν : Nat → K) (x y : Nat → Nat → R)
    (distinct : (initialSlopes ν n).Nodup)
    (disjoint : ∀ u ∈ initialSlopes ν n, u∉initialSlopes μ m) : Data K R where
  scalarMap := φ
  leftSlopes := initialSlopes μ m
  rightSlopes := initialSlopes ν n
  rightDistinct := distinct
  disjoint := disjoint
  p := pencil φ μ x m
  q := pencil φ ν y n
  pBound := by simpa only [initialSlopes_length] using pencil_bound φ μ x m
  qBound := by simpa only [initialSlopes_length] using pencil_bound φ ν y n
  pLeading := by simpa only [initialSlopes_length] using pencil_leading φ μ x m
  qLeading := by simpa only [initialSlopes_length] using pencil_leading φ ν y n

variable [IsCharP K 0]

theorem hessenberg_product_basis (m n : Nat)
    (μ ν : Nat → K) (x y : Nat → Nat → R)
    (distinct : (initialSlopes ν n).Nodup)
    (disjoint : ∀ u ∈ initialSlopes ν n, u∉initialSlopes μ m) :
    Function.Injective (SpectralAlgebraBasis.coordinates
      (spectralData φ m n μ ν x y distinct disjoint)) ∧
    Function.Surjective (SpectralAlgebraBasis.coordinates
      (spectralData φ m n μ ν x y distinct disjoint)) :=
  SpectralAlgebraBasis.product_basis _

end HessenbergSpectralFactor

#print axioms HessenbergSpectralFactor.pencil_leading
#print axioms HessenbergSpectralFactor.hessenberg_product_basis
