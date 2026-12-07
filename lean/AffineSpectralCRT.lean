import AffineSpectralGrid
import BivariateFullEvaluation
import ConcreteSpectralBasis

/-! Evaluation on the affine line grid in the literal spectral factor.
The affine prefix products have the same extreme homogeneous parts as
the product basis of the spectral factor. -/
namespace AffineSpectralCRT
open Lean.Grind BivariateTotalDegree ConcreteSpectralIdeal
open AffineSpectralGrid (Line gap crossTime crossValue lineProduct)
open BivariateFullEvaluation (evaluate evaluate_zero evaluate_one evaluate_add evaluate_sub
  evaluate_mul evaluate_scalar evaluate_sum evaluate_homogeneous_line)
open SpectralFilteredBasis (Candidates)

variable {K : Type} [Field K]

noncomputable def affineLine (a : Line K) : Poly K := spectralLine a.slope - scalar a.intercept

private theorem affineLine_bound_top (a : Line K) :
    Low 1 (affineLine a) ∧ layer 1 (affineLine a) = spectralLine a.slope := by
  have leadBound := pure_bound (spectralLine_pure a.slope)
  have interceptBound := pure_bound (scalar_pure a.intercept)
  have bound : Low 1 (scalar a.intercept) :=
    filtration.mono (by decide : (0 : Int) ≤ 1) interceptBound
  refine ⟨filtration.sub leadBound bound,?_⟩
  have vanishes : layer 1 (scalar a.intercept) = 0 :=
    (filtration.drop bound).2 (by change Low (1-1) _; rwa [Int.sub_self])
  have eq := filtration.top_sub leadBound bound
  change layer 1 (affineLine a) = layer 1 (spectralLine a.slope) - layer 1 (scalar a.intercept) at eq
  rw [eq,show layer 1 (spectralLine a.slope) = _ from spectralLine_pure a.slope,vanishes]
  grind only

noncomputable def affineProduct : List (Line K) → Poly K
  | [] => scalar 1
  | a :: tail => affineLine a * affineProduct tail

theorem affineProduct_bound_top (as : List (Line K)) :
    Low as.length (affineProduct as) ∧
      layer as.length (affineProduct as) = leadingForm (as.map Line.slope) := by
  induction as with
  | nil => exact ⟨pure_bound (scalar_pure _),scalar_pure _⟩
  | cons a rest ih =>
    obtain ⟨bound,top⟩ := affineLine_bound_top a
    have deg : ((a::rest).length : Int) = 1+(rest.length : Int) := by simp; omega
    rw [deg,affineProduct,List.map_cons,leadingForm]
    exact ⟨filtration.mul bound ih.1,by rw [layer_mul bound ih.1,top,ih.2]⟩

theorem evaluate_affineProduct (as : List (Line K)) (x t : K) :
    evaluate x t (affineProduct as) = lineProduct x t as := by
  induction as with
  | nil => exact evaluate_scalar _ _ _
  | cons a rest ih => simp only [affineProduct,lineProduct,AffineSpectralGrid.product_cons,
      evaluate_mul,affineLine,evaluate_sub,spectralLine,scalar,evaluate_homogeneous_line,evaluate_scalar,
      AffineSpectralGrid.value,ih,lineProduct]

structure Arrangement (K : Type) [Field K] where
  left : List (Line K)
  right : List (Line K)
  rightDistinct : (right.map Line.slope).Nodup
  disjoint : ∀ a ∈ left, ∀ b ∈ right, a.slope ≠ b.slope

variable [IsCharP K 0] (G : Arrangement K)

noncomputable def equations : Data K where
  leftSlopes := G.left.map Line.slope
  rightSlopes := G.right.map Line.slope
  rightDistinct := G.rightDistinct
  disjoint := by
    intro slope hr hl
    obtain ⟨a,ha,pa⟩ := List.mem_map.1 hl
    obtain ⟨b,hb,pb⟩ := List.mem_map.1 hr
    exact G.disjoint a ha b hb (pa.trans pb.symm)
  p := affineProduct G.left
  q := affineProduct G.right
  pBound := by simpa only [List.length_map] using (affineProduct_bound_top G.left).1
  qBound := by simpa only [List.length_map] using (affineProduct_bound_top G.right).1
  pLeading := by simpa only [List.length_map] using (affineProduct_bound_top G.left).2
  qLeading := by simpa only [List.length_map] using (affineProduct_bound_top G.right).2

noncomputable abbrev Factor := (equations G).SpectralFactor
noncomputable abbrev Label := ConcreteSpectralBasis.Label (equations G)


def leftLine (i : Label G) : Line K :=
  G.left[i.1.val]'(by simpa only [equations,List.length_map] using i.1.isLt)

def rightLine (i : Label G) : Line K :=
  G.right[i.2.val]'(by simpa only [equations,List.length_map] using i.2.isLt)

omit [IsCharP K 0] in
theorem leftLine_mem (i : Label G) : leftLine G i ∈ G.left := List.getElem_mem _
omit [IsCharP K 0] in
theorem rightLine_mem (i : Label G) : rightLine G i ∈ G.right := List.getElem_mem _

private theorem crossing_unit (i : Label G) :
    (gap (leftLine G i) (rightLine G i))⁻¹*gap (leftLine G i) (rightLine G i) = 1 := by
  apply Field.inv_mul_cancel
  intro h
  apply G.disjoint _ (leftLine_mem G i) _ (rightLine_mem G i)
  unfold gap at h
  grind

def time (i : Label G) : K :=
  crossTime (gap (leftLine G i) (rightLine G i))⁻¹ (leftLine G i) (rightLine G i)

def lambda (i : Label G) : K :=
  crossValue (gap (leftLine G i) (rightLine G i))⁻¹ (leftLine G i) (rightLine G i)

theorem line_vanish (i : Label G) :
    AffineSpectralGrid.value (lambda G i) (time G i) (leftLine G i) = 0 ∧
      AffineSpectralGrid.value (lambda G i) (time G i) (rightLine G i) = 0 :=
  AffineSpectralGrid.crossing_lies_on_lines _ _ _ (crossing_unit G i)

omit [IsCharP K 0] in
private theorem prod_contains_zero {I : Type} (ls : List I) (f : I → K) (j : I) (h : j ∈ ls)
    (zero : f j = 0) : (ls.map f).prod = 0 := by
  induction ls with
  | nil => cases h
  | cons a tail ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.1 h with rfl | hm
    · rw [zero,Semiring.zero_mul]
    · rw [ih hm,Semiring.mul_zero]

theorem equations_vanish (i : Label G) :
    evaluate (lambda G i) (time G i) (equations G).p = 0 ∧
      evaluate (lambda G i) (time G i) (equations G).q = 0 := by
  change evaluate _ _ (affineProduct G.left) = 0 ∧ evaluate _ _ (affineProduct G.right) = 0
  rw [evaluate_affineProduct,evaluate_affineProduct]
  exact ⟨prod_contains_zero _ _ _ (leftLine_mem G i) (line_vanish G i).1,
    prod_contains_zero _ _ _ (rightLine_mem G i) (line_vanish G i).2⟩

/-- The actual map from the quotient by the two spectral equations to
the functions on the affine crossing grid. -/
noncomputable def readGrid (z : Factor G) : Label G → K :=
  Quotient.liftOn z (fun a i => evaluate (lambda G i) (time G i) a) (by
    intro a b h
    have eq := ((equations G).equations.project_eq_iff a b).1 (Quotient.sound h)
    obtain ⟨u,v,eq⟩ := eq
    funext i
    change a-b = u*(equations G).p+v*(equations G).q at eq
    have e := congrArg (evaluate (lambda G i) (time G i)) eq
    rw [evaluate_sub,evaluate_add,evaluate_mul,evaluate_mul,(equations_vanish G i).1,
      (equations_vanish G i).2,Semiring.mul_zero,Semiring.mul_zero,Semiring.add_zero] at e
    grind)

theorem readGrid_project (a : Poly K) (i : Label G) :
    readGrid G ((equations G).equations.project a) i = evaluate (lambda G i) (time G i) a := rfl

theorem readGrid_add (a b : Factor G) : readGrid G (a+b) = fun i => readGrid G a i+readGrid G b i := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  funext i
  exact evaluate_add _ _ x y

theorem readGrid_mul (a b : Factor G) : readGrid G (a*b) = fun i => readGrid G a i*readGrid G b i := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  funext i
  exact evaluate_mul _ _ x y

theorem readGrid_scalar (a : K) : readGrid G ((equations G).equations.project (scalar a)) = fun _ => a := by
  funext i
  exact evaluate_scalar _ _ a

noncomputable def prefixBasis (i : Label G) : Poly K :=
  affineProduct (G.left.take i.1.val) * affineProduct (G.right.take i.2.val)

omit [IsCharP K 0] in
private theorem leftPrefix_length (i : Label G) : (G.left.take i.1.val).length = i.1.val := by
  have h : i.1.val < G.left.length := by simpa only [equations,List.length_map] using i.1.isLt
  simp [Nat.min_eq_left (Nat.le_of_lt h)]

omit [IsCharP K 0] in
private theorem rightPrefix_length (i : Label G) : (G.right.take i.2.val).length = i.2.val := by
  have h : i.2.val < G.right.length := by simpa only [equations,List.length_map] using i.2.isLt
  simp [Nat.min_eq_left (Nat.le_of_lt h)]

omit [IsCharP K 0] in
private theorem prefixBasis_bound_top (i : Label G) :
    Low (ConcreteSpectralBasis.weight (equations G) i) (prefixBasis G i) ∧
      layer (ConcreteSpectralBasis.weight (equations G) i) (prefixBasis G i) =
        ConcreteSpectralBasis.product (equations G) i := by
  have hleft := affineProduct_bound_top (G.left.take i.1.val)
  have hright := affineProduct_bound_top (G.right.take i.2.val)
  rw [leftPrefix_length] at hleft
  rw [rightPrefix_length] at hright
  rcases hleft with ⟨hl,el⟩
  rcases hright with ⟨hr,er⟩
  unfold prefixBasis ConcreteSpectralBasis.weight
  rw [Int.natCast_add]
  refine ⟨filtration.mul hl hr,?_⟩
  rw [layer_mul hl hr,el,er,List.map_take,List.map_take]
  rfl

noncomputable def prefixCandidates : Candidates (filtration (R := K)) K (Label G) :=
  { ConcreteSpectralBasis.candidates (equations G) with
    lift := prefixBasis G
    liftBound := fun i => (prefixBasis_bound_top G i).1 }

omit [IsCharP K 0] in
private theorem prefixLeading (d : Nat) (c : Label G → K) :
    (prefixCandidates G).leading d c = (ConcreteSpectralBasis.candidates (equations G)).leading d c := by
  unfold Candidates.leading
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases e : ConcreteSpectralBasis.weight (equations G) i = d
  · subst d
    have h := (prefixBasis_bound_top G i).2
    rw [← (ConcreteSpectralBasis.product_pure (equations G) i)] at h
    simp only [prefixCandidates, ConcreteSpectralBasis.candidates, ite_true]
    change scalar (c i) * layer _ (prefixBasis G i) =
      scalar (c i) * layer _ (ConcreteSpectralBasis.product (equations G) i)
    rw [h]
  · exact (ite_eq_right e).trans (ite_eq_right e).symm

theorem prefixCoordinates_surjective :
    Function.Surjective ((prefixCandidates G).quotientCoordinates (equations G).equations) := by
  apply (prefixCandidates G).coordinate_surjective
  intro d a ha
  obtain ⟨c,u,v,hc,hu,hv,eq⟩ := ConcreteSpectralBasis.spans_leading (equations G) d a ha
  refine ⟨c,u,v,hc,hu,hv,?_⟩
  rwa [prefixLeading]

def before (i j : Label G) : Prop :=
  i.1.val < j.1.val ∨ (i.1 = j.1 ∧ i.2.val < j.2.val)

omit [IsCharP K 0] in
private theorem labels_sorted : (ConcreteSpectralBasis.labels (equations G)).Pairwise (before G) := by
  unfold ConcreteSpectralBasis.labels
  rw [List.pairwise_flatMap]
  have fin_sorted (n : Nat) : (List.finRange n).Pairwise (fun i j => i.val < j.val) := by
    apply List.pairwise_iff_getElem.2
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  constructor
  · intro l _
    exact (fin_sorted _).map _ (fun _ _ h => Or.inr ⟨rfl,h⟩)
  · apply (fin_sorted _).imp
    intro a b h x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.1 hy
    exact Or.inl h

omit [IsCharP K 0] in
private theorem labels_nodup : (ConcreteSpectralBasis.labels (equations G)).Nodup := by
  apply (labels_sorted G).imp
  intro a b h same
  subst b
  rcases h with lt | ⟨_,lt⟩ <;> omega

noncomputable def valueMatrix (i j : Label G) : K := evaluate (lambda G i) (time G i) (prefixBasis G j)

private theorem valueMatrix_below_only (r c : Label G) (order : before G r c) : valueMatrix G r c = 0 := by
  unfold valueMatrix prefixBasis
  rw [evaluate_mul,evaluate_affineProduct,evaluate_affineProduct]
  rcases order with left | ⟨_,right⟩
  · have hn : r.1.val < (G.left.take c.1.val).length := by rwa [leftPrefix_length]
    have inside : leftLine G r ∈ G.left.take c.1.val := by
      simpa only [leftLine,List.getElem_take] using
        (List.getElem_mem (l := G.left.take c.1.val) (n := r.1.val) hn)
    have zero := prod_contains_zero _ _ _ inside (line_vanish G r).1
    change lineProduct _ _ _ = 0 at zero
    rw [zero,Semiring.zero_mul]
  · have hn : r.2.val < (G.right.take c.2.val).length := by rwa [rightPrefix_length]
    have inside : rightLine G r ∈ G.right.take c.2.val := by
      simpa only [rightLine,List.getElem_take] using
        (List.getElem_mem (l := G.right.take c.2.val) (n := r.2.val) hn)
    have zero := prod_contains_zero _ _ _ inside (line_vanish G r).2
    change lineProduct _ _ _ = 0 at zero
    rw [zero,Semiring.mul_zero]

omit [IsCharP K 0] in
private theorem prod_nonzero {I : Type} (ls : List I) (f : I → K)
    (bound : ∀ i ∈ ls, f i ≠ 0) : (ls.map f).prod ≠ 0 := by
  induction ls with
  | nil => exact Ne.symm Field.zero_ne_one
  | cons i ls ih =>
    intro zero
    rw [List.map_cons,List.prod_cons] at zero
    rcases Field.of_mul_eq_zero zero with z | z
    · exact bound i List.mem_cons_self z
    · exact ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)) z

private theorem left_prefix_factors_nonzero (inject : Function.Injective (time G)) (r : Label G) :
    ∀ a ∈ G.left.take r.1.val, AffineSpectralGrid.value (lambda G r) (time G r) a ≠ 0 := by
  intro a ha hz
  obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.1 ha
  have lt : j < r.1.val := by rwa [leftPrefix_length] at hj
  let row : Label G := (⟨j,Nat.lt_trans lt r.1.isLt⟩,r.2)
  have line : leftLine G row = a := by
    simpa only [leftLine,row,List.getElem_take] using heq
  have other : rightLine G row = rightLine G r := rfl
  have ht := AffineSpectralGrid.crossing_unique (lambda G r) (time G r) _
    (leftLine G row) (rightLine G row) (crossing_unit G row)
    (by rwa [line]) (by rw [other]; exact (line_vanish G r).2)
  have equal : r = row := inject ht.1
  have first := congrArg (fun z : Label G => z.1.val) equal
  change r.1.val = j at first
  omega

private theorem right_prefix_factors_nonzero (inject : Function.Injective (time G)) (r : Label G) :
    ∀ a ∈ G.right.take r.2.val, AffineSpectralGrid.value (lambda G r) (time G r) a ≠ 0 := by
  intro a ha hz
  obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.1 ha
  have lt : j < r.2.val := by rwa [rightPrefix_length] at hj
  let row : Label G := (r.1,⟨j,Nat.lt_trans lt r.2.isLt⟩)
  have line : rightLine G row = a := by
    simpa only [rightLine,row,List.getElem_take] using heq
  have other : leftLine G row = leftLine G r := rfl
  have ht := AffineSpectralGrid.crossing_unique (lambda G r) (time G r) _
    (leftLine G row) (rightLine G row) (crossing_unit G row)
    (by rw [other]; exact (line_vanish G r).1) (by rwa [line])
  have equal : r = row := inject ht.1
  have second := congrArg (fun z : Label G => z.2.val) equal
  change r.2.val = j at second
  omega

private theorem valueMatrix_diagonal (inject : Function.Injective (time G)) (r : Label G) :
    valueMatrix G r r ≠ 0 := by
  unfold valueMatrix prefixBasis
  rw [evaluate_mul,evaluate_affineProduct,evaluate_affineProduct]
  intro zero
  rcases Field.of_mul_eq_zero zero with l | r'
  · exact prod_nonzero _ _ (left_prefix_factors_nonzero G inject r) l
  · exact prod_nonzero _ _ (right_prefix_factors_nonzero G inject r) r'

section Triangular
omit [IsCharP K 0]

private theorem matrix_tail_zero {I : Type} (ls : List I) (f : I → K)
    (zero : ∀ i ∈ ls, f i = 0) : (ls.map f).sum = 0 := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    rw [List.map_cons,List.sum_cons,zero i List.mem_cons_self,
      ih (fun j hj => zero j (List.mem_cons_of_mem _ hj)),AddCommMonoid.zero_add]

/-- Forward substitution on a lower triangular matrix over a field. -/
private theorem triangular_solve {I : Type} [DecidableEq I] (order : I → I → Prop)
    (a : I → I → K) (indices : List I) (sorted : indices.Pairwise order) (distinct : indices.Nodup)
    (unit : ∀ i ∈ indices, a i i ≠ 0)
    (upper : ∀ i ∈ indices, ∀ j ∈ indices, order i j → a i j = 0) (target : I → K) :
    ∃ c : I → K,
      (∀ i ∈ indices, (indices.map (fun j => a i j*c j)).sum = target i) ∧
      (∀ c' : I → K, (∀ i ∈ indices, (indices.map (fun j => a i j*c' j)).sum = target i) →
        ∀ i ∈ indices, c' i = c i) := by
  induction indices generalizing target with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons head tail ih =>
    obtain ⟨first,tailSorted⟩ := List.pairwise_cons.1 sorted
    obtain ⟨absent,tailDistinct⟩ := List.nodup_cons.1 distinct
    let v := (a head head)⁻¹*target head
    have vv : a head head*v = target head := by
      dsimp [v]
      rw [← Semiring.mul_assoc,Field.mul_inv_cancel (unit head List.mem_cons_self),Semiring.one_mul]
    let rem := fun i => target i - a i head*v
    obtain ⟨w,solution,only⟩ := ih tailSorted tailDistinct
      (fun i hi => unit i (List.mem_cons_of_mem _ hi))
      (fun i hi j hj h => upper i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) h) rem
    let c := fun j => if j = head then v else w j
    have atHead : c head = v := by simp [c]
    have atTail (i : I) (hi : i ∈ tail) : c i = w i := by
      have ne : i ≠ head := fun e => absent (e ▸ hi)
      simp [c,ne]
    have headSum (d : I → K) :
        ((head::tail).map (fun j => a head j*d j)).sum = a head head*d head := by
      simp only [List.map_cons,List.sum_cons]
      rw [matrix_tail_zero _ _ (fun j hj => by
        rw [upper head List.mem_cons_self j (List.mem_cons_of_mem _ hj) (first j hj),
          Semiring.zero_mul]),Semiring.add_zero]
    refine ⟨c,?_ ,?_⟩
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | old
      · rw [headSum,atHead,vv]
      · rw [List.map_cons,List.sum_cons,atHead]
        have sumEq : (tail.map (fun j => a i j*c j)).sum =
            (tail.map (fun j => a i j*w j)).sum := by
          rw [List.map_congr_left (fun j hj => congrArg (a i j*·) (atTail j hj))]
        rw [sumEq,solution i old]
        dsimp [rem]
        grind only
    · intro c' hc' i hi
      have headEq : c' head = v := by
        have e := hc' head List.mem_cons_self
        rw [headSum] at e
        have inverse := Field.inv_mul_cancel (unit head List.mem_cons_self)
        grind only
      rcases List.mem_cons.1 hi with rfl | hm
      · exact headEq.trans atHead.symm
      · rw [atTail i hm]
        apply only c' _ i hm
        intro j hj
        have eq := hc' j (List.mem_cons_of_mem _ hj)
        rw [List.map_cons,List.sum_cons,headEq] at eq
        dsimp [rem]
        grind only

end Triangular

open SpectralFilteredBasis.Candidates (quotientCoordinates)

private theorem readGrid_affineCoordinates (c : Label G → K) (r : Label G) :
    readGrid G ((prefixCandidates G).quotientCoordinates (equations G).equations c) r =
      ((ConcreteSpectralBasis.labels (equations G)).map (fun j => valueMatrix G r j*c j)).sum := by
  change evaluate (lambda G r) (time G r) ((prefixCandidates G).evaluate c) = _
  unfold Candidates.evaluate
  rw [evaluate_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  change evaluate (lambda G r) (time G r) (scalar (c j)*prefixBasis G j) = _
  rw [evaluate_mul,show evaluate _ _ (scalar (c j)) = c j from evaluate_scalar _ _ _,
    CommSemiring.mul_comm]
  rfl

/-- The actual Chinese remainder evaluation is bijective. Its inverse
is obtained by forward substitution in the affine prefix basis. -/
theorem readGrid_bijective (separated : Function.Injective (time G)) :
    Function.Injective (readGrid G) ∧ Function.Surjective (readGrid G) := by
  have solve (target : Label G → K) := triangular_solve (before G) (valueMatrix G)
    (ConcreteSpectralBasis.labels (equations G)) (labels_sorted G) (labels_nodup G)
    (fun i _ => valueMatrix_diagonal G separated i)
    (fun i _ j _ h => valueMatrix_below_only G i j h) target
  constructor
  · intro a b eq
    obtain ⟨c,rfl⟩ := prefixCoordinates_surjective G a
    obtain ⟨d,rfl⟩ := prefixCoordinates_surjective G b
    obtain ⟨e,_,unique⟩ := solve (readGrid G ((prefixCandidates G).quotientCoordinates (equations G).equations c))
    have left := unique c (fun i _ => (readGrid_affineCoordinates G c i).symm)
    have right := unique d (fun i _ => (readGrid_affineCoordinates G d i).symm.trans
      (congrFun eq i).symm)
    congr 1
    funext i
    exact (left i (ConcreteSpectralBasis.mem_labels _ i)).trans
      (right i (ConcreteSpectralBasis.mem_labels _ i)).symm
  · intro target
    obtain ⟨c,rows,_⟩ := solve target
    refine ⟨(prefixCandidates G).quotientCoordinates (equations G).equations c,?_⟩
    funext i
    rw [readGrid_affineCoordinates]
    exact rows i (ConcreteSpectralBasis.mem_labels _ i)

/-- The ideal detected by evaluation on the whole separated grid is
exactly the literal ideal of the two polynomial equations. -/
theorem vanishing_ideal (separated : Function.Injective (time G)) (p : Poly K) :
    (∀ i, evaluate (lambda G i) (time G i) p = 0) ↔
      ∃ a b : Poly K, p = a*(equations G).p+b*(equations G).q := by
  have zero : readGrid G (0 : Factor G) = fun _ => 0 := by
    funext i
    exact evaluate_zero _ _
  constructor
  · intro h
    apply ((equations G).equations.project_eq_zero_iff p).1
    apply (readGrid_bijective G separated).1
    rw [zero]
    exact funext h
  · rintro ⟨a,b,rfl⟩ i
    rw [evaluate_add,evaluate_mul,evaluate_mul,(equations_vanish G i).1,
      (equations_vanish G i).2,Semiring.mul_zero,Semiring.mul_zero,Semiring.add_zero]

private def numberedLeft (i : Fin G.left.length) : Fin (equations G).leftSlopes.length :=
  ⟨i.val,by simpa only [equations,List.length_map] using i.isLt⟩

private def numberedRight (i : Fin G.right.length) : Fin (equations G).rightSlopes.length :=
  ⟨i.val,by simpa only [equations,List.length_map] using i.isLt⟩

private def rightFirst : List (Label G) :=
  (List.finRange G.right.length).flatMap (fun j =>
    (List.finRange G.left.length).map (fun i => (numberedLeft G i,numberedRight G j)))

omit [IsCharP K 0] in
private theorem mem_rightFirst (p : Label G) : p ∈ rightFirst G := by
  let i : Fin G.left.length := ⟨p.1.val,by simpa only [equations,List.length_map] using p.1.isLt⟩
  let j : Fin G.right.length := ⟨p.2.val,by simpa only [equations,List.length_map] using p.2.isLt⟩
  exact List.mem_flatMap.2 ⟨j,List.mem_finRange j,List.mem_map.2 ⟨i,List.mem_finRange i,rfl⟩⟩

omit [IsCharP K 0] in
private theorem map_getElem {I : Type} (ls : List I) :
    (List.finRange ls.length).map (fun i => ls[i.val]) = ls := by
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_getElem

private def timeAt (a b : Line K) : K := crossTime (gap a b)⁻¹ a b

omit [IsCharP K 0] in
private theorem map_time_rightFirst :
    (rightFirst G).map (time G) = G.right.flatMap (fun b => G.left.map (fun a => timeAt a b)) := by
  calc
    _ = ((List.finRange G.right.length).map (fun i => G.right[i.val])).flatMap (fun b =>
        ((List.finRange G.left.length).map (fun i => G.left[i.val])).map (fun a => timeAt a b)) := by
      simp only [rightFirst,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
      rfl
    _ = _ := by rw [map_getElem G.right,map_getElem G.left]

omit [IsCharP K 0] in
private theorem map_nodup_mono {I X : Type} (ls : List I) (f : I → X) (distinct : (ls.map f).Nodup) :
    ∀ a ∈ ls, ∀ b ∈ ls, f a = f b → a = b := by
  induction ls with
  | nil => simp
  | cons h ls ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.1 distinct
    intro a ha b hb eq
    rcases List.mem_cons.1 ha with ea | ma <;> rcases List.mem_cons.1 hb with eb | mb
    · exact ea.trans eb.symm
    · rw [ea] at eq
      exact False.elim (fresh (List.mem_map.2 ⟨b,mb,eq.symm⟩))
    · rw [eb] at eq
      exact False.elim (fresh (List.mem_map.2 ⟨a,ma,eq⟩))
    · exact ih nd a ma b mb eq

/-- For any simple input slopes, the explicitly allowed affine lower
terms realize a split actual quotient of dimension `m*n`. -/
theorem exists_split_arrangement (leftSlopes rightSlopes : List K)
    (leftDistinct : leftSlopes.Nodup) (rightDistinct : rightSlopes.Nodup)
    (disjoint : ∀ a ∈ leftSlopes, ∀ b ∈ rightSlopes, a ≠ b) :
    ∃ G : Arrangement K, (equations G).leftSlopes = leftSlopes ∧
      (equations G).rightSlopes = rightSlopes ∧
      Function.Injective (readGrid G) ∧ Function.Surjective (readGrid G) := by
  obtain ⟨right,hr,distinct⟩ := AffineSpectralGrid.exists_distinct_projectedTimes_charZero
    leftSlopes rightSlopes leftDistinct disjoint
  let G : Arrangement K := {
    left := leftSlopes.map (fun a => ⟨a,0⟩)
    right := right
    rightDistinct := hr ▸ rightDistinct
    disjoint := by
      intro a ha b hb
      obtain ⟨s,hs,rfl⟩ := List.mem_map.1 ha
      have hb' : b.slope ∈ rightSlopes := hr ▸ List.mem_map.2 ⟨b,hb,rfl⟩
      exact disjoint s hs b.slope hb' }
  have separation : Function.Injective (time G) := by
    intro a b eq
    apply map_nodup_mono (rightFirst G) (time G) _ a (mem_rightFirst G a) b (mem_rightFirst G b) eq
    rw [map_time_rightFirst]
    change (right.flatMap (fun r => (leftSlopes.map fun s => (⟨s,0⟩ : Line K)).map
      (fun l => timeAt l r))).Nodup
    simpa only [List.map_map,Function.comp_def,timeAt,AffineSpectralGrid.projectedTimes,
      gap,crossTime,show ∀ x : K, x - 0 = x from fun x => by grind only] using distinct
  exact ⟨G,by simp [equations,G,List.map_map,Function.comp_def],hr,readGrid_bijective G separation⟩

end AffineSpectralCRT

#print axioms AffineSpectralCRT.affineProduct_bound_top
#print axioms AffineSpectralCRT.equations_vanish
#print axioms AffineSpectralCRT.readGrid_mul
#print axioms AffineSpectralCRT.prefixCoordinates_surjective
#print axioms AffineSpectralCRT.readGrid_bijective
#print axioms AffineSpectralCRT.vanishing_ideal
#print axioms AffineSpectralCRT.exists_split_arrangement
