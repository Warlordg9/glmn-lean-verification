import SpectralAlgebraLayers
import SpectralFilteredBasis

/-! The product basis of the actual inhomogeneous spectral factor
over any commutative algebra of a characteristic-zero field. The checked homogeneous spanning
and independence theorems are instantiated in the finite bivariate
polynomial ring and passed through degree descent. -/
namespace SpectralAlgebraBasis

open Lean.Grind
open BivariateTotalDegree
open SpectralAlgebraIdeal
open SpectralFilteredBasis (Candidates)
open SpectralLeadingSyzygy (PrefixTerm)
open SpectralAlgebraLayers (evaluatePrefixSum evaluateTerm)
open SpectralScalarCoefficients (characteristicOver)
open BivariateDehomogenization (evaluate)
open MatrixSuperalgebra (sumAdd sumPoint sumZeros)

variable {K R : Type} [Field K] [CommRing R] (D : Data K R)

abbrev Label (D : Data K R) := Fin D.leftSlopes.length × Fin D.rightSlopes.length

def labels : List (Label D) :=
  (List.finRange D.leftSlopes.length).flatMap (fun i =>
    (List.finRange D.rightSlopes.length).map (fun j => (i,j)))

theorem mem_labels (i : Label D) : i ∈ labels D :=
  List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,List.mem_map.mpr ⟨i.2,List.mem_finRange _,rfl⟩⟩

theorem labels_length :
    (labels D).length = D.leftSlopes.length*D.rightSlopes.length := by
  let row (i : Fin D.leftSlopes.length) :=
    (List.finRange D.rightSlopes.length).map (fun j => (i,j))
  have length (ls : List (Fin D.leftSlopes.length)) :
      (ls.flatMap row).length = ls.length*D.rightSlopes.length := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,row,List.length_map,
        List.length_finRange,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  change ((List.finRange D.leftSlopes.length).flatMap row).length = _
  rw [length,List.length_finRange]

def weight (i : Label D) : Nat := i.1.val+i.2.val

noncomputable def product (i : Label D) : Poly R :=
  leadingForm D.scalarMap (D.leftSlopes.take i.1.val)*leadingForm D.scalarMap (D.rightSlopes.take i.2.val)

theorem product_pure (i : Label D) : Pure (weight D i) (product D i) := by
  have p := leadingForm_pure D.scalarMap (D.leftSlopes.take i.1.val)
  have q := leadingForm_pure D.scalarMap (D.rightSlopes.take i.2.val)
  have lenP : (D.leftSlopes.take i.1.val).length = i.1.val := by simp [Nat.min_eq_left (Nat.le_of_lt i.1.isLt)]
  have lenQ : (D.rightSlopes.take i.2.val).length = i.2.val := by simp [Nat.min_eq_left (Nat.le_of_lt i.2.isLt)]
  have h := pure_mul p q
  rw [lenP,lenQ,← Int.natCast_add] at h
  exact h

theorem dehom_product (i : Label D) (x : R) :
    dehomAt (weight D i) (product D i) x =
      characteristicOver D.scalarMap (D.leftSlopes.take i.1.val) x * characteristicOver D.scalarMap (D.rightSlopes.take i.2.val) x := by
  let p := D.leftSlopes.take i.1.val
  let q := D.rightSlopes.take i.2.val
  have lenP : p.length = i.1.val := by simp [p,Nat.min_eq_left (Nat.le_of_lt i.1.isLt)]
  have lenQ : q.length = i.2.val := by simp [q,Nat.min_eq_left (Nat.le_of_lt i.2.isLt)]
  have h := dehomAt_mul (leadingForm_pure D.scalarMap p) (leadingForm_pure D.scalarMap q) x
  rw [dehomAt_leadingForm,dehomAt_leadingForm,lenP,lenQ,← Int.natCast_add] at h
  exact h

noncomputable def candidates : Candidates (filtration (R := R)) R (Label D) where
  indices := labels D
  complete := mem_labels D
  scalar :=
    { run := scalar
      zero := rfl
      one := rfl
      add := fun a b => SuperMonomials.scalar_poly_add a b |>.symm
      mul := fun a b => SuperMonomials.scalar_poly_mul a b |>.symm }
  scalarBound := fun c => pure_bound (scalar_pure c)
  scalarTop := scalar_pure
  lift := product D
  weight := weight D
  liftBound := fun i => pure_bound (product_pure D i)

private theorem pure_sum {I : Type} (ls : List I) (d : Int) (f : I → Poly R)
    (h : ∀ i, Pure d (f i)) : Pure d ((ls.map f).sum) := by
  induction ls with
  | nil => exact pure_zero _
  | cons i ls ih => exact pure_add (h i) ih

private theorem dehom_sum {I : Type} (ls : List I) (d : Int) (f : I → Poly R) (x : R) :
    dehomAt d ((ls.map f).sum) x = (ls.map fun i => dehomAt d (f i) x).sum := by
  induction ls with
  | nil => exact dehomAt_zero _ _
  | cons i ls ih => simp only [List.map_cons,List.sum_cons,dehomAt_add,ih]

private theorem sum_append {A : Type} [CommRing A] (l r : List A) :
    (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a l ih => simp only [List.cons_append,List.sum_cons,ih,AddCommMonoid.add_assoc]

private theorem sum_labels (f : Label D → R) :
    ((labels D).map f).sum =
      ((List.finRange D.leftSlopes.length).map fun i =>
        ((List.finRange D.rightSlopes.length).map (fun j => f (i,j))).sum).sum := by
  unfold labels
  generalize List.finRange D.leftSlopes.length = base
  induction base with
  | nil => rfl
  | cons i base ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,sum_append,
      List.map_cons,List.sum_cons,ih]

def termEval (d : Nat) (c : Label D → R) (x : R) (i : Label D) : R :=
  if weight D i = d then c i * characteristicOver D.scalarMap (D.leftSlopes.take i.1.val) x *
    characteristicOver D.scalarMap (D.rightSlopes.take i.2.val) x else 0

def gridEval (d : Nat) (c : Label D → R) (x : R) : R :=
  ((labels D).map (termEval D d c x)).sum

theorem pure_leading (d : Nat) (c : Label D → R) :
    Pure d ((candidates D).leading d c) := by
  change Pure d (((labels D).map (fun i => if weight D i=d then
    scalar (c i)*layer d (product D i) else 0)).sum)
  apply pure_sum
  intro i
  split
  · have h := pure_mul (scalar_pure (c i)) (layer_idempotent d (product D i))
    rwa [Int.zero_add] at h
  · exact pure_zero _

theorem dehom_leading (d : Nat) (c : Label D → R) (x : R) :
    dehomAt d ((candidates D).leading d c) x = gridEval D d c x := by
  change dehomAt d (((labels D).map (fun i => if weight D i=d then
    scalar (c i)*layer d (product D i) else 0)).sum) x = _
  rw [dehom_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold termEval
  by_cases h : weight D i=d
  · rw [ite_eq_left h,ite_eq_left h]
    have pure := product_pure D i
    rw [h] at pure
    rw [pure]
    have eval := dehomAt_mul (scalar_pure (c i)) (product_pure D i) x
    rw [Int.zero_add,dehomAt_scalar,dehom_product,h] at eval
    exact eval.trans (Semiring.mul_assoc _ _ _).symm
  · rw [ite_eq_right h,ite_eq_right h,dehomAt_zero]

private theorem gridEval_add (d : Nat) (c e : Label D → R) (x : R) :
    gridEval D d (fun i => c i+e i) x = gridEval D d c x+gridEval D d e x := by
  unfold gridEval
  rw [← sumAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : weight D i=d <;> simp [termEval,h,Semiring.right_distrib,AddCommMonoid.zero_add]

def point (b : PrefixTerm R) (i : Label D) : R :=
  if i.1.val=b.leftCount ∧ i.2.val=b.rightCount then b.coefficient else 0

def collect : List (PrefixTerm R) → Label D → R
  | [], _ => 0
  | b::terms, i => point D b i+collect terms i

private theorem point_support (b : PrefixTerm R) (d : Nat)
    (total : b.leftCount+b.rightCount=d) (i : Label D) (off : weight D i≠d) :
    point D b i = 0 := by
  unfold point
  apply ite_eq_right
  intro h
  exact off (by unfold weight; rw [h.1,h.2,total])

private theorem collect_support (terms : List (PrefixTerm R)) (d : Nat)
    (bounds : ∀ b ∈ terms, b.leftCount+b.rightCount=d) :
    (candidates D).SupportedAt d (collect D terms) := by
  intro i h
  induction terms with
  | nil => rfl
  | cons b terms ih =>
    change point D b i+collect D terms i=0
    rw [point_support D b d (bounds b List.mem_cons_self) i h,
      ih (fun t ht => bounds t (List.mem_cons_of_mem _ ht)),AddCommMonoid.zero_add]

private theorem gridEval_point (b : PrefixTerm R) (d : Nat)
    (lp : b.leftCount<D.leftSlopes.length) (rp : b.rightCount<D.rightSlopes.length)
    (total : b.leftCount+b.rightCount=d) (x : R) :
    gridEval D d (point D b) x = evaluateTerm D.scalarMap D.leftSlopes D.rightSlopes x b := by
  let i₀ : Fin D.leftSlopes.length := ⟨b.leftCount,lp⟩
  let j₀ : Fin D.rightSlopes.length := ⟨b.rightCount,rp⟩
  let value := evaluateTerm D.scalarMap D.leftSlopes D.rightSlopes x b
  have term (i : Fin D.leftSlopes.length) (j : Fin D.rightSlopes.length) :
      termEval D d (point D b) x (i,j) =
        if i=i₀ then (if j=j₀ then value else 0) else 0 := by
    by_cases hi : i=i₀ <;> by_cases hj : j=j₀
    · subst i j
      simp only [termEval,point,weight,i₀,j₀,total,ite_true,and_self,value,evaluateTerm]
    · have h : j.val ≠ b.rightCount := fun eq => hj (Fin.ext eq)
      subst i
      by_cases hw : i₀.val+j.val=d <;>
        simp [termEval,point,weight,hw,h,hj,Semiring.zero_mul]
    · have h : i.val ≠ b.leftCount := fun eq => hi (Fin.ext eq)
      subst j
      by_cases hw : i.val+j₀.val=d <;>
        simp [termEval,point,weight,hw,h,hi,Semiring.zero_mul]
    · have h : i.val ≠ b.leftCount := fun eq => hi (Fin.ext eq)
      by_cases hw : i.val+j.val=d <;>
        simp [termEval,point,weight,hw,h,hi,Semiring.zero_mul]
  unfold gridEval
  rw [sum_labels D]
  have row (i : Fin D.leftSlopes.length) :
      ((List.finRange D.rightSlopes.length).map fun j => termEval D d (point D b) x (i,j)).sum =
        if i=i₀ then value else 0 := by
    simp only [term]
    by_cases hi : i=i₀
    · simp only [hi,ite_true]
      exact sumPoint _ j₀ value (List.nodup_finRange _) (List.mem_finRange _)
    · simp only [hi,ite_false,sumZeros]
  simp only [row]
  exact sumPoint _ i₀ value (List.nodup_finRange _) (List.mem_finRange _)

theorem gridEval_collect (terms : List (PrefixTerm R)) (d : Nat) (x : R)
    (bounds : ∀ b ∈ terms, b.leftCount<D.leftSlopes.length ∧ b.rightCount<D.rightSlopes.length ∧
      b.leftCount+b.rightCount=d) :
    gridEval D d (collect D terms) x = evaluatePrefixSum D.scalarMap D.leftSlopes D.rightSlopes x terms := by
  induction terms with
  | nil =>
    have zero (i : Label D) : termEval D d (collect D []) x i = 0 := by
      unfold termEval
      split <;> simp [collect,Semiring.zero_mul]
    unfold gridEval
    rw [List.map_congr_left (g := fun _ => 0) (fun i _ => zero i),sumZeros]
    rfl
  | cons b terms ih =>
    obtain ⟨l,r,eq⟩ := bounds b List.mem_cons_self
    change gridEval D d (fun i => point D b i+collect D terms i) x =
      evaluateTerm D.scalarMap D.leftSlopes D.rightSlopes x b + evaluatePrefixSum D.scalarMap D.leftSlopes D.rightSlopes x terms
    rw [gridEval_add D,gridEval_point D b d l r eq,ih (fun t ht => bounds t (List.mem_cons_of_mem _ ht))]

def rowTerm (d : Nat) (c : Label D → R) (i : Fin D.leftSlopes.length) : Option (PrefixTerm R) :=
  if h : i.val≤d ∧ d-i.val<D.rightSlopes.length then
    some ⟨i.val,d-i.val,c (i,⟨d-i.val,h.2⟩)⟩
  else none

def degreeTerms (d : Nat) (c : Label D → R) : List (PrefixTerm R) :=
  (List.finRange D.leftSlopes.length).filterMap (rowTerm D d c)

theorem degreeTerms_bound (d : Nat) (c : Label D → R) (b : PrefixTerm R)
    (h : b ∈ degreeTerms D d c) :
    b.leftCount<D.leftSlopes.length ∧ b.rightCount<D.rightSlopes.length ∧ b.leftCount+b.rightCount=d := by
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp h
  unfold rowTerm at eq
  by_cases hh : i.val≤d ∧ d-i.val<D.rightSlopes.length
  · rw [dite_eq_left hh] at eq
    cases eq
    change i.val<D.leftSlopes.length ∧ d-i.val<D.rightSlopes.length ∧ i.val+(d-i.val)=d
    exact ⟨i.isLt,hh.2,by omega⟩
  · rw [dite_eq_right hh] at eq
    contradiction

private theorem rowTerm_left (d : Nat) (c : Label D → R) (i : Fin D.leftSlopes.length)
    (b : PrefixTerm R) (h : rowTerm D d c i = some b) : b.leftCount=i.val := by
  unfold rowTerm at h
  split at h
  · cases h
    rfl
  · contradiction

theorem degreeTerms_ordered (d : Nat) (c : Label D → R) :
    (degreeTerms D d c).Pairwise (fun a b => a.leftCount<b.leftCount) := by
  have base : (List.finRange D.leftSlopes.length).Pairwise (fun a b => a.val<b.val) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_finRange]
    change i<j
    exact lt
  exact base.filterMap _ (fun i j order a ha b hb => by
    rw [rowTerm_left D d c i a ha,rowTerm_left D d c j b hb]
    exact order)

theorem degreeTerms_member (d : Nat) (c : Label D → R) (i : Label D) (h : weight D i=d) :
    ⟨i.1.val,i.2.val,c i⟩ ∈ degreeTerms D d c := by
  have eq : d-i.1.val=i.2.val := by unfold weight at h; omega
  have present : i.1.val≤d ∧ d-i.1.val<D.rightSlopes.length := by
    rw [eq]
    exact ⟨by unfold weight at h; omega,i.2.isLt⟩
  apply List.mem_filterMap.mpr
  refine ⟨i.1,List.mem_finRange _,?_⟩
  rw [rowTerm,dite_eq_left present]
  have same : (⟨d-i.1.val,present.2⟩ : Fin D.rightSlopes.length) = i.2 := Fin.ext eq
  rw [same,eq]

theorem gridEval_degreeTerms (d : Nat) (c : Label D → R) (x : R) :
    gridEval D d c x = evaluatePrefixSum D.scalarMap D.leftSlopes D.rightSlopes x (degreeTerms D d c) := by
  unfold gridEval degreeTerms
  rw [sum_labels D]
  have row (i : Fin D.leftSlopes.length) :
      ((List.finRange D.rightSlopes.length).map (fun j => termEval D d c x (i,j))).sum =
        (rowTerm D d c i).elim 0 (evaluateTerm D.scalarMap D.leftSlopes D.rightSlopes x) := by
    by_cases present : i.val≤d ∧ d-i.val<D.rightSlopes.length
    · let j₀ : Fin D.rightSlopes.length := ⟨d-i.val,present.2⟩
      rw [rowTerm,dite_eq_left present]
      let value := evaluateTerm D.scalarMap D.leftSlopes D.rightSlopes x ⟨i.val,d-i.val,c (i,j₀)⟩
      change _ = value
      have term (j : Fin D.rightSlopes.length) :
          termEval D d c x (i,j) = if j=j₀ then value else 0 := by
        have matchIndex : weight D (i,j)=d ↔ j=j₀ := by
          unfold weight
          constructor
          · intro h
            change i.val+j.val=d at h
            apply Fin.ext
            change j.val=d-i.val
            omega
          · intro h
            subst j
            change i.val+(d-i.val)=d
            omega
        by_cases h : j=j₀
        · subst j
          simp [termEval,matchIndex,value,evaluateTerm,j₀]
        · simp [termEval,matchIndex,h]
      simp only [term]
      exact sumPoint _ j₀ value (List.nodup_finRange _) (List.mem_finRange _)
    · rw [rowTerm,dite_eq_right present]
      have zero (j : Fin D.rightSlopes.length) : termEval D d c x (i,j)=0 := by
        unfold termEval
        apply ite_eq_right
        intro h
        have hv := j.isLt
        change i.val+j.val=d at h
        exact present (by constructor <;> omega)
      simp only [zero,sumZeros]
      rfl
  simp only [row]
  generalize List.finRange D.leftSlopes.length = ls
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    cases h : rowTerm D d c i with
    | none =>
      rw [List.filterMap_cons_none h]
      simp only [List.map_cons,List.sum_cons,h,Option.elim,AddCommMonoid.zero_add]
      exact ih
    | some term =>
      rw [List.filterMap_cons_some h]
      simp only [List.map_cons,List.sum_cons,h,Option.elim,evaluatePrefixSum] at ih ⊢
      rw [ih]

variable [IsCharP K 0]

theorem spans_leading : (candidates D).SpansLeading D.equations := by
  intro d f _
  let fList := coefficientsAt d (layer d f)
  have fBound : fList.length ≤ d+1 := by
    dsimp [fList]
    rw [coefficientsAt_length]
    omega
  have disjoint : ∀ a ∈ D.leftSlopes, a ∉ D.rightSlopes := fun a h₀ h₁ => D.disjoint a h₁ h₀
  obtain ⟨terms,pM,qM,hp,hq,ht,eq⟩ :=
    SpectralAlgebraLayers.homogeneous_prefix_span D.scalarMap D.leftSlopes D.rightSlopes disjoint d fList fBound
  let c := collect D terms
  let a := liftAt ((d : Int)-D.leftSlopes.length) pM
  let b := liftAt ((d : Int)-D.rightSlopes.length) qM
  have aPure := liftAt_pure ((d : Int)-D.leftSlopes.length) pM
  have bPure := liftAt_pure ((d : Int)-D.rightSlopes.length) qM
  change Pure _ a at aPure
  change Pure _ b at bPure
  have ap := pure_mul aPure (leadingForm_pure D.scalarMap D.leftSlopes)
  have bq := pure_mul bPure (leadingForm_pure D.scalarMap D.rightSlopes)
  have ip : (d : Int)-D.leftSlopes.length+D.leftSlopes.length = d := by omega
  have iq : (d : Int)-D.rightSlopes.length+D.rightSlopes.length = d := by omega
  rw [ip] at ap
  rw [iq] at bq
  have pLen : pM.length ≤ ((d : Int)-D.leftSlopes.length+1).toNat := by omega
  have qLen : qM.length ≤ ((d : Int)-D.rightSlopes.length+1).toNat := by omega
  refine ⟨c,a,b,collect_support D terms d (fun t ht' => (ht t ht').2.2),
    pure_bound aPure,pure_bound bPure,?_⟩
  change layer d f = (candidates D).leading d c +
    (layer ((d : Int)-D.leftSlopes.length) a*layer D.leftSlopes.length D.p +
      layer ((d : Int)-D.rightSlopes.length) b*layer D.rightSlopes.length D.q)
  rw [aPure,bPure,D.pLeading,D.qLeading]
  apply pure_eq_of_dehomAt D.scalarMap d _ _ (layer_idempotent _ _) (pure_add (pure_leading D d c) (pure_add ap bq))
  intro x
  rw [dehomAt_add,dehomAt_add,dehom_leading,gridEval_collect D terms d x ht]
  have vP := dehomAt_mul aPure (leadingForm_pure D.scalarMap D.leftSlopes) x
  have vQ := dehomAt_mul bPure (leadingForm_pure D.scalarMap D.rightSlopes) x
  rw [ip,dehomAt_leadingForm] at vP
  rw [iq,dehomAt_leadingForm] at vQ
  rw [vP,vQ]
  have aValue := dehomAt_liftAt _ pM pLen x
  have bValue := dehomAt_liftAt _ qM qLen x
  change dehomAt ((d : Int)-D.leftSlopes.length) a x = _ at aValue
  change dehomAt ((d : Int)-D.rightSlopes.length) b x = _ at bValue
  rw [aValue,bValue]
  have h := eq x
  change dehomAt d (layer d f) x = _ at h
  grind only

theorem independent_leading : (candidates D).IndependentLeading D.equations := by
  intro d c a b _ _ relation i weightEq
  let aTop := layer ((d : Int)-D.leftSlopes.length) a
  let bTop := layer ((d : Int)-D.rightSlopes.length) b
  let pM := coefficientsAt ((d : Int)-D.leftSlopes.length) aTop
  let qM := coefficientsAt ((d : Int)-D.rightSlopes.length) bTop
  change (candidates D).leading d c =
    aTop*layer D.leftSlopes.length D.p + bTop*layer D.rightSlopes.length D.q at relation
  rw [D.pLeading,D.qLeading] at relation
  have ip : (d : Int)-D.leftSlopes.length+D.leftSlopes.length = d := by omega
  have iq : (d : Int)-D.rightSlopes.length+D.rightSlopes.length = d := by omega
  have pLen : pM.length≤d+1-D.leftSlopes.length := by
    dsimp [pM]
    rw [coefficientsAt_length]
    omega
  have qLen : qM.length≤d+1-D.rightSlopes.length := by
    dsimp [qM]
    rw [coefficientsAt_length]
    omega
  have disjoint : ∀ a ∈ D.leftSlopes, a ∉ D.rightSlopes := fun a h₀ h₁ => D.disjoint a h₁ h₀
  have rel (x : R) :
      evaluatePrefixSum D.scalarMap D.leftSlopes D.rightSlopes x (degreeTerms D d c) =
        characteristicOver D.scalarMap D.leftSlopes x*evaluate x pM +
          characteristicOver D.scalarMap D.rightSlopes x*evaluate x qM := by
    have eq := congrArg (fun z => dehomAt (d : Int) z x) relation
    rw [dehom_leading,gridEval_degreeTerms,dehomAt_add] at eq
    have ap : Pure ((d : Int)-D.leftSlopes.length) aTop := layer_idempotent _ _
    have bq : Pure ((d : Int)-D.rightSlopes.length) bTop := layer_idempotent _ _
    have pe := dehomAt_mul ap (leadingForm_pure D.scalarMap D.leftSlopes) x
    have qe := dehomAt_mul bq (leadingForm_pure D.scalarMap D.rightSlopes) x
    rw [ip,dehomAt_leadingForm] at pe
    rw [iq,dehomAt_leadingForm] at qe
    rw [pe,qe] at eq
    change _ = evaluate x pM*characteristicOver D.scalarMap D.leftSlopes x +
      evaluate x qM*characteristicOver D.scalarMap D.rightSlopes x at eq
    grind only
  exact SpectralAlgebraLayers.homogeneous_prefix_independent D.scalarMap D.leftSlopes D.rightSlopes
    disjoint d (degreeTerms D d c) (degreeTerms_ordered D d c) (degreeTerms_bound D d c)
    pM qM pLen qLen rel _ (degreeTerms_member D d c i weightEq)

noncomputable def coordinates (c : Label D → R) : D.SpectralFactor :=
  (candidates D).quotientCoordinates D.equations c

theorem coordinates_add (a b : Label D → R) :
    coordinates D (fun i => a i+b i) = coordinates D a+coordinates D b :=
  (candidates D).coordinates_add D.equations a b

theorem coordinates_scale (a : R) (c : Label D → R) :
    coordinates D (fun i => a*c i) =
      D.equations.project (scalar a)*coordinates D c :=
  (candidates D).coordinates_scale D.equations a c

/-- The factor has the product basis indexed by `Fin m × Fin n`.
This holds for all lower terms of the two equations with the stated
leading factors. -/
theorem product_basis :
    Function.Injective (coordinates D) ∧ Function.Surjective (coordinates D) :=
  (candidates D).coordinate_basis D.equations (spans_leading D) (independent_leading D)

end SpectralAlgebraBasis

#print axioms SpectralAlgebraBasis.spans_leading
#print axioms SpectralAlgebraBasis.independent_leading
#print axioms SpectralAlgebraBasis.product_basis

#print axioms SpectralAlgebraBasis.coordinates_add
#print axioms SpectralAlgebraBasis.coordinates_scale
