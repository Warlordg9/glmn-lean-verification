import PositiveGradedGeneration
import SaturatedImage

/-!
For a positively graded module, projecting a relation modulo the
positive ideal produces the lower-degree relations needed by graded
Nakayama. A nonzero homogeneous minor at the origin also separates
the lifts in any ambient coordinates over a domain.
-/
namespace GradedOriginBasis
open Lean.Grind PositiveGradedGeneration

variable {R M I : Type} [Ring R] [AddCommGroup M]

/-- A direct-sum grading given by component projections. Every element
has a finite primary decomposition, with no bound fixed in advance. -/
structure Grading (A : Type) [AddCommGroup A] where
  component : Nat → A → A
  zero : ∀ d, component d 0 = 0
  add : ∀ d x y, component d (x+y) = component d x + component d y
  orthogonal : ∀ d e x, component d (component e x) =
    if d = e then component e x else 0
  decompose : ∀ x, ∃ degrees : List Nat, x = (degrees.map fun d => component d x).sum

namespace Grading

variable {A : Type} [AddCommGroup A] (g : Grading A)

def Homogeneous (d : Nat) (x : A) : Prop := g.component d x = x

theorem component_homogeneous (d : Nat) (x : A) : g.Homogeneous d (g.component d x) := by
  simp [Homogeneous, g.orthogonal]

theorem component_of_homogeneous {e : Nat} {x : A} (h : g.Homogeneous e x) (d : Nat) :
    g.component d x = if d = e then x else 0 := by
  have eq := g.orthogonal d e x
  rwa [show g.component e x = x from h] at eq

theorem component_sum {T : Type} (d : Nat) (xs : List T) (f : T → A) :
    g.component d ((xs.map f).sum) = (xs.map (fun x => g.component d (f x))).sum := by
  induction xs with
  | nil => exact g.zero d
  | cons t xs ih =>
    simp only [List.map_cons,List.sum_cons,g.add,ih]

theorem homogeneous_decomposition (x : A) : ∃ pieces : List (Nat × A),
    (∀ t ∈ pieces, g.Homogeneous t.1 t.2) ∧ x = (pieces.map Prod.snd).sum := by
  obtain ⟨ds, eq⟩ := g.decompose x
  refine ⟨ds.map (fun d => (d,g.component d x)),?_,?_⟩
  · intro t h
    obtain ⟨d,_,rfl⟩ := List.mem_map.1 h
    exact g.component_homogeneous d x
  · simpa only [List.map_map,Function.comp_def] using eq

end Grading

/-- Scalar multiplication preserves the degree sum. A scalar of
degree zero and a basis lift of degree j therefore contribute only
to the degree-j projection. -/
structure GradedAction (R M : Type) [Ring R] [AddCommGroup M] where
  action : Action R M
  base : Grading R
  module : Grading M
  scalar_zero : ∀ x, action.run 0 x = 0
  scalar_add : ∀ c d x, action.run (c+d) x = action.run c x + action.run d x
  mul_homogeneous : ∀ i j c x, base.Homogeneous i c → module.Homogeneous j x →
    module.Homogeneous (i+j) (action.run c x)

namespace GradedAction

variable (a : GradedAction R M)

private theorem run_sum_left {T : Type} (xs : List T) (f : T → R) (x : M) :
    a.action.run ((xs.map f).sum) x = (xs.map (fun t => a.action.run (f t) x)).sum := by
  induction xs with
  | nil => exact a.scalar_zero x
  | cons t xs ih => simp only [List.map_cons,List.sum_cons,a.scalar_add,ih]

private theorem run_sum_right {T : Type} (xs : List T) (f : T → M) (c : R) :
    a.action.run c ((xs.map f).sum) = (xs.map (fun t => a.action.run c (f t))).sum := by
  induction xs with
  | nil => exact a.action.run_zero c
  | cons t xs ih => simp only [List.map_cons,List.sum_cons,a.action.run_add,ih]

private def remainderSum (rem : List (LowerTerm R M)) : M :=
  (rem.map (fun t => a.action.run t.scalar t.value)).sum

private theorem remainderSum_append (left right : List (LowerTerm R M)) :
    a.remainderSum (left++right) = a.remainderSum left + a.remainderSum right := by
  induction left with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons t left ih =>
    simp only [remainderSum,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,AddCommMonoid.add_assoc]

private def Lower (d : Nat) (rem : List (LowerTerm R M)) : Prop :=
  ∀ t ∈ rem, t.degree < d ∧ a.module.Homogeneous t.degree t.value

private theorem lower_append {d : Nat} {l r : List (LowerTerm R M)}
    (hl : a.Lower d l) (hr : a.Lower d r) : a.Lower d (l++r) :=
  fun t h => (List.mem_append.1 h).elim (hl t) (hr t)

/-- Project a positive-degree scalar times any module element. Every
surviving module factor has strictly smaller degree. -/
private theorem project_homogeneous_scalar (d i : Nat) (c : R) (x : M) (positive : 0 < i)
    (hc : a.base.Homogeneous i c) :
    ∃ rem : List (LowerTerm R M), a.Lower d rem ∧
      a.module.component d (a.action.run c x) = a.remainderSum rem := by
  obtain ⟨ds, eq⟩ := a.module.decompose x
  have sx : a.action.run c x = (ds.map (fun j => a.action.run c (a.module.component j x))).sum := by
    exact (congrArg (a.action.run c) eq).trans
      (a.run_sum_right ds (fun j => a.module.component j x) c)
  rw [sx,a.module.component_sum]
  clear eq sx
  induction ds with
  | nil => exact ⟨[],by simp [Lower],rfl⟩
  | cons j ds ih =>
    have term : a.module.Homogeneous (i+j) (a.action.run c (a.module.component j x)) :=
      a.mul_homogeneous i j c _ hc (a.module.component_homogeneous j x)
    obtain ⟨tail,low,tail_eq⟩ := ih
    simp only [List.map_cons,List.sum_cons,a.module.component_of_homogeneous term,tail_eq]
    by_cases keep : d = i+j
    · rw [ite_eq_left keep]
      refine ⟨⟨c,j,a.module.component j x⟩::tail,?_,rfl⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | rest
      · exact ⟨by change j < d; omega,a.module.component_homogeneous j x⟩
      · exact low t rest
    · simp only [keep,ite_false,AddCommMonoid.zero_add]
      exact ⟨tail,low,rfl⟩

private theorem project_positive (d : Nat) (c : R) (x : M) (hc : a.base.component 0 c = 0) :
    ∃ rem : List (LowerTerm R M), a.Lower d rem ∧
      a.module.component d (a.action.run c x) = a.remainderSum rem := by
  obtain ⟨ds, eq⟩ := a.base.decompose c
  have sx : a.action.run c x =
      (ds.map (fun i => a.action.run (a.base.component i c) x)).sum := by
    exact (congrArg (fun s => a.action.run s x) eq).trans
      (a.run_sum_left ds (fun i => a.base.component i c) x)
  rw [sx,a.module.component_sum]
  clear eq sx
  induction ds with
  | nil => exact ⟨[],by simp [Lower],rfl⟩
  | cons i ds ih =>
    obtain ⟨tail,low,tail_eq⟩ := ih
    simp only [List.map_cons,List.sum_cons,tail_eq]
    cases i with
    | zero =>
      rw [hc,a.scalar_zero,a.module.zero,AddCommMonoid.zero_add]
      exact ⟨tail,low,rfl⟩
    | succ i =>
      obtain ⟨head,head_low,head_eq⟩ :=
        a.project_homogeneous_scalar d (i+1) _ x (by omega) (a.base.component_homogeneous (i+1) c)
      exact ⟨head++tail,a.lower_append head_low low,
        congrArg (· + a.remainderSum tail) head_eq |>.trans (a.remainderSum_append head tail).symm⟩

private theorem project_positive_sum (d : Nat) (ts : List (R × M))
    (positive : ∀ t ∈ ts, a.base.component 0 t.1 = 0) :
    ∃ rem : List (LowerTerm R M), a.Lower d rem ∧
      a.module.component d ((ts.map fun t => a.action.run t.1 t.2).sum) = a.remainderSum rem := by
  rw [a.module.component_sum]
  induction ts with
  | nil => exact ⟨[],by simp [Lower],rfl⟩
  | cons t ts ih =>
    obtain ⟨head,head_low,head_eq⟩ := a.project_positive d t.1 t.2 (positive t List.mem_cons_self)
    obtain ⟨tail,tail_low,tail_eq⟩ := ih (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    refine ⟨head++tail,a.lower_append head_low tail_low,?_⟩
    simp only [List.map_cons,List.sum_cons,head_eq,tail_eq,a.remainderSum_append]

private theorem project_graded_lifts (b : I → M) (degrees : I → Nat)
    (hb : ∀ i, a.module.Homogeneous (degrees i) (b i)) (d : Nat) (xs : List (R × I))
    (constant : ∀ t ∈ xs, a.base.Homogeneous 0 t.1) :
    ∃ ys : List (R × I), (∀ t ∈ ys, degrees t.2 = d) ∧
      a.module.component d (combination a.action b xs) = combination a.action b ys := by
  induction xs with
  | nil => exact ⟨[],by simp,a.module.zero d⟩
  | cons t xs ih =>
    obtain ⟨tail,tail_grade,tail_eq⟩ := ih (fun x hx => constant x (List.mem_cons_of_mem _ hx))
    have head_grade : a.module.Homogeneous (degrees t.2) (a.action.run t.1 (b t.2)) :=
      Nat.zero_add (degrees t.2) ▸
        a.mul_homogeneous 0 (degrees t.2) t.1 (b t.2) (constant t List.mem_cons_self) (hb t.2)
    change ∃ ys, (∀ t ∈ ys, degrees t.2 = d) ∧
      a.module.component d (a.action.run t.1 (b t.2) + combination a.action b xs) =
        combination a.action b ys
    rw [a.module.add,a.module.component_of_homogeneous head_grade,tail_eq]
    by_cases eq : d = degrees t.2
    · refine ⟨t::tail,?_ ,?_⟩
      · intro x hx
        exact (List.mem_cons.1 hx).elim (fun h => h ▸ eq.symm) (tail_grade x)
      · rw [ite_eq_left eq]
        rfl
    · rw [ite_eq_right eq,AddCommMonoid.zero_add]
      exact ⟨tail,tail_grade,rfl⟩

/-- Spanning modulo the positive ideal gives spanning of the graded
module. The positive-ideal equality may be ungraded. Its projection
is constructed before applying the degree-descent theorem. -/
theorem span_of_origin (b : I → M) (degrees : I → Nat)
    (hb : ∀ i, a.module.Homogeneous (degrees i) (b i))
    (origin_span : ∀ x : M, ∃ (xs : List (R × I)) (terms : List (R × M)),
      (∀ t ∈ xs, a.base.Homogeneous 0 t.1) ∧
      (∀ t ∈ terms, a.base.component 0 t.1 = 0) ∧
      x = combination a.action b xs + (terms.map (fun t => a.action.run t.1 t.2)).sum) :
    ∀ x, InSpan a.action b x := by
  apply span_of_homogeneous_decomposition a.action b a.module.Homogeneous
  · apply homogeneous_span a.action b a.module.Homogeneous
    intro d x hx
    obtain ⟨xs, terms, constants, positives, eq⟩ := origin_span x
    obtain ⟨ys,_,eq_left⟩ := a.project_graded_lifts b degrees hb d xs constants
    obtain ⟨rem,lower,eq_right⟩ := a.project_positive_sum d terms positives
    have result := congrArg (a.module.component d) eq
    rw [a.module.add,eq_left,eq_right] at result
    exact ⟨ys,rem,lower,(show x = a.module.component d x from hx.symm).trans result⟩
  · exact a.module.homogeneous_decomposition

/-- A fibre map realizes the quotient by the positive ideal. The
kernel description uses finite sums of positive coefficients. -/
structure OriginMap (F : Type) [AddCommGroup F] where
  run : M → F
  map_zero : run 0 = 0
  map_sub : ∀ x y, run (x-y) = run x - run y
  kernel : ∀ x, run x = 0 → ∃ terms : List (R × M),
    (∀ t ∈ terms, a.base.component 0 t.1 = 0) ∧
      x = (terms.map (fun t => a.action.run t.1 t.2)).sum

theorem span_of_fibre {F : Type} [AddCommGroup F] (fibre : a.OriginMap F)
    (b : I → M) (degrees : I → Nat)
    (hb : ∀ i, a.module.Homogeneous (degrees i) (b i))
    (spans : ∀ x : M, ∃ xs : List (R × I),
      (∀ t ∈ xs, a.base.Homogeneous 0 t.1) ∧
      fibre.run (combination a.action b xs) = fibre.run x) :
    ∀ x, InSpan a.action b x := by
  apply a.span_of_origin b degrees hb
  intro x
  obtain ⟨xs,constants,eq⟩ := spans x
  have zero : fibre.run (x-combination a.action b xs) = 0 := by
    rw [fibre.map_sub,eq,AddCommGroup.sub_self]
  obtain ⟨terms,positive,remainder⟩ := fibre.kernel _ zero
  refine ⟨xs,terms,constants,positive,?_⟩
  rw [← remainder,AddCommMonoid.add_comm (combination a.action b xs),AddCommGroup.sub_add_cancel]

/-- Evaluate a coefficient vector on an indexed finite family. -/
def evaluate {r : Nat} (b : Fin r → M) (c : Fin r → R) : M :=
  ((List.finRange r).map (fun i => a.action.run (c i) (b i))).sum

private theorem sum_terms_add {T : Type} (ls : List T) (f g : T → M) :
    (ls.map (fun i => f i + g i)).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i ls ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [AddCommMonoid.add_assoc (f i) (g i),
      AddCommMonoid.add_left_comm (g i),← AddCommMonoid.add_assoc (f i)]

theorem evaluate_add {r : Nat} (b : Fin r → M) (c d : Fin r → R) :
    a.evaluate b (fun i => c i+d i) = a.evaluate b c + a.evaluate b d := by
  simp only [evaluate,a.scalar_add,sum_terms_add]

private theorem sum_single {T : Type} [DecidableEq T] (ls : List T) (i : T) (x : M)
    (nodup : ls.Nodup) :
    (ls.map (fun j => if i = j then x else 0)).sum = if i ∈ ls then x else 0 := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.1 nodup
    by_cases same : i = j
    · subst j
      simp only [List.map_cons,List.sum_cons,ite_true,ih distinct,ite_eq_right absent,
        List.mem_cons_self,AddCommMonoid.add_zero]
    · simp only [List.map_cons,List.sum_cons,ih distinct,
        List.mem_cons,same,false_or,ite_false,AddCommMonoid.zero_add]

theorem evaluate_single {r : Nat} (b : Fin r → M) (i : Fin r) (c : R) :
    a.evaluate b (fun j => if i=j then c else 0) = a.action.run c (b i) := by
  unfold evaluate
  have eq (j : Fin r) :
      a.action.run (if i=j then c else 0) (b j) = if i=j then a.action.run c (b i) else 0 := by
    split
    · rename_i h
      subst j
      rfl
    · exact a.scalar_zero _
  simp only [eq,sum_single _ i _ (List.nodup_finRange r),List.mem_finRange,ite_true]

theorem evaluate_zero {r : Nat} (b : Fin r → M) : a.evaluate b (fun _ => 0) = 0 := by
  have sum_zero (ls : List (Fin r)) : (ls.map fun _ => (0 : M)).sum = 0 := by
    induction ls with
    | nil => rfl
    | cons i ls ih => simp only [List.map_cons,List.sum_cons,ih,AddCommMonoid.zero_add]
  simpa only [evaluate,a.scalar_zero] using sum_zero (List.finRange r)

theorem exists_vector_of_combination {r : Nat} (b : Fin r → M) (xs : List (R × Fin r)) :
    ∃ c : Fin r → R, a.evaluate b c = combination a.action b xs := by
  induction xs with
  | nil => exact ⟨fun _ => 0,a.evaluate_zero b⟩
  | cons t xs ih =>
    obtain ⟨c,eq⟩ := ih
    refine ⟨fun j => (if t.2=j then t.1 else 0)+c j,?_⟩
    rw [a.evaluate_add,a.evaluate_single,eq]
    rfl

end GradedAction

section AmbientCoordinates

open SaturatedImage (applyMatrix sumOn)

variable {C J : Type} [CommRing C] {r : Nat}

private theorem sumOn_congr (indices : List (Fin r)) {f g : Fin r → C}
    (eq : ∀ i ∈ indices, f i = g i) : sumOn indices f = sumOn indices g := by
  unfold sumOn
  rw [List.map_congr_left eq]

private theorem sumOn_zero (indices : List (Fin r)) : sumOn indices (fun _ => (0 : C)) = 0 := by
  induction indices with
  | nil => rfl
  | cons i indices ih => rw [SaturatedImage.sumOn_cons,ih,AddCommMonoid.zero_add]

private theorem matrix_zero (A : J → Fin r → C) :
    applyMatrix (List.finRange r) A (fun _ => 0) = fun _ => 0 := by
  funext j
  unfold applyMatrix
  simp only [Semiring.mul_zero,sumOn_zero]

private theorem matrix_sub (A : J → Fin r → C) (x y : Fin r → C) (j : J) :
    applyMatrix (List.finRange r) A (fun i => x i-y i) j =
      applyMatrix (List.finRange r) A x j - applyMatrix (List.finRange r) A y j := by
  let t (i : Fin r) := A j i * x i
  let s (i : Fin r) := A j i * y i
  have sub_sum (ls : List (Fin r)) :
      sumOn ls (fun i => t i - s i) = sumOn ls t - sumOn ls s := by
    induction ls with
    | nil => exact (AddCommGroup.sub_self _).symm
    | cons i ls ih =>
      simp only [SaturatedImage.sumOn_cons]
      rw [ih]
      simp only [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_add]
      rw [AddCommMonoid.add_assoc (t i) (-s i),AddCommMonoid.add_left_comm (-s i),
        ← AddCommMonoid.add_assoc (t i)]
  exact (sumOn_congr _ (fun i _ => by
    dsimp [t,s]
    rw [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,
      ← AddCommGroup.sub_eq_add_neg])).trans (sub_sum _)

/-- In a homogeneous matrix the coefficients of degree zero form the
matrix at the origin. A kernel vector would have a nonzero component
of maximal column degree, which is already in the origin kernel.
No localization or determinant identities enter this implication. -/
theorem matrix_injective_of_origin (A origin : J → Fin r → C)
    (rowDegree : J → Nat) (columnDegree : Fin r → Nat)
    (negative : ∀ j i, columnDegree i < rowDegree j → A j i = 0)
    (equal : ∀ j i, columnDegree i = rowDegree j → A j i = origin j i)
    (origin_zero : ∀ j i, columnDegree i ≠ rowDegree j → origin j i = 0)
    (origin_injective : Function.Injective (applyMatrix (List.finRange r) origin)) :
    Function.Injective (applyMatrix (List.finRange r) A) := by
  classical
  suffices kernel : ∀ c : Fin r → C, applyMatrix (List.finRange r) A c = (fun _ => 0) →
      c = fun _ => 0 by
    intro x y eq
    have zero : applyMatrix (List.finRange r) A (fun i => x i-y i) = fun _ => 0 := by
      funext j
      rw [matrix_sub,congrFun eq j,AddCommGroup.sub_self]
    have same := kernel _ zero
    exact funext (fun i => AddCommGroup.sub_eq_zero_iff.1 (congrFun same i))
  intro c zero
  funext witness
  false_or_by_contra
  rename_i active
  let support := (List.finRange r).filter (fun i => decide (c i ≠ 0))
  have present : ∀ {i}, c i ≠ 0 → i ∈ support :=
    fun {i} h => List.mem_filter.2 ⟨List.mem_finRange i,decide_eq_true h⟩
  have nonempty : support ≠ [] := by
    intro empty
    have mem := present active
    simp only [empty,List.not_mem_nil] at mem
  let pivot := support.maxOn columnDegree nonempty
  have pivot_mem : pivot ∈ support := List.maxOn_mem (h := nonempty)
  have pivot_active : c pivot ≠ 0 := of_decide_eq_true (List.mem_filter.1 pivot_mem).2
  let d := columnDegree pivot
  have support_bounded (i : Fin r) (active : c i ≠ 0) : columnDegree i ≤ d :=
    List.le_apply_maxOn_of_mem (f := columnDegree) (present active)
  let top := fun i : Fin r => if columnDegree i = d then c i else 0
  have at_origin : applyMatrix (List.finRange r) origin top = fun _ => 0 := by
    funext j
    by_cases same_row : rowDegree j = d
    · have eq : applyMatrix (List.finRange r) origin top j =
          applyMatrix (List.finRange r) A c j := by
        unfold applyMatrix
        apply sumOn_congr
        intro i _
        by_cases same_col : columnDegree i = d
        · have match_deg : columnDegree i = rowDegree j := same_col.trans same_row.symm
          rw [equal j i match_deg]
          simp only [top,same_col,ite_true]
        · simp only [top,same_col,ite_false,Semiring.mul_zero]
          by_cases live : c i = 0
          · rw [live,Semiring.mul_zero]
          · have lt : columnDegree i < rowDegree j := by
              have bound := support_bounded i live
              omega
            rw [negative j i lt,Semiring.zero_mul]
      exact eq.trans (congrFun zero j)
    · unfold applyMatrix
      refine (sumOn_congr _ ?_).trans (sumOn_zero _)
      intro i _
      by_cases same_col : columnDegree i = d
      · have diff : columnDegree i ≠ rowDegree j :=
          fun eq => same_row (eq.symm.trans same_col)
        rw [origin_zero j i diff,Semiring.zero_mul]
      · simp only [top,same_col,ite_false,Semiring.mul_zero]
  have top_zero : top = fun _ => 0 := origin_injective (at_origin.trans (matrix_zero origin).symm)
  have impossible : c pivot = 0 := by simpa [top,d] using congrFun top_zero pivot
  exact pivot_active impossible

variable {X : Type} [AddCommGroup X] (g : GradedAction C X)

/-- A degree can be assigned to each ambient coordinate. The proof
only needs linearity and the degree conditions on the candidate
basis columns. -/
structure Coordinates (J : Type) where
  read : X → J → C
  read_zero : ∀ j, read 0 j = 0
  read_add : ∀ x y j, read (x+y) j = read x j + read y j
  read_scale : ∀ c x j, read (g.action.run c x) j = c * read x j

theorem Coordinates.read_evaluate (coords : Coordinates g J) (b : Fin r → X) (c : Fin r → C) :
    coords.read (g.evaluate b c) = applyMatrix (List.finRange r) (fun j i => coords.read (b i) j) c := by
  funext j
  unfold GradedAction.evaluate applyMatrix
  have eq (ls : List (Fin r)) :
      coords.read ((ls.map (fun i => g.action.run (c i) (b i))).sum) j =
        sumOn ls (fun i => coords.read (b i) j * c i) := by
    induction ls with
    | nil => exact coords.read_zero j
    | cons i ls ih =>
      simp only [List.map_cons,List.sum_cons,coords.read_add,coords.read_scale,ih,SaturatedImage.sumOn_cons]
      rw [CommSemiring.mul_comm (c i)]
  exact eq _

/-- A homogeneous family spanning the fibre and independent in
ambient coordinates at the origin is a global basis. Its vectors
give a bijection from all coefficient vectors to the module. -/
theorem basis_from_origin_and_coordinates {F : Type} [AddCommGroup F] (fibre : g.OriginMap F)
    (coords : Coordinates g J) (b : Fin r → X) (col : Fin r → Nat) (row : J → Nat)
    (origin : J → Fin r → C)
    (homogeneous : ∀ i, g.module.Homogeneous (col i) (b i))
    (fibre_spanning : ∀ x : X, ∃ xs : List (C × Fin r),
      (∀ t ∈ xs, g.base.Homogeneous 0 t.1) ∧
      fibre.run (combination g.action b xs) = fibre.run x)
    (negative : ∀ j i, col i < row j → coords.read (b i) j = 0)
    (equal : ∀ j i, col i = row j → coords.read (b i) j = origin j i)
    (origin_zero : ∀ j i, col i ≠ row j → origin j i = 0)
    (origin_injective : Function.Injective (applyMatrix (List.finRange r) origin)) :
    Function.Injective (g.evaluate b) ∧ Function.Surjective (g.evaluate b) := by
  constructor
  · intro c d eq
    apply matrix_injective_of_origin _ origin row col negative equal origin_zero origin_injective
    rw [← coords.read_evaluate,← coords.read_evaluate,eq]
  · intro x
    obtain ⟨xs, eq⟩ := g.span_of_fibre fibre b col homogeneous fibre_spanning x
    obtain ⟨c, value⟩ := g.exists_vector_of_combination b xs
    exact ⟨c,value.trans eq⟩

end AmbientCoordinates

end GradedOriginBasis

#print axioms GradedOriginBasis.GradedAction.span_of_origin
#print axioms GradedOriginBasis.GradedAction.span_of_fibre
#print axioms GradedOriginBasis.GradedAction.exists_vector_of_combination
#print axioms GradedOriginBasis.matrix_injective_of_origin
#print axioms GradedOriginBasis.basis_from_origin_and_coordinates
