import GlOneOneModule

/-!
The full PBW word types of gl(1|1). The two odd letters occur at
most once, and their occupancy determines the eigenvalue of the
quadratic commutator after extracting its central factor.
-/
namespace GlOneOneWeights

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open GlOneOne
attribute [local instance] Semiring.npow

abbrev Tag := Nat × Nat × Bool × Bool
abbrev Letter := Root 1 1

private abbrev aa : Letter := (0,0)
private abbrev bb : Letter := (1,1)
private abbrev xx : Letter := (0,1)
private abbrev yy : Letter := (1,0)

def word (tag : Tag) : List Letter :=
  List.replicate tag.1 aa ++ (if tag.2.2.1 then [xx] else []) ++
  (if tag.2.2.2 then [yy] else []) ++ List.replicate tag.2.1 bb

private abbrev admissible : Letter → Letter → Prop :=
  PBWSpanning.admissible position rootParity

private theorem adm_aa : admissible aa aa := by unfold admissible PBWSpanning.admissible; decide
private theorem adm_bb : admissible bb bb := by unfold admissible PBWSpanning.admissible; decide
private theorem adm_ax : admissible aa xx := by unfold admissible PBWSpanning.admissible; decide
private theorem adm_ay : admissible aa yy := by unfold admissible PBWSpanning.admissible; decide
private theorem adm_ab : admissible aa bb := by unfold admissible PBWSpanning.admissible; decide
private theorem adm_xy : admissible xx yy := by unfold admissible PBWSpanning.admissible; decide
private theorem adm_xb : admissible xx bb := by unfold admissible PBWSpanning.admissible; decide
private theorem adm_yb : admissible yy bb := by unfold admissible PBWSpanning.admissible; decide

theorem word_ordered (tag : Tag) : PBWSpanning.Ordered position rootParity (word tag) := by
  obtain ⟨r,s,e,f⟩ := tag
  cases e <;> cases f <;>
    simp [word, PBWSpanning.Ordered, List.pairwise_append, List.mem_replicate,
      adm_aa, adm_bb, adm_ax, adm_ay, adm_ab, adm_xy, adm_xb, adm_yb]

def indexWord (tag : Tag) : RootWord 1 1 := ⟨word tag,word_ordered tag⟩

private theorem count_a (tag : Tag) : (word tag).count aa = tag.1 := by
  obtain ⟨r,s,e,f⟩ := tag
  cases e <;> cases f <;> simp [word, List.count_append, List.count_replicate]

private theorem count_b (tag : Tag) : (word tag).count bb = tag.2.1 := by
  obtain ⟨r,s,e,f⟩ := tag
  cases e <;> cases f <;> simp [word, List.count_append, List.count_replicate]

private theorem count_x (tag : Tag) : (word tag).count xx = if tag.2.2.1 then 1 else 0 := by
  obtain ⟨r,s,e,f⟩ := tag
  cases e <;> cases f <;> simp [word, List.count_append, List.count_replicate]

private theorem count_y (tag : Tag) : (word tag).count yy = if tag.2.2.2 then 1 else 0 := by
  obtain ⟨r,s,e,f⟩ := tag
  cases e <;> cases f <;> simp [word, List.count_append, List.count_replicate]

theorem indexWord_injective : Function.Injective indexWord := by
  intro t u heq
  have eq := congrArg Subtype.val heq
  have r := congrArg (fun w : List Letter => w.count aa) eq
  have s := congrArg (fun w : List Letter => w.count bb) eq
  have e := congrArg (fun w : List Letter => w.count xx) eq
  have f := congrArg (fun w : List Letter => w.count yy) eq
  change (word t).count aa = (word u).count aa at r
  change (word t).count bb = (word u).count bb at s
  change (word t).count xx = (word u).count xx at e
  change (word t).count yy = (word u).count yy at f
  rw [count_a, count_a] at r
  rw [count_b, count_b] at s
  rw [count_x, count_x] at e
  rw [count_y, count_y] at f
  refine Prod.ext r (Prod.ext s (Prod.ext ?_ ?_))
  · cases ht : t.2.2.1 <;> cases hu : u.2.2.1 <;> simp_all
  · cases ht : t.2.2.2 <;> cases hu : u.2.2.2 <;> simp_all

private theorem ordered_eq_of_perm {u v : List Letter}
    (hu : PBWSpanning.Ordered position rootParity u)
    (hv : PBWSpanning.Ordered position rootParity v) (e : u.Perm v) : u = v := by
  apply e.eq_of_pairwise _ hu hv
  intro x y _ _ hxy hyx
  rcases hxy with lt₁ | eq₁
  · rcases hyx with lt₂ | eq₂
    · omega
    · exact eq₂.1.symm
  · exact eq₁.1

private theorem odd_count_le_one (u : List Letter) (c : Letter) (odd : rootParity c = true)
    (order : PBWSpanning.Ordered position rootParity u) : u.count c ≤ 1 := by
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨heads, tails⟩ := List.pairwise_cons.mp order
    by_cases h : x = c
    · subst x
      have no : c ∉ u := by
        intro hc
        rcases heads c hc with lt | en
        · exact Nat.lt_irrefl _ lt
        · simp [odd] at en
      simp [List.count_eq_zero.2 no]
    · simpa [List.count_cons,h] using ih tails

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have bound := i.isLt
  by_cases z : i.val = 0
  · exact .inl (Fin.ext z)
  · exact .inr (Fin.ext (show i.val = 1 by omega))

theorem indexWord_surjective : Function.Surjective indexWord := by
  intro u
  let t : Tag := (u.val.count aa,u.val.count bb,decide (xx∈u.val),decide (yy∈u.val))
  have counts (c : Letter) (odd : rootParity c = true) :
      u.val.count c = if decide (c∈u.val) then 1 else 0 := by
    by_cases mem : c ∈ u.val
    · have le := odd_count_le_one u.val c odd u.property
      have nonzero : u.val.count c ≠ 0 := fun z => (List.count_eq_zero.1 z) mem
      simp [mem, show u.val.count c = 1 by omega]
    · simp [mem,List.count_eq_zero.2 mem]
  have permutation : (word t).Perm u.val := by
    apply List.perm_iff_count.2
    intro c
    obtain ⟨i,j⟩ := c
    rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl
    · exact count_a t
    · exact (count_x t).trans (counts xx (by decide)).symm
    · exact (count_y t).trans (counts yy (by decide)).symm
    · exact count_b t
  exact ⟨t,Subtype.ext (ordered_eq_of_perm (word_ordered t) u.property permutation)⟩

variable {K : Type} [Field K]

abbrev U (K : Type) [Field K] := MatAlgebra K 1 1 true

def value (t : Tag) : U K := wordValue true (word t)

theorem value_ordered (t : Tag) :
    value (K := K) t = (a true)^t.1 * (if t.2.2.1 then xi true else 1) *
      (if t.2.2.2 then eta true else 1) * (b true)^t.2.1 := by
  have con (u v : List Letter) : wordValue (K := K) true (u++v) =
      wordValue true u * wordValue true v := PBWSpanning.wordValue_append _ u v
  have pow (g : Letter) (r : Nat) :
      wordValue (K := K) true (List.replicate r g) = unit true g ^ r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      change unit true g * wordValue (K := K) true (List.replicate r g) = unit true g ^ (r+1)
      rw [ih,Nat.add_comm,Semiring.pow_add,Semiring.pow_one]
  obtain ⟨r,s,e,f⟩ := t
  cases e <;> cases f <;>
    simp only [value,word,Bool.false_eq_true,ite_false,ite_true,
      List.append_nil,con,pow] <;>
    simp [wordValue,PBWSpanning.wordValue,Semiring.mul_one,Semiring.mul_assoc]

end GlOneOneWeights

#print axioms GlOneOneWeights.indexWord_injective
#print axioms GlOneOneWeights.indexWord_surjective
#print axioms GlOneOneWeights.value_ordered
