import GlOneOne
import FilteredFreeness

/-!
The two families of even monomials in the gl(1|1) example. PBW
separates the polynomial multiples of 1 and of the odd pair in
both concrete presentations.
-/
namespace GlOneOneModule

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open GlOneOne
attribute [local instance] Semiring.npow

abbrev Tag := Nat × Nat × Bool
abbrev Letter := Root 1 1

private abbrev aa : Letter := (0,0)
private abbrev bb : Letter := (1,1)
private abbrev xx : Letter := (0,1)
private abbrev yy : Letter := (1,0)

def word (tag : Tag) : List Letter :=
  List.replicate tag.1 aa ++ (if tag.2.2 then [xx, yy] else []) ++
    List.replicate tag.2.1 bb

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
  obtain ⟨r,s,e⟩ := tag
  cases e <;> simp [word, PBWSpanning.Ordered, List.pairwise_append, List.mem_replicate,
    adm_aa, adm_bb, adm_ax, adm_ay, adm_ab, adm_xy, adm_xb, adm_yb]

def indexWord (tag : Tag) : RootWord 1 1 := ⟨word tag, word_ordered tag⟩

private theorem count_a (tag : Tag) : (word tag).count aa = tag.1 := by
  obtain ⟨r,s,e⟩ := tag
  cases e <;> simp [word, List.count_append, List.count_replicate]

private theorem count_b (tag : Tag) : (word tag).count bb = tag.2.1 := by
  obtain ⟨r,s,e⟩ := tag
  cases e <;> simp [word, List.count_append, List.count_replicate]

private theorem count_x (tag : Tag) : (word tag).count xx = if tag.2.2 then 1 else 0 := by
  obtain ⟨r,s,e⟩ := tag
  cases e <;> simp [word, List.count_append, List.count_replicate]

theorem indexWord_injective : Function.Injective indexWord := by
  intro t u heq
  have eq := congrArg Subtype.val heq
  have r := congrArg (fun w : List Letter => w.count aa) eq
  have s := congrArg (fun w : List Letter => w.count bb) eq
  have e := congrArg (fun w : List Letter => w.count xx) eq
  change (word t).count aa = (word u).count aa at r
  change (word t).count bb = (word u).count bb at s
  change (word t).count xx = (word u).count xx at e
  rw [count_a, count_a] at r
  rw [count_b, count_b] at s
  rw [count_x, count_x] at e
  refine Prod.ext r (Prod.ext s ?_)
  cases ht : t.2.2 <;> cases hu : u.2.2 <;> simp_all

variable {K : Type} [Field K]

private theorem wordValue_replicate (q : Bool) (x : Letter) (r : Nat) :
    wordValue (K := K) q (List.replicate r x) = unit q x ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change unit q x * wordValue (K := K) q (List.replicate r x) = unit q x ^ (r+1)
    rw [ih, Nat.add_comm, Semiring.pow_add, Semiring.pow_one]

private theorem b_commutes_pair (q : Bool) :
    b (K := K) q * pair q = pair q * b q := by
  cases q with
  | false =>
    have bx : b (K := K) false * xi false = xi false * b false := by
      have h := defining_relation (symmetricRelations (K := K) 1 1) bb xx
      exact h.trans (AddCommMonoid.add_zero _)
    have by' : b (K := K) false * eta false = eta false * b false := by
      have h := defining_relation (symmetricRelations (K := K) 1 1) bb yy
      exact h.trans (AddCommMonoid.add_zero _)
    unfold pair
    rw [← Semiring.mul_assoc, bx, Semiring.mul_assoc, by', ← Semiring.mul_assoc]
  | true =>
    have bx : b (K := K) true * xi true = xi true * b true + -xi true := by
      have h := defining_relation (envelopingRelations (K := K) 1 1) bb xx
      change b true * xi true = xi true * b true + (0 + -xi true) at h
      simpa only [AddCommMonoid.zero_add] using h
    have by' : b (K := K) true * eta true = eta true * b true + eta true := by
      have h := defining_relation (envelopingRelations (K := K) 1 1) bb yy
      change b true * eta true = eta true * b true + (eta true + -0) at h
      simpa only [AddCommGroup.neg_zero, AddCommMonoid.add_zero] using h
    unfold pair
    rw [← Semiring.mul_assoc, bx, Semiring.right_distrib, Ring.neg_mul,
      Semiring.mul_assoc, by', Semiring.left_distrib, ← Semiring.mul_assoc]
    rw [AddCommMonoid.add_assoc, AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero]

private theorem b_power_commutes_pair (q : Bool) (s : Nat) :
    b (K := K) q ^ s * pair q = pair q * b q ^ s := by
  induction s with
  | zero => simp [Semiring.pow_zero, Semiring.one_mul, Semiring.mul_one]
  | succ s ih =>
    rw [Semiring.pow_succ, Semiring.mul_assoc, b_commutes_pair,
      ← Semiring.mul_assoc (b q ^ s) (pair q), ih, Semiring.mul_assoc (pair q)]

def value (q : Bool) (tag : Tag) : MatAlgebra K 1 1 q :=
  a q ^ tag.1 * b q ^ tag.2.1 * (if tag.2.2 then pair q else 1)

theorem value_ordered (q : Bool) (tag : Tag) :
    value (K := K) q tag = wordValue q (indexWord tag).val := by
  obtain ⟨r,s,e⟩ := tag
  unfold indexWord
  have unfold_concat (u v : List Letter) : wordValue (K := K) q (u ++ v) =
      wordValue q u * wordValue q v := PBWSpanning.wordValue_append _ u v
  cases e with
  | false =>
    simp only [value, word, ↓reduceIte, Bool.false_eq_true, List.append_nil,
      Semiring.mul_one, unfold_concat, wordValue_replicate]
  | true =>
    change a q ^ r * b q ^ s * pair q = wordValue q
      ((List.replicate r aa ++ [xx,yy]) ++ List.replicate s bb)
    rw [unfold_concat, unfold_concat, wordValue_replicate, wordValue_replicate,
      Semiring.mul_assoc, b_power_commutes_pair, ← Semiring.mul_assoc]
    simp only [wordValue, PBWSpanning.wordValue, Semiring.mul_one]
    rfl

variable [IsCharP K 0]

/-- Polynomial multiples of the unit and of the odd pair have no
relations. The output is a statement in the actual S or U. -/
theorem polynomial_pairs_independent (q : Bool) :
    FilteredFreeness.Independent (K := K) q (value q) := by
  intro xs distinct eq x hx
  let orderedTerms := xs.map (fun x => (x.1, indexWord x.2))
  have ordDistinct : (orderedTerms.map Prod.snd).Nodup := by
    change ((xs.map (fun x => (x.1, indexWord x.2))).map Prod.snd).Nodup
    simp only [List.map_map, Function.comp_def]
    apply List.nodup_iff_pairwise_ne.2
    have hd := List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 distinct)
    exact List.pairwise_map.2 (hd.imp (fun ne eq => ne (indexWord_injective eq)))
  have evalEq : combination q orderedTerms = FilteredFreeness.evaluate q (value q) xs := by
    unfold orderedTerms combination FilteredFreeness.evaluate
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [value_ordered]
  exact MatrixPBWTheorem.independent q orderedTerms ordDistinct (evalEq.trans eq)
    (x.1, indexWord x.2) (List.mem_map.2 ⟨x,hx,rfl⟩)

end GlOneOneModule

#print axioms GlOneOneModule.indexWord_injective
#print axioms GlOneOneModule.value_ordered
#print axioms GlOneOneModule.polynomial_pairs_independent
