import GlOneOneOrderedAction
import GlOneOneModule
import FilteredLiftCoefficients
import QuadraticShiftSymbols

/-!
The ordinary centralizer of the odd product in the actual enveloping
algebra of gl(1|1). Its PBW words have either both odd letters or neither.
-/
namespace GlOneOneCentralizer
open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open GlOneOne GlOneOneWeights GlOneOneOrderedAction PBWBasisCoordinates

variable {K : Type} [Field K] [IsCharP K 0]

def tagValue (q : Bool) (t : Tag) : MatAlgebra K 1 1 q := wordValue q (word t)

abbrev evalTags (q : Bool) (xs : List (K × Tag)) : MatAlgebra K 1 1 q :=
  FilteredFreeness.evaluate q (tagValue q) xs

abbrev eval (xs : List (K × Tag)) : U K := evalTags true xs

theorem tags_independent (q : Bool) : FilteredFreeness.Independent (K := K) q (tagValue q) := by
  intro xs distinct eq x hx
  let orderedTerms := xs.map (fun x => (x.1,indexWord x.2))
  have ordDistinct : (orderedTerms.map Prod.snd).Nodup := by
    change ((xs.map (fun x => (x.1,indexWord x.2))).map Prod.snd).Nodup
    simp only [List.map_map,Function.comp_def]
    apply List.nodup_iff_pairwise_ne.2
    have hd := List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 distinct)
    exact List.pairwise_map.2 (hd.imp (fun ne eq => ne (indexWord_injective eq)))
  have evalEq : combination q orderedTerms = evalTags q xs := by
    simp only [orderedTerms,combination,FilteredFreeness.evaluate,List.map_map,Function.comp_def]
    rfl
  exact MatrixPBWTheorem.independent q orderedTerms ordDistinct (evalEq.trans eq)
    (x.1,indexWord x.2) (List.mem_map.2 ⟨x,hx,rfl⟩)

theorem exists_rep (q : Bool) (x : MatAlgebra K 1 1 q) :
    ∃ xs : List (K × Tag), (xs.map Prod.snd).Nodup ∧ evalTags q xs = x := by
  classical
  obtain ⟨ws,distinct,eq⟩ := finite_combination q x
  let decode : Words 1 1 → Tag := fun w => Classical.choose (indexWord_surjective w)
  have inverse (w : Words 1 1) : indexWord (decode w) = w :=
    Classical.choose_spec (indexWord_surjective w)
  have injective : Function.Injective decode := by
    intro w z same
    simpa only [inverse] using congrArg indexWord same
  refine ⟨ws.map (fun w => (w.1,decode w.2)),?_,?_⟩
  · simp only [List.map_map,Function.comp_def]
    apply List.nodup_iff_pairwise_ne.2
    have hd := List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 distinct)
    exact List.pairwise_map.2 (hd.imp (fun ne same => ne (injective same)))
  · suffices evalTags q (ws.map (fun w => (w.1,decode w.2))) = combination q ws by exact this.trans eq
    simp only [FilteredFreeness.evaluate,combination,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    change coeff w.1 * wordValue q (indexWord (decode w.2)).val =
      coeff w.1 * wordValue q w.2.val
    rw [inverse]

theorem eval_zero_imp_sumAt (q : Bool) (xs : List (K × Tag)) (eq : evalTags q xs = 0) (t : Tag) :
    sumAt xs t = 0 := by
  rw [← sumAt_collect]
  by_cases present : t ∈ (collect xs).map Prod.snd
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.1 present
    rw [sumAt_distinct_entry (collect xs) p (collect_distinct xs) hp]
    exact tags_independent q (collect xs) (collect_distinct xs)
      ((FilteredLiftCoefficients.evaluate_collect q (tagValue q) xs).trans eq) p hp
  · exact sumAt_eq_zero_of_absent (collect xs) t present

omit [IsCharP K 0] in
theorem eval_filter (q : Bool) (xs : List (K × Tag)) (keep : K × Tag → Bool)
    (drop_zero : ∀ t ∈ xs, keep t = false → t.1 = 0) :
    evalTags q (xs.filter keep) = evalTags q xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have tail := ih (fun p hp => drop_zero p (List.mem_cons_of_mem _ hp))
    cases h : keep t with
    | false =>
      have zero := drop_zero t List.mem_cons_self h
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false]
      rw [tail]
      simp only [FilteredFreeness.evaluate,List.map_cons,List.sum_cons,zero,coeff_zero,
        Semiring.zero_mul,AddCommMonoid.zero_add]
    | true =>
      simp only [List.filter_cons,h,ite_true,FilteredFreeness.evaluate,List.map_cons,
        List.sum_cons] at tail ⊢
      rw [tail]

private def shiftTerm (wt : Tag → K) (x : K × Tag) : List (K × Tag) :=
  [(x.1,incA x.2),(x.1,incB x.2),(x.1*wt x.2,x.2)]

private def shifted (wt : Tag → K) (xs : List (K × Tag)) := xs.flatMap (shiftTerm wt)

def ShiftRule (q : Bool) (wt : Tag → K) : Prop :=
  ∀ t : Tag, h q * tagValue q t =
    tagValue q (incA t) + tagValue q (incB t) + coeff (wt t) * tagValue q t

omit [IsCharP K 0] in
private theorem eval_shiftTerm (q : Bool) (wt : Tag → K) (rule : ShiftRule q wt) (x : K × Tag) :
    evalTags q (shiftTerm wt x) = h q * (coeff x.1 * tagValue q x.2) := by
  simp only [shiftTerm,FilteredFreeness.evaluate,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,AddCommMonoid.add_zero]
  rw [← Semiring.mul_assoc,← coeff_central _ x.1,Semiring.mul_assoc,rule,
    Semiring.left_distrib,Semiring.left_distrib,← Semiring.mul_assoc (coeff x.1),
    coeff_mul,AddCommMonoid.add_assoc]

omit [IsCharP K 0] in
private theorem eval_shifted (q : Bool) (wt : Tag → K) (rule : ShiftRule q wt)
    (xs : List (K × Tag)) : evalTags q (shifted wt xs) = h q * evalTags q xs := by
  induction xs with
  | nil =>
    change (0 : MatAlgebra K 1 1 q) = h q * 0
    rw [Semiring.mul_zero]
  | cons t xs ih =>
    change FilteredFreeness.evaluate q (tagValue q) (shiftTerm wt t ++ shifted wt xs) = _
    rw [FilteredFreeness.evaluate_append]
    change evalTags q (shiftTerm wt t) + evalTags q (shifted wt xs) = _
    rw [eval_shiftTerm q wt rule]
    change h q * (coeff t.1 * tagValue q t.2) + evalTags q (shifted wt xs) =
      h q * (coeff t.1 * tagValue q t.2 + evalTags q xs)
    rw [ih,Semiring.left_distrib]

omit [IsCharP K 0] in
private theorem shifted_coefficient (wt : Tag → K) (xs : List (K × Tag)) (p : Tag)
    (bound : ∀ t ∈ xs, t.2.1 ≤ p.1) :
    sumAt (shifted wt xs) (incA p) = sumAt xs p := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have tail := ih (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    have top := bound t List.mem_cons_self
    have no_b : incB t.2 ≠ incA p := by
      intro eq
      have ex := congrArg (fun w : Tag => w.1) eq
      change t.2.1 = p.1+1 at ex
      omega
    have no_id : t.2 ≠ incA p := by
      intro eq
      have ex := congrArg (fun w : Tag => w.1) eq
      change t.2.1 = p.1+1 at ex
      omega
    have chooseA : incA t.2 = incA p ↔ t.2 = p :=
      ⟨fun eq => incA_injective eq,congrArg incA⟩
    rw [shifted,List.flatMap_cons,sumAt_append]
    change sumAt (shiftTerm wt t) (incA p) + sumAt (shifted wt xs) (incA p) =
      sumAt (t::xs) p
    rw [tail]
    simp only [shiftTerm,sumAt_cons,sumAt_nil,chooseA,no_b,no_id,ite_false,
      AddCommMonoid.add_zero]

theorem h_left_regular_of_shift (q : Bool) (wt : Tag → K) (rule : ShiftRule q wt)
    (x : MatAlgebra K 1 1 q) (ann : h q * x = 0) : x = 0 := by
  classical
  false_or_by_contra
  rename_i nonzero
  obtain ⟨xs,distinct,eq⟩ := exists_rep q x
  let support := xs.filter (fun t => decide (t.1 ≠ 0))
  have support_eq : evalTags q support = x := by
    exact (eval_filter q xs (fun t => decide (t.1 ≠ 0))
      (by intro t _ h; simpa using h)).trans eq
  have nonempty : support ≠ [] := by
    intro empty
    apply nonzero
    rw [empty] at support_eq
    exact support_eq.symm
  let t := support.maxOn (fun t => t.2.1) nonempty
  have member : t ∈ support := List.maxOn_mem (h := nonempty)
  have bound (z : K × Tag) (hz : z ∈ support) : z.2.1 ≤ t.2.1 :=
    List.le_apply_maxOn_of_mem (f := fun z : K × Tag => z.2.1) hz
  have distinct_support : (support.map Prod.snd).Nodup :=
    List.Sublist.nodup (List.filter_sublist.map Prod.snd) distinct
  have annSupport : evalTags q (shifted wt support) = 0 := by
    rw [eval_shifted q wt rule,support_eq,ann]
  have zero := eval_zero_imp_sumAt q _ annSupport (incA t.2)
  rw [shifted_coefficient wt support t.2 bound,
    sumAt_distinct_entry support t distinct_support member] at zero
  have coefficient : t.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 member).2
  exact coefficient zero

theorem h_left_regular (x : U K) (ann : h true * x = 0) : x = 0 :=
  h_left_regular_of_shift true (fun t => bWeight t.2.2.1 t.2.2.2) h_mul_value x ann

def weighted (xs : List (K × Tag)) : List (K × Tag) :=
  xs.map (fun t => (t.1*vWeight t.2.2.2.1 t.2.2.2.2,t.2))

private theorem adjoint_evaluate (xs : List (K × Tag)) :
    adjoint (eval xs) = h true * eval (weighted xs) := by
  induction xs with
  | nil =>
    change adjoint (0 : U K) = h true * 0
    rw [adjoint,Semiring.mul_zero,Semiring.zero_mul,AddCommGroup.sub_self,Semiring.mul_zero]
  | cons t xs ih =>
    change adjoint (coeff t.1 * value t.2 + eval xs) =
      h true * (coeff (t.1*vWeight t.2.2.2.1 t.2.2.2.2) * value t.2 + eval (weighted xs))
    rw [adjoint_add,adjoint_scale,adjoint_value,ih,Semiring.left_distrib,
      ← Semiring.mul_assoc (coeff t.1) (h true),coeff_central _ t.1 (h true),
      Semiring.mul_assoc (h true),← Semiring.mul_assoc (coeff t.1),coeff_mul]

omit [IsCharP K 0] in
theorem vWeight_zero_iff (e f : Bool) : vWeight (K := K) e f = 0 ↔ e = f := by
  have one : (1 : K) ≠ 0 := Ne.symm Field.zero_ne_one
  have neg_one : (-1 : K) ≠ 0 := by
    intro eq
    apply one
    simpa [AddCommGroup.neg_neg, AddCommGroup.neg_zero] using congrArg (fun x : K => -x) eq
  cases e <;> cases f <;>
    simp [vWeight,AddCommGroup.sub_self,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,
      AddCommMonoid.add_zero,AddCommMonoid.zero_add,one,neg_one]

theorem zero_iff_evenPBW (q : Bool) (action : MatAlgebra K 1 1 q → MatAlgebra K 1 1 q)
    (action_evaluate : ∀ xs, action (evalTags q xs) = h q * evalTags q (weighted xs))
    (regular : ∀ x : MatAlgebra K 1 1 q, h q * x = 0 → x = 0)
    (x : MatAlgebra K 1 1 q) :
    action x = 0 ↔
      ∃ xs : List (K × Tag), (∀ t ∈ xs, t.2.2.2.1 = t.2.2.2.2) ∧ evalTags q xs = x := by
  constructor
  · intro ann
    obtain ⟨xs,distinct,eq⟩ := exists_rep q x
    have weighted_zero : evalTags q (weighted xs) = 0 := by
      apply regular
      rwa [← action_evaluate,eq]
    have weighted_distinct : ((weighted xs).map Prod.snd).Nodup := by
      simpa only [weighted,List.map_map,Function.comp_def] using distinct
    have odd_zero (t : K × Tag) (member : t ∈ xs) (odd : t.2.2.2.1 ≠ t.2.2.2.2) : t.1 = 0 := by
      let w := vWeight (K := K) t.2.2.2.1 t.2.2.2.2
      have nonzero : w ≠ 0 := fun h => odd ((vWeight_zero_iff _ _).1 h)
      have member' : (t.1*w,t.2) ∈ weighted xs := List.mem_map.2 ⟨t,member,rfl⟩
      have zero := tags_independent q _ weighted_distinct weighted_zero _ member'
      change t.1*w = 0 at zero
      have cancel := congrArg (fun y : K => y*w⁻¹) zero
      rwa [Semiring.mul_assoc,Field.mul_inv_cancel nonzero,Semiring.mul_one,Semiring.zero_mul] at cancel
    let keep := fun t : K × Tag => t.2.2.2.1 == t.2.2.2.2
    refine ⟨xs.filter keep,?_,?_⟩
    · intro t h
      simpa [keep] using (List.mem_filter.1 h).2
    · apply (eval_filter q xs keep ?_).trans eq
      intro t member excluded
      exact odd_zero t member (by simpa [keep] using excluded)
  · rintro ⟨xs,even,rfl⟩
    rw [action_evaluate]
    suffices evalTags q (weighted xs) = 0 by rw [this,Semiring.mul_zero]
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      have zero := (vWeight_zero_iff (K := K) _ _).2 (even t List.mem_cons_self)
      have tail := ih (fun z hz => even z (List.mem_cons_of_mem _ hz))
      change coeff (t.1*vWeight t.2.2.2.1 t.2.2.2.2) * tagValue q t.2 +
        evalTags q (weighted xs) = 0
      rw [zero,Semiring.mul_zero,coeff_zero,Semiring.zero_mul,AddCommMonoid.zero_add,tail]

theorem adjoint_zero_iff_evenPBW (x : U K) :
    adjoint x = 0 ↔ ∃ xs : List (K × Tag), (∀ t ∈ xs, t.2.2.2.1 = t.2.2.2.2) ∧ eval xs = x :=
  zero_iff_evenPBW true adjoint adjoint_evaluate h_left_regular x

private abbrev forgetOdd (t : Tag) : GlOneOneModule.Tag := (t.1,t.2.1,t.2.2.1)
private abbrev equalOdd (t : GlOneOneModule.Tag) : Tag := (t.1,t.2.1,t.2.2,t.2.2)

omit [IsCharP K 0] in
private theorem value_forgetOdd (q : Bool) (t : Tag) (even : t.2.2.1 = t.2.2.2) :
    tagValue (K := K) q t = GlOneOneModule.value q (forgetOdd t) := by
  obtain ⟨r,s,e,f⟩ := t
  change e = f at even
  subst f
  unfold tagValue
  rw [GlOneOneModule.value_ordered]
  cases e <;> simp only [GlOneOneWeights.word,GlOneOneModule.indexWord,
    GlOneOneModule.word,Bool.false_eq_true,ite_true,ite_false,List.append_nil,
    List.append_assoc] <;> rfl

omit [IsCharP K 0] in
theorem evenPBW_iff_polynomial_pairs (q : Bool) (x : MatAlgebra K 1 1 q) :
    (∃ xs : List (K × Tag), (∀ t ∈ xs, t.2.2.2.1 = t.2.2.2.2) ∧ evalTags q xs = x) ↔
      ∃ xs : List (K × GlOneOneModule.Tag),
        FilteredFreeness.evaluate q (GlOneOneModule.value q) xs = x := by
  constructor
  · rintro ⟨xs,even,eq⟩
    refine ⟨xs.map (fun t => (t.1,forgetOdd t.2)),?_⟩
    rw [← eq]
    simp only [FilteredFreeness.evaluate,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [value_forgetOdd q t.2 (even t ht)]
  · rintro ⟨xs,eq⟩
    refine ⟨xs.map (fun t => (t.1,equalOdd t.2)),?_,?_⟩
    · intro t ht
      obtain ⟨z,_,rfl⟩ := List.mem_map.1 ht
      rfl
    · rw [← eq]
      simp only [FilteredFreeness.evaluate,List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      rw [value_forgetOdd q (equalOdd t.2) rfl]

theorem adjoint_zero_iff_polynomial_pairs (x : U K) :
    adjoint x = 0 ↔ ∃ xs : List (K × GlOneOneModule.Tag),
      FilteredFreeness.evaluate true (GlOneOneModule.value true) xs = x :=
  (adjoint_zero_iff_evenPBW x).trans (evenPBW_iff_polynomial_pairs true x)

omit [IsCharP K 0] in
private theorem h_commutes_eval (xs : List (K × Tag)) : h true * eval xs = eval xs * h true := by
  induction xs with
  | nil =>
    change h true * (0 : U K) = 0 * h true
    rw [Semiring.mul_zero,Semiring.zero_mul]
  | cons t xs ih =>
    change h true * (coeff t.1 * value t.2 + eval xs) =
      (coeff t.1 * value t.2 + eval xs) * h true
    rw [Semiring.left_distrib,Semiring.right_distrib,ih,← Semiring.mul_assoc,
      ← coeff_central _ t.1 (h true),Semiring.mul_assoc,h_commutes_value,← Semiring.mul_assoc]

theorem h_central (x : U K) : h true * x = x * h true := by
  obtain ⟨xs,_,eq⟩ := exists_rep true x
  exact eq ▸ h_commutes_eval xs

open QuadraticShiftSymbols (T)

private abbrev TAt (mu : Fin 2 → K) (i : Fin 2) : U K := T (m := 1) (n := 1) mu i

omit [IsCharP K 0] in
private theorem T_zero_formula (mu : Fin 2 → K) :
    TAt mu 0 = coeff ((-(1 : K))/(mu 0-mu 1)) * pair true := by
  change (coeff (((1 : K)*(-1))/(mu 0-mu 1)) * pair true+0 : U K) = _
  rw [Semiring.one_mul,AddCommMonoid.add_zero]

omit [IsCharP K 0] in
private theorem T_one_formula (mu : Fin 2 → K) :
    TAt mu 1 = coeff ((-(1 : K))/(mu 1-mu 0)) * (h true-pair true) := by
  change (coeff (((-1 : K)*1)/(mu 1-mu 0)) * (eta true*xi true)+0 : U K) = _
  have rel := defining_relation (envelopingRelations (K := K) 1 1) (1,0) (0,1)
  change eta true*xi true = -(xi true*eta true)+(b true+a true) at rel
  have reverse : eta true*xi true = h (K := K) true-pair true := by
    rw [rel, AddCommGroup.sub_eq_add_neg,AddCommMonoid.add_comm (b true) (a true),
      AddCommMonoid.add_comm (-(xi true*eta true))]
    rfl
  rw [Semiring.mul_one,AddCommMonoid.add_zero,reverse]

omit [IsCharP K 0] in
theorem inverse_scalar (q : Bool) (c : K) (nonzero : c ≠ 0) :
    coeff (c⁻¹) * coeff c = (1 : MatAlgebra K 1 1 q) := by
  rw [← coeff_mul,CommSemiring.mul_comm,Field.mul_inv_cancel nonzero,coeff_one]

omit [IsCharP K 0] in
private theorem commutes_scalar_iff (c : K) (nonzero : c ≠ 0) (z x : U K) :
    (coeff c * z)*x = x*(coeff c * z) ↔ z*x = x*z := by
  rw [← Semiring.mul_assoc x,← coeff_central _ c x,Semiring.mul_assoc (coeff c),
    Semiring.mul_assoc (coeff c)]
  constructor
  · intro eq
    have same := congrArg (fun y : U K => coeff c⁻¹*y) eq
    simpa only [← Semiring.mul_assoc,inverse_scalar true c nonzero,Semiring.one_mul] using same
  · exact congrArg (fun y : U K => coeff c*y)

omit [IsCharP K 0] in
private theorem difference_commutes (z w x : U K) (hz : z*x = x*z) (hw : w*x = x*w) :
    (z-w)*x = x*(z-w) := by
  rw [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Semiring.left_distrib,
    Ring.neg_mul,Ring.mul_neg,hz,hw]

omit [IsCharP K 0] in
theorem neg_one_div_ne_zero (d : K) (nonzero : d ≠ 0) : (-(1 : K))/d ≠ 0 := by
  intro zero
  have cancel := congrArg (fun z : K => z*d) zero
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,CommSemiring.mul_comm d⁻¹,
    Field.mul_inv_cancel nonzero,Semiring.mul_one,Semiring.zero_mul] at cancel
  have same := congrArg (fun z : K => -z) cancel
  exact Field.zero_ne_one (by simpa only [AddCommGroup.neg_neg,AddCommGroup.neg_zero] using same.symm)

theorem commutes_T_iff_polynomial_pairs (mu : Fin 2 → K) (distinct : mu 0 ≠ mu 1) (x : U K) :
    (∀ i : Fin 2, TAt mu i * x = x * TAt mu i) ↔
      ∃ xs : List (K × GlOneOneModule.Tag),
        FilteredFreeness.evaluate true (GlOneOneModule.value true) xs = x := by
  rw [← adjoint_zero_iff_polynomial_pairs,adjoint]
  constructor
  · intro commutes
    have delta_nonzero : mu 0-mu 1 ≠ 0 := by
      intro zero
      apply distinct
      exact AddCommGroup.sub_eq_zero_iff.1 zero
    have coefficient_nonzero := neg_one_div_ne_zero _ delta_nonzero
    have first := commutes 0
    rw [T_zero_formula] at first
    apply AddCommGroup.sub_eq_zero_iff.2
    exact (commutes_scalar_iff _ coefficient_nonzero _ _).1 first
  · intro ann i
    have commutes := AddCommGroup.sub_eq_zero_iff.1 ann
    have scalar_lift (c : K) (z : U K) (hz : z*x = x*z) : (coeff c*z)*x = x*(coeff c*z) := by
      rw [Semiring.mul_assoc,hz,← Semiring.mul_assoc,coeff_central _ c x,Semiring.mul_assoc]
    have cases_i : i = 0 ∨ i = 1 := by
      have bound := i.isLt
      have h : i.val = 0 ∨ i.val = 1 := by omega
      exact h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    rcases cases_i with rfl | rfl
    · rw [T_zero_formula]
      exact scalar_lift _ _ commutes
    · rw [T_one_formula]
      exact scalar_lift _ _ (difference_commutes _ _ _ (h_central x) commutes)

end GlOneOneCentralizer

#print axioms GlOneOneCentralizer.h_left_regular
#print axioms GlOneOneCentralizer.adjoint_zero_iff_evenPBW
#print axioms GlOneOneCentralizer.h_central
#print axioms GlOneOneCentralizer.commutes_T_iff_polynomial_pairs
