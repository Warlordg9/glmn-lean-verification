import Std

/-! The finite permutation step in the monodromy proof. A doubly
transitive group containing one transposition contains all permutations. -/
namespace FullPermutationMonodromy

variable {I : Type} [DecidableEq I]

def transposition (a b : I) (x : I) : I :=
  if x=a then b else if x=b then a else x

theorem transposition_apply_left (a b : I) : transposition a b a=b := by
  simp [transposition]

theorem transposition_apply_right (a b : I) : transposition a b b=a := by
  by_cases same : a=b
  · subst b
    simp [transposition]
  · simp [transposition,Ne.symm same]

theorem transposition_involutive (a b x : I) :
    transposition a b (transposition a b x)=x := by
  by_cases left : x=a
  · subst x
    rw [transposition_apply_left,transposition_apply_right]
  by_cases right : x=b
  · subst x
    rw [transposition_apply_right,transposition_apply_left]
  simp [transposition,left,right]

theorem conjugate_transposition (f inv : I → I)
    (left : ∀ x, inv (f x)=x) (right : ∀ x, f (inv x)=x) (a b : I) :
    f ∘ transposition a b ∘ inv=transposition (f a) (f b) := by
  funext x
  have move (v : I) : inv x=v ↔ x=f v := by
    constructor
    · intro h
      rw [← right x,h]
    · intro h
      rw [h,left]
  simp only [Function.comp_def,transposition,move]
  by_cases first : x=f a
  · rw [ite_eq_left first,ite_eq_left first]
  by_cases second : x=f b
  · rw [ite_eq_right first,ite_eq_right first,ite_eq_left second,ite_eq_left second]
  rw [ite_eq_right first,ite_eq_right first,ite_eq_right second,ite_eq_right second,right]

variable (member : (I → I) → Prop)

private theorem generate_on_support
    (identity : member id)
    (closed : ∀ {f g}, member f → member g → member (f ∘ g))
    (swaps : ∀ a b, member (transposition a b))
    (points : List I) (f : I → I) (injective : Function.Injective f)
    (support : ∀ x, x ∉ points → f x=x) : member f := by
  induction points generalizing f with
  | nil =>
    have e : f=id := funext (fun x => support x (by simp))
    rwa [e]
  | cons a points ih =>
    let g := transposition a (f a) ∘ f
    have g_injective : Function.Injective g := by
      intro x y e
      apply injective
      have h := congrArg (transposition a (f a)) e
      simpa only [g,Function.comp_def,transposition_involutive] using h
    have g_support (x : I) (outside : x ∉ points) : g x=x := by
      by_cases same : x=a
      · subst x
        exact transposition_apply_right a (f a)
      have fixed : f x=x := support x (by simp [same,outside])
      have apart : x≠f a := by
        intro e
        apply same
        apply injective
        exact fixed.trans e
      simp [g,Function.comp_def,fixed,transposition,same,apart]
    have close := closed (swaps a (f a)) (ih g g_injective g_support)
    have recover : transposition a (f a) ∘ g=f := by
      funext x
      exact transposition_involutive a (f a) (f x)
    rwa [recover] at close

theorem full_of_two_transitive (points : List I) (covers : ∀ x, x ∈ points)
    (identity : member id)
    (closed : ∀ {f g}, member f → member g → member (f ∘ g))
    (a b : I) (_different : a≠b) (oneSwap : member (transposition a b))
    (twoTransitive : ∀ i j, i≠j → ∃ f inv : I → I,
      member f ∧ member inv ∧ (∀ x, inv (f x)=x) ∧ (∀ x, f (inv x)=x) ∧
        f a=i ∧ f b=j)
    (f : I → I) (injective : Function.Injective f) : member f := by
  have swaps (i j : I) : member (transposition i j) := by
    by_cases same : i=j
    · subst j
      have id_swap : transposition i i=id := by
        funext x
        by_cases hit : x=i
        · subst x
          simp [transposition]
        · simp [transposition,hit]
      rwa [id_swap]
    obtain ⟨perm,inv,ad,bd,left,right,fa,fb⟩ := twoTransitive i j same
    have conjugate := conjugate_transposition perm inv left right a b
    rw [fa,fb] at conjugate
    have h := closed ad (closed oneSwap bd)
    rwa [conjugate] at h
  exact generate_on_support member identity closed swaps points f injective
    (fun x h => False.elim (h (covers x)))

end FullPermutationMonodromy

#print axioms FullPermutationMonodromy.conjugate_transposition
#print axioms FullPermutationMonodromy.full_of_two_transitive
