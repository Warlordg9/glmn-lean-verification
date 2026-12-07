import SimpleCollisionBlocks
import CollisionSubsetMasks

/-! The coordinates of the unaffected points separate the blocks
of the induced action on fixed-cardinality subsets at one collision. -/
namespace CollisionSubsetBlocks

open Lean.Grind CollisionSubsetMasks SimpleCollisionBlocks

abbrev Fixed (n k : Nat) :=
  {w : List Bool // w ∈ subsets (n+2) k ∧ swapFirst w = w}

abbrev Moving (n k : Nat) :=
  {w : List Bool // w ∈ subsets (n+2) k ∧ canonical w = true}

abbrev Block (n k : Nat) := Sum (Fixed n k) (Moving n k)

def blockMask {n k : Nat} : Block n k → List Bool
  | .inl w => w.val
  | .inr w => w.val

theorem blockMask_membership {n k : Nat} (b : Block n k) : blockMask b ∈ subsets (n+2) k := by
  cases b with
  | inl a => exact a.property.1
  | inr a => exact a.property.1

theorem blockMask_canonical {n k : Nat} (b : Block n k) :
    swapFirst (blockMask b) = blockMask b ∨ canonical (blockMask b) = true := by
  cases b with
  | inl a => exact Or.inl a.property.2
  | inr a => exact Or.inr a.property.2

private theorem fixed_is_not_canonical (w : List Bool) (fixed : swapFirst w = w) :
    canonical w ≠ true := by
  cases w with
  | nil => decide
  | cons a w =>
    cases w with
    | nil => cases a <;> decide
    | cons b w => cases a <;> cases b <;> simp [canonical,swapFirst] at fixed ⊢

theorem blockMask_injective (n k : Nat) : Function.Injective (blockMask (n := n) (k := k)) := by
  intro b c eq
  cases b with
  | inl b =>
    cases c with
    | inl c => exact congrArg Sum.inl (Subtype.ext eq)
    | inr c =>
      change b.val = c.val at eq
      exact False.elim (fixed_is_not_canonical b.val b.property.2 (eq.symm ▸ c.property.2))
  | inr b =>
    cases c with
    | inl c =>
      change b.val = c.val at eq
      exact False.elim (fixed_is_not_canonical c.val c.property.2 (eq ▸ b.property.2))
    | inr c => exact congrArg Sum.inr (Subtype.ext eq)

def remainingMask {n k : Nat} (b : Block n k) : List Bool := (blockMask b).drop 2

theorem remainingMask_length {n k : Nat} (b : Block n k) : (remainingMask b).length = n := by
  have length := ((mem_subsets_iff (n+2) k _).1 (blockMask_membership b)).1
  simp [remainingMask,List.length_drop,length]

private theorem prefix_exists {n : Nat} (w : List Bool) (length : w.length = n+2) :
    ∃ a b rest, w = a::b::rest := by
  cases w with
  | nil => simp at length
  | cons a w =>
    cases w with
    | nil => simp at length
    | cons b w => exact ⟨a,b,w,rfl⟩

private theorem prefix_unique (a b c d : Bool) (w : List Bool)
    (left : swapFirst (a::b::w) = a::b::w ∨ canonical (a::b::w) = true)
    (right : swapFirst (c::d::w) = c::d::w ∨ canonical (c::d::w) = true)
    (weight_eq : weight (a::b::w) = weight (c::d::w)) :
    a::b::w = c::d::w := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [swapFirst,canonical,weight] at left right weight_eq ⊢ <;> omega

/-- Two blocks of a fixed k-sector cannot have the same set of
unaffected marks, since those marks determine how many colliding
points belong to the subset. -/
theorem remainingMask_injective (n k : Nat) :
    Function.Injective (remainingMask (n := n) (k := k)) := by
  intro u v eq
  have mu := (mem_subsets_iff (n+2) k _).1 (blockMask_membership u)
  have mv := (mem_subsets_iff (n+2) k _).1 (blockMask_membership v)
  obtain ⟨a,b,left,hl⟩ := prefix_exists _ mu.1
  obtain ⟨c,d,right,hr⟩ := prefix_exists _ mv.1
  have same : left = right := by
    simpa [remainingMask,hl,hr] using eq
  subst right
  apply blockMask_injective n k
  rw [hl,hr]
  have ul := blockMask_canonical u
  have vr := blockMask_canonical v
  rw [hl] at ul
  rw [hr] at vr
  exact prefix_unique a b c d left ul vr ((congrArg weight hl).symm.trans
    (mu.2.trans (mv.2.symm.trans (congrArg weight hr))))

def mark {n k : Nat} (i : Fin n) (b : Block n k) : Bool :=
  (remainingMask b)[i.val]'(by rw [remainingMask_length]; exact i.isLt)

theorem marks_separate {n k : Nat} (x y : Block n k) (different : x ≠ y) :
    ∃ i : Fin n, mark i x ≠ mark i y := by
  apply Classical.byContradiction
  intro no
  apply different
  apply remainingMask_injective n k
  apply List.ext_getElem ((remainingMask_length x).trans (remainingMask_length y).symm)
  intro j hjx hjy
  have jn : j < n := by rwa [remainingMask_length] at hjx
  let i : Fin n := ⟨j,jn⟩
  have same : mark i x = mark i y := by
    apply Classical.byContradiction
    intro ne
    exact no ⟨i,ne⟩
  exact same

variable {R : Type} [CommRing R]

/-- The formal local commutant with markers given by the actual subset
membership patterns of all unaffected labels. -/
theorem subset_commutant_iff_normal (n k : Nat) (s : R)
    (X : Entries R (Fixed n k) (Moving n k)) :
    CommutesMarkers (mark (n := n) (k := k)) X ∧ CommutesCollision s X ↔
      X = normal s (singleCoefficients X) (pairCoefficients X) :=
  commutant_iff_normal s mark X marks_separate

end CollisionSubsetBlocks

#print axioms CollisionSubsetBlocks.remainingMask_injective
#print axioms CollisionSubsetBlocks.marks_separate
#print axioms CollisionSubsetBlocks.subset_commutant_iff_normal
