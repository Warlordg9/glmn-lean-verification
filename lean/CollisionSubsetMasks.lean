import Lean

/-! A transposition of two labels acts on fixed-cardinality subsets.
The moving two-cycles have canonical representatives with the first
bit false and the second true. Removing those two bits gives the
Pascal count of the local double blocks. -/
namespace CollisionSubsetMasks

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

def weight : List Bool → Nat
  | [] => 0
  | b::w => (if b then 1 else 0)+weight w

def subsets (n k : Nat) : List (List Bool) :=
  (masks n).filter (fun w => decide (weight w = k))

/-- Pascal's definition of the binomial coefficient. -/
def choose : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => choose n 0
  | n+1,k+1 => choose n (k+1)+choose n k

theorem mem_masks_iff (n : Nat) (w : List Bool) :
    w ∈ masks n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [masks,List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [masks]
    | cons b w =>
      cases b <;> simp [masks,ih]

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    rw [masks,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · exact List.pairwise_map.2 (ih.imp (fun ne eq => ne (List.cons.inj eq).2))
    · exact List.pairwise_map.2 (ih.imp (fun ne eq => ne (List.cons.inj eq).2))
    · intro a ha b hb eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.1 ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.1 hb
      exact Bool.false_ne_true (List.cons.inj eq).1

theorem mem_subsets_iff (n k : Nat) (w : List Bool) :
    w ∈ subsets n k ↔ w.length = n ∧ weight w = k := by
  simp [subsets,List.mem_filter,mem_masks_iff]

theorem subsets_nodup (n k : Nat) : (subsets n k).Nodup :=
  List.Sublist.nodup List.filter_sublist (masks_nodup n)

theorem fin_mask_membership {n k : Nat} (f : Fin n → Bool) :
    List.ofFn f ∈ subsets n k ↔ weight (List.ofFn f) = k := by
  rw [mem_subsets_iff,List.length_ofFn]
  simp

/-- Every displayed mask comes from a unique function on Fin n. -/
theorem mask_eq_ofFn {n : Nat} {w : List Bool} (length : w.length = n) :
    ∃ f : Fin n → Bool, List.ofFn f = w ∧
      ∀ g : Fin n → Bool, List.ofFn g = w → g=f := by
  subst n
  let f : Fin w.length → Bool := fun i => w[i.val]
  refine ⟨f,List.ofFn_getElem,?_⟩
  intro g h
  funext i
  have eq := congrArg (fun ls : List Bool => ls[i.val]?) h
  change (List.ofFn g)[i.val]? = w[i.val]? at eq
  rw [List.getElem?_ofFn,dite_eq_left i.isLt,List.getElem?_eq_getElem i.isLt] at eq
  exact Option.some.inj eq

private theorem map_filter_weight_false (xs : List (List Bool)) (k : Nat) :
    ((xs.map (false :: ·)).filter (fun w => decide (weight w = k))) =
      (xs.filter (fun w => decide (weight w = k))).map (false :: ·) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    by_cases hw : weight w = k <;> simp [weight,hw,ih]

private theorem filter_weight_true_zero (xs : List (List Bool)) :
    ((xs.map (true :: ·)).filter (fun w => decide (weight w = 0))) = [] := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp [weight,ih]

private theorem map_filter_weight_true_succ (xs : List (List Bool)) (k : Nat) :
    ((xs.map (true :: ·)).filter (fun w => decide (weight w = k+1))) =
      (xs.filter (fun w => decide (weight w = k))).map (true :: ·) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    have eq : weight (true::w) = k+1 ↔ weight w = k := by
      change 1 + weight w = k+1 ↔ _
      omega
    by_cases hw : weight w = k <;>
      simp only [List.map_cons,List.filter_cons,eq,hw,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,ih]

theorem subsets_zero_succ (n : Nat) :
    subsets (n+1) 0 = (subsets n 0).map (false :: ·) := by
  simp [subsets,masks,List.filter_append,map_filter_weight_false,filter_weight_true_zero]

theorem subsets_succ_succ (n k : Nat) :
    subsets (n+1) (k+1) =
      (subsets n (k+1)).map (false :: ·) ++ (subsets n k).map (true :: ·) := by
  simp [subsets,masks,List.filter_append,map_filter_weight_false,map_filter_weight_true_succ]

theorem length_subsets (n k : Nat) : (subsets n k).length = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [subsets,masks,weight,choose]
  | succ n ih =>
    cases k with
    | zero => simp [subsets_zero_succ,choose,ih]
    | succ k => simp [subsets_succ_succ,choose,ih]

def swapFirst : List Bool → List Bool
  | a::b::w => b::a::w
  | w => w

def canonical : List Bool → Bool
  | false::true::_ => true
  | _ => false

theorem swapFirst_involution (w : List Bool) :
    swapFirst (swapFirst w) = w := by
  cases w with
  | nil => rfl
  | cons a w => cases w <;> rfl

theorem swapFirst_weight (w : List Bool) : weight (swapFirst w) = weight w := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => rfl
    | cons b u => cases a <;> cases b <;> simp [weight,swapFirst]

theorem swapFirst_length (w : List Bool) : (swapFirst w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a w => cases w <;> rfl

theorem swapFirst_preserves (n k : Nat) (w : List Bool) (mem : w ∈ subsets n k) :
    swapFirst w ∈ subsets n k := by
  exact (mem_subsets_iff n k _).2
    ⟨(swapFirst_length w).trans ((mem_subsets_iff n k _).1 mem).1,
     (swapFirst_weight w).trans ((mem_subsets_iff n k _).1 mem).2⟩

/-- The selected masks contain exactly one representative of every
moving orbit, with the other representative obtained by swapFirst. -/
theorem moving_iff_one_canonical (w : List Bool) :
    swapFirst w ≠ w ↔ xor (canonical w) (canonical (swapFirst w)) = true := by
  cases w with
  | nil => simp [swapFirst,canonical]
  | cons a w =>
    cases w with
    | nil => simp [swapFirst,canonical]
    | cons b u => cases a <;> cases b <;> simp [swapFirst,canonical]

private theorem no_true_prefix (xs : List (List Bool)) :
    ((xs.map (true :: ·)).filter canonical) = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [canonical,ih]

private theorem no_double_false_prefix (xs : List (List Bool)) :
    ((xs.map (false :: false :: ·)).filter canonical) = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [canonical,ih]

private theorem all_false_true_prefix (xs : List (List Bool)) :
    ((xs.map (false :: true :: ·)).filter canonical) = xs.map (false :: true :: ·) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [canonical]

/-- At d=n+2 and k=j+1, the moving orbits are in bijection with the
j-element subsets of the n labels outside the colliding pair. -/
theorem collision_pair_representatives (n j : Nat) :
    ((subsets (n+2) (j+1)).filter canonical) =
      (subsets n j).map (false :: true :: ·) := by
  rw [subsets_succ_succ (n+1) j,subsets_succ_succ n j,
    List.filter_append,no_true_prefix,List.append_nil,List.map_append,List.filter_append]
  simp only [List.map_map,Function.comp_def,no_double_false_prefix,
    all_false_true_prefix,List.nil_append]

theorem collision_pair_count (n j : Nat) :
    ((subsets (n+2) (j+1)).filter canonical).length = choose n j := by
  rw [collision_pair_representatives,List.length_map,length_subsets]

def fixed (w : List Bool) : Bool := decide (swapFirst w = w)

private theorem fixed_prefix (a b : Bool) (xs : List (List Bool)) :
    ((xs.map (a :: b :: ·)).filter fixed) = if a=b then xs.map (a :: b :: ·) else [] := by
  induction xs with
  | nil => cases a <;> cases b <;> rfl
  | cons w xs ih =>
    cases a <;> cases b <;> simp [fixed,swapFirst,ih]

theorem fixed_count_zero (n : Nat) :
    ((subsets (n+2) 0).filter fixed).length = choose n 0 := by
  simp only [subsets_zero_succ,List.map_map,Function.comp_def,fixed_prefix,ite_true,
    List.length_map,length_subsets]

theorem fixed_count_one (n : Nat) :
    ((subsets (n+2) 1).filter fixed).length = choose n 1 := by
  simp [subsets_succ_succ,subsets_zero_succ,List.map_append,List.map_map,
    Function.comp_def,List.filter_append,fixed_prefix,length_subsets]

theorem fixed_count_two_add (n j : Nat) :
    ((subsets (n+2) (j+2)).filter fixed).length = choose n (j+2)+choose n j := by
  simp [subsets_succ_succ,List.map_append,List.map_map,Function.comp_def,
    List.filter_append,fixed_prefix,length_subsets]

end CollisionSubsetMasks

#print axioms CollisionSubsetMasks.mask_eq_ofFn
#print axioms CollisionSubsetMasks.moving_iff_one_canonical
#print axioms CollisionSubsetMasks.collision_pair_representatives
#print axioms CollisionSubsetMasks.collision_pair_count
#print axioms CollisionSubsetMasks.fixed_count_two_add
