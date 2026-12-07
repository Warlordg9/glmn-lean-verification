import PlanarPairing

/-! An explicit factorial-size triangular minor for the alternating
product pairing of the nonreduced monogenic model k[t]/(t^d).
A word lists tensor exponents, highest position first. A product pairs
nontrivially exactly when the exponents sum to a permutation of d-1,…,0. -/

namespace CurvilinearPairing
open Lean.Grind

def descending : Nat → List Nat
  | 0 => []
  | d + 1 => d :: descending d

theorem descending_member_lt {d a : Nat} (h : a ∈ descending d) : a < d := by
  induction d with
  | zero => cases h
  | succ d ih =>
    rcases List.mem_cons.mp h with eq | hm
    · omega
    · have hlt := ih hm
      omega

def IsStaircase : Nat → List Nat → Prop
  | 0, [] => True
  | d + 1, a :: rest => a ≤ d ∧ IsStaircase d rest
  | _, _ => False

def complement : Nat → List Nat → List Nat
  | d + 1, a :: rest => (d - a) :: complement d rest
  | _, _ => []

theorem sum_complement_self {d : Nat} {a : List Nat} (bound : IsStaircase d a) :
    List.zipWith Nat.add a (complement d a) = descending d := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => rfl
    | cons h t => cases bound
  | succ d ih =>
    cases a with
    | nil => cases bound
    | cons b rest =>
      have h := ih bound.2
      have hb : b + (d - b) = d := by
        have := bound.1
        omega
      change (b + (d - b)) :: List.zipWith Nat.add rest (complement d rest) = d :: descending d
      rw [hb, h]

theorem complement_staircase {d : Nat} {a : List Nat} (bound : IsStaircase d a) :
    IsStaircase d (complement d a) := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => trivial
    | cons h t => cases bound
  | succ d ih =>
    cases a with
    | nil => cases bound
    | cons b rest =>
      exact ⟨Nat.sub_le _ _, ih bound.2⟩

theorem complement_involutive {d : Nat} {a : List Nat} (bound : IsStaircase d a) :
    complement d (complement d a) = a := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => rfl
    | cons h t => cases bound
  | succ d ih =>
    cases a with
    | nil => cases bound
    | cons b rest =>
      change (d - (d - b)) :: complement d (complement d rest) = b :: rest
      have hb : b ≤ d := bound.1
      have headEq : d - (d - b) = b := by omega
      rw [headEq, ih bound.2]

theorem staircase_exponents {d : Nat} {a : List Nat} (bound : IsStaircase d a) :
    a.length = d ∧ ∀ n ∈ a, n < d := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => simp
    | cons h t => cases bound
  | succ d ih =>
    cases a with
    | nil => cases bound
    | cons b rest =>
      have h := ih bound.2
      refine ⟨by simp [h.1], ?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with eq | ht
      · subst n
        exact Nat.lt_succ_of_le bound.1
      · exact Nat.lt_succ_of_lt (h.2 n ht)

/-- If the row is later in lex order than the column's index, the
sum word cannot be a permutation of the exponents. At the first
different position the sum is too large for the remaining labels. -/
theorem sum_not_perm_of_after {d : Nat} {a b : List Nat}
    (ha : IsStaircase d a) (hb : IsStaircase d b) (after : List.Lex Nat.lt b a) :
    ¬ (List.zipWith Nat.add a (complement d b)).Perm (descending d) := by
  induction d generalizing a b with
  | zero =>
    cases a <;> cases b
    · cases after
    · cases hb
    · cases ha
    · cases ha
  | succ d ih =>
    cases a with
    | nil => cases ha
    | cons ar as =>
      cases b with
      | nil => cases hb
      | cons br bs =>
        intro hperm
        change ((ar + (d - br)) :: List.zipWith Nat.add as (complement d bs)).Perm
          (d :: descending d) at hperm
        rcases List.cons_lex_cons_iff.mp after with hlt | ⟨eq, ht⟩
        · have mem := hperm.subset (List.mem_cons_self (a := ar + (d - br))
            (l := List.zipWith Nat.add as (complement d bs)))
          have hsmall : ar + (d - br) < d + 1 := descending_member_lt (d := d + 1) mem
          have hbr : br ≤ d := hb.1
          have hlt' : br < ar := hlt
          omega
        · subst br
          have headEq : ar + (d - ar) = d := by
            have har := ha.1
            omega
          rw [headEq] at hperm
          exact ih ha.2 hb.2 ht hperm.cons_inv

def staircaseWords : Nat → List (List Nat)
  | 0 => [[]]
  | d + 1 => (List.range (d + 1)).flatMap fun a => (staircaseWords d).map (a :: ·)

theorem staircaseWords_complete {d : Nat} {a : List Nat} :
    a ∈ staircaseWords d ↔ IsStaircase d a := by
  induction d generalizing a with
  | zero => cases a <;> simp [staircaseWords, IsStaircase]
  | succ d ih =>
    cases a with
    | nil => simp [staircaseWords, IsStaircase]
    | cons a rest =>
      simp only [staircaseWords, List.mem_flatMap, List.mem_map, List.mem_range, List.cons.injEq,
        IsStaircase]
      constructor
      · rintro ⟨i, hi, tail, ht, rfl, rfl⟩
        exact ⟨by omega, ih.mp ht⟩
      · intro ⟨ha, ht⟩
        exact ⟨a, by omega, rest, ih.mpr ht, rfl, rfl⟩

theorem staircaseWords_sorted (d : Nat) : (staircaseWords d).Pairwise (List.Lex Nat.lt) := by
  induction d with
  | zero => simp [staircaseWords]
  | succ d ih =>
    rw [staircaseWords, List.pairwise_flatMap]
    constructor
    · intro a _
      exact List.Pairwise.map (a :: ·) (fun _ _ h => List.Lex.cons h) ih
    · apply List.pairwise_lt_range.imp
      intro a b hab x hx y hy
      obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
      exact List.Lex.rel hab

private theorem lex_irrefl (a : List Nat) : ¬ List.Lex Nat.lt a a := by
  induction a with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro h
    rcases List.cons_lex_cons_iff.mp h with hl | ⟨_, ht⟩
    · exact Nat.lt_irrefl _ hl
    · exact ih ht

theorem staircaseWords_nodup (d : Nat) : (staircaseWords d).Nodup := by
  apply (staircaseWords_sorted d).imp
  intro a b h eq
  subst b
  exact lex_irrefl a h

private theorem flatMap_const_length {A B : Type} (l : List A) (f : A → List B)
    (length : Nat) (allLength : ∀ a ∈ l, (f a).length = length) :
    (l.flatMap f).length = l.length * length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, allLength a (by simp),
      ih (fun a ha => allLength a (by simp [ha])), List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The staircase minor has exactly d! rows, independent of the field. -/
theorem staircaseWords_length (d : Nat) : (staircaseWords d).length = PlanarPairing.factorial d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [staircaseWords, flatMap_const_length _ _ (staircaseWords d).length,
      List.length_range, ih, PlanarPairing.factorial, Nat.mul_comm]
    intro a _
    exact List.length_map _

/-- Tensor monomials in the truncated model have d exponents smaller
than d. The missing value of an optional monomial represents zero. -/
abbrev TensorWord (d : Nat) :=
  {w : List Nat // w.length = d ∧ ∀ i ∈ w, i < d}

def productWord {d : Nat} (a b : TensorWord d) : Option (TensorWord d) :=
  let total := List.zipWith Nat.add a.val b.val
  if h : total.all (fun i => decide (i < d)) then
    some ⟨total, by
      rw [List.length_zipWith, a.property.1, b.property.1, Nat.min_self], by
      intro i hi
      exact of_decide_eq_true ((List.all_eq_true).1 h i hi)⟩
  else none

def staircaseTensorWord {d : Nat} (w : List Nat) (hw : IsStaircase d w) : TensorWord d :=
  ⟨w, staircase_exponents hw⟩

section Pairing
variable {R : Type} [CommRing R]

/-- Coefficient of the descending top alternant in a product of two
curvilinear tensor words. If any exponent is truncated the summed word
also fails the permutation condition. -/
def pairingEntry (d : Nat) (a b : List Nat) : R :=
  let total := List.zipWith Nat.add a b
  if total.Perm (descending d)
  then PlanarPairing.wordSign (descending d) * PlanarPairing.wordSign total
  else 0

def topAltCoefficient {d : Nat} : Option (TensorWord d) → R
  | none => 0
  | some w => if w.val.Perm (descending d) then
      PlanarPairing.wordSign (descending d) * PlanarPairing.wordSign w.val
    else 0

/-- The literal multiplication of truncated tensor monomials followed
by their top alternating coefficient gives the signed pairing matrix. -/
theorem topAltCoefficient_product {d : Nat} (a b : TensorWord d) :
    topAltCoefficient (R := R) (productWord a b) = pairingEntry d a.val b.val := by
  unfold productWord pairingEntry
  let total := List.zipWith Nat.add a.val b.val
  by_cases allSmall : total.all (fun i => decide (i < d))
  · simp only [total, allSmall, dite_eq_left, topAltCoefficient]
  · have notPerm : ¬ total.Perm (descending d) := by
      intro perm
      apply allSmall
      exact List.all_eq_true.2 (fun n hn => decide_eq_true (descending_member_lt (perm.subset hn)))
    simp [total, allSmall, topAltCoefficient, notPerm]

/-- For the selected d! columns the complementary tensor powers are
pairwise distinct; they are genuine basis monomials of the truncated model. -/
theorem complement_columns_injective {d : Nat} {a b : List Nat}
    (ha : IsStaircase d a) (hb : IsStaircase d b)
    (eq : staircaseTensorWord (complement d a) (complement_staircase ha) =
      staircaseTensorWord (complement d b) (complement_staircase hb)) : a = b := by
  have h := congrArg (fun w : TensorWord d => complement d w.val) eq
  change complement d (complement d a) = complement d (complement d b) at h
  rwa [complement_involutive ha, complement_involutive hb] at h

theorem pairingEntry_diagonal {d : Nat} {a : List Nat} (ha : IsStaircase d a) :
    pairingEntry (R := R) d a (complement d a) = 1 := by
  simp only [pairingEntry, sum_complement_self ha, List.Perm.refl, ite_true]
  exact PlanarPairing.wordSign_square _

theorem pairingEntry_below_diagonal {d : Nat} {a b : List Nat}
    (ha : IsStaircase d a) (hb : IsStaircase d b) (after : List.Lex Nat.lt b a) :
    pairingEntry (R := R) d a (complement d b) = 0 := by
  simp only [pairingEntry, ite_eq_right (sum_not_perm_of_after ha hb after)]

private theorem sum_zero_of_terms {I : Type} (l : List I) (f : I → R)
    (zero : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, zero a (by simp),
      ih (fun b hb => zero b (by simp [hb])), Semiring.add_zero]

/-- Independence for a triangular minor over any commutative ring.
Rows and columns are indexed by the very same ordered list. -/
theorem triangular_separates {I : Type} (order : I → I → Prop) (l : List I)
    (sorted : l.Pairwise order) (matrix : I → I → R)
    (diagonal : ∀ a ∈ l, matrix a a = 1)
    (below : ∀ a ∈ l, ∀ b ∈ l, order b a → matrix a b = 0)
    (f : I → R) (zeroOnRows : ∀ a ∈ l, (l.map fun b => matrix a b * f b).sum = 0) :
    ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons head tail ih =>
    have hs := List.pairwise_cons.mp sorted
    have allTail : ∀ a ∈ tail, f a = 0 := by
      apply ih hs.2 (fun a ha => diagonal a (by simp [ha]))
        (fun a ha b hb h => below a (by simp [ha]) b (by simp [hb]) h)
      intro a ha
      have hz := zeroOnRows a (by simp [ha])
      have hbelow := below a (by simp [ha]) head (by simp) (hs.1 a ha)
      simpa only [List.map_cons, List.sum_cons, hbelow, Semiring.zero_mul,
        AddCommMonoid.zero_add] using hz
    have hhead := zeroOnRows head (by simp)
    have restZero : (tail.map fun b => matrix head b * f b).sum = 0 :=
      sum_zero_of_terms _ _ (fun b hb => by rw [allTail b hb, Semiring.mul_zero])
    simp only [List.map_cons, List.sum_cons, diagonal head (by simp), Semiring.one_mul,
      restZero, Semiring.add_zero] at hhead
    intro a ha
    rcases List.mem_cons.mp ha with eq | ht
    · rwa [eq]
    · exact allTail a ht

def productAlong {I : Type} (matrix : I → I → R) : List I → List I → R
  | a :: as, b :: bs => matrix a b * productAlong matrix as bs
  | _, _ => 1

private theorem productAlong_zero_from_column {I : Type} (matrix : I → I → R)
    {rows columns : List I} (sameLength : rows.length = columns.length)
    {col : I} (location : col ∈ columns) (zeros : ∀ a ∈ rows, matrix a col = 0) :
    productAlong matrix rows columns = 0 := by
  induction rows generalizing columns with
  | nil =>
    have empty : columns = [] := List.eq_nil_of_length_eq_zero (by simpa using sameLength.symm)
    rw [empty] at location
    cases location
  | cons a rest ih =>
    cases columns with
    | nil => cases location
    | cons b tail =>
      rw [productAlong]
      rcases List.mem_cons.mp location with eq | ht
      · subst b
        rw [zeros a (by simp), Semiring.zero_mul]
      · have tailLength : rest.length = tail.length := by simpa using sameLength
        rw [ih tailLength ht (fun x hx => zeros x (by simp [hx])), Semiring.mul_zero]

private theorem productAlong_diag {I : Type} (matrix : I → I → R) (rows : List I)
    (diagonal : ∀ a ∈ rows, matrix a a = 1) :
    productAlong matrix rows rows = 1 := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    rw [productAlong, diagonal a (by simp), ih (fun x hx => diagonal x (by simp [hx])),
      Semiring.one_mul]

private theorem productAlong_zero_of_nonidentity {I : Type} (order : I → I → Prop)
    (matrix : I → I → R) {rows columns : List I} (sorted : rows.Pairwise order)
    (below : ∀ a ∈ rows, ∀ b ∈ rows, order b a → matrix a b = 0)
    (perm : columns.Perm rows) (notIdentity : columns ≠ rows) :
    productAlong matrix rows columns = 0 := by
  induction rows generalizing columns with
  | nil => exact False.elim (notIdentity perm.eq_nil)
  | cons a rest ih =>
    cases columns with
    | nil => exact False.elim (List.not_perm_nil_cons _ _ perm)
    | cons b tail =>
      classical
      rw [productAlong]
      by_cases heq : b = a
      · subst b
        have htail : tail ≠ rest := fun h => notIdentity (by rw [h])
        have zeroTail := ih (List.pairwise_cons.mp sorted).2
          (fun x hx y hy h => below x (by simp [hx]) y (by simp [hy]) h)
          perm.cons_inv htail
        rw [zeroTail, Semiring.mul_zero]
      · have member : a ∈ b :: tail := perm.symm.subset List.mem_cons_self
        have onTail : a ∈ tail := List.mem_of_ne_of_mem (Ne.symm heq) member
        have sameLength : rest.length = tail.length := by simpa using perm.length_eq.symm
        have zeroTail := productAlong_zero_from_column matrix sameLength onTail (fun x hx =>
           below x (by simp [hx]) a (by simp) ((List.pairwise_cons.mp sorted).1 x hx))
        rw [zeroTail, Semiring.mul_zero]

private theorem sum_single_indicator {I : Type} [DecidableEq I] (words : List I) (a : I)
    (unique : words.Nodup) :
    (words.map (fun b => if b = a then (1 : R) else 0)).sum =
      if a ∈ words then 1 else 0 := by
  induction words with
  | nil => simp
  | cons b tail ih =>
    have h := List.nodup_cons.mp unique
    by_cases eq : b = a
    · subst b
      simp [ih h.2, h.1, Semiring.add_zero]
    · simp [eq, Ne.symm eq, ih h.2, AddCommMonoid.zero_add]

/-- In a unit triangular matrix only the identity permutation contributes
to the determinant, so any signed permutation expansion evaluates to one.
The signs of other permutations are immaterial. -/
theorem determinant_of_unit_triangular {I : Type} [DecidableEq I]
    (order : I → I → Prop) (l : List I)
    (sorted : l.Pairwise order) (unique : l.Nodup) (matrix : I → I → R)
    (diagonal : ∀ a ∈ l, matrix a a = 1)
    (below : ∀ a ∈ l, ∀ b ∈ l, order b a → matrix a b = 0)
    (sign : List I → R) (identitySign : sign l = 1) :
    ((PlanarPairing.permutationWords l).map (fun q => sign q * productAlong matrix l q)).sum = 1 := by
  have termRewrite : (PlanarPairing.permutationWords l).map
      (fun q => sign q * productAlong matrix l q) =
      (PlanarPairing.permutationWords l).map (fun q => if q = l then 1 else 0) := by
    apply List.map_congr_left
    intro q hq
    by_cases h : q = l
    · subst q
      rw [identitySign, productAlong_diag _ _ diagonal, Semiring.one_mul, ite_eq_left rfl]
    · rw [productAlong_zero_of_nonidentity order matrix sorted below
        (PlanarPairing.mem_permutationWords_iff.mp hq) h, Semiring.mul_zero, ite_eq_right h]
  rw [termRewrite, sum_single_indicator _ _ (PlanarPairing.nodup_permutationWords l unique)]
  exact ite_eq_left (PlanarPairing.mem_permutationWords_iff.mpr (List.Perm.refl l))

/-- The original pairing therefore has a concrete independent family
of d! columns at the nonreduced monogenic fiber. -/
theorem curvilinear_staircase_minor (d : Nat) (f : List Nat → R)
    (zeroOnRows : ∀ a ∈ staircaseWords d,
      ((staircaseWords d).map (fun b => pairingEntry d a (complement d b) * f b)).sum = 0) :
    ∀ b ∈ staircaseWords d, f b = 0 :=
  triangular_separates (List.Lex Nat.lt) _ (staircaseWords_sorted d) _
    (fun _ ha => pairingEntry_diagonal (staircaseWords_complete.mp ha))
    (fun _ ha _ hb => pairingEntry_below_diagonal
       (staircaseWords_complete.mp ha) (staircaseWords_complete.mp hb))
    f zeroOnRows

/-- The explicit staircase minor has determinant exactly one. -/
theorem curvilinear_staircase_determinant (d : Nat) (sign : List (List Nat) → R)
    (identitySign : sign (staircaseWords d) = 1) :
    ((PlanarPairing.permutationWords (staircaseWords d)).map (fun q =>
       sign q * productAlong (fun a b => pairingEntry d a (complement d b))
         (staircaseWords d) q)).sum = 1 :=
  determinant_of_unit_triangular (List.Lex Nat.lt) _ (staircaseWords_sorted d)
    (staircaseWords_nodup d) _
    (fun _ ha => pairingEntry_diagonal (staircaseWords_complete.mp ha))
    (fun _ ha _ hb => pairingEntry_below_diagonal
       (staircaseWords_complete.mp ha) (staircaseWords_complete.mp hb))
    sign identitySign

def columnInversions : List (List Nat) → Nat
  | [] => 0
  | a :: tail => tail.countP (fun b => decide (b < a)) + columnInversions tail

theorem columnInversions_zero (words : List (List Nat))
    (sorted : words.Pairwise (List.Lex Nat.lt)) : columnInversions words = 0 := by
  induction words with
  | nil => rfl
  | cons a rest ih =>
    have hs := List.pairwise_cons.mp sorted
    rw [columnInversions, ih hs.2, Nat.add_zero]
    apply List.countP_eq_zero.mpr
    intro b hb hba
    exact List.lt_asymm (hs.1 b hb) (of_decide_eq_true hba)

def columnSign (words : List (List Nat)) : R :=
  if columnInversions words % 2 = 0 then 1 else -1

theorem curvilinear_signed_determinant (d : Nat) :
    ((PlanarPairing.permutationWords (staircaseWords d)).map (fun q =>
       columnSign (R := R) q * productAlong (fun a b => pairingEntry d a (complement d b))
         (staircaseWords d) q)).sum = 1 := by
  apply curvilinear_staircase_determinant
  simp [columnSign, columnInversions_zero _ (staircaseWords_sorted d)]

end Pairing
end CurvilinearPairing

#print axioms CurvilinearPairing.sum_not_perm_of_after
#print axioms CurvilinearPairing.staircaseWords_nodup
#print axioms CurvilinearPairing.staircaseWords_length
#print axioms CurvilinearPairing.topAltCoefficient_product
#print axioms CurvilinearPairing.complement_columns_injective
#print axioms CurvilinearPairing.pairingEntry_diagonal
#print axioms CurvilinearPairing.curvilinear_staircase_minor
#print axioms CurvilinearPairing.curvilinear_staircase_determinant
#print axioms CurvilinearPairing.curvilinear_signed_determinant
