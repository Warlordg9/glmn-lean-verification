import PBWSpanning

/-!
For the leading term of a directional quasiderivative, one matching
letter is deleted, with the Koszul sign for passing the derivative over
the prefix. Iterating deletion defines a pairing of two words. On
ordered words the pairing is diagonal and its diagonal entries are
products of falling multiplicities.
-/
namespace PBWDeletion

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {K A : Type} [Ring K] [DecidableEq A]

def signed (p : Bool) (x : K) : K := if p then -x else x

def wordParity (odd : A → Bool) : List A → Bool
  | [] => false
  | x :: xs => xor (odd x) (wordParity odd xs)


/-- All single-letter deletions with their prefix Koszul signs. -/
def deletions (odd : A → Bool) (letter : A) : List A → List (K × List A)
  | [] => []
  | x :: xs =>
    (if x = letter then [(1, xs)] else []) ++
      (deletions odd letter xs).map
        (fun (c, w) => (signed (odd letter && odd x) c, x :: w))

def pairing (odd : A → Bool) : List A → List A → K
  | [], source => if source = [] then 1 else 0
  | a :: tail, source =>
    ((deletions odd a source).map (fun (c, w) => c * pairing odd tail w)).sum

def fallingMultiplicity : List A → Nat
  | [] => 1
  | a :: tail => (a :: tail).count a * fallingMultiplicity tail

theorem deletion_length (odd : A → Bool) (letter : A) (source : List A) :
    (deletions (K := K) odd letter source).length = source.count letter := by
  induction source with
  | nil => rfl
  | cons x xs ih =>
    simp only [deletions, List.length_append, List.length_map, ih, List.count_cons]
    by_cases h : x = letter
    · simp [h, Nat.add_comm]
    · simp [h]

theorem deletions_eq_nil_of_absent (odd : A → Bool) (letter : A)
    {source : List A} (h : letter ∉ source) : deletions (K := K) odd letter source = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [deletion_length, List.count_eq_zero.2 h]

/-- Every deletion term represents the source with one occurrence removed. -/
theorem deletion_support (odd : A → Bool) (letter : A) (source : List A)
    {t : K × List A} (h : t ∈ deletions odd letter source) :
    (letter :: t.2).Perm source ∧ t.2.Sublist source := by
  induction source generalizing t with
  | nil => simp [deletions] at h
  | cons x xs ih =>
    simp only [deletions, List.mem_append] at h
    rcases h with head | tail
    · by_cases eq : x = letter
      · subst x
        simp only [ite_true, List.mem_singleton] at head
        subst t
        exact ⟨List.Perm.refl _, .cons _ (List.Sublist.refl _)⟩
      · simp [eq] at head
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 tail
      obtain ⟨same, sub⟩ := ih hu
      exact ⟨(List.Perm.swap x letter u.2).trans (same.cons x), sub.cons_cons x⟩

theorem deletion_term_length_succ (odd : A → Bool) (letter : A) (source : List A)
    {t : K × List A} (h : t ∈ deletions odd letter source) :
    t.2.length + 1 = source.length :=
  (deletion_support odd letter source h).1.length_eq


private theorem sum_zero_of_terms {T : Type} (l : List T) (f : T → K)
    (zero : ∀ t ∈ l, f t = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, zero t (by simp)]
    rw [ih (fun u hu => zero u (by simp [hu])), AddCommMonoid.zero_add]

private theorem exists_term_nonzero {T : Type} (l : List T) (f : T → K)
    (h : (l.map f).sum ≠ 0) : ∃ t ∈ l, f t ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  apply sum_zero_of_terms l f
  intro t ht
  apply Classical.byContradiction
  intro nz
  exact hn ⟨t, ht, nz⟩

theorem requests_permute_source_of_nonzero (odd : A → Bool) (requests source : List A)
    (h : pairing (K := K) odd requests source ≠ 0) : requests.Perm source := by
  induction requests generalizing source with
  | nil =>
    cases source with
    | nil => exact List.Perm.refl _
    | cons x xs => simp [pairing] at h
  | cons a tail ih =>
    obtain ⟨t, ht, hnz⟩ := exists_term_nonzero (deletions odd a source)
      (fun t => t.1 * pairing odd tail t.2) h
    have nonzeroTail : pairing (K := K) odd tail t.2 ≠ 0 := by
      intro zero
      apply hnz
      rw [zero, Semiring.mul_zero]
    exact ((ih _ nonzeroTail).cons a).trans (deletion_support odd a source ht).1

theorem pairing_zero_of_length_ne (odd : A → Bool) (requests source : List A)
    (h : requests.length ≠ source.length) : pairing (K := K) odd requests source = 0 := by
  classical
  apply Classical.byContradiction
  intro nonzero
  exact h (requests_permute_source_of_nonzero odd requests source nonzero).length_eq

private theorem ordered_eq_of_perm (index : A → Nat) (odd : A → Bool)
    {a b : List A} (ha : PBWSpanning.Ordered index odd a)
    (hb : PBWSpanning.Ordered index odd b) (perm : a.Perm b) : a = b := by
  apply perm.eq_of_pairwise _ ha hb
  intro x y _ _ hxy hyx
  rcases hxy with lt₁ | eq₁
  · rcases hyx with lt₂ | eq₂
    · omega
    · exact eq₂.1.symm
  · exact eq₁.1

theorem pairing_zero_of_ordered_ne (index : A → Nat) (odd : A → Bool) (a b : List A)
    (ha : PBWSpanning.Ordered index odd a)
    (hb : PBWSpanning.Ordered index odd b) (h : a ≠ b) :
    pairing (K := K) odd a b = 0 := by
  classical
  apply Classical.byContradiction
  intro nonzero
  exact h (ordered_eq_of_perm index odd ha hb
    (requests_permute_source_of_nonzero odd a b nonzero))

private theorem deletion_coeff_one_of_even (odd : A → Bool) (a : A)
    (even : odd a = false) (source : List A) {t : K × List A}
    (mem : t ∈ deletions odd a source) : t.1 = 1 := by
  induction source generalizing t with
  | nil => simp [deletions] at mem
  | cons x xs ih =>
    simp only [deletions, List.mem_append] at mem
    rcases mem with head | tail
    · by_cases h : x = a
      · simp only [h, ite_true, List.mem_singleton] at head
        subst t
        rfl
      · simp [h] at head
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 tail
      simp [signed, even, ih hu]

theorem deletion_of_first_ordered (index : A → Nat) (odd : A → Bool) (a : A)
    (source : List A) (ordered : PBWSpanning.Ordered index odd (a :: source))
    {t : K × List A} (mem : t ∈ deletions odd a (a :: source)) :
    t = (1, source) := by
  cases hodd : odd a with
  | false =>
    have data := deletion_support odd a (a :: source) mem
    have subOrdered := ordered.sublist data.2
    have tailOrdered := (List.pairwise_cons.1 ordered).2
    have same := ordered_eq_of_perm index odd subOrdered tailOrdered data.1.cons_inv
    exact Prod.ext (deletion_coeff_one_of_even odd a hodd _ mem) same
  | true =>
    have noRepeat : a ∉ source := by
      intro h
      rcases (List.pairwise_cons.1 ordered).1 a h with lt | eq
      · exact Nat.lt_irrefl _ lt
      · simp [hodd] at eq
    have noTail := deletions_eq_nil_of_absent (K := K) odd a noRepeat
    simpa [deletions, noTail] using mem

omit [DecidableEq A] in
private theorem sum_constant (l : List (K × List A)) (value : K) :
    (l.map (fun _ => value)).sum = (Nat.cast l.length : K) * value := by
  induction l with
  | nil =>
    change 0 = (Nat.cast 0 : K) * value
    have z := (Semiring.ofNat_eq_natCast (α := K) 0).symm
    rw [z, Semiring.zero_mul]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    have succ : (Nat.cast (ts.length+1) : K) = Nat.cast ts.length + 1 := by
      calc
        (Nat.cast (ts.length+1) : K) = OfNat.ofNat (α := K) (ts.length+1) :=
          (Semiring.ofNat_eq_natCast _).symm
        _ = OfNat.ofNat (α := K) ts.length + 1 := Semiring.ofNat_succ _
        _ = _ := congrArg (fun x : K => x+1) (Semiring.ofNat_eq_natCast _)
    rw [succ, Semiring.right_distrib, Semiring.one_mul, Semiring.add_comm]

/-- On an ordered word the signed pairing counts removal choices.
The integer before casting is the product of successive multiplicities. -/
theorem pairing_diagonal (index : A → Nat) (odd : A → Bool) (w : List A)
    (h : PBWSpanning.Ordered index odd w) :
    pairing (K := K) odd w w = Nat.cast (fallingMultiplicity w) := by
  induction w with
  | nil => exact (Semiring.ofNat_eq_natCast (α := K) 1)
  | cons a tail ih =>
    let ts : List (K × List A) := deletions odd a (a :: tail)
    change (ts.map (fun t => t.1 * pairing odd tail t.2)).sum =
      Nat.cast ((a :: tail).count a * fallingMultiplicity tail)
    rw [List.map_congr_left (g := fun _ => pairing odd tail tail)]
    · rw [sum_constant, deletion_length, ih (List.pairwise_cons.1 h).2]
      exact (Semiring.natCast_mul _ _).symm
    · intro t ht
      rw [deletion_of_first_ordered index odd a tail h ht, Semiring.one_mul]

theorem falling_multiplicity_positive (word : List A) : 0 < fallingMultiplicity word := by
  induction word with
  | nil => simp [fallingMultiplicity]
  | cons a xs ih =>
    have countPositive : 0 < (a :: xs).count a := by
      rw [List.count_cons]
      simp
    exact Nat.mul_pos countPositive ih

theorem pairing_diagonal_nonzero [IsCharP K 0]
    (index : A → Nat) (odd : A → Bool) (w : List A)
    (h : PBWSpanning.Ordered index odd w) : pairing (K := K) odd w w ≠ 0 := by
  rw [pairing_diagonal index odd w h]
  intro zero
  have asInt : (Int.cast (R := K) (fallingMultiplicity w : Int)) = 0 := by
    exact ((Ring.intCast_ofNat (α := K) _).trans (Semiring.ofNat_eq_natCast _)).trans zero
  have intZero := (IsCharP.intCast_eq_zero_iff (α := K) (p := 0)
    (fallingMultiplicity w : Int)).1 asInt
  have positive := falling_multiplicity_positive w
  omega

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def multiplicityFactorials (labels word : List A) : Nat :=
  (labels.map fun a => factorial (word.count a)).prod

/-- The diagonal factor is literally the product of multiplicity
factorials, with zero multiplicities contributing one. -/
theorem falling_multiplicity_eq_factorials (labels word : List A)
    (distinct : labels.Nodup) (cover : ∀ a ∈ word, a ∈ labels) :
    fallingMultiplicity word = multiplicityFactorials labels word := by
  induction word with
  | nil =>
    change 1 = (labels.map (Function.const A 1)).prod
    rw [List.map_const, List.prod_replicate_nat, Nat.one_pow]
  | cons a tail ih =>
    have headMem := cover a (by simp)
    have tailCover : ∀ b ∈ tail, b ∈ labels := fun b hb => cover b (by simp [hb])
    have leadCount : (a :: tail).count a = tail.count a + 1 := by simp
    have remain : ∀ b ∈ labels.erase a, (a :: tail).count b = tail.count b := by
      intro b hb
      have ne : a ≠ b := Ne.symm (distinct.mem_erase_iff.1 hb).1
      simp [ne]
    have fullProd := ((List.perm_cons_erase headMem).map
      (fun b => factorial ((a :: tail).count b))).prod_nat
    have tailProd := ((List.perm_cons_erase headMem).map
      (fun b => factorial (tail.count b))).prod_nat
    have restProd :
        ((labels.erase a).map fun b => factorial ((a :: tail).count b)).prod =
          ((labels.erase a).map fun b => factorial (tail.count b)).prod := by
      rw [List.map_congr_left]
      intro b hb
      rw [remain b hb]
    change (a :: tail).count a * fallingMultiplicity tail = _
    rw [ih tailCover]
    unfold multiplicityFactorials
    rw [fullProd, tailProd, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      restProd, leadCount, factorial, Nat.mul_assoc]

theorem pairing_diagonal_factorials (index : A → Nat) (odd : A → Bool)
    (labels word : List A) (ordered : PBWSpanning.Ordered index odd word)
    (distinct : labels.Nodup) (cover : ∀ a ∈ word, a ∈ labels) :
    pairing (K := K) odd word word = Nat.cast (multiplicityFactorials labels word) := by
  rw [pairing_diagonal index odd word ordered, falling_multiplicity_eq_factorials labels word distinct cover]

def pairCombination (odd : A → Bool) (requests : List A) (terms : List (K × List A)) : K :=
  (terms.map fun (c,w) => c * pairing odd requests w).sum

/-- Applying the deletion pairing to a finite combination of distinct
ordered words keeps just the requested coefficient (times its diagonal
multiplicity factor). -/
theorem pair_combination_extract (index : A → Nat) (odd : A → Bool)
    (terms : List (K × List A)) (distinct : (terms.map Prod.snd).Nodup)
    (ordered : ∀ t ∈ terms, PBWSpanning.Ordered index odd t.2)
    (u : K × List A) (present : u ∈ terms) :
    pairCombination odd u.2 terms = u.1 * pairing odd u.2 u.2 := by
  induction terms with
  | nil => simp at present
  | cons t rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.1 present with rfl | inTail
    · have zeros : ∀ v ∈ rest, v.1 * pairing (K := K) odd u.2 v.2 = 0 := by
        intro v hv
        have different : u.2 ≠ v.2 := fun eq =>
          distinct.1 (List.mem_map.2 ⟨v, hv, eq.symm⟩)
        rw [pairing_zero_of_ordered_ne index odd _ _ (ordered u (by simp))
          (ordered v (by simp [hv])) different, Semiring.mul_zero]
      simp only [pairCombination, List.map_cons, List.sum_cons]
      rw [sum_zero_of_terms rest _ zeros, Semiring.add_zero]
    · have different : u.2 ≠ t.2 := fun eq =>
        distinct.1 (List.mem_map.2 ⟨u, inTail, eq⟩)
      simp only [pairCombination, List.map_cons, List.sum_cons]
      rw [pairing_zero_of_ordered_ne index odd _ _ (ordered u (by simp [inTail]))
        (ordered t (by simp)) different, Semiring.mul_zero, AddCommMonoid.zero_add]
      exact ih distinct.2 (fun v hv => ordered v (by simp [hv])) inTail


end PBWDeletion

#print axioms PBWDeletion.deletion_support
#print axioms PBWDeletion.pairing_zero_of_length_ne
#print axioms PBWDeletion.pairing_zero_of_ordered_ne
#print axioms PBWDeletion.pairing_diagonal
#print axioms PBWDeletion.pairing_diagonal_nonzero

#print axioms PBWDeletion.pairing_diagonal_factorials
#print axioms PBWDeletion.pair_combination_extract
