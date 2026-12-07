import MatrixPBWSpanning

/-! The odd generators of the concrete symmetric presentation
generate a nilpotent ideal, with exponent 2*m*n+1 in characteristic zero. -/
namespace OddFiltration

open Lean.Grind TensorPresentation PBWSpanning

variable {K : Type} [Field K]
variable {m n : Nat}

private def evenIndex (i : Fin m) : Fin (m+n) := ⟨i.val, by omega⟩
private def oddIndex (i : Fin n) : Fin (m+n) := ⟨m+i.val, by omega⟩

def oddRoots (m n : Nat) : List (Root m n) :=
  ((List.finRange m).flatMap fun i => (List.finRange n).map fun j =>
    (evenIndex i, oddIndex j)) ++
  ((List.finRange m).flatMap fun i => (List.finRange n).map fun j =>
    (oddIndex j, evenIndex i))

private theorem length_cross {I J L : Type} (xs : List I) (ys : List J) (f : I → J → L) :
    (xs.flatMap fun i => ys.map (f i)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem length_oddRoots : (oddRoots m n).length = 2*m*n := by
  simp only [oddRoots, List.length_append, length_cross, List.length_finRange]
  rw [Nat.two_mul, Nat.add_mul]

theorem odd_mem_oddRoots (a : Root m n) (h : rootParity a = true) : a ∈ oddRoots m n := by
  obtain ⟨a,b⟩ := a
  change xor (decide (m ≤ a.val)) (decide (m ≤ b.val)) = true at h
  by_cases ha : m ≤ a.val <;> by_cases hb : m ≤ b.val <;> simp [ha,hb] at h
  · -- first coordinate odd, second even
    let j : Fin n := ⟨a.val-m, by omega⟩
    let i : Fin m := ⟨b.val, by omega⟩
    have e₁ : oddIndex (m := m) j = a := Fin.ext (by
      change m+(a.val-m) = a.val
      omega)
    have e₂ : evenIndex (n := n) i = b := rfl
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j,
      by rw [e₁,e₂]⟩⟩
  · let i : Fin m := ⟨a.val, by omega⟩
    let j : Fin n := ⟨b.val-m, by omega⟩
    have e₁ : evenIndex (n := n) i = a := rfl
    have e₂ : oddIndex (m := m) j = b := Fin.ext (by
      change m+(b.val-m) = b.val
      omega)
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j,
      by rw [e₁,e₂]⟩⟩

def E (a : Root m n) : Symmetric K m n := gen a
def value (w : List (Root m n)) : Symmetric K m n := wordValue E w

private theorem move_right (a : Root m n) (w : List (Root m n)) :
    ∃ r : Symmetric K m n, value w * E a = E a * r := by
  induction w with
  | nil =>
    refine ⟨1, ?_⟩
    simp [value, wordValue, Semiring.one_mul, Semiring.mul_one]
  | cons b w ih =>
    obtain ⟨r, hr⟩ := ih
    have hs : E b * (E a : Symmetric K m n) =
        if rootParity b && rootParity a then -(E a * E b) else E a * E b := by
      have hh := defining_relation (symmetricRelations (K := K) m n) b a
      change E b * E a =
        (if rootParity b && rootParity a then -(E a * E b) else E a * E b) + 0 at hh
      simpa only [AddCommMonoid.add_zero] using hh
    change ∃ r', (E b * value w) * E a = E a * r'
    rw [Semiring.mul_assoc, hr, ← Semiring.mul_assoc, hs]
    by_cases h : rootParity b && rootParity a
    · refine ⟨-(E b*r), ?_⟩
      simp only [h, ↓reduceIte, Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc]
    · refine ⟨E b*r, ?_⟩
      simp [h, Semiring.mul_assoc]

private theorem value_append (u v : List (Root m n)) :
    value (K := K) (u ++ v) = value u * value v :=
  wordValue_append E u v

variable [IsCharP K 0]

private theorem zero_of_odd_duplicate (a : Root m n) (ha : rootParity a = true)
    (pre mid post : List (Root m n)) :
    value (K := K) (pre ++ [a] ++ mid ++ [a] ++ post) = 0 := by
  obtain ⟨r, hr⟩ := move_right (K := K) a mid
  have square : E a * (E a : Symmetric K m n) = 0 := MatrixPBWSpanning.odd_square_zero false a ha
  have hv : value (K := K) [a] = E a := Semiring.mul_one _
  simp only [value_append, hv]
  calc
    value pre * E a * value mid * E a * value post =
      value pre * (E a * (value mid * E a)) * value post := by
        simp only [Semiring.mul_assoc]
    _ = 0 := by
      rw [hr, ← Semiring.mul_assoc (E a) (E a), square]
      simp only [Semiring.zero_mul, Semiring.mul_zero]

private theorem unfilter_duplicate {I : Type} (p : I → Bool) (w : List I) :
    (¬ (w.filter p).Nodup) → ∃ a pre mid post, p a = true ∧
      w = pre ++ [a] ++ mid ++ [a] ++ post := by
  intro h
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : p a
    · rw [List.filter_cons_of_pos ha] at h
      by_cases mm : a ∈ w.filter p
      · obtain ⟨mid,post,hh⟩ := List.mem_iff_append.mp ((List.mem_filter.mp mm).1)
        exact ⟨a,[],mid,post,ha,by simp [hh,List.append_assoc]⟩
      · have ht : ¬ (w.filter p).Nodup := fun hn => h (List.nodup_cons.mpr ⟨mm,hn⟩)
        obtain ⟨b,pre,mid,post,hb,hh⟩ := ih ht
        exact ⟨b,a::pre,mid,post,hb,by simp [hh]⟩
    · rw [List.filter_cons_of_neg ha] at h
      obtain ⟨b,pre,mid,post,hb,hh⟩ := ih h
      exact ⟨b,a::pre,mid,post,hb,by simp [hh]⟩

theorem word_zero_of_many_odd (w : List (Root m n))
    (h : 2*m*n < w.countP rootParity) : value (K := K) w = 0 := by
  have nh : ¬ (w.filter rootParity).Nodup := by
    intro hn
    have le := hn.length_le_of_subset (l₂ := oddRoots m n) fun a hm =>
      odd_mem_oddRoots a ((List.mem_filter.mp hm).2)
    rw [← List.countP_eq_length_filter, length_oddRoots] at le
    omega
  obtain ⟨a,pre,mid,post,ha,hw⟩ := unfilter_duplicate rootParity w nh
  rw [hw]
  exact zero_of_odd_duplicate a ha pre mid post

/-- Linear span of words containing at least k odd letters. -/
inductive OddSpan (k : Nat) : Symmetric K m n → Prop
  | zero : OddSpan k 0
  | word (w : List (Root m n)) : k ≤ w.countP rootParity → OddSpan k (value w)
  | add {a b} : OddSpan k a → OddSpan k b → OddSpan k (a+b)
  | neg {a} : OddSpan k a → OddSpan k (-a)
  | scalar (c : K) {a} : OddSpan k a → OddSpan k (coeff c * a)

omit [IsCharP K 0] in
theorem oddSpan_mul {k l : Nat} {a b : Symmetric K m n} (ha : OddSpan k a)
    (hb : OddSpan l b) : OddSpan (k+l) (a*b) := by
  induction ha with
  | zero => rw [Semiring.zero_mul]; exact .zero
  | word u hu =>
    induction hb with
    | zero => rw [Semiring.mul_zero]; exact .zero
    | word v hv =>
      rw [← value_append]
      exact .word _ (by simp only [List.countP_append]; omega)
    | add _ _ h₁ h₂ =>
      rw [Semiring.left_distrib]
      exact .add h₁ h₂
    | neg _ ih =>
      rw [Ring.mul_neg]
      exact .neg ih
    | scalar c _ ih =>
      rw [← Semiring.mul_assoc, ← coeff_central, Semiring.mul_assoc]
      exact .scalar c ih
  | add _ _ h₁ h₂ =>
    rw [Semiring.right_distrib]
    exact .add h₁ h₂
  | neg _ ih =>
    rw [Ring.neg_mul]
    exact .neg ih
  | scalar c _ ih =>
    rw [Semiring.mul_assoc]
    exact .scalar c ih

theorem oddSpan_zero {k : Nat} (h : 2*m*n < k) {a : Symmetric K m n}
    (ha : OddSpan k a) : a = 0 := by
  induction ha with
  | zero => rfl
  | word w hw => exact word_zero_of_many_odd w (by omega)
  | add _ _ h₁ h₂ => simp only [h₁,h₂, AddCommMonoid.add_zero]
  | neg _ ih => simp only [ih, AddCommGroup.neg_zero]
  | scalar _ _ ih => simp only [ih, Semiring.mul_zero]

omit [IsCharP K 0] in
theorem exhaustive_at_zero (a : Symmetric K m n) : OddSpan 0 a := by
  refine Quot.inductionOn a ?_
  intro e
  change OddSpan 0 (mk e)
  induction e with
  | scalar c =>
    have h : OddSpan 0 ((coeff c : Symmetric K m n) * value []) :=
      .scalar c (.word [] (Nat.zero_le _))
    simpa only [value, wordValue, Semiring.mul_one, mk_scalar] using h
  | generator a =>
    have h : OddSpan 0 (value (K := K) [a]) := .word [a] (Nat.zero_le _)
    simpa only [value, wordValue, Semiring.mul_one, E, gen] using h
  | add a b ha hb => rw [mk_add]; exact .add ha hb
  | neg a ha => rw [mk_neg]; exact .neg ha
  | mul a b ha hb => rw [mk_mul]; exact oddSpan_mul ha hb

omit [IsCharP K 0] in
theorem odd_ideal_left (a : Symmetric K m n) {b : Symmetric K m n}
    (hb : OddSpan 1 b) : OddSpan 1 (a*b) := oddSpan_mul (exhaustive_at_zero a) hb

omit [IsCharP K 0] in
theorem odd_ideal_right {a : Symmetric K m n} (ha : OddSpan 1 a)
    (b : Symmetric K m n) : OddSpan 1 (a*b) := oddSpan_mul ha (exhaustive_at_zero b)

omit [IsCharP K 0] in
theorem odd_generator_in_ideal (a : Root m n) (ha : rootParity a = true) :
    OddSpan 1 (E a : Symmetric K m n) := by
  have h : OddSpan 1 (value (K := K) [a]) := .word [a] (by simp [ha])
  simpa only [value, wordValue, Semiring.mul_one] using h

omit [IsCharP K 0] in
/-- F₁ is contained in every two-sided ideal containing the odd generators. -/
theorem odd_ideal_least (I : Symmetric K m n → Prop)
    (zero : I 0) (add : ∀ a b, I a → I b → I (a+b))
    (neg : ∀ a, I a → I (-a))
    (left : ∀ a b, I b → I (a*b)) (right : ∀ a b, I a → I (a*b))
    (generators : ∀ a, rootParity a = true → I (E a))
    {a : Symmetric K m n} (ha : OddSpan 1 a) : I a := by
  induction ha with
  | zero => exact zero
  | word w hw =>
    have pos : 0 < w.countP rootParity := by omega
    obtain ⟨a,ma,pa⟩ := List.countP_pos_iff.mp pos
    obtain ⟨u,v,hw'⟩ := List.mem_iff_append.mp ma
    rw [hw', value_append]
    change I (value u * (E a * value v))
    exact left _ _ (right _ _ (generators a pa))
  | add _ _ h₁ h₂ => exact add _ _ h₁ h₂
  | neg _ ih => exact neg _ ih
  | scalar _ _ ih => exact left _ _ ih

omit [IsCharP K 0] in
theorem product_odd_ideal (xs : List (Symmetric K m n)) (h : ∀ x ∈ xs, OddSpan 1 x) :
    OddSpan xs.length xs.prod := by
  induction xs with
  | nil => exact exhaustive_at_zero 1
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simpa only [List.length_cons, List.prod_cons, Nat.add_comm] using oddSpan_mul ha ht

theorem odd_ideal_nilpotent (xs : List (Symmetric K m n)) (h : ∀ x ∈ xs, OddSpan 1 x)
    (bound : 2*m*n < xs.length) : xs.prod = 0 :=
  oddSpan_zero bound (product_odd_ideal xs h)

end OddFiltration

#print axioms OddFiltration.odd_mem_oddRoots
#print axioms OddFiltration.word_zero_of_many_odd
#print axioms OddFiltration.oddSpan_mul
#print axioms OddFiltration.oddSpan_zero

#print axioms OddFiltration.odd_ideal_least
#print axioms OddFiltration.odd_ideal_nilpotent
