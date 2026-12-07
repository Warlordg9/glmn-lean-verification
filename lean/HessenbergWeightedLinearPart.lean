import HessenbergWeightedRestriction
import FilteredLiftCoefficients
import SymmetricCoordinateDetection

/-!
The weight-d part of an ordinary Hessenberg restriction decomposes into
linear coordinates of weight d and products of coordinates of smaller
weights. Differentiation at zero recovers the linear coefficients.
-/
namespace HessenbergWeightedLinearPart

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open HessenbergWeightedRestriction SymmetricOffDiagonal
open MatrixTraceAtPoint SymmetricCoordinateDetection
open SymmetricTranslation (evenOffset)
open PBWBasisCoordinates

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

omit [IsCharP K 0] in
inductive Higher (d : Nat) : S K m n → Prop where
  | zero : Higher d 0
  | term (c : K) (w : RootList m n) (keep : ∀ a ∈ w, retained a = true)
      (exact' : wordWeight w = d) (length : 2 ≤ w.length) :
      Higher d ((coeff c : S K m n) * sWord w)
  | add {x y : S K m n} : Higher d x → Higher d y → Higher d (x + y)

omit [IsCharP K 0] in
def linearEval (xs : List (K × Root m n)) : S K m n :=
  FilteredFreeness.evaluate false sGen xs

omit [IsCharP K 0] in
theorem decomposition {d : Nat} (positive : 0 < d) {x : S K m n} (h : Weighted d x) :
    ∃ (xs : List (K × Root m n)) (y : S K m n),
      (∀ t ∈ xs, retained t.2 = true ∧ weight t.2 = d) ∧ Higher d y ∧
        x = linearEval xs + y := by
  induction h with
  | zero =>
    exact ⟨[], 0, by simp, .zero, (AddCommMonoid.zero_add _).symm⟩
  | term c w keep exact' =>
    cases w with
    | nil =>
      change 0 = d at exact'
      omega
    | cons a w =>
      cases w with
      | nil =>
        have one : sWord (K := K) ([] : RootList m n) = 1 := rfl
        have wt : weight a = d := by simpa [wordWeight] using exact'
        refine ⟨[(c,a)], 0, ?_, .zero, ?_⟩
        · intro t ht
          have eq := List.mem_singleton.mp ht
          subst t
          exact ⟨keep a (by simp), wt⟩
        · rw [sWord_cons, one, Semiring.mul_one]
          change _ = (_ + 0) + 0
          simp only [AddCommMonoid.add_zero]
      | cons b w =>
        exact ⟨[], (coeff c : S K m n) * sWord (a :: b :: w), by simp,
          .term c _ keep exact' (by simp), (AddCommMonoid.zero_add _).symm⟩
  | add xh yh ihx ihy =>
    obtain ⟨xs, xr, xkeep, hx, ex⟩ := ihx
    obtain ⟨ys, yr, ykeep, hy, ey⟩ := ihy
    refine ⟨xs ++ ys, xr + yr, ?_, .add hx hy, ?_⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (xkeep t) (ykeep t)
    · rw [ex, ey]
      have app : linearEval (xs ++ ys) = linearEval xs + linearEval ys :=
        FilteredFreeness.evaluate_append false sGen xs ys
      rw [app]
      grind

private theorem letter_le_total (w : RootList m n) (a : Root m n) (mem : a ∈ w) :
    weight a ≤ wordWeight w := by
  induction w with
  | nil => simp at mem
  | cons b w ih =>
    change weight a ≤ weight b + wordWeight w
    rcases List.mem_cons.mp mem with e | e
    · subst b; omega
    · have h := ih e; omega

private theorem positive_of_nonempty (w : RootList m n) (nonempty : w ≠ []) :
    0 < wordWeight w := by
  cases w with
  | nil => exact False.elim (nonempty rfl)
  | cons a w =>
    change 0 < weight a + wordWeight w
    have := weight_pos a
    omega

theorem letter_lt_total (w : RootList m n) (length : 2 ≤ w.length)
    (a : Root m n) (mem : a ∈ w) : weight a < wordWeight w := by
  cases w with
  | nil => simp at length
  | cons b w =>
    change weight a < weight b + wordWeight w
    obtain h | h := List.mem_cons.mp mem
    · subst b
      have ne : w ≠ [] := by intro e; subst w; simp at length
      have := positive_of_nonempty w ne
      omega
    · have := letter_le_total w a h
      have := weight_pos b
      omega

def probe (a : Root m n) (x : S K m n) : K :=
  point (fun _ => 0) (derivative a x)

omit [IsCharP K 0] in
theorem probe_add (a : Root m n) (x y : S K m n) :
    probe a (x+y) = probe a x + probe a y := by
  simp only [probe, derivative_add, point_add]

omit [IsCharP K 0] in
theorem probe_scale (a : Root m n) (c : K) (x : S K m n) :
    probe a ((coeff c : S K m n)*x) = c*probe a x := by
  simp only [probe, derivative_scale, point_mul, point_coeff]

omit [IsCharP K 0] in
theorem probe_zero (a : Root m n) : probe a (0 : S K m n) = 0 := by
  have zero : (coeff (0 : K) : S K m n) = 0 := coeff_zero _
  calc
    probe a (0 : S K m n) = probe a (coeff (0 : K)) := congrArg (probe a) zero.symm
    _ = 0 := by rw [probe, derivative_coeff]; exact point_coeff _ (0 : K)

omit [IsCharP K 0] in
theorem probe_gen (a b : Root m n) (even : rootParity a = false) :
    probe a (sGen (K := K) b) = if b=a then 1 else 0 := by
  simp only [probe, derivative_gen _ _ even, point_coeff]

omit [IsCharP K 0] in
private theorem point_gen_zero (a : Root m n) :
    point (fun _ => 0) (sGen (K := K) a) = 0 := by
  rw [point_gen]
  cases h : rootParity a <;> simp [evenOffset,h]

omit [IsCharP K 0] in
private theorem point_nonempty_word (a : Root m n) (w : RootList m n) :
    point (fun _ => 0) (sWord (K := K) (a::w)) = 0 := by
  rw [sWord_cons, point_mul, point_gen_zero, Semiring.zero_mul]

omit [IsCharP K 0] in
theorem probe_word_of_long (a : Root m n) (w : RootList m n) (long : 2 ≤ w.length) :
    probe a (sWord (K := K) w) = 0 := by
  cases w with
  | nil => simp at long
  | cons b w =>
    cases w with
    | nil => simp at long
    | cons c w =>
      rw [probe, sWord_cons b, derivative_mul, point_add, point_mul, point_mul,
        point_nonempty_word, point_gen_zero, Semiring.mul_zero, Semiring.zero_mul,
        AddCommMonoid.zero_add]

omit [IsCharP K 0] in
theorem probe_higher (a : Root m n) {d : Nat} {x : S K m n} (higher : Higher d x) :
    probe a x = 0 := by
  induction higher with
  | zero => exact probe_zero a
  | term c w _ _ long => rw [probe_scale, probe_word_of_long a w long, Semiring.mul_zero]
  | add _ _ h₁ h₂ => rw [probe_add, h₁, h₂, AddCommMonoid.zero_add]

omit [IsCharP K 0] in
theorem probe_linearEval (a : Root m n) (even : rootParity a = false)
    (xs : List (K × Root m n)) :
    probe a (linearEval xs) = sumAt xs a := by
  induction xs with
  | nil => exact probe_zero a
  | cons t xs ih =>
    change probe a (((coeff t.1 : S K m n)*sGen t.2 : S K m n) + linearEval xs) = _
    rw [probe_add, probe_scale, probe_gen _ _ even, ih, sumAt_cons]
    by_cases h : t.2=a
    · rw [ite_eq_left h, ite_eq_left h, Semiring.mul_one]
    · rw [ite_eq_right h, ite_eq_right h, Semiring.mul_zero]

omit [IsCharP K 0] in
/-- Every retained coefficient of weight d is the directional derivative at zero.
    The entire nonlinear part has zero directional derivative at zero. -/
theorem decomposition_with_coefficients {d : Nat} (positive : 0 < d)
    {x : S K m n} (h : Weighted d x) :
    ∃ (xs : List (K × Root m n)) (y : S K m n),
      (∀ t ∈ xs, retained t.2 = true ∧ weight t.2 = d) ∧ Higher d y ∧
        x = linearEval xs + y ∧
        ∀ a, rootParity a = false → probe a x = sumAt xs a := by
  obtain ⟨xs,y,keep,higher,eq⟩ := decomposition positive h
  refine ⟨xs,y,keep,higher,eq,?_⟩
  intro a even
  rw [eq,probe_add,probe_higher a higher,probe_linearEval a even,AddCommMonoid.add_zero]


omit [IsCharP K 0] in
private theorem linearEval_eq_zero_of_entries (xs : List (K × Root m n))
    (zeros : ∀ t ∈ xs, t.1 = 0) : linearEval xs = 0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change ((coeff t.1 : S K m n) * sGen t.2 : S K m n) + linearEval xs = 0
    rw [zeros t (by simp), coeff_zero, Semiring.zero_mul, AddCommMonoid.zero_add]
    exact ih fun u hu => zeros u (by simp [hu])

omit [IsCharP K 0] in
theorem linearEval_eq_zero {xs : List (K × Root m n)} (vanish : ∀ a, sumAt xs a = 0) :
    linearEval xs = 0 := by
  let ys := collect xs
  have eq : linearEval ys = linearEval xs :=
    FilteredLiftCoefficients.evaluate_collect false sGen xs
  rw [← eq]
  apply linearEval_eq_zero_of_entries
  intro t mem
  exact (sumAt_distinct_entry ys t (collect_distinct xs) mem).symm.trans
    ((sumAt_collect xs t.2).trans (vanish t.2))

omit [IsCharP K 0] in
private theorem linearEval_neg (xs : List (K × Root m n)) :
    linearEval (xs.map (fun t => (-t.1,t.2))) = -linearEval xs := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons t xs ih =>
    change ((coeff (-t.1) : S K m n) * sGen t.2 : S K m n) +
      linearEval (xs.map (fun t => (-t.1,t.2))) =
        -(((coeff t.1 : S K m n) * sGen t.2 : S K m n) + linearEval xs)
    rw [ih, AddCommGroup.neg_add, coeff_neg, Ring.neg_mul]

omit [IsCharP K 0] in
theorem linearEval_eq_of_sumAt {xs ys : List (K × Root m n)}
    (same : ∀ a, sumAt xs a = sumAt ys a) : linearEval xs = linearEval ys := by
  have hz : linearEval (xs ++ ys.map (fun t => (-t.1,t.2))) = 0 := by
    apply linearEval_eq_zero
    intro a
    rw [sumAt_append, sumAt_neg, same a, AddCommGroup.add_neg_cancel]
  have e := FilteredFreeness.evaluate_append false (sGen (K := K)) xs
    (ys.map (fun t => (-t.1,t.2)))
  change linearEval (xs ++ ys.map (fun t => (-t.1,t.2))) =
    linearEval xs + linearEval (ys.map (fun t => (-t.1,t.2))) at e
  rw [hz,linearEval_neg] at e
  grind

omit [IsCharP K 0] in
theorem higher_remainder {d : Nat} (positive : 0 < d) {x : S K m n} (weighted : Weighted d x)
    (ys : List (K × Root m n)) (eligible : ∀ t ∈ ys, retained t.2 = true ∧ weight t.2 = d)
    (same : ∀ a, retained a = true → weight a = d → probe a x = sumAt ys a) :
    ∃ r : S K m n, Higher d r ∧ x = linearEval ys + r := by
  obtain ⟨xs,r,keep,hr,eq,probeEq⟩ := decomposition_with_coefficients positive weighted
  refine ⟨r, hr, ?_⟩
  have equal : linearEval xs = linearEval ys := by
    apply linearEval_eq_of_sumAt
    intro a
    by_cases valid : retained a = true ∧ weight a = d
    · exact (probeEq a ((retained_iff a).1 valid.1).1).symm.trans (same a valid.1 valid.2)
    · have absent (as : List (K × Root m n))
          (all : ∀ t ∈ as, retained t.2 = true ∧ weight t.2 = d) : a ∉ as.map Prod.snd := by
        intro mem
        obtain ⟨t,ht,eq⟩ := List.mem_map.1 mem
        exact valid (eq ▸ all t ht)
      rw [sumAt_eq_zero_of_absent xs a (absent xs keep),sumAt_eq_zero_of_absent ys a (absent ys eligible)]
  rw [← equal]
  exact eq

omit [IsCharP K 0] in
/-- If the weight-d origin derivatives form a delta at one retained
    coordinate, that coordinate accounts for the complete linear part. -/
theorem higher_remainder_of_delta {d : Nat} (positive : 0 < d) {x : S K m n}
    (weighted : Weighted d x) (a : Root m n) (ret : retained a = true) (wt : weight a = d) (c : K)
    (delta : ∀ b, retained b = true → weight b = d → probe b x = if a=b then c else 0) :
    ∃ r : S K m n, Higher d r ∧ x = ((coeff c : S K m n) * sGen a : S K m n) + r := by
  have eligible (t : K × Root m n) (mem : t ∈ [(c,a)]) : retained t.2 = true ∧ weight t.2 = d := by
    have eq := List.mem_singleton.1 mem
    subst t
    exact ⟨ret,wt⟩
  obtain ⟨r,hr,eq⟩ := higher_remainder positive weighted [(c,a)] eligible (by
    intro b rb wb
    rw [delta b rb wb,sumAt_cons,sumAt_nil,AddCommMonoid.add_zero])
  refine ⟨r,hr,?_⟩
  rw [eq]
  change (((coeff c : S K m n) * sGen a : S K m n) + 0) + r = _
  rw [AddCommMonoid.add_zero]

end HessenbergWeightedLinearPart
