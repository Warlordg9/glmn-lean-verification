import DualNumbers
import SquareZeroDeterminant

/-!
# First variation of the literal determinant

The infinitesimal part of the Leibniz determinant over dual numbers is
the determinant's linear tangent. At an upper triangular matrix it
vanishes on strictly upper triangular variations.
-/
namespace DeterminantDifferential
open Lean.Grind
open DualNumbers (Dual)

variable {R : Type} [CommRing R]

private theorem value_prod (l : List (Dual R)) : l.prod.value = (l.map Dual.value).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.prod_cons, DualNumbers.value_mul, ih, List.map_cons]

private theorem tangent_prod_add {A : Type} (l : List A) (base x y : A → R) :
    (l.map (fun k => (⟨base k, x k + y k⟩ : Dual R))).prod.tangent =
      (l.map (fun k => (⟨base k, x k⟩ : Dual R))).prod.tangent +
      (l.map (fun k => (⟨base k, y k⟩ : Dual R))).prod.tangent := by
  induction l with
  | nil => simp [AddCommMonoid.zero_add]
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, DualNumbers.tangent_mul, value_prod,
      List.map_map, Function.comp_def, ih]
    grind only

private theorem tangent_prod_scale {A : Type} (l : List A) (base x : A → R) (c : R) :
    (l.map (fun k => (⟨base k, c * x k⟩ : Dual R))).prod.tangent =
      c * (l.map (fun k => (⟨base k, x k⟩ : Dual R))).prod.tangent := by
  induction l with
  | nil => simp [Semiring.mul_zero]
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, DualNumbers.tangent_mul, value_prod,
      List.map_map, Function.comp_def, ih]
    grind only

private theorem sign_tangent {n : Nat} (σ : Fin n → Fin n) :
    (SquareZeroDeterminant.sign σ : Dual R).tangent = 0 := by
  unfold SquareZeroDeterminant.sign
  split
  · rfl
  · change -(0 : R) = 0
    exact AddCommGroup.neg_zero

private theorem sign_value {n : Nat} (σ : Fin n → Fin n) :
    (SquareZeroDeterminant.sign σ : Dual R).value = SquareZeroDeterminant.sign σ := by
  unfold SquareZeroDeterminant.sign
  split <;> rfl

private theorem sum_add {A : Type} (l : List A) (f g : A → R) :
    (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [AddCommMonoid.zero_add]
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind only

private theorem sum_scale {A : Type} (l : List A) (f : A → R) (c : R) :
    (l.map fun k => c * f k).sum = c * (l.map f).sum := by
  induction l with
  | nil => exact (Semiring.mul_zero c).symm
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Semiring.left_distrib]

def tangent {n : Nat} (a b : Fin n → Fin n → R) : R :=
  (SquareZeroDeterminant.determinant (fun i j => (⟨a i j, b i j⟩ : Dual R))).tangent

theorem tangent_add {n : Nat} (a x y : Fin n → Fin n → R) :
    tangent a (fun i j => x i j + y i j) = tangent a x + tangent a y := by
  simp only [tangent, SquareZeroDeterminant.determinant, DualNumbers.tangent_list_sum,
    List.map_map, Function.comp_def, DualNumbers.tangent_mul, sign_tangent, sign_value,
    Semiring.zero_mul, AddCommMonoid.add_zero]
  rw [← sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ _
  rw [tangent_prod_add (List.finRange n) (fun i => a i (σ i)) (fun i => x i (σ i))
    (fun i => y i (σ i)), Semiring.left_distrib]

theorem tangent_scale {n : Nat} (a x : Fin n → Fin n → R) (c : R) :
    tangent a (fun i j => c * x i j) = c * tangent a x := by
  simp only [tangent, SquareZeroDeterminant.determinant, DualNumbers.tangent_list_sum,
    List.map_map, Function.comp_def, DualNumbers.tangent_mul, sign_tangent, sign_value,
    Semiring.zero_mul, AddCommMonoid.add_zero]
  rw [← sum_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ _
  rw [tangent_prod_scale (List.finRange n) (fun i => a i (σ i)) (fun i => x i (σ i))]
  grind only

private theorem same_index_sum {n : Nat} {σ : Fin n → Fin n}
    (inj : Function.Injective σ) :
    ((List.finRange n).map fun i => (σ i).val).sum = ((List.finRange n).map Fin.val).sum := by
  have hit := SquareZeroDeterminant.finite_injective_surjective inj
  have unique : ((List.finRange n).map σ).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun ne eq => ne (inj eq))
  have reorder : ((List.finRange n).map σ).Perm (List.finRange n) := by
    apply List.perm_iff_count.2
    intro i
    have mem : i ∈ (List.finRange n).map σ := by
      obtain ⟨j, rfl⟩ := hit i
      exact List.mem_map_of_mem (List.mem_finRange _)
    simp only [List.nodup_iff_count_eq_ite.1 unique,
      List.nodup_iff_count_eq_ite.1 (List.nodup_finRange _),
      mem, List.mem_finRange, ite_true]
  simpa only [List.map_map, Function.comp_def] using (reorder.map Fin.val).sum_nat

private theorem backward_step {n : Nat} {σ : Fin n → Fin n}
    (inj : Function.Injective σ) (different : σ ≠ id) :
    ∃ i, (σ i).val < i.val := by
  apply Classical.byContradiction
  intro no
  have nondecreasing (i : Fin n) : i.val ≤ (σ i).val := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨i, by omega⟩
  have redistribute :
      ((List.finRange n).map fun i => (σ i).val).sum =
        ((List.finRange n).map fun i => i.val + ((σ i).val - i.val)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have h := nondecreasing i
    omega
  have sums {A : Type} (l : List A) (f g : A → Nat) :
      (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons h l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega
  rw [same_index_sum inj, sums] at redistribute
  have zero : ((List.finRange n).map fun i => (σ i).val - i.val).sum = 0 := by omega
  apply different
  funext i
  have vanished := (List.sum_eq_zero_iff_forall_eq_nat.1 zero) _ (List.mem_map_of_mem
    (f := fun i : Fin n => (σ i).val-i.val) (List.mem_finRange i))
  have order := nondecreasing i
  exact Fin.ext (by dsimp; omega)

private theorem prod_vanishes (l : List R) (zero : 0 ∈ l) : l.prod = 0 := by
  induction l with
  | nil => simp at zero
  | cons a l ih =>
    obtain h | ht := List.mem_cons.1 zero
    · rw [← h, List.prod_cons, Semiring.zero_mul]
    · rw [List.prod_cons, ih ht, Semiring.mul_zero]

private theorem sum_const_zero {A : Type} (l : List A) :
    (l.map (Function.const A (0 : R))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Function.const, ih, AddCommMonoid.zero_add]

private theorem onesum {A : Type} [DecidableEq A] (l : List A) (a : A) (f : A → R)
    (unique : l.Nodup) (present : a ∈ l)
    (other : ∀ b ∈ l, b ≠ a → f b = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => simp at present
  | cons b l ih =>
    by_cases same : b = a
    · subst b
      have tail : (l.map f).sum = 0 := by
        have zero (u : A) (hu : u ∈ l) : f u = 0 := by
          apply other u (List.mem_cons_of_mem _ hu)
          intro same
          subst u
          exact (List.nodup_cons.1 unique).1 hu
        rw [List.map_congr_left (g := Function.const _ 0) (fun u hu => zero u hu)]
        exact sum_const_zero l
      simp only [List.map_cons, List.sum_cons, tail, AddCommMonoid.add_zero]
    · have htail : a ∈ l := by simpa [List.mem_cons, Ne.symm same] using present
      rw [List.map_cons, List.sum_cons, other b (by simp) same,
        ih (List.nodup_cons.1 unique).2 htail (fun u hu neq => other u (by simp [hu]) neq),
        AddCommMonoid.zero_add]

/-- In the actual Leibniz determinant, an upper triangular matrix
has determinant equal to the product of its diagonal entries. -/
theorem upper_triangular_determinant {n : Nat} (a : Fin n → Fin n → R)
    (upper : ∀ i j, j.val < i.val → a i j = 0) :
    SquareZeroDeterminant.determinant a = ((List.finRange n).map fun i => a i i).prod := by
  classical
  let term (σ : Fin n → Fin n) :=
    (SquareZeroDeterminant.sign σ : R) * ((List.finRange n).map fun i => a i (σ i)).prod
  change ((SquareZeroDeterminant.permutations n).map term).sum = _
  rw [onesum _ id term (SquareZeroDeterminant.nodup_permutations n)
    ((SquareZeroDeterminant.mem_permutations id).2 (by intro i j h; exact h))]
  · simp [term, SquareZeroDeterminant.sign, SquareZeroDeterminant.inversionCount_id,
      Semiring.one_mul]
  · intro σ hσ distinct
    have inj := (SquareZeroDeterminant.mem_permutations σ).1 hσ
    obtain ⟨i, backward⟩ := backward_step inj distinct
    have zero := upper i (σ i) backward
    have present : (0 : R) ∈ (List.finRange n).map (fun i => a i (σ i)) :=
      List.mem_map.2 ⟨i, List.mem_finRange i, zero⟩
    simp [term, prod_vanishes _ present, Semiring.mul_zero]

private theorem tangent_of_constant_prod {A : Type} (l : List A) (values : A → R) :
    (l.map (fun i => (⟨values i, 0⟩ : Dual R))).prod.tangent = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, DualNumbers.tangent_mul, ih, Semiring.mul_zero,
      Semiring.zero_mul, AddCommMonoid.zero_add]

/-- The first variation along any strictly upper triangular direction
vanishes at an upper triangular matrix. -/
theorem tangent_strict_upper_zero {n : Nat} (a b : Fin n → Fin n → R)
    (upper : ∀ i j, j.val < i.val → a i j = 0)
    (strict : ∀ i j, j.val ≤ i.val → b i j = 0) : tangent a b = 0 := by
  unfold tangent
  rw [upper_triangular_determinant
      (fun i j => (⟨a i j, b i j⟩ : Dual R)) (by
    intro i j h
    rw [upper i j h, strict i j (Nat.le_of_lt h)]
    rfl)]
  have term :
      ((List.finRange n).map fun i => (⟨a i i, b i i⟩ : Dual R)) =
        ((List.finRange n).map fun i => (⟨a i i, 0⟩ : Dual R)) := by
    apply List.map_congr_left
    intro i _
    rw [strict i i (Nat.le_refl _)]
  rw [term]
  exact tangent_of_constant_prod _ _

end DeterminantDifferential

#print axioms DeterminantDifferential.tangent_add
#print axioms DeterminantDifferential.tangent_scale
#print axioms DeterminantDifferential.upper_triangular_determinant
#print axioms DeterminantDifferential.tangent_strict_upper_zero
