import QuadraticBraidRelations

/-! Pairwise commutativity of the actual quadratic operators, obtained
by grouping the commutator into three terms for each third index. -/
namespace QuadraticShiftCommutativity

open Lean.Grind TensorPresentation
open QuadraticBraidRelations (I U A)
open PBWSupercommutator (bracket)
open SuperTensorTrace (summation)

set_option linter.unusedSimpArgs false

variable {K : Type} [Field K] {m n : Nat}
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev c (a : K) : U K m n := coeff a
private abbrev s (i : I m n) : K := QuantumDefect.signed (p i) 1
private abbrev comm {R : Type} [Ring R] (x y : R) := bracket false false x y

private theorem commAddLeft {R : Type} [Ring R] (x y z : R) :
    comm (x+y) z=comm x z+comm y z := PBWSupercommutator.bracket_add_left false false _ _ _
private theorem commAddRight {R : Type} [Ring R] (x y z : R) :
    comm x (y+z)=comm x y+comm x z := PBWSupercommutator.bracket_add_right false false _ _ _
private theorem commZeroLeft {R : Type} [Ring R] (x : R) :
    comm 0 x=0 := PBWSupercommutator.bracket_zero_left false false _
private theorem commZeroRight {R : Type} [Ring R] (x : R) :
    comm x 0=0 := PBWSupercommutator.bracket_zero_right false false _
private theorem scale {R : Type} [Ring R] (a b x y : R)
    (ha : ∀ z, a*z=z*a) (hb : ∀ z, b*z=z*b) :
    comm (a*x) (b*y)=(a*b)*comm x y := by
  change bracket false false (a*x) (b*y)=(a*b)*bracket false false x y
  rw [PBWSupercommutator.bracket_central_left _ _ _ _ _ ha,
    PBWSupercommutator.bracket_central_right _ _ _ _ _ hb,Semiring.mul_assoc]

private theorem weighted_bracket (a b : K) (x y : U K m n) :
    comm (c a*x) (c b*y)=c (a*b)*comm x y := by
  have ha (z : U K m n) : c a*z=z*c a := coeff_central _ _ _
  have hb (z : U K m n) : c b*z=z*c b := coeff_central _ _ _
  have hc : c (m := m) (n := n) (a*b)=c a*c b := coeff_mul _ _ _
  rw [scale _ _ _ _ ha hb,hc]

section Sums

variable {J R : Type} [Ring R]

private theorem sum_zero (xs : List J) (f : J → R) (h : ∀ j ∈ xs, f j=0) :
    summation xs f=0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    change f j+summation xs f=0
    rw [h _ (by simp),ih (fun l hl => h l (List.mem_cons_of_mem _ hl)),AddCommMonoid.zero_add]

private theorem sum_left (xs : List J) (f : J → R) (x : R) :
    comm (summation xs f) x=summation xs (fun j => comm (f j) x) := by
  induction xs with
  | nil => exact commZeroLeft _
  | cons j xs ih =>
    change comm (f j+summation xs f) x=comm (f j) x+summation xs (fun j => comm (f j) x)
    rw [commAddLeft,ih]

private theorem sum_right (xs : List J) (f : J → R) (x : R) :
    comm x (summation xs f)=summation xs (fun j => comm x (f j)) := by
  induction xs with
  | nil => exact commZeroRight _
  | cons j xs ih =>
    change comm x (f j+summation xs f)=comm x (f j)+summation xs (fun j => comm x (f j))
    rw [commAddRight,ih]

private theorem sum_add (xs : List J) (f g : J → R) :
    summation xs f+summation xs g=summation xs (fun j => f j+g j) := by
  induction xs with
  | nil => exact AddCommMonoid.zero_add _
  | cons j xs ih =>
    change (f j+summation xs f)+(g j+summation xs g)=
      (f j+g j)+summation xs (fun j => f j+g j)
    rw [← ih]
    grind

private theorem sum_mul (xs : List J) (f : J → R) (b : R) :
    b*summation xs f=summation xs (fun j => b*f j) := by
  induction xs with
  | nil => exact Semiring.mul_zero _
  | cons j xs ih =>
    change b*(f j+summation xs f)=b*f j+summation xs (fun j => b*f j)
    rw [Semiring.left_distrib,ih]

private theorem sum_filter (xs : List J) (f : J → R) (keep : J → Bool)
    (h : ∀ j ∈ xs, keep j=false → f j=0) :
    summation xs f=summation (xs.filter keep) f := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have tail := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    cases hj : keep j
    · change f j+summation xs f = summation ((j::xs).filter keep) f
      simp only [List.filter_cons,hj,Bool.false_eq_true,↓reduceIte]
      rw [h j (by simp) hj,AddCommMonoid.zero_add,tail]
    · change f j+summation xs f = summation ((j::xs).filter keep) f
      simp only [List.filter_cons,hj,↓reduceIte]
      change f j+summation xs f=f j+summation (xs.filter keep) f
      rw [tail]

variable [DecidableEq J]

private theorem sum_extract (xs : List J) (f : J → R) (i : J)
    (uniq : xs.Nodup) (mem : i ∈ xs) :
    summation xs f=f i+summation (xs.filter (fun j => decide (j≠i))) f := by
  induction xs with
  | nil => simp at mem
  | cons j xs ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp uniq
    by_cases h : j=i
    · subst j
      change f i+summation xs f=f i+summation ((i::xs).filter (fun j => decide (j≠i))) f
      simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
      rw [← sum_filter xs f _ (by
        intro j hj keep
        have ne : j≠i := fun h => absent (h ▸ hj)
        simp [ne] at keep)]
    · have htail : i ∈ xs := by simpa [List.mem_cons,Ne.symm h] using mem
      change f j+summation xs f=f i+summation ((j::xs).filter (fun j => decide (j≠i))) f
      have hb : decide (j≠i)=true := decide_eq_true h
      simp only [List.filter_cons,hb,↓reduceIte]
      change f j+summation xs f=f i+(f j+summation (xs.filter (fun j => decide (j≠i))) f)
      rw [ih uniq htail]
      grind

private theorem sum_diagonal (xs : List J) (f g : J → R) (uniq : xs.Nodup)
    (vanish : ∀ k ∈ xs, ∀ l ∈ xs, k≠l → comm (f k) (g l)=0) :
    comm (summation xs f) (summation xs g)=summation xs (fun k => comm (f k) (g k)) := by
  rw [sum_left]
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  change comm (f k) (summation xs g)=comm (f k) (g k)
  rw [sum_right,sum_extract xs _ k uniq hk]
  have z : summation (xs.filter (fun j => decide (j≠k))) (fun j => comm (f k) (g j))=0 := by
    apply sum_zero
    intro l hl
    have facts : l ∈ xs ∧ l≠k := by simpa only [List.mem_filter,decide_eq_true_eq] using hl
    exact vanish k hk l facts.1 facts.2.symm
  rw [z,Semiring.add_zero]

end Sums

private def weight (mu : I m n → K) (i j : I m n) : K := (mu i-mu j)⁻¹
private def summand (mu : I m n → K) (i j : I m n) : U K m n :=
  c (weight mu i j)*A i j
private def row (mu : I m n → K) (i : I m n) : U K m n :=
  summation (List.finRange (m+n)) (summand mu i)

private theorem row_self (mu : I m n → K) (i : I m n) : summand mu i i=0 := by
  unfold summand weight
  rw [AddCommGroup.sub_self,Field.inv_zero]
  have h : c (m := m) (n := n) (0 : K)=0 := rfl
  rw [h,Semiring.zero_mul]

private theorem sum_row_cut (mu : I m n → K) (i j : I m n) :
    row mu i=summand mu i j+summation ((List.finRange (m+n)).filter
      (fun k => decide (k≠i ∧ k≠j))) (summand mu i) := by
  unfold row
  rw [sum_extract _ _ j (List.nodup_finRange _) (List.mem_finRange _)]
  rw [sum_filter _ _ (fun k => decide (k≠i))]
  · rw [List.filter_filter]
    congr 2
  · intro k _ h
    have eq : k=i := by simpa using h
    subst k
    exact row_self mu i

private theorem weight_neg (mu : I m n → K) (i j : I m n) :
    weight mu j i=-weight mu i j := by
  have h : mu j-mu i=-(mu i-mu j) := by grind
  unfold weight
  rw [h,Field.inv_neg]

private theorem scalar_cancel (mu : I m n → K) (simple : Function.Injective mu) (i j k : I m n)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    -(weight mu i j*weight mu j k) - (weight mu i k*weight mu j i) +
      (weight mu i k*weight mu j k)=0 := by
  rw [weight_neg mu i j]
  have nonzero (i j : I m n) (h : i≠j) : mu i-mu j≠0 := by
    intro zero
    exact h (simple (by grind))
  have a := Field.inv_mul_cancel (nonzero i j hij)
  have b := Field.inv_mul_cancel (nonzero i k hik)
  have c := Field.inv_mul_cancel (nonzero j k hjk)
  have e : mu i-mu k=(mu i-mu j)+(mu j-mu k) := by grind
  unfold weight
  grind


private theorem triple_cancel (mu : I m n → K) (simple : Function.Injective mu) (i j k : I m n)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    comm (summand mu i j) (summand mu j k) + comm (summand mu i k) (summand mu j i) +
      comm (summand mu i k) (summand mu j k)=0 := by
  let X : U K m n := comm (A i j) (A i k)
  have first : comm (A i j) (A j k)= -X := by
    have e : X+comm (A i j) (A j k)=0 := QuadraticBraidRelations.triple i j k hij hik hjk
    grind
  have second : comm (A i k) (A j i)= -X := by
    have e : comm (A (K := K) i k) (A j i)=comm (A i k) (A i j) :=
      QuadraticBraidRelations.swap_right i k j i
    have reverse : comm (A (K := K) i k) (A i j)= -X :=
      PBWSupercommutator.bracket_superantisymm false false _ _
    exact e.trans reverse
  have third : comm (A i k) (A j k)=X := QuadraticBraidRelations.triple_second i j k hij hik hjk
  unfold summand
  rw [weighted_bracket,weighted_bracket,weighted_bracket,first,second,third]
  simp only [Ring.mul_neg]
  have e : -c (weight mu i j*weight mu j k)-c (weight mu i k*weight mu j i)+
      c (m := m) (n := n) (weight mu i k*weight mu j k)=0 := by
    have h := scalar_cancel mu simple i j k hij hik hjk
    have q := congrArg (c (m := m) (n := n)) h
    simpa only [AddCommGroup.sub_eq_add_neg,TensorPresentation.coeff_add,
      TensorPresentation.coeff_neg,TensorPresentation.coeff_zero] using q
  have eq {R : Type} [Ring R] (a b c x : R) : -(a*x)+ -(b*x)+c*x=(-a-b+c)*x := by
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
  rw [eq,e,Semiring.zero_mul]

private theorem normalized_rows_commute (mu : I m n → K) (simple : Function.Injective mu)
    (i j : I m n) : comm (row mu i) (row mu j)=0 := by
  by_cases hij : i=j
  · subst j
    exact AddCommGroup.sub_self _
  · let rest := (List.finRange (m+n)).filter (fun k => decide (k≠i ∧ k≠j))
    have R : row mu j=summand mu j i+summation rest (summand mu j) := by
      have h := sum_row_cut mu j i
      simpa only [and_comm,rest] using h
    have L : row mu i=summand mu i j+summation rest (summand mu i) := sum_row_cut mu i j
    have mem (k : I m n) (hk : k ∈ rest) : k≠i ∧ k≠j := by
      have h := (List.mem_filter.mp hk).2
      exact of_decide_eq_true h
    have uniq : rest.Nodup := (List.nodup_finRange _).filter _
    have disj : ∀ k ∈ rest, ∀ l ∈ rest, k≠l → comm (summand mu i k) (summand mu j l)=0 := by
      intro k hk l hl hkl
      have e : comm (A (K := K) i k) (A j l)=0 :=
        QuadraticBraidRelations.disjoint i k j l hij (mem l hl).1.symm (mem k hk).2 hkl
      unfold summand
      rw [weighted_bracket,e,Semiring.mul_zero]
    have opp : comm (summand mu i j) (summand mu j i)=0 := by
      have e : comm (A (K := K) i j) (A j i)=0 := QuadraticBraidRelations.opposite i j
      unfold summand
      rw [weighted_bracket,e,Semiring.mul_zero]
    rw [L,R,commAddLeft,commAddRight,commAddRight,opp,AddCommMonoid.zero_add,
      sum_left,sum_right,sum_diagonal rest _ _ uniq disj,sum_add,sum_add]
    apply sum_zero
    intro k hk
    have e := triple_cancel mu simple i j k hij (mem k hk).1.symm (mem k hk).2.symm
    simpa only [Semiring.add_assoc] using e

private theorem T_normalized (mu : I m n → K) (i : I m n) :
    QuadraticShiftSymbols.T mu i=c (s i)*row mu i := by
  have f : row mu i=summation (QuadraticShiftSymbols.offDiagonal i) (summand mu i) := by
    unfold row QuadraticShiftSymbols.offDiagonal
    apply sum_filter
    intro j _ hj
    have eq : j=i := by simpa using hj
    subst j
    exact row_self mu i
  rw [f,sum_mul]
  change summation (QuadraticShiftSymbols.offDiagonal i)
    (fun j => c ((s i*s j)/(mu i-mu j))*
      (CanonicalTensor.envelopingUnits K i j*CanonicalTensor.envelopingUnits K j i))=_
  unfold summation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold summand A weight
  have hc (a b : K) : c (m := m) (n := n) (a*b)=c a*c b := coeff_mul _ _ _
  rw [Field.div_eq_mul_inv,hc,hc]
  simp only [Semiring.mul_assoc]
  have move : c (m := m) (n := n) (s j)*c ((mu i-mu j)⁻¹)=
      c ((mu i-mu j)⁻¹)*c (s j) := coeff_central _ _ _
  rw [← Semiring.mul_assoc (c (s j)),move,Semiring.mul_assoc]
  rfl

/-- Every pair of quadratic shifts commutes for an injective diagonal parameter. -/
theorem T_commute (mu : I m n → K) (simple : Function.Injective mu) (i j : I m n) :
    QuantumDefect.bracket (QuadraticShiftSymbols.T mu i) (QuadraticShiftSymbols.T mu j)=0 := by
  change comm (QuadraticShiftSymbols.T mu i) (QuadraticShiftSymbols.T mu j)=0
  rw [T_normalized,T_normalized,weighted_bracket,normalized_rows_commute mu simple,Semiring.mul_zero]

/-- Each quadratic shift commutes with every diagonal generator. -/
theorem T_commutes_cartan (mu : I m n → K) (i j : I m n) :
    QuantumDefect.bracket (QuadraticShiftSymbols.T mu i) (CanonicalTensor.envelopingUnits K j j)=0 := by
  let h : U K m n := CanonicalTensor.envelopingUnits K j j
  change comm (QuadraticShiftSymbols.T mu i) h=0
  rw [T_normalized]
  have hc (z : U K m n) : c (s i)*z=z*c (s i) := coeff_central _ _ _
  change bracket false false (c (s i)*row mu i) h=0
  rw [PBWSupercommutator.bracket_central_left _ _ _ _ _ hc]
  change c (s i)*comm (row mu i) h=0
  have act : comm (row mu i) h=0 := by
    unfold row
    rw [sum_left]
    apply sum_zero
    intro k _
    unfold summand
    have hc₁ (z : U K m n) : c (weight mu i k)*z=z*c (weight mu i k) :=
      coeff_central _ _ _
    change bracket false false (c (weight mu i k)*A i k) h=0
    rw [PBWSupercommutator.bracket_central_left _ _ _ _ _ hc₁]
    have zero : bracket false false (A (K := K) i k) h=0 :=
      QuadraticBraidRelations.cartan i k j
    rw [zero,Semiring.mul_zero]
  rw [act,Semiring.mul_zero]

end QuadraticShiftCommutativity

#print axioms QuadraticShiftCommutativity.T_commute

#print axioms QuadraticShiftCommutativity.T_commutes_cartan
