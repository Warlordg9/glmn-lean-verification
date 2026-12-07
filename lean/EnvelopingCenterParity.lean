import MatrixPBWTheorem
import QuadraticDefectPropagation

/-! The ordinary center is fixed by the parity automorphism. The sum of
the odd diagonal matrix units detects the parity of every PBW monomial
by the parity of its integral adjoint eigenvalue. -/

namespace EnvelopingCenterParity

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration
open EnvelopingParity (parityAutomorphism parity_add parity_mul parity_coeff)
open QuantumDefect (bracket signed)
open SuperTensorTrace (summation)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}

abbrev U (K : Type) [Field K] (m n : Nat) := Enveloping K m n
private abbrev I (m n : Nat) := Fin (m+n)
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev E (i j : I m n) : U K m n := CanonicalTensor.envelopingUnits K i j
private abbrev c (x : K) : U K m n := coeff x
private abbrev W (w : List (Root m n)) : U K m n := EnvelopingDifferentials.wordValue w

/-- The diagonal element with zeros on the even part and ones on the odd part. -/
def oddDiagonal : U K m n :=
  summation (List.finRange (m+n)) fun d => if p d then E d d else 0

def rootWeight (a : Root m n) : Int :=
  (if p a.1 then 1 else 0) - (if p a.2 then 1 else 0)

def wordWeight : List (Root m n) → Int
  | [] => 0
  | a :: w => rootWeight a + wordWeight w

private theorem rootWeightParity (a : Root m n) : ∃ k : Int,
    rootWeight a = 2*k + (if rootParity a then 1 else 0) := by
  obtain ⟨i,j⟩ := a
  change ∃ k : Int, (if p i then 1 else 0) - (if p j then 1 else 0) =
    2*k + (if xor (p i) (p j) then 1 else 0)
  cases hi : p i <;> cases hj : p j <;> simp only [Bool.xor,↓reduceIte,Bool.false_eq_true]
  · exact ⟨0, by decide⟩
  · exact ⟨-1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

private theorem wordWeightParity (w : List (Root m n)) : ∃ k : Int,
    wordWeight w = 2*k + (if EnvelopingDifferentials.wordParity w then 1 else 0) := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons a w ih =>
    obtain ⟨k,hk⟩ := rootWeightParity a
    obtain ⟨l,hl⟩ := ih
    change ∃ r : Int, rootWeight a + wordWeight w =
      2*r + (if xor (rootParity a) (EnvelopingDifferentials.wordParity w) then 1 else 0)
    cases ha : rootParity a <;> cases hw : EnvelopingDifferentials.wordParity w <;>
      simp [ha,hw,Bool.xor] at hk hl ⊢
    · exact ⟨k+l, by omega⟩
    · exact ⟨k+l, by omega⟩
    · exact ⟨k+l, by omega⟩
    · exact ⟨k+l+1, by omega⟩

attribute [local instance] Semiring.natCast Ring.intCast

private theorem sumZero (ls : List (I m n)) : summation ls (fun _ => (0 : U K m n))=0 := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    change 0+summation ls (fun _ => (0 : U K m n))=0
    rw [ih, AddCommMonoid.zero_add]

private theorem sumPoint (ls : List (I m n)) (i : I m n) (x : U K m n)
    (unique : ls.Nodup) (inList : i ∈ ls) :
    summation ls (fun j => if j=i then x else 0)=x := by
  induction ls with
  | nil => simp at inList
  | cons j ls ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp unique
    by_cases h : j=i
    · subst j
      have hz : summation ls (fun j => if j=i then x else 0)=0 := by
        unfold summation
        rw [List.map_congr_left (g := fun _ => 0)]
        · exact sumZero _
        · intro j hj
          have ne : j ≠ i := fun e => hn (e ▸ hj)
          simp only [ne,ite_false]
      change (if i=i then x else 0)+summation ls (fun j => if j=i then x else 0)=x
      simp only [ite_true,hz,Semiring.add_zero]
    · have htail : i ∈ ls := by simpa [List.mem_cons,Ne.symm h] using inList
      change (if j=i then x else 0)+summation ls (fun j => if j=i then x else 0)=x
      simp only [h,ite_false,AddCommMonoid.zero_add,ih hu htail]

private theorem sumSub (ls : List (I m n)) (f g : I m n → U K m n) :
    summation ls (fun d => f d-g d)=summation ls f-summation ls g := by
  induction ls with
  | nil => exact (AddCommGroup.sub_self 0).symm
  | cons d ls ih =>
    change (f d-g d)+summation ls (fun d => f d-g d) =
      (f d+summation ls f)-(g d+summation ls g)
    rw [ih]
    grind

private theorem bracket_sum (ls : List (I m n)) (f : I m n → U K m n) (x : U K m n) :
    bracket (summation ls f) x=summation ls (fun d => bracket (f d) x) := by
  induction ls with
  | nil =>
    change bracket (0 : U K m n) x=0
    simp [bracket,Semiring.zero_mul,Semiring.mul_zero,AddCommGroup.sub_self]
  | cons d ls ih =>
    change bracket (f d+summation ls f) x=bracket (f d) x+summation ls (fun d => bracket (f d) x)
    rw [← ih]
    unfold bracket
    rw [Semiring.left_distrib,Semiring.right_distrib]
    grind

private theorem generator_delta (d i j : I m n) :
    bracket (E (K := K) d d) (E i j) =
      (if d=i then E i j else 0)-(if d=j then E i j else 0) := by
  have eq := CanonicalTensor.enveloping_matrix_unit_relations (K := K) (m := m) (n := n) d d i j
  simp only [Bool.xor_self,Bool.false_and,QuantumDefect.signed,Bool.false_eq_true,↓reduceIte] at eq
  change E d d*E i j-E i j*E d d=_
  rw [eq]
  by_cases hi : d=i <;> by_cases hj : d=j
  · subst d
    subst j
    simp
  · subst d
    simp [hj,Ne.symm hj]
  · subst d
    simp [hi]
  · simp [hi,hj,Ne.symm hj]

private theorem weighted_term (d i j : I m n) :
    bracket (if p d then E (K := K) d d else 0) (E i j) =
      (if d=i then c (if p i then 1 else 0)*E i j else 0) -
      (if d=j then c (if p j then 1 else 0)*E i j else 0) := by
  by_cases hi : d=i <;> by_cases hj : d=j
  · subst d
    subst j
    by_cases hp : p i <;> simp [hp,bracket,Semiring.zero_mul,Semiring.mul_zero,AddCommGroup.sub_self]
  · subst d
    by_cases hp : p i
    · simp [hp,hj,generator_delta,Semiring.one_mul]
    · simp [hp,hj,bracket,Semiring.zero_mul,Semiring.mul_zero]
  · subst d
    by_cases hp : p j
    · simp [hp,hi,generator_delta,Semiring.one_mul]
    · simp [hp,hi,bracket,Semiring.zero_mul,Semiring.mul_zero]
  · by_cases hp : p d
    · simp [hp,hi,hj,generator_delta]
    · simp [hp,hi,hj,bracket,Semiring.zero_mul,Semiring.mul_zero]

private theorem coeff_sub (x y : K) : c (m := m) (n := n) (x-y)=c x-c y := by
  simp only [AddCommGroup.sub_eq_add_neg,TensorPresentation.coeff_add,TensorPresentation.coeff_neg]

theorem oddDiagonal_generator (a : Root m n) :
    bracket (oddDiagonal : U K m n) (E a.1 a.2)=c (rootWeight a : K)*E a.1 a.2 := by
  obtain ⟨i,j⟩ := a
  rw [oddDiagonal,bracket_sum]
  have rewrite : (fun d => bracket (if p d then E (K := K) d d else 0) (E i j)) =
      (fun d => (if d=i then c (if p i then 1 else 0)*E i j else 0)-
        (if d=j then c (if p j then 1 else 0)*E i j else 0)) := funext fun d => weighted_term d i j
  rw [rewrite,sumSub,sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange i),
    sumPoint _ _ _ (List.nodup_finRange _) (List.mem_finRange j)]
  have castFlag (b : Bool) : (((if b then 1 else 0) : Int) : K) = (if b then 1 else 0) := by
    cases b <;> simp [Ring.intCast_zero,Ring.intCast_one]
  rw [rootWeight,Ring.intCast_sub,castFlag,castFlag,coeff_sub]
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]

private theorem bracket_product {R : Type} [Ring R] (h x y : R) :
    bracket h (x*y)=bracket h x*y+x*bracket h y := by
  unfold bracket
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind

theorem oddDiagonal_word (w : List (Root m n)) :
    bracket (oddDiagonal : U K m n) (W w)=c (wordWeight w : K)*W w := by
  induction w with
  | nil =>
    change bracket (oddDiagonal : U K m n) 1=c ((0 : Int) : K)*1
    simp [bracket,Ring.intCast_zero,Semiring.mul_one,Semiring.one_mul,AddCommGroup.sub_self]
  | cons a w ih =>
    change bracket (oddDiagonal : U K m n) (E a.1 a.2*W w)=
      c ((rootWeight a+wordWeight w : Int) : K)*(E a.1 a.2*W w)
    rw [bracket_product,oddDiagonal_generator a,ih,Ring.intCast_add]
    have hc : c ((rootWeight a : K)+(wordWeight w : K)) =
        c (m := m) (n := n) (rootWeight a : K)+c (wordWeight w : K) := coeff_add _ _ _
    have commute : E a.1 a.2 * c (wordWeight w : K) = c (wordWeight w : K)*E a.1 a.2 :=
      (coeff_central _ _ _).symm
    rw [hc,Semiring.right_distrib,← Semiring.mul_assoc (E a.1 a.2) (c _),commute]
    simp only [Semiring.mul_assoc]


private theorem bracket_add_right {R : Type} [Ring R] (h x y : R) :
    bracket h (x+y)=bracket h x+bracket h y := by
  unfold bracket
  simp only [Semiring.left_distrib,Semiring.right_distrib]
  grind

private theorem bracket_coeff (h x : U K m n) (a : K) :
    bracket h (c a*x)=c a*bracket h x := by
  unfold bracket
  have hc : h*c a=c a*h := (coeff_central _ _ _).symm
  rw [← Semiring.mul_assoc h (c a),hc]
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,Semiring.mul_assoc]

private def weightedTerms (xs : List (K × RootWord m n)) : List (K × RootWord m n) :=
  xs.map fun t => (t.1*(wordWeight t.2.val : K),t.2)

private theorem oddDiagonal_combination (xs : List (K × RootWord m n)) :
    bracket (oddDiagonal : U K m n) (combination true xs)=combination true (weightedTerms xs) := by
  induction xs with
  | nil =>
    change bracket (oddDiagonal : U K m n) 0=0
    simp only [bracket,Semiring.zero_mul,Semiring.mul_zero,AddCommGroup.sub_self]
  | cons x xs ih =>
    change bracket (oddDiagonal : U K m n) (c x.1*W x.2.val+combination true xs)=
      c (x.1*(wordWeight x.2.val : K))*W x.2.val+combination true (weightedTerms xs)
    rw [bracket_add_right,bracket_coeff,oddDiagonal_word,ih,← Semiring.mul_assoc]
    have hc : c (m := m) (n := n) (x.1*(wordWeight x.2.val : K))=c x.1*c (wordWeight x.2.val : K) :=
      coeff_mul _ _ _
    rw [hc]

private theorem combination_even (xs : List (K × RootWord m n))
    (allowed : ∀ t ∈ xs, EnvelopingDifferentials.wordParity t.2.val=false ∨ t.1=0) :
    parityAutomorphism (combination true xs)=combination true xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change parityAutomorphism (c x.1*W x.2.val+combination true xs)=
      c x.1*W x.2.val+combination true xs
    rw [parity_add,parity_mul,parity_coeff,EnvelopingDifferentials.parity_word,
      ih (fun t ht => allowed t (List.mem_cons_of_mem _ ht))]
    rcases allowed x (by simp) with hp | hzero
    · simp [hp,QuantumDefect.signed]
    · simp only [hzero,TensorPresentation.coeff_zero,Semiring.zero_mul]

variable [IsCharP K 0]

/-- The sum of the odd diagonal units already detects evenness. -/
theorem even_of_oddDiagonal_commutator (z : U K m n) (commute : bracket oddDiagonal z=0) :
    parityAutomorphism z=z := by
  obtain ⟨xs,distinct,expansion,_⟩ := MatrixPBWTheorem.ordered_basis true z
  have zero : combination true (weightedTerms xs)=0 := by
    rw [← oddDiagonal_combination,expansion]
    exact commute
  have wt_distinct : ((weightedTerms xs).map Prod.snd).Nodup := by
    simpa only [weightedTerms,List.map_map,Function.comp_def] using distinct
  rw [← expansion]
  apply combination_even
  intro t ht
  cases h : EnvelopingDifferentials.wordParity t.2.val
  · exact Or.inl rfl
  · right
    have mem : (t.1*(wordWeight t.2.val : K),t.2) ∈ weightedTerms xs :=
      List.mem_map.mpr ⟨t,ht,rfl⟩
    have prod_eq : t.1*(wordWeight t.2.val : K)=0 :=
      MatrixPBWTheorem.independent true (weightedTerms xs) wt_distinct zero _ mem
    have nonzero : (wordWeight t.2.val : K)≠0 := by
      intro contra
      have hw : wordWeight t.2.val=0 := by
        have hz := (IsCharP.intCast_eq_zero_iff (α := K) 0 _).1 contra
        change wordWeight t.2.val % 0 = 0 at hz
        simpa only [Int.emod_zero] using hz
      obtain ⟨k,hk⟩ := wordWeightParity t.2.val
      rw [h,ite_eq_left rfl,hw] at hk
      omega
    exact (Field.of_mul_eq_zero prod_eq).resolve_right nonzero


theorem even_of_commuting_diagonal (z : U K m n) (commute : ∀ i : I m n, E i i*z=z*E i i) :
    parityAutomorphism z=z := by
  apply even_of_oddDiagonal_commutator
  rw [oddDiagonal,bracket_sum]
  have zero (i : I m n) : bracket (if p i then E i i else 0) z=0 := by
    split
    · change E i i*z-z*E i i=0
      rw [commute,AddCommGroup.sub_self]
    · change (0 : U K m n)*z-z*0=0
      rw [Semiring.zero_mul,Semiring.mul_zero,AddCommGroup.sub_self]
  unfold summation
  rw [List.map_congr_left (g := fun _ => 0) (fun i _ => zero i)]
  exact sumZero _

/-- Every element of the ordinary center is fixed by the parity automorphism. -/
theorem central_even (z : U K m n) (central : ∀ a : U K m n, z*a=a*z) :
    parityAutomorphism z=z := even_of_commuting_diagonal z (fun _ => (central _).symm)

/-- Concrete quantum commutation for every ordinary central element. -/
theorem all_central_iterates_commute (mu : I m n → K) (simple : Function.Injective mu) (i : I m n)
    (z : U K m n) (central : ∀ a : U K m n, z*a=a*z) (r : Nat) :
    bracket (QuadraticShiftSymbols.T mu i)
      (QuantumDefect.iterate (QuadraticShiftSymbols.directional mu) z r)=0 :=
  QuadraticDefectPropagation.central_iterates_commute mu simple i z (central_even z central) central r

end EnvelopingCenterParity

#print axioms EnvelopingCenterParity.even_of_commuting_diagonal
#print axioms EnvelopingCenterParity.central_even
#print axioms EnvelopingCenterParity.all_central_iterates_commute
