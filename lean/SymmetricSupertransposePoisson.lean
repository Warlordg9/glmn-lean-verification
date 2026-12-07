import SymmetricSupertranspose

/-! The concrete symmetric supertranspose reverses the Lie--Poisson
bracket. The generator calculation extends by graded Leibniz and
the finite PBW expansions. -/
namespace SymmetricSupertranspose

open Lean.Grind TensorPresentation HamiltonianPBWComparison PBWFiltration
open SymmetricSupertranspose
open SymmetricPoissonPencil
open SymmetricPoissonLaws (Homogeneous poisson_super_leibniz poisson_super_skew)
open SymmetricPoissonParity (homogeneous_of_twist twist_homogeneous homogeneous_word homogeneous_generator)
open SymmetricHamiltonian (linearBracket twist)
open PBWSupercommutator (wordParity)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}
local notation "𝒮" => symmetricRelations (K := K) m n
local notation "sg" => PBWSpanning.signed
local notation "p" => MatrixSuperalgebra.coordinateParity (m := m) (n := n)

private theorem sg_add (a : Bool) (x y : S K m n) :
    sg a (x+y) = sg a x+sg a y := by
  cases a <;> simp [PBWSpanning.signed,AddCommGroup.neg_add]

private theorem sg_neg (a : Bool) (x : S K m n) :
    sg a (-x) = -sg a x := by cases a <;> rfl

private theorem sg_zero (a : Bool) : sg a (0 : S K m n) = 0 :=
  SuperTensorTrace.signed_zero a

private theorem theta_zero : theta (0 : S K m n) = 0 := theta_coeff 0

private def unitWhen (condition : Prop) [Decidable condition] (a : Root m n) : S K m n :=
  if condition then sGen a else 0

private theorem linear_formula (a b : Root m n) :
    linearBracket (K := K) a b = unitWhen (a.2=b.1) (a.1,b.2) +
      sg (!(rootParity a && rootParity b)) (unitWhen (b.2=a.1) (b.1,a.2)) := by
  have term (condition : Prop) [Decidable condition] (c : Root m n) :
      mk (S := 𝒮) (if condition then .generator c else .scalar (0 : K)) = unitWhen condition c := by
    by_cases h : condition <;> simp only [h,unitWhen,ite_true,ite_false] <;> rfl
  have sign (d : Bool) (e : Expr K (Root m n)) :
      mk (S := 𝒮) (TensorPresentation.signed d e) = sg d (mk e) := by cases d <;> rfl
  change mk (S := 𝒮) (bracketOfUnits m n a b) = _
  unfold bracketOfUnits
  rw [mk_add,sign,term,term]

/-- The antibracket identity on linear generators before allowing
arbitrary polynomial degrees. -/
theorem theta_linearBracket (a b : Root m n) :
    theta (linearBracket (K := K) a b) =
      -(sg (exponent a) (sg (exponent b) (linearBracket (transpose a) (transpose b)))) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  rw [linear_formula (i,j) (k,l),linear_formula (transpose (i,j)) (transpose (k,l)),
    theta_add,theta_sign,sg_add,sg_add,AddCommGroup.neg_add]
  simp only [transpose,unitWhen]
  by_cases first : j=k
  · subst k
    by_cases second : l=i
    · subst l
      simp only [ite_true,theta_gen]
      unfold exponent rootParity transpose
      generalize p i = a
      generalize p j = b
      cases a <;> cases b <;>
        simp [PBWSpanning.signed, AddCommGroup.neg_neg, AddCommMonoid.add_comm]
    · simp only [ite_true,second,Ne.symm second,ite_false,theta_gen,theta_zero]
      unfold exponent rootParity transpose
      generalize p i = a
      generalize p j = b
      generalize p l = c
      cases a <;> cases b <;> cases c <;>
        simp [PBWSpanning.signed,AddCommGroup.neg_neg,AddCommGroup.neg_zero,
          AddCommMonoid.zero_add,AddCommMonoid.add_zero]
  · by_cases second : l=i
    · subst l
      simp only [ite_true,first,Ne.symm first,ite_false,theta_gen,theta_zero]
      unfold exponent rootParity transpose
      generalize p i = a
      generalize p j = b
      generalize p k = c
      cases a <;> cases b <;> cases c <;>
        simp [PBWSpanning.signed,AddCommGroup.neg_neg,AddCommGroup.neg_zero,
          AddCommMonoid.zero_add,AddCommMonoid.add_zero]
    · simp only [first,Ne.symm first,second,Ne.symm second,ite_false,theta_zero,
        sg_zero,AddCommGroup.neg_zero,AddCommMonoid.add_zero]

variable [IsCharP K 0]

theorem theta_homogeneous (d : Bool) {x : S K m n} (hx : Homogeneous d x) :
    Homogeneous d (theta x) := by
  apply homogeneous_of_twist
  have eq := twist_homogeneous true d hx
  change twist true x = sg d x at eq
  have move := theta_twist true x
  rw [eq,theta_sign] at move
  exact move.symm

private theorem poisson_sg_left (d : Bool) (x y : S K m n) :
    poisson (sg d x) y = sg d (poisson x y) := by
  cases d
  · rfl
  · change poisson (-x) y = -poisson x y
    have help (v : S K m n) : (coeff (-(1 : K)) : S K m n)*v = -v := by
      rw [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul]
    rw [← help x,poisson_scale_left,help]

private theorem poisson_sg_right (d : Bool) (x y : S K m n) :
    poisson x (sg d y) = sg d (poisson x y) := by
  cases d
  · rfl
  · change poisson x (-y) = -poisson x y
    have help (v : S K m n) : (coeff (-(1 : K)) : S K m n)*v = -v := by
      rw [coeff_neg,coeff_one,Ring.neg_mul,Semiring.one_mul]
    rw [← help y,poisson_scale_right,help]

private def Reverses (x y : S K m n) : Prop :=
  theta (poisson x y) = -poisson (theta x) (theta y)

private theorem generator_pair_reverses (a b : Root m n) :
    Reverses (sGen (K := K) a) (sGen b) := by
  unfold Reverses
  rw [poisson_generators,theta_gen,theta_gen,poisson_sg_left,poisson_sg_right,poisson_generators]
  exact theta_linearBracket a b

private theorem reverses_swap (a b : Bool) {x y : S K m n}
    (hx : Homogeneous a x) (hy : Homogeneous b y) (rev : Reverses x y) :
    Reverses y x := by
  unfold Reverses at rev ⊢
  have skew : poisson y x = sg (!(b && a)) (poisson x y) := poisson_super_skew b a hy hx
  have skewT : poisson (theta y) (theta x) = sg (!(b && a)) (poisson (theta x) (theta y)) :=
    poisson_super_skew b a (theta_homogeneous _ hy) (theta_homogeneous _ hx)
  rw [skew,theta_sign,rev,skewT,sg_neg]

private theorem reverses_mul_right (a b : Bool) {x y z : S K m n}
    (hx : Homogeneous a x) (hy : Homogeneous b y)
    (revY : Reverses x y) (revZ : Reverses x z) : Reverses x (y*z) := by
  unfold Reverses at revY revZ ⊢
  have leibniz : poisson x (y*z) = poisson x y*z + sg (a && b) (y*poisson x z) :=
    poisson_super_leibniz a b z hx hy
  have leibnizT : poisson (theta x) (theta y*theta z) =
      poisson (theta x) (theta y)*theta z +
        sg (a && b) (theta y*poisson (theta x) (theta z)) :=
    poisson_super_leibniz a b (theta z) (theta_homogeneous _ hx) (theta_homogeneous _ hy)
  rw [leibniz,theta_add,theta_mul,theta_sign,theta_mul,revY,revZ,theta_mul,leibnizT,
    Ring.neg_mul,Ring.mul_neg,sg_neg,AddCommGroup.neg_add]

private theorem generator_word_reverses (a : Root m n) (w : List (Root m n)) :
    Reverses (sGen (K := K) a) (sWord w) := by
  induction w with
  | nil =>
    change theta (poisson (sGen (K := K) a) (coeff (1 : K))) =
      -poisson (theta (sGen a)) (theta (coeff (1 : K)))
    rw [theta_coeff,poisson_coeff_right,poisson_coeff_right,theta_zero,AddCommGroup.neg_zero]
  | cons b w ih =>
    change Reverses (sGen (K := K) a) (sGen b * sWord w)
    exact reverses_mul_right (rootParity a) (rootParity b) (homogeneous_generator a)
      (homogeneous_generator b) (generator_pair_reverses a b) ih

private theorem words_reverses (w v : List (Root m n)) :
    Reverses (sWord (K := K) w) (sWord v) := by
  induction w with
  | nil =>
    change theta (poisson (coeff (1 : K)) (sWord (K := K) v)) =
      -poisson (theta (coeff (1 : K))) (theta (sWord v))
    rw [theta_coeff,poisson_coeff_left,poisson_coeff_left,theta_zero,AddCommGroup.neg_zero]
  | cons a w ih =>
    have hv : Homogeneous (wordParity v) (sWord (K := K) v) := homogeneous_word v
    have hw : Homogeneous (wordParity w) (sWord (K := K) w) := homogeneous_word w
    have ha : Homogeneous (rootParity a) (sGen (K := K) a) := homogeneous_generator a
    have head := reverses_swap _ _ ha hv (generator_word_reverses a v)
    have tail := reverses_swap _ _ hw hv ih
    have rev := reverses_mul_right _ _ hv ha head tail
    exact reverses_swap _ _ hv (homogeneous_word (a::w)) rev

private theorem reverses_add_left {x y z : S K m n} (h : Reverses x z) (g : Reverses y z) :
    Reverses (x+y) z := by
  unfold Reverses at *
  rw [poisson_add_left,theta_add,h,g,theta_add,poisson_add_left,AddCommGroup.neg_add]

private theorem reverses_add_right {x y z : S K m n} (h : Reverses x y) (g : Reverses x z) :
    Reverses x (y+z) := by
  unfold Reverses at *
  rw [poisson_add_right,theta_add,h,g,theta_add,poisson_add_right,AddCommGroup.neg_add]

private theorem reverses_scale_left (c : K) {x y : S K m n} (h : Reverses x y) :
    Reverses ((coeff c : S K m n)*x) y := by
  unfold Reverses at *
  rw [poisson_scale_left,theta_scalar,h,theta_scalar,poisson_scale_left,Ring.mul_neg]

private theorem reverses_scale_right (c : K) {x y : S K m n} (h : Reverses x y) :
    Reverses x ((coeff c : S K m n)*y) := by
  unfold Reverses at *
  rw [poisson_scale_right,theta_scalar,h,theta_scalar,poisson_scale_right,Ring.mul_neg]

private theorem combination_reverses (xs ys : List (K × RootWord m n)) :
    Reverses (combination false xs) (combination false ys) := by
  induction xs with
  | nil =>
    change theta (poisson (coeff (0 : K)) (combination false ys)) =
      -poisson (theta (coeff (0 : K))) (theta (combination false ys))
    rw [theta_coeff,poisson_coeff_left,poisson_coeff_left,theta_zero,AddCommGroup.neg_zero]
  | cons x xs ih =>
    change Reverses ((coeff x.1 : S K m n)*sWord x.2.val + combination false xs) (combination false ys)
    apply reverses_add_left _ ih
    apply reverses_scale_left
    clear xs ih
    induction ys with
    | nil =>
      change theta (poisson (sWord (K := K) x.2.val) (coeff (0 : K))) =
        -poisson (theta (sWord x.2.val)) (theta (coeff (0 : K)))
      rw [theta_coeff,poisson_coeff_right,poisson_coeff_right,theta_zero,AddCommGroup.neg_zero]
    | cons y ys ih =>
      change Reverses (sWord (K := K) x.2.val) ((coeff y.1 : S K m n)*sWord y.2.val + combination false ys)
      exact reverses_add_right (reverses_scale_right _ (words_reverses x.2.val y.2.val)) ih

/-- Antipoisson identity for arbitrary elements of the symmetric
algebra, proved over every field of characteristic zero. -/
theorem theta_poisson (x y : S K m n) :
    theta (poisson x y) = -poisson (theta x) (theta y) := by
  obtain ⟨xs,_,ex⟩ := PBWBasisCoordinates.finite_combination false x
  obtain ⟨ys,_,ey⟩ := PBWBasisCoordinates.finite_combination false y
  subst x
  subst y
  exact combination_reverses xs ys

end SymmetricSupertranspose

#print axioms SymmetricSupertranspose.theta_linearBracket
#print axioms SymmetricSupertranspose.theta_poisson
