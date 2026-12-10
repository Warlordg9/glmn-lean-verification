import HessenbergEvenLifting
import OddTruncatedSchurTrace

/-! Products of concrete symbol lifts and the induced criterion for comparison. -/
namespace HessenbergExteriorLift

open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal PBWFiltration
open ShiftCentralizerAssembly QuasiderivativeShiftAlgebra
open SymmetricOddSymbolDescent SymmetricOddTranslation OddFiltration
open SymmetricAffineSliceDetection SymmetricSliceCoordinates
open HessenbergTraceTransverse (upperCut)
open HessenbergBlockPoint (hessenbergPoint)
open SymmetricTranslation (shift shift_add shift_mul shift_coeff)

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

private theorem exact_mul {i j : Nat} {x y : S K m n}
    (hx : ExactOdd i x) (hy : ExactOdd j y) : ExactOdd (i+j) (x*y) := by
  obtain ⟨xs,P,rfl⟩ := hx
  induction xs with
  | nil =>
    change ExactOdd (i+j) ((0 : S K m n)*y)
    rw [Semiring.zero_mul]
    exact exact_zero _
  | cons a xs ih =>
    let A : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change ExactOdd (i+j) (((coeff a.1 : S K m n)*A+V)*y)
    rw [Semiring.right_distrib,Semiring.mul_assoc]
    have first : ExactOdd (i+j) (A*y) := by
      change ExactOdd (i+j) (sWord (K := K) a.2.val*y)
      rw [← P a (by simp)]
      exact exact_word_mul a.2.val hy
    exact exact_add (exact_scale a.1 first) (ih (fun t ht => P t (by simp [ht])))

/-- The first potentially nonzero odd symbol of a product is
the product of those of its factors. This holds in the actual S. -/
theorem oddSymbol_mul_of_oddSpan {i j : Nat} {x y : S K m n}
    (hx : OddSpan i x) (hy : OddSpan j y) :
    oddSymbol (i+j) (x*y) = oddSymbol i x * oddSymbol j y := by
  have high₁ : OddSpan (i+j+1) ((x-oddSymbol i x)*y) := by
    have h := oddSpan_mul (symbol_remainder i hx) hy
    rwa [show i+1+j=i+j+1 by omega] at h
  have high₂ : OddSpan (i+j+1) (oddSymbol i x*(y-oddSymbol j y)) := by
    have h := oddSpan_mul (symbol_in_oddSpan i x) (symbol_remainder j hy)
    rwa [← Nat.add_assoc] at h
  have diff : x*y-(oddSymbol i x * oddSymbol j y) =
      (x-oddSymbol i x)*y + oddSymbol i x*(y-oddSymbol j y) := by
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
      Ring.neg_mul,Ring.mul_neg]
    grind
  have zero := PoissonOddFiltration.oddSymbol_zero_of_next (diff ▸ OddSpan.add high₁ high₂)
  rw [oddSymbol_sub,
    symbol_of_exact _ _ (exact_mul (exact_of_symbol i x) (exact_of_symbol j y)),
    ite_eq_left rfl, AddCommGroup.sub_eq_zero_iff] at zero
  exact zero

/-- The declared odd symbol on the literal affine Hessenberg section. -/
noncomputable def restrictedSymbol (q : Nat) (x : S K m n) : S K m n :=
  affineRestrict upperCut hessenbergPoint (oddSymbol q x)

theorem restrictedSymbol_add (q : Nat) (x y : S K m n) :
    restrictedSymbol q (x+y)=restrictedSymbol q x+restrictedSymbol q y := by
  simp only [restrictedSymbol,affineRestrict,oddSymbol_add,shift_add,cut_add]

theorem restrictedSymbol_mul {i j : Nat} {x y : S K m n}
    (hx : OddSpan i x) (hy : OddSpan j y) :
    restrictedSymbol (i+j) (x*y)=restrictedSymbol i x*restrictedSymbol j y := by
  simp only [restrictedSymbol,affineRestrict,oddSymbol_mul_of_oddSpan hx hy,shift_mul,cut_mul]


private theorem restrictedSymbol_zero (q : Nat) :
    restrictedSymbol q (0 : S K m n) = 0 := by
  rw [restrictedSymbol,affineRestrict,oddSymbol_zero]
  change cut upperCut (shift hessenbergPoint (coeff (0 : K) : S K m n)) = 0
  rw [shift_coeff,cut_coeff,coeff_zero]

private theorem restrictedSymbol_scalar (c : K) :
    restrictedSymbol 0 (coeff c : S K m n) = coeff c := by
  rw [restrictedSymbol,affineRestrict,symbol_of_exact 0 0 (exactCoeff c),ite_eq_left rfl,
    shift_coeff,cut_coeff]

omit [IsCharP K 0] in
private theorem generated_zero (mu : I → K) (d : Nat) : ClassicalGenerated mu d (0 : S K m n) := by
  have h := ClassicalGenerated.mul (.scalar (mu := mu) (0 : K)) (.differentiate (mu := mu) d 0)
  rw [Nat.zero_add] at h
  change ClassicalGenerated mu d ((coeff (0 : K) : S K m n)*classicalIterate mu d 0) at h
  rwa [coeff_zero,Semiring.zero_mul] at h

/-- Bigraded generation on the actual section. The first index is the
original symmetric degree, the second is the odd order. At odd order
zero the coordinates carry their Hessenberg weights, not the ordinary
degrees of the coordinate variables on the slice. -/
inductive GeneratedSymbol (quadratic : Nat → S K m n → Prop) : Nat → Nat → S K m n → Prop
  | zero (d q : Nat) : GeneratedSymbol quadratic d q 0
  | scalar (c : K) : GeneratedSymbol quadratic 0 0 (coeff c)
  | coordinate (a : Root m n) (keep : HessenbergWeightedRestriction.retained a = true) :
      GeneratedSymbol quadratic (HessenbergWeightedRestriction.weight a) 0 (sGen a)
  | quadratic {d : Nat} {s : S K m n} (hs : quadratic d s) : GeneratedSymbol quadratic d 2 s
  | add {d q : Nat} {s t : S K m n} :
      GeneratedSymbol quadratic d q s → GeneratedSymbol quadratic d q t → GeneratedSymbol quadratic d q (s+t)
  | mul {d e q r : Nat} {s t : S K m n} :
      GeneratedSymbol quadratic d q s → GeneratedSymbol quadratic e r t →
      GeneratedSymbol quadratic (d+e) (q+r) (s*t)

/-- Each chosen quadratic symbol has a lift in the intended
shift-of-argument subalgebra, of the indicated total degree. -/
def QuadraticsRealized (mu : I → K) (quadratic : Nat → S K m n → Prop) : Prop :=
  ∀ d s, quadratic d s →
    ∃ y, ClassicalGenerated mu d y ∧ OddSpan 2 y ∧ restrictedSymbol 2 y=s

/-- Any homogeneous expression in slice coordinates and realized
quadratics has a lift of the prescribed degrees. In particular no
parameter-dependent divisions are introduced when lifting products. -/
theorem lift_generated_symbol (mu : I → K) (simple : Function.Injective mu)
    {quadratic : Nat → S K m n → Prop} (realizeQuadratic : QuadraticsRealized mu quadratic)
    {d q : Nat} {s : S K m n} (gen : GeneratedSymbol quadratic d q s) :
    ∃ y, ClassicalGenerated mu d y ∧ OddSpan q y ∧ restrictedSymbol q y=s := by
  induction gen with
  | zero d q => exact ⟨0,generated_zero mu d,.zero,restrictedSymbol_zero q⟩
  | scalar c => exact ⟨coeff c,.scalar c,exhaustive_at_zero _,restrictedSymbol_scalar c⟩
  | coordinate a keep =>
    obtain ⟨y,gy,ey⟩ := HessenbergEvenLifting.coordinate_lift mu simple a keep
    exact ⟨y,gy,exhaustive_at_zero y,ey⟩
  | quadratic hs => exact realizeQuadratic _ _ hs
  | add _ _ is it =>
    obtain ⟨y,gy,oy,ey⟩ := is
    obtain ⟨z,gz,oz,ez⟩ := it
    exact ⟨y+z,.add gy gz,.add oy oz,by rw [restrictedSymbol_add,ey,ez]⟩
  | mul _ _ is it =>
    obtain ⟨y,gy,oy,ey⟩ := is
    obtain ⟨z,gz,oz,ez⟩ := it
    exact ⟨y*z,.mul gy gz,oddSpan_mul oy oz,by rw [restrictedSymbol_mul oy oz,ey,ez]⟩

/-- The outstanding spanning assertion lives solely on restricted
symbols. Quadratics have an independent realization obligation. -/
def KernelSymbolsGenerated (mu : I → K) (quadratic : Nat → S K m n → Prop) : Prop :=
  ∀ d q x, 0<q → q%2=0 → q≤2*m*n → ClassicalKernel mu x →
    SymmetricHomogeneousPieces.Homogeneous d x → OddSpan q x →
    GeneratedSymbol quadratic d q (restrictedSymbol q x)

/-- A positive lift follows from quadratic realization and the
bigraded spanning of restricted kernel symbols. -/
theorem positive_lift_of_generated_symbols (mu : I → K) (simple : Function.Injective mu)
    {quadratic : Nat → S K m n → Prop} (realizeQuadratic : QuadraticsRealized mu quadratic)
    (spanning : KernelSymbolsGenerated mu quadratic) : HessenbergEvenLifting.PositiveHessenbergLift mu := by
  intro d q x pos even bound kernel homogeneous ox
  obtain ⟨y,gy,oy,ey⟩ := lift_generated_symbol mu simple realizeQuadratic
    (spanning d q x pos even bound kernel homogeneous ox)
  exact ⟨y,gy,oy,ey.symm⟩

/-- The complete finite comparison conditional on the two explicit
spectral inputs. The conclusion is the existing Comparison predicate. -/
theorem comparison_of_generated_symbols (mu : I → K) (simple : Function.Injective mu)
    {quadratic : Nat → S K m n → Prop} (realizeQuadratic : QuadraticsRealized mu quadratic)
    (spanning : KernelSymbolsGenerated mu quadratic) : HessenbergEvenLifting.Comparison mu :=
  HessenbergEvenLifting.comparison_of_positive_hessenberg_lift mu simple
    (positive_lift_of_generated_symbols mu simple realizeQuadratic spanning)


open SuperTensorTrace (summation)

private def blockWeight (i : I) : K :=
  if MatrixSuperalgebra.coordinateParity (m := m) (n := n) i then 0 else 1

/-- This combination of the \(G_i\) uses constant weights in each
parity block. Its same-block contributions cancel. -/
noncomputable def mixedQuadratic (mu : I → K) : S K m n :=
  QuadraticMomentSpan.weighted (QuadraticShiftSymbols.G mu) blockWeight

omit [IsCharP K 0] in
private theorem generated_sum (mu : I → K) (d : Nat)
    (indices : List I) (f : I → S K m n) (h : ∀ i ∈ indices, ClassicalGenerated mu d (f i)) :
    ClassicalGenerated mu d (summation indices f) := by
  induction indices with
  | nil => exact generated_zero mu d
  | cons i indices ih =>
    exact .add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem mixedQuadratic_generated (mu : I → K) (simple : Function.Injective mu) :
    ClassicalGenerated (m := m) (n := n) mu 2 (mixedQuadratic (m := m) (n := n) mu) := by
  unfold mixedQuadratic QuadraticMomentSpan.weighted
  apply generated_sum mu 2
  intro i _
  exact ClassicalGenerated.mul (.scalar (blockWeight (m := m) (n := n) i))
    (TraceMomentsAssembly.quadratic_generated mu simple i)

omit [IsCharP K 0] in
private theorem pair_in_two (mu : I → K) (i j : I)
    (cross : MatrixSuperalgebra.coordinateParity (m := m) (n := n) i ≠
      MatrixSuperalgebra.coordinateParity (m := m) (n := n) j) :
    OddSpan 2 (QuadraticMomentPairing.pair (m := m) (n := n) mu i j) := by
  unfold QuadraticMomentPairing.pair
  apply OddSpan.scalar
  have move₁ : rootParity (m := m) (n := n) (i,j) = true := by
    change xor (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i)
      (MatrixSuperalgebra.coordinateParity (m := m) (n := n) j) = true
    cases a : MatrixSuperalgebra.coordinateParity (m := m) (n := n) i <;>
      cases b : MatrixSuperalgebra.coordinateParity (m := m) (n := n) j <;> simp_all
  have move₂ : rootParity (m := m) (n := n) (j,i) = true := by
    change xor (MatrixSuperalgebra.coordinateParity (m := m) (n := n) j)
      (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) = true
    rwa [Bool.xor_comm]
  exact oddSpan_mul (odd_generator_in_ideal _ move₁) (odd_generator_in_ideal _ move₂)

omit [IsCharP K 0] in
private theorem oddSpan_sum (q : Nat) (indices : List I)
    (f : I → S K m n) (h : ∀ i ∈ indices, OddSpan q (f i)) :
    OddSpan q (summation indices f) := by
  induction indices with
  | nil => exact .zero
  | cons i indices ih =>
    exact .add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

/-- The weighted sum is in the positive second odd layer
for every rank. This realization uses no spectral spanning hypothesis. -/
theorem mixedQuadratic_oddSpan (mu : I → K) :
    OddSpan 2 (mixedQuadratic (m := m) (n := n) mu) := by
  let Q : S K m n := mixedQuadratic mu
  have twice : OddSpan 2 (Q+Q) := by
    have pairs := QuadraticMomentPairing.doubled_weighted_G mu (blockWeight (m := m) (n := n))
    change Q+Q = _ at pairs
    rw [pairs]
    apply oddSpan_sum
    intro i _
    apply oddSpan_sum
    intro j _
    by_cases same : MatrixSuperalgebra.coordinateParity (m := m) (n := n) i =
        MatrixSuperalgebra.coordinateParity (m := m) (n := n) j
    · simp [blockWeight,same,AddCommGroup.sub_self,coeff_zero,Semiring.zero_mul]
      exact OddSpan.zero
    · exact OddSpan.scalar _ (pair_in_two mu i j same)
  let t : K := (1 : K)+1
  have nt : t ≠ 0 := by
    have ns := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at ns
    exact fun hz => (by decide : ¬ (2 % 0 = 0)) (ns.1 hz)
  have heq : (coeff t : S K m n)*Q = Q+Q := by
    change (coeff ((1 : K)+1) : S K m n)*Q = _
    rw [coeff_add,coeff_one,Semiring.right_distrib,Semiring.one_mul]
  have result := OddSpan.scalar t⁻¹ twice
  rw [← heq,← Semiring.mul_assoc,← coeff_mul,Field.inv_mul_cancel nt,coeff_one,Semiring.one_mul] at result
  exact result

attribute [local instance] Semiring.npow

/-- The concrete mixed quadratic supplies a lift in every even order
in which its power survives. Both gradings are tracked over the base field. -/
theorem mixedQuadratic_pow (mu : I → K) (simple : Function.Injective mu) (k : Nat) :
    ClassicalGenerated (m := m) (n := n) mu (2*k) (mixedQuadratic (m := m) (n := n) mu ^ k) ∧
    OddSpan (2*k) (mixedQuadratic (m := m) (n := n) mu ^ k) ∧
    restrictedSymbol (2*k) (mixedQuadratic (m := m) (n := n) mu ^ k) =
      restrictedSymbol 2 (mixedQuadratic (m := m) (n := n) mu) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Semiring.pow_zero]
    exact ⟨ ClassicalGenerated.scalar 1,exhaustive_at_zero _,restrictedSymbol_scalar 1⟩
  | succ k ih =>
    rw [Nat.mul_succ,Semiring.pow_succ,Semiring.pow_succ]
    exact ⟨ ClassicalGenerated.mul ih.1 (mixedQuadratic_generated mu simple),
      oddSpan_mul ih.2.1 (mixedQuadratic_oddSpan mu),
      (restrictedSymbol_mul ih.2.1 (mixedQuadratic_oddSpan mu)).trans
        (congrArg (· * restrictedSymbol 2 (mixedQuadratic mu)) ih.2.2)⟩

end HessenbergExteriorLift

#print axioms HessenbergExteriorLift.oddSymbol_mul_of_oddSpan
#print axioms HessenbergExteriorLift.restrictedSymbol_mul
#print axioms HessenbergExteriorLift.lift_generated_symbol
#print axioms HessenbergExteriorLift.positive_lift_of_generated_symbols
#print axioms HessenbergExteriorLift.comparison_of_generated_symbols
#print axioms HessenbergExteriorLift.mixedQuadratic_generated
#print axioms HessenbergExteriorLift.mixedQuadratic_oddSpan
#print axioms HessenbergExteriorLift.mixedQuadratic_pow

namespace HessenbergExteriorLift

open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal
attribute [local instance] Semiring.npow Semiring.natCast

variable {K : Type} [Field K] {m n : Nat}
local notation "A" => S K m n
local notation "c" r:arg => (coeff (r : K) : A)

private theorem commute_pow (x y : A) (comm : x*y=y*x) (r : Nat) :
    x*y^r=y^r*x := by
  induction r with
  | zero => rw [Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one]
  | succ r ih => rw [Semiring.pow_succ,← Semiring.mul_assoc,ih,Semiring.mul_assoc,comm,← Semiring.mul_assoc]

/-- First-order binomial identity for a commuting square-zero element. -/
theorem square_zero_binomial (x y : A) (comm : x*y=y*x) (square : x*x=0) (k : Nat) :
    (x+y)^(k+1) = y^(k+1) + c ((k+1 : Nat) : K)*(x*y^k) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add,Semiring.pow_one,Semiring.pow_zero,Semiring.mul_one,
      Semiring.natCast_one,coeff_one,Semiring.one_mul,AddCommMonoid.add_comm]
  | succ k ih =>
    rw [Semiring.pow_succ (x+y),ih,Semiring.left_distrib,Semiring.right_distrib,
      Semiring.right_distrib]
    have xyx : (x*y^k)*x=0 := by
      rw [Semiring.mul_assoc,← commute_pow x y comm,← Semiring.mul_assoc,square,Semiring.zero_mul]
    have scalar_mul := fun (t : K) (u v : A) =>
      Semiring.mul_assoc (c t) u v
    rw [scalar_mul,scalar_mul,xyx,Semiring.mul_zero,AddCommMonoid.add_zero,
      Semiring.mul_assoc x (y^k) y,← Semiring.pow_succ y k,← commute_pow x y comm,
      ← Semiring.pow_succ y (k+1),Semiring.natCast_succ (α := K) (k+1),coeff_add,coeff_one,
      Semiring.right_distrib,Semiring.one_mul]
    grind

def pairwiseCentral (terms : List A) : Prop := ∀ w ∈ terms, ∀ z : A, w*z=z*w

def squareZero (terms : List A) : Prop := ∀ w ∈ terms, w*w=0

private theorem natFac_succ (k : Nat) :
    c ((PBWDeletion.factorial (k+1) : Nat) : K) =
      c ((k+1 : Nat) : K)*c ((PBWDeletion.factorial k : Nat) : K) := by
  change c (((k+1)*PBWDeletion.factorial k : Nat) : K) = _
  rw [Semiring.natCast_mul,coeff_mul]

/-- Under one square-zero and one centrality condition on each term,
the top nontrivial power of their sum is the factorial times the product. -/
theorem top_power_square_zero (terms : List A)
    (commute : pairwiseCentral terms) (square : squareZero terms) :
    terms.sum ^ terms.length = c ((PBWDeletion.factorial terms.length : Nat) : K) * terms.prod ∧
      terms.sum ^ (terms.length+1) = 0 := by
  induction terms with
  | nil =>
    simp only [List.sum_nil,List.prod_nil,List.length_nil,PBWDeletion.factorial,
      Nat.zero_add,Semiring.pow_zero,Semiring.pow_one,Semiring.natCast_one,coeff_one,Semiring.one_mul,
      and_self]
  | cons w terms ih =>
    obtain ⟨top,nilp⟩ := ih (fun z hz => commute z (by simp [hz]))
      (fun z hz => square z (by simp [hz]))
    have comm : w*terms.sum=terms.sum*w := commute w (by simp) terms.sum
    have ws : w*w=0 := square w (by simp)
    simp only [List.sum_cons,List.prod_cons,List.length_cons]
    constructor
    · rw [square_zero_binomial w terms.sum comm ws terms.length,nilp,AddCommMonoid.zero_add,
        top,← Semiring.mul_assoc w,← coeff_central,Semiring.mul_assoc,
        ← Semiring.mul_assoc (c _),← natFac_succ]
    · rw [square_zero_binomial w terms.sum comm ws (terms.length+1),nilp,Semiring.mul_zero,
        Semiring.mul_zero, AddCommMonoid.add_zero,Semiring.pow_succ,nilp,Semiring.zero_mul]

end HessenbergExteriorLift

#print axioms HessenbergExteriorLift.top_power_square_zero

namespace HessenbergExteriorLift
open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal
open SuperTensorTrace (summation)
open QuadraticMomentPairing (pair pair_reverse G_sum)
attribute [local instance] Semiring.npow Semiring.natCast
variable {K : Type} [Field K] {m n : Nat}
local notation "A" => S K m n
local notation "I" => Fin (m+n)
local notation "c" r:arg => (coeff (r : K) : A)
local notation "par" => MatrixSuperalgebra.coordinateParity (m := m) (n := n)

private abbrev leftIdx (m n : Nat) := (List.finRange m).map (Fin.castAdd n)
private abbrev rightIdx (m n : Nat) := (List.finRange n).map (Fin.natAdd m)

private theorem nodes_eq (m n : Nat) : List.finRange (m+n) = leftIdx m n ++ rightIdx m n := by
  apply List.ext_getElem (by simp)
  intro k hk hk'
  apply Fin.ext
  rw [List.getElem_finRange]
  by_cases left : k<m
  · rw [List.getElem_append_left (by simpa using left),List.getElem_map,List.getElem_finRange]
    rfl
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt left),List.getElem_map,List.getElem_finRange]
    change k = m+(k-(leftIdx m n).length)
    simp only [List.length_map,List.length_finRange]
    omega

private theorem left_even (i : I) (hi : i ∈ leftIdx m n) : par i = false := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  change decide (m ≤ j.val) = false
  exact decide_eq_false (by omega)

private theorem right_odd (i : I) (hi : i ∈ rightIdx m n) : par i = true := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  change decide (m ≤ m+j.val) = true
  exact decide_eq_true (by omega)

private theorem change_sum {B : Type} (ls : List B) (f g : B → A)
    (same : ∀ i ∈ ls, f i=g i) : summation ls f = summation ls g :=
  congrArg List.sum (List.map_congr_left same)

private theorem add_sums {B : Type} (ls : List B) (f g : B → A) :
    summation ls (fun i => f i+g i)=summation ls f+summation ls g := by
  induction ls with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a ls ih =>
    change (f a+g a)+summation ls (fun i => f i+g i)=
      (f a+summation ls f)+(g a+summation ls g)
    rw [ih]
    grind

private theorem neg_sum {B : Type} (ls : List B) (f : B → A) :
    summation ls (fun i => -f i)= -summation ls f := by
  induction ls with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons a ls ih =>
    change -f a+summation ls (fun i => -f i)= -(f a+summation ls f)
    rw [ih, AddCommGroup.neg_add]

private theorem zero_sum {B : Type} (ls : List B) :
    summation ls (fun _ => (0 : A))=0 := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change 0+summation ls (fun _ => (0 : A))=0
    rw [AddCommMonoid.zero_add,ih]

private theorem sum_append' {B : Type} (ls rs : List B) (f : B → A) :
    summation (ls++rs) f=summation ls f+summation rs f := by
  induction ls with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons a ls ih =>
    change f a+summation (ls++rs) f=(f a+summation ls f)+summation rs f
    rw [ih,AddCommMonoid.add_assoc]

private theorem sum_interchange (ls rs : List I) (f : I → I → A) :
    summation ls (fun i => summation rs (f i)) =
      summation rs (fun j => summation ls (fun i => f i j)) := by
  induction ls with
  | nil => exact (zero_sum rs).symm
  | cons a ls ih =>
    change summation rs (f a)+summation ls (fun i => summation rs (f i)) =
      summation rs (fun j => f a j+summation ls (fun i => f i j))
    rw [ih,add_sums]

variable [IsCharP K 0] in
private theorem anti_diagonal_sum (mu : I → K) (ls : List I) :
    summation ls (fun i => summation ls (pair (m := m) (n := n) mu i))=0 := by
  let V : A := summation ls (fun i => summation ls (pair mu i))
  have neg : V=-V := by
    calc
      V = summation ls (fun j => summation ls (fun i => pair mu i j)) :=
        sum_interchange ls ls (pair mu)
      _ = -V := by
        unfold V
        rw [← neg_sum]
        apply change_sum
        intro j _
        rw [← neg_sum]
        apply change_sum
        intro i _
        exact pair_reverse mu j i
  let t : K := (1 : K)+1
  have nt : t ≠ 0 := by
    have ns := IsCharP.ofNat_eq_zero_iff (α := K) (p := 0) 2
    rw [Semiring.ofNat_succ (α := K) 1] at ns
    exact fun hz => (by decide : ¬ (2 % 0 = 0)) (ns.1 hz)
  have heq : c t*V=0 := by
    change c ((1 : K)+1) * V=0
    rw [coeff_add,coeff_one,Semiring.right_distrib,Semiring.one_mul]
    exact (congrArg (fun z => z+V) neg).trans (AddCommGroup.neg_add_cancel _)
  have h := congrArg (fun z : A => c t⁻¹*z) heq
  rwa [← Semiring.mul_assoc,← coeff_mul,Field.inv_mul_cancel nt,coeff_one,Semiring.one_mul,
    Semiring.mul_zero] at h

private theorem sum_flat {B : Type} (ls : List B) (f : B → List A) :
    (ls.flatMap f).sum = summation ls (fun i => (f i).sum) := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.flatMap_cons]
    calc
      (f i ++ ls.flatMap f).sum = summation (f i ++ ls.flatMap f) id := by simp [summation]
      _ = summation (f i) id + summation (ls.flatMap f) id := sum_append' _ _ _
      _ = _ := by
        simp only [summation,List.map_id]
        rw [ih]
        rfl

/-- The actual terms of the mixed quadratic, indexed once per ordered
pair from the first and second parity blocks. -/
noncomputable def mixedTerms (mu : I → K) : List A :=
  (leftIdx m n).flatMap (fun i => (rightIdx m n).map (pair mu i))

variable [IsCharP K 0] in
theorem mixedQuadratic_eq_sum (mu : I → K) :
    mixedQuadratic (m := m) (n := n) mu=(mixedTerms (m := m) (n := n) mu).sum := by
  unfold mixedQuadratic QuadraticMomentSpan.weighted mixedTerms
  rw [nodes_eq m n,sum_append',sum_flat]
  have rz : summation (rightIdx m n)
      (fun i => c (blockWeight (m := m) (n := n) i)*QuadraticShiftSymbols.G (m := m) (n := n) mu i)=0 := by
    rw [← zero_sum (rightIdx m n)]
    apply change_sum
    intro i hi
    simp [blockWeight,right_odd i hi,coeff_zero,Semiring.zero_mul]
  rw [rz,AddCommMonoid.add_zero]
  have val : summation (leftIdx m n)
      (fun i => c (blockWeight (m := m) (n := n) i)*QuadraticShiftSymbols.G (m := m) (n := n) mu i)=
    summation (leftIdx m n) (fun i => summation (leftIdx m n) (pair mu i) +
      summation (rightIdx m n) (pair mu i)) := by
    apply change_sum
    intro i hi
    simp only [blockWeight,left_even i hi,Bool.false_eq_true,ite_false,coeff_one,Semiring.one_mul]
    rw [G_sum,nodes_eq m n,sum_append']
  rw [val,add_sums,anti_diagonal_sum,AddCommMonoid.zero_add]
  rfl

theorem mixedTerms_length (mu : I → K) : (mixedTerms (m := m) (n := n) mu).length=m*n := by
  unfold mixedTerms
  have aux (ls : List I) :
      (ls.flatMap (fun i => (rightIdx m n).map (pair (m := m) (n := n) mu i))).length=ls.length*n := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_map,List.length_finRange,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [aux,List.length_map,List.length_finRange]

end HessenbergExteriorLift

namespace HessenbergExteriorLift
open Lean.Grind TensorPresentation HamiltonianPBWComparison SymmetricOffDiagonal
open QuadraticMomentPairing (pair)
attribute [local instance] Semiring.npow Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations
variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "A" => S K m n
local notation "I" => Fin (m+n)
local notation "par" => MatrixSuperalgebra.coordinateParity (m := m) (n := n)

private theorem pair_square (mu : I → K) (i j : I) (hi : par i = false) (hj : par j = true) :
    pair (m := m) (n := n) mu i j * pair (m := m) (n := n) mu i j = 0 := by
  let X : A := sGen (i,j)
  let Y : A := sGen (j,i)
  have ex : rootParity (m := m) (n := n) (i,j) = true := by
    change xor (par i) (par j)=true
    rw [hi,hj]
    rfl
  have ey : rootParity (m := m) (n := n) (j,i) = true := by
    change xor (par j) (par i)=true
    rw [hi,hj]
    rfl
  have rel := defining_relation (symmetricRelations (K := K) m n) (j,i) (i,j)
  change Y*X=(if (rootParity (m := m) (n := n) (j,i) &&
      rootParity (m := m) (n := n) (i,j)) then -(X*Y) else X*Y)+0 at rel
  have anti : Y*X = -(X*Y) := by
    simpa [ex,ey,AddCommMonoid.add_zero] using rel
  have sq : X*X=0 := MatrixPBWSpanning.odd_square_zero false (i,j) ex
  have vanish : X*((X*Y)*Y)=0 := by
    rw [← Semiring.mul_assoc X (X*Y) Y,← Semiring.mul_assoc X X Y,sq,
      Semiring.zero_mul,Semiring.zero_mul]
  have z : (X*Y)*(X*Y)=0 := by
    rw [Semiring.mul_assoc X Y,← Semiring.mul_assoc Y X Y,anti,Ring.neg_mul,
      Ring.mul_neg,vanish,AddCommGroup.neg_zero]
  let a : K := (usigned (par j) (1 : K))/(mu i-mu j)
  change ((coeff a : A)*(X*Y))*((coeff a : A)*(X*Y))=0
  rw [Semiring.mul_assoc,← Semiring.mul_assoc (X*Y),← coeff_central,
    Semiring.mul_assoc (coeff a : A), z,Semiring.mul_zero,Semiring.mul_zero]

private theorem pair_central (mu : I → K) (i j : I) (hi : par i = false) (hj : par j = true) (z : A) :
    pair (m := m) (n := n) mu i j * z = z * pair (m := m) (n := n) mu i j := by
  have even := SymmetricPoissonParity.homogeneous_word (K := K) (m := m) (n := n) [(i,j),(j,i)]
  have p : PBWSupercommutator.wordParity (m := m) (n := n) [(i,j),(j,i)] = false := by
    change xor (xor (par i) (par j)) (xor (xor (par j) (par i)) false)=false
    rw [hi,hj]
    rfl
  rw [p] at even
  have e := OddTruncatedSchurTrace.homogeneous_twist_commutes even z
  rw [SymmetricHamiltonian.twist_even] at e
  let X : A := sGen (i,j)
  let Y : A := sGen (j,i)
  change (X*(Y*1))*z = z*(X*(Y*1)) at e
  simp only [Semiring.mul_one] at e
  let a : K := (usigned (par j) (1 : K))/(mu i-mu j)
  change ((coeff a : A)*(X*Y))*z=z*((coeff a : A)*(X*Y))
  rw [Semiring.mul_assoc,e,← Semiring.mul_assoc,coeff_central,Semiring.mul_assoc]

/-- At the highest odd order, the power of the actual mixed quadratic
is the factorial times the product of its mixed pair terms. -/
theorem mixedQuadratic_top_product (mu : I → K) :
    (mixedQuadratic (m := m) (n := n) mu) ^ (m*n) =
      (coeff ((PBWDeletion.factorial (m*n) : Nat) : K) : A) *
        (mixedTerms (m := m) (n := n) mu).prod := by
  let terms := mixedTerms (m := m) (n := n) mu
  have factor (w : A) (hw : w∈terms) :
      ∃ (i j : I), par i = false ∧ par j = true ∧ w=pair mu i j := by
    obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp hw
    obtain ⟨j,hj,e⟩ := List.mem_map.mp rest
    exact ⟨i,j,left_even i hi,right_odd j hj,e.symm⟩
  have formula := (top_power_square_zero terms (by
    intro w hw z
    obtain ⟨i,j,hi,hj,rfl⟩ := factor w hw
    exact pair_central mu i j hi hj z) (by
    intro w hw
    obtain ⟨i,j,hi,hj,rfl⟩ := factor w hw
    exact pair_square mu i j hi hj)).1
  change terms.sum ^ terms.length = _ at formula
  rw [show terms.length=m*n from mixedTerms_length mu,← mixedQuadratic_eq_sum mu] at formula
  exact formula

end HessenbergExteriorLift

#print axioms HessenbergExteriorLift.mixedQuadratic_top_product
#print axioms HessenbergExteriorLift.mixedQuadratic_eq_sum
#print axioms HessenbergExteriorLift.mixedTerms_length
