import PBWSupercommutator
import QuadraticShiftSymbols

/-! Local infinitesimal braid relations between the ordered quadratic
terms used to define the shift Hamiltonians. -/
namespace QuadraticBraidRelations

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket bracket_product_left bracket_product_right
  bracket_superantisymm bracket_add_right bracket_sub_right)
open SuperTensorTrace (summation)

set_option linter.unusedSimpArgs false

variable {K : Type} [Field K] {m n : Nat}
abbrev U (K : Type) [Field K] (m n : Nat) := Enveloping K m n
abbrev I (m n : Nat) := Fin (m+n)
private abbrev p (i : I m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev d (i j : I m n) := xor (p i) (p j)
private abbrev signed {R : Type} [Ring R] := @PBWSupercommutator.signed R _
private abbrev E (i j : I m n) : U K m n := CanonicalTensor.envelopingUnits K i j
private abbrev c (a : K) : U K m n := coeff a
private abbrev s (i : I m n) : K := signed (p i) 1
private abbrev comm {R : Type} [Ring R] (x y : R) := bracket false false x y

def A (i j : I m n) : U K m n := c (s j)*(E i j*E j i)

private theorem sb {R : Type} [Ring R] (b : Bool) (x y : R) : signed b (x-y)=signed b x-signed b y := by
  cases b <;> simp only [PBWSupercommutator.signed,Bool.false_eq_true,↓reduceIte] <;> grind
private theorem sm {R : Type} [Ring R] (b : Bool) (x y : R) : signed b (x*y)=x*signed b y := by
  cases b <;> simp only [PBWSupercommutator.signed,Bool.false_eq_true,↓reduceIte,Ring.mul_neg]
private theorem sl {R : Type} [Ring R] (b : Bool) (x y : R) : signed b (x*y)=signed b x*y := by
  cases b <;> simp only [PBWSupercommutator.signed,Bool.false_eq_true,↓reduceIte,Ring.neg_mul]
private theorem ss {R : Type} [Ring R] (b : Bool) (x : R) : signed b (signed b x)=x :=
  SuperTensorTrace.sign_involution b x
private theorem sz {R : Type} [Ring R] (b : Bool) : signed b (0 : R)=0 :=
  SuperTensorTrace.signed_zero b
private theorem ns {R : Type} [Ring R] (b : Bool) (x : R) : signed b (-x)=-signed b x := by
  cases b <;> rfl

private theorem units (i j k l : I m n) :
    bracket (d i j) (d k l) (E (K := K) i j) (E k l) =
      (if j=k then E i l else 0)-signed (d i j && d k l) (if l=i then E k j else 0) :=
  CanonicalTensor.enveloping_matrix_unit_relations i j k l

private theorem d_symm (i j : I m n) : d i j=d j i := Bool.xor_comm _ _

private theorem pair_gen (i j k l : I m n) :
    bracket false (d k l) (E (K := K) i j*E j i) (E k l)=
      E i j*bracket (d j i) (d k l) (E j i) (E k l)+
      signed (d j i && d k l) (bracket (d i j) (d k l) (E i j) (E k l))*E j i := by
  have h := bracket_product_left (d i j) (d j i) (d k l) (E (K := K) i j) (E j i) (E k l)
  have he : xor (d i j) (d j i) = false := by rw [d_symm j i,Bool.xor_self]
  rw [he] at h
  exact h

private theorem pair_pair (i j k l : I m n) :
    comm (E (K := K) i j*E j i) (E k l*E l k)=
      bracket false (d k l) (E i j*E j i) (E k l)*E l k+
      E k l*bracket false (d l k) (E i j*E j i) (E l k) := by
  have h := bracket_product_right false (d k l) (d l k) (E (K := K) i j*E j i) (E k l) (E l k)
  have he : xor (d k l) (d l k) = false := by rw [d_symm l k,Bool.xor_self]
  simpa only [he,Bool.false_and,PBWSupercommutator.signed,Bool.false_eq_true,↓reduceIte] using h

private theorem bracket_scale_pair (a b : K) (x y : U K m n) :
    comm (c a*x) (c b*y)=c (a*b)*comm x y := by
  change bracket false false (c a*x) (c b*y)=c (a*b)*bracket false false x y
  have ha (z : U K m n) : c a*z=z*c a := coeff_central _ _ _
  have hb (z : U K m n) : c b*z=z*c b := coeff_central _ _ _
  rw [PBWSupercommutator.bracket_central_left _ _ _ _ _ ha,
    PBWSupercommutator.bracket_central_right _ _ _ _ _ hb, ← Semiring.mul_assoc]
  have h : c (m := m) (n := n) (a*b)=c a*c b := coeff_mul _ _ _
  rw [h]

theorem disjoint (i j k l : I m n) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) :
    comm (A (K := K) i j) (A k l)=0 := by
  unfold A
  rw [bracket_scale_pair,pair_pair,pair_gen,pair_gen,units,units,units,units]
  simp [hik,hil,hjk,hjl,Ne.symm hil,Ne.symm hik,Ne.symm hjl,Ne.symm hjk,sz,
    Semiring.mul_zero,Semiring.zero_mul,AddCommGroup.sub_self,AddCommMonoid.zero_add]

private theorem raw_triple_left (i j k : I m n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    comm (E (K := K) i j*E j i) (E i k*E k i)=
      E i j*(E j k*E k i)-E i k*(E k j*E j i) := by
  rw [pair_pair,pair_gen,pair_gen,units,units,units,units]
  rw [d_symm j i]
  rw [d_symm k i]
  simp only [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk,eq_self,ite_true,ite_false,
    sz,Semiring.mul_zero,Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.add_zero]
  have subzero (a : U K m n) : a - 0 = a := by grind
  have zerosub (a : U K m n) : 0 - a = -a := by grind
  simp only [subzero,zerosub,ns,ss,sz,Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc,
    AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.mul_zero,Semiring.zero_mul,
    AddCommMonoid.zero_add,Semiring.add_zero]

private theorem raw_triple_right (i j k : I m n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    comm (E (K := K) i j*E j i) (E j k*E k j)=
      -(E i j*(E j k*E k i)-E i k*(E k j*E j i)) := by
  let sign := d i j && d j k
  have u₁ := units (K := K) j i k j
  have u₂ := units (K := K) i j j k
  rw [d_symm j i,d_symm k j] at u₁
  simp only [hik,eq_self,ite_false,ite_true] at u₁
  simp only [Ne.symm hik,eq_self,ite_false,ite_true,sz] at u₂
  have re₁ : signed sign (E (K := K) j i*E k j)=E k j*E j i-E k i := by
    change E j i*E k j-signed sign (E k j*E j i)=0-signed sign (E k i) at u₁
    have e := congrArg (signed sign) u₁
    simp only [sb,ss,sz] at e
    grind
  have re₂ : signed sign (E (K := K) j k*E i j)=E i j*E j k-E i k := by
    change E i j*E j k-signed sign (E j k*E i j)=E i k - 0 at u₂
    grind
  rw [pair_pair,pair_gen,pair_gen,units,units,units,units]
  rw [d_symm j i,d_symm k j]
  simp only [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk,eq_self,ite_true,ite_false,
    sz,Semiring.mul_zero,Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.add_zero]
  have subzero (a : U K m n) : a - 0 = a := by grind
  have zerosub (a : U K m n) : 0 - a = -a := by grind
  simp only [subzero,zerosub,ns,sz,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_zero,
    Semiring.mul_zero,Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.add_zero]
  change (signed sign (E (K := K) i k)*E j i)*E k j+ -(E j k*(E i j*signed sign (E k i)))=_
  have first : (signed sign (E (K := K) i k)*E j i)*E k j=E i k*(E k j*E j i-E k i) := by
    rw [← re₁,← sm,sl]
    exact Semiring.mul_assoc _ _ _
  have second : E (K := K) j k*(E i j*signed sign (E k i))=(E i j*E j k-E i k)*E k i := by
    rw [← re₂,← sl,sm]
    exact (Semiring.mul_assoc _ _ _).symm
  rw [first,second]
  simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind

/-- Two ordered pairs sharing the first vertex and the corresponding
two ordered pairs forming a chain have opposite commutators. -/
theorem triple (i j k : I m n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    comm (A (K := K) i j) (A i k)+comm (A i j) (A j k)=0 := by
  unfold A
  rw [bracket_scale_pair,bracket_scale_pair,raw_triple_left _ _ _ hij hik hjk,
    raw_triple_right _ _ _ hij hik hjk,Ring.mul_neg,AddCommGroup.add_neg_cancel]


private theorem scaled_sign (i j : I m n) (x : U K m n) :
    c (s j)*signed (d i j) x=c (s i)*x := by
  cases hi : p i <;> cases hj : p j <;>
    simp [d,hi,hj,PBWSupercommutator.signed,TensorPresentation.coeff_neg,
      Semiring.one_mul,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg]

theorem orientation (i j : I m n) :
    A (K := K) i j-A j i=c (s j)*E i i-c (s i)*E j j := by
  have rel := units (K := K) i j j i
  have flag : (d i j && d j i)=d i j := by
    rw [d_symm j i]
    exact Bool.and_self _
  simp only [flag,eq_self,ite_true,PBWSupercommutator.bracket] at rel
  unfold A
  calc
    _ = c (s j)*(E i j*E j i-signed (d i j) (E j i*E i j)) := by
      simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,scaled_sign]
    _ = c (s j)*(E i i-signed (d i j) (E j j)) := by rw [rel]
    _ = _ := by
      simp only [AddCommGroup.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,scaled_sign]

private theorem raw_pair_cartan (i j k : I m n) :
    comm (E (K := K) i j*E j i) (E k k)=0 := by
  have flag : d k k=false := Bool.xor_self _
  have act := pair_gen (K := K) i j k k
  rw [flag] at act
  change bracket false false (E (K := K) i j*E j i) (E k k)=0
  rw [act]
  have ul := units (K := K) j i k k
  have ur := units (K := K) i j k k
  rw [flag] at ul ur
  rw [ul,ur]
  simp only [Bool.and_false,PBWSupercommutator.signed,Bool.false_eq_true,↓reduceIte]
  by_cases hi : i=k <;> by_cases hj : j=k
  · subst i
    subst j
    simp [AddCommGroup.sub_self,Semiring.mul_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
  · subst i
    simp [hj,Ne.symm hj,Semiring.mul_zero,Semiring.zero_mul]
    grind
  · subst j
    simp [hi,Ne.symm hi,Semiring.mul_zero,Semiring.zero_mul]
    grind
  · simp [hi,hj,Ne.symm hi,Ne.symm hj,AddCommGroup.sub_self,Semiring.mul_zero,
      Semiring.zero_mul,AddCommMonoid.zero_add]

theorem cartan (i j k : I m n) : comm (A (K := K) i j) (E k k)=0 := by
  unfold A
  change bracket false false (c (s j)*(E (K := K) i j*E j i)) (E k k)=0
  have central (x : U K m n) : c (s j)*x=x*c (s j) := coeff_central _ _ _
  rw [PBWSupercommutator.bracket_central_left _ _ _ _ _ central]
  change c (s j)*comm (E i j*E j i) (E k k)=0
  rw [raw_pair_cartan,Semiring.mul_zero]

theorem swap_right (i j k l : I m n) :
    comm (A (K := K) i j) (A k l)=comm (A i j) (A l k) := by
  have h := congrArg (comm (A (K := K) i j)) (orientation (K := K) k l)
  have hc (a : K) (z : U K m n) : c a*z=z*c a := coeff_central _ _ _
  simp only [comm] at h
  rw [bracket_sub_right,bracket_sub_right,
    PBWSupercommutator.bracket_central_right _ _ _ _ _ (hc _),
    PBWSupercommutator.bracket_central_right _ _ _ _ _ (hc _)] at h
  change comm (A i j) (A k l)-comm (A i j) (A l k)=
    c (s l)*comm (A i j) (E k k)-c (s k)*comm (A i j) (E l l) at h
  rw [cartan,cartan,Semiring.mul_zero,Semiring.mul_zero,AddCommGroup.sub_self] at h
  grind

private theorem anti {R : Type} [Ring R] (x y : R) : comm x y=-(comm y x) :=
  bracket_superantisymm false false x y

theorem swap_left (i j k l : I m n) :
    comm (A (K := K) i j) (A k l)=comm (A j i) (A k l) := by
  rw [anti (A i j),anti (A j i),swap_right k l i j]

theorem opposite (i j : I m n) : comm (A (K := K) i j) (A j i)=0 := by
  rw [swap_right i j j i]
  exact AddCommGroup.sub_self _

theorem triple_second (i j k : I m n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    comm (A (K := K) i k) (A j k)=comm (A i j) (A i k) := by
  have h := triple (K := K) i k j hik hij hjk.symm
  rw [← swap_right i k j k,anti (A i k) (A i j)] at h
  grind

end QuadraticBraidRelations

#print axioms QuadraticBraidRelations.disjoint
#print axioms QuadraticBraidRelations.triple
#print axioms QuadraticBraidRelations.triple_second
#print axioms QuadraticBraidRelations.opposite
