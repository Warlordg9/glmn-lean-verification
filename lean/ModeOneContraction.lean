import ExtendedAffineVacuum
import ModeOneCurrent
import SugawaraRaisingContraction

/-! A single split of the critical mode-one trace commutator.
The two scalar cocycle terms cancel the two zero-mode contractions
that involve the superdimension and the trace of the product. -/
namespace ModeOneContraction

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open ExtendedAffineVacuum
open ModeOneCurrent
open AffineTranslation (Extended mode currentMatrix modeMatrix)
open AffineManinRelations (Index entryParity coordinateParity)
open MatrixSuperalgebra (Matrix mMul mAdd leftSum rightSum sumPoint sumAdd sumNeg sumZeros)
open SugawaraZeroMode (Covariant supertrace sum_constIte signed_sum)
attribute [local instance] Semiring.natCast

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒱" => Extended K m n
local notation "𝑀" => Matrix m n 𝒱
local notation "sg" => PBWSupercommutator.signed
local notation "ε" => entryParity
local notation "π" => coordinateParity
local notation "𝓛" => List.finRange (m+n)

def traceSign (u v i j : Index m n) : Bool := xor (π i) (ε u v && ε i j)

def doubleSum (F : Index m n → Index m n → 𝒱) : 𝒱 :=
  ((𝓛).map (fun i => ((𝓛).map (F i)).sum)).sum

theorem doubleSum_add (F G : Index m n → Index m n → 𝒱) :
    doubleSum (fun i j => F i j+G i j) = doubleSum F+doubleSum G := by
  simp only [doubleSum, sumAdd]

theorem doubleSum_sub (F G : Index m n → Index m n → 𝒱) :
    doubleSum (fun i j => F i j-G i j) = doubleSum F-doubleSum G := by
  simp only [doubleSum, AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg]

theorem doubleSum_congr {F G : Index m n → Index m n → 𝒱}
    (h : ∀ i j, F i j=G i j) : doubleSum F=doubleSum G := by
  exact congrArg doubleSum (funext fun i => funext (h i))

theorem doubleSum_mod {F G : Index m n → Index m n → 𝒱}
    (h : ∀ i j, ModVacuum (F i j) (G i j)) : ModVacuum (doubleSum F) (doubleSum G) := by
  apply mod_sum
  intro i _
  apply mod_sum
  intro j _
  exact h i j

theorem sum_select {R : Type} [Ring R] (i : Index m n) (F : Index m n → R) :
    ((𝓛).map (fun j => if j=i then F j else 0)).sum = F i := by
  rw [← sumPoint (𝓛) i (F i) (List.nodup_finRange _) (List.mem_finRange _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases h : j=i <;> simp [h]

private theorem double_select_outer (a : Index m n) (F : Index m n → Index m n → 𝒱) :
    doubleSum (fun i j => if i=a then F i j else 0) = ((𝓛).map (F a)).sum := by
  unfold doubleSum
  simp only [sum_constIte]
  exact sum_select a (fun i => ((𝓛).map (F i)).sum)

private theorem double_select_inner (a : Index m n) (F : Index m n → Index m n → 𝒱) :
    doubleSum (fun i j => if j=a then F i j else 0) = ((𝓛).map (fun i => F i a)).sum := by
  unfold doubleSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact sum_select a (F i)

private theorem double_select_diagonal (F : Index m n → Index m n → 𝒱) :
    doubleSum (fun i j => if j=i then F i j else 0) = ((𝓛).map (fun i => F i i)).sum := by
  unfold doubleSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact sum_select i (F i)

private theorem double_constantIte (P : Prop) [Decidable P] (F : Index m n → Index m n → 𝒱) :
    doubleSum (fun i j => if P then F i j else 0) = if P then doubleSum F else 0 := by
  unfold doubleSum
  simp only [sum_constIte]

private theorem double_sum_const_mul (c : K) (F : Index m n → Index m n → 𝒱) :
    doubleSum (fun i j => coeff c * F i j) = coeff c * doubleSum F := by
  unfold doubleSum
  simp only [leftSum]

/-- Ordinary trace contraction with the signs of the super-Leibniz
rule already moved to the left of the varied factor. -/
def contraction (u v : Index m n) (A F : 𝑀) : 𝒱 :=
  doubleSum (fun i j => sg (traceSign u v i j) (A i j * F j i))

theorem contraction_add (u v : Index m n) (A F G : 𝑀) :
    contraction u v A (MatrixSuperalgebra.mAdd F G) =
      contraction u v A F + contraction u v A G := by
  unfold contraction MatrixSuperalgebra.mAdd
  simp only [Semiring.left_distrib, signed_add, doubleSum_add]

theorem contraction_sub (u v : Index m n) (A F G : 𝑀) :
    contraction u v A (fun j i => F j i-G j i) =
      contraction u v A F-contraction u v A G := by
  unfold contraction
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg,
    signed_add]
  have sgNeg (q : Bool) (x : 𝒱) : sg q (-x)= -sg q x := by cases q <;> rfl
  simp only [sgNeg, doubleSum, sumAdd, sumNeg]

private theorem contraction_mod (u v : Index m n) (A F G : 𝑀)
    (h : ∀ i j, ModVacuum (F i j) (G i j)) :
    ModVacuum (contraction u v A F) (contraction u v A G) :=
  doubleSum_mod (fun i j => mod_signed _ (mod_mul _ (h j i)))

private theorem mode_zero_mod (B : 𝑀) (h : ∀ u v, Covariant (mode (u,v) 0) u v B)
    (u v j i : Index m n) :
    ModVacuum (mode (u,v) 0 * B j i)
      ((if j=v then B u i else 0)-(if i=u then sg (ε u v && ε j v) (B j v) else 0)) := by
  rw [← h u v j i]
  unfold ModVacuum bracket
  have eq {R : Type} [Ring R] (a b : R) : a-(a-b)=b := by grind
  rw [eq, signed_as_scalar]
  exact .leftMul _ (.leftMul _ (.generator _ _ (by decide)))

def flipped (u v : Index m n) (A B : 𝑀) : 𝒱 :=
  ((𝓛).map (fun i => sg (traceSign u v i v) (A i v*B u i))).sum

private theorem commutes_coeff_signed (c : K) (q : Bool) (x : 𝒱) :
    sg q (coeff c*x)=coeff c*sg q x := by
  cases q <;> simp [PBWSupercommutator.signed, Ring.mul_neg]

private theorem sign_on_row (u v j : Index m n) (x : 𝒱) :
    sg (traceSign u v u j) (sg (ε u v && ε j v) x)=sg (π v) x := by
  rw [signed_signed]
  change sg (xor (xor (π u) (xor (π u) (π v) && xor (π u) (π j)))
    (xor (π u) (π v) && xor (π j) (π v))) x=sg (π v) x
  cases π u <;> cases π v <;> cases π j <;> rfl

private theorem tauProduct (u v : Index m n) (B : 𝑀) (j i : Index m n) :
    mMul (tauTerm u v) B j i=mode (u,v) 0 * B j i := by
  unfold mMul tauTerm
  have eq (l : Index m n) : (if j=l then mode (K := K) (u,v) 0 else 0)*B l i =
      if l=j then mode (u,v) 0*B j i else 0 := by
    by_cases h : l=j
    · subst l
      simp
    · simp [h, Ne.symm h, Semiring.zero_mul]
  rw [List.map_congr_left (fun l _ => eq l), sum_select j]

theorem tau_contraction (u v : Index m n) (A B : 𝑀)
    (h : ∀ x y, Covariant (mode (x,y) 0) x y B) :
    ModVacuum (contraction u v A (mMul (tauTerm u v) B))
      (flipped u v A B-sg (π v) (mMul A B u v)) := by
  have hi := contraction_mod u v A (mMul (tauTerm u v) B)
    (fun j i => (if j=v then B u i else 0)-
      (if i=u then sg (ε u v && ε j v) (B j v) else 0))
    (fun j i => (tauProduct u v B j i).symm ▸ mode_zero_mod B h u v j i)
  unfold contraction at hi
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg, signed_add] at hi
  have norm (i j : Index m n) : sg (traceSign u v i j) (A i j*(if j=v then B u i else 0)) =
      if j=v then sg (traceSign u v i j) (A i j*B u i) else 0 := by
    by_cases h' : j=v <;> simp [h', signed_zero, Semiring.mul_zero]
  have norm' (i j : Index m n) :
      sg (traceSign u v i j) (-(A i j*(if i=u then sg (ε u v && ε j v) (B j v) else 0))) =
      -(if i=u then sg (π v) (A u j*B j v) else 0) := by
    by_cases h' : i=u
    · subst i
      simp only [eq_self, ite_true]
      have hg (q : Bool) (x : 𝒱) : sg q (-x)= -sg q x := by cases q <;> rfl
      rw [hg, signed_mul_right, sign_on_row]
    · simp [h', Semiring.mul_zero, AddCommGroup.neg_zero, signed_zero]
  simp only [norm, norm', doubleSum_add] at hi
  have ns : doubleSum (fun i j => -(if i=u then sg (π v) (A u j*B j v) else 0)) =
      -sg (π v) (mMul A B u v) := by
    unfold doubleSum
    simp only [sumNeg, sum_constIte, signed_sum, sum_select u]
    rfl
  rw [double_select_inner, ns] at hi
  exact hi

private theorem scalar_inside_product (c : K) (q : Bool) (x y : 𝒱) :
    sg q (x*(coeff c*y)) = coeff c*sg q (x*y) := by
  rw [← Semiring.mul_assoc x, ← coeff_central (AffineTranslation.relations K m n) c x,
    Semiring.mul_assoc, commutes_coeff_signed]

private theorem contraction_selected_scalar (u v : Index m n) (A B : 𝑀) (c : K) :
    contraction u v A (fun j i => if j=v then coeff c*B u i else 0) =
      coeff c*flipped u v A B := by
  unfold contraction
  have eq (i j : Index m n) :
      sg (traceSign u v i j) (A i j*(if j=v then coeff c*B u i else 0)) =
        if j=v then coeff c*sg (traceSign u v i j) (A i j*B u i) else 0 := by
    by_cases h : j=v
    · simp only [h, ite_true]
      exact scalar_inside_product _ _ _ _
    · simp [h, Semiring.mul_zero, signed_zero]
  rw [doubleSum_congr eq, double_select_inner, leftSum]
  rfl

private theorem traceSign_uv (u v : Index m n) : traceSign u v u v = π v := by
  change xor (π u) (xor (π u) (π v) && xor (π u) (π v))=π v
  cases π u <;> cases π v <;> rfl

private theorem contraction_selected_entry (u v : Index m n) (A : 𝑀) (z : 𝒱) :
    contraction u v A (fun j i => if j=v then (if i=u then z else 0) else 0) =
      sg (π v) (A u v*z) := by
  unfold contraction
  have eq (i j : Index m n) :
      sg (traceSign u v i j) (A i j*(if j=v then (if i=u then z else 0) else 0)) =
        if j=v then (if i=u then sg (traceSign u v i j) (A i j*z) else 0) else 0 := by
    by_cases hj : j=v <;> by_cases hi : i=u <;> simp [hj, hi, Semiring.mul_zero, signed_zero]
  rw [doubleSum_congr eq, double_select_inner, sum_select u, traceSign_uv]

private theorem firstZero_product (u v : Index m n) (B : 𝑀) (j i : Index m n) :
    mMul (firstZeroTerm u v) B j i =
      if j=v then mMul (modeMatrix 0) B u i else 0 := by
  unfold mMul firstZeroTerm AffineTranslation.modeMatrix
  by_cases h : j=v <;> simp [h, Semiring.zero_mul, sumZeros]

private theorem rightZeroModes_ideal (B : 𝑀) (u i : Index m n) :
    VacuumIdeal (SugawaraRaisingContraction.rightZeroModes B u i) := by
  unfold SugawaraRaisingContraction.rightZeroModes
  have h := mod_sum (𝓛)
    (fun l => sg (π l) (sg (ε u l && ε l i) (B l i*mode (u,l) 0))) (fun _ => 0)
    (fun l _ =>
      by
        have h := mod_signed (π l)
          (mod_signed (ε u l && ε l i) (mod_of_ideal
            (.leftMul (B l i) (.generator (u,l) 0 (by decide)))))
        simpa only [signed_zero] using h)
  simpa only [sumZeros, mod_zero_iff] using h

private theorem firstZero_mod_term (u v : Index m n) (B : 𝑀)
    (h : ∀ x y, Covariant (mode (x,y) 0) x y B) (j i : Index m n) :
    ModVacuum (mMul (firstZeroTerm u v) B j i)
      ((if j=v then coeff (superdimension K m n)*B u i else 0)-
        (if j=v then (if i=u then supertrace B else 0) else 0)) := by
  rw [firstZero_product]
  by_cases h' : j=v
  · simp only [h', ite_true]
    rw [SugawaraRaisingContraction.contracted_zero_modes _ h]
    have indi : (if u=i then supertrace B else 0) = (if i=u then supertrace B else 0) := by
      by_cases h'' : i=u
      · subst i
        simp
      · simp [h'', Ne.symm h'']
    rw [indi]
    have he := mod_add (mod_refl (coeff (superdimension K m n)*B u i -
      (if i=u then supertrace B else 0))) (mod_of_ideal (rightZeroModes_ideal B u i))
    simpa only [Semiring.add_zero, superdimension] using he
  · simp only [h', ite_false, AddCommGroup.sub_self]
    exact mod_refl _

theorem firstZero_contraction (u v : Index m n) (A B : 𝑀)
    (h : ∀ x y, Covariant (mode (x,y) 0) x y B) :
    ModVacuum (contraction u v A (mMul (firstZeroTerm u v) B))
      (coeff (superdimension K m n)*flipped u v A B-sg (π v) (A u v*supertrace B)) := by
  have he := contraction_mod u v A _ _ (firstZero_mod_term u v B h)
  rw [contraction_sub, contraction_selected_scalar, contraction_selected_entry] at he
  exact he

private theorem firstScalar_product (u v : Index m n) (B : 𝑀) (j i : Index m n) :
    mMul (firstScalarTerm u v) B j i=if j=v then coeff (negativeSuperdimension K m n)*B u i else 0 := by
  unfold mMul firstScalarTerm
  by_cases h : j=v
  · simp only [h, true_and, ite_true]
    have localEq (l : Index m n) :
        (if l=u then coeff (S := AffineTranslation.relations K m n) (negativeSuperdimension K m n) else 0)*B l i =
          if l=u then coeff (negativeSuperdimension K m n)*B l i else 0 := by
      by_cases h' : l=u <;> simp [h', Semiring.zero_mul]
    rw [List.map_congr_left (fun l _ => localEq l), sum_select u]
  · simp [h, Semiring.zero_mul, sumZeros]

theorem firstScalar_contraction (u v : Index m n) (A B : 𝑀) :
    contraction u v A (mMul (firstScalarTerm u v) B) =
      coeff (negativeSuperdimension K m n)*flipped u v A B := by
  have h : mMul (firstScalarTerm u v) B = fun j i =>
      if j=v then coeff (negativeSuperdimension K m n)*B u i else 0 :=
    funext fun j => funext (firstScalar_product u v B j)
  rw [h, contraction_selected_scalar]

private def secondZeroSign (u v j : Index m n) : Bool := xor (π u) (ε u v && ε j u)

private theorem secondZero_product (u v : Index m n) (B : 𝑀) (j i : Index m n) :
    mMul (secondZeroTerm u v) B j i =
      sg (secondZeroSign u v j) (mode (j,v) 0*B u i) := by
  change ((𝓛).map (fun l =>
    (if l=u then sg (secondZeroSign u v j) (mode (j,v) 0) else 0)*B l i)).sum = _
  have eq (l : Index m n) :
      (if l=u then sg (secondZeroSign u v j) (mode (K := K) (j,v) 0) else 0)*B l i =
        if l=u then sg (secondZeroSign u v j) (mode (j,v) 0*B l i) else 0 := by
    by_cases h : l=u <;> simp [h, Semiring.zero_mul, signed_mul_left]
  rw [List.map_congr_left (fun l _ => eq l), sum_select u]

private theorem secondZero_mod_term (u v : Index m n) (B : 𝑀)
    (h : ∀ x y, Covariant (mode (x,y) 0) x y B) (j i : Index m n) :
    ModVacuum (mMul (secondZeroTerm u v) B j i)
      ((if u=v then sg (π u) (B j i) else 0) -
        (if i=j then sg (π v) (B u v) else 0)) := by
  rw [secondZero_product]
  have hm := mod_signed (secondZeroSign u v j) (mode_zero_mod B h j v u i)
  rw [signed_sub, signed_if, signed_if, signed_signed] at hm
  have first : (if u=v then sg (secondZeroSign u v j) (B j i) else 0) =
      (if u=v then sg (π u) (B j i) else 0) := by
    by_cases h : u=v
    · subst v
      simp only [eq_self, ite_true, secondZeroSign, show ε u u=false from Bool.xor_self _,
        Bool.false_and, Bool.xor_false]
    · simp [h]
  have flags : xor (secondZeroSign u v j) (ε j v && ε u v) = π v := by
    change xor (xor (π u) (xor (π u) (π v) && xor (π j) (π u)))
      (xor (π j) (π v) && xor (π u) (π v))=π v
    cases π u <;> cases π v <;> cases π j <;> rfl
  rw [first, flags] at hm
  exact hm

def diagonalTerm (u v : Index m n) (A B : 𝑀) : 𝒱 :=
  if u=v then sg (π u) (supertrace (mMul A B)) else 0

private theorem adjacent_signs_commute (a b : Bool) (x : 𝒱) :
    sg a (sg b x)=sg b (sg a x) := by
  rw [signed_signed, signed_signed, Bool.xor_comm]

private theorem diagonal_contraction (u v : Index m n) (A B : 𝑀) :
    contraction u v A (fun j i => if u=v then sg (π u) (B j i) else 0) = diagonalTerm u v A B := by
  unfold contraction diagonalTerm
  by_cases h : u=v
  · subst v
    simp only [eq_self, ite_true]
    have flags (i j : Index m n) : traceSign u u i j = π i := by
      unfold traceSign
      simp only [show ε u u=false from Bool.xor_self _, Bool.false_and, Bool.xor_false]
    simp only [flags, signed_mul_right]
    unfold supertrace mMul doubleSum
    simp only [← signed_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact adjacent_signs_commute _ _ _
  · simp [h, doubleSum, Semiring.mul_zero, signed_zero, sumZeros]

private theorem sign_diagonal_entry (u v i : Index m n) : traceSign u v i i=π i := by
  unfold traceSign
  simp only [show ε i i=false from Bool.xor_self _, Bool.and_false, Bool.xor_false]

private theorem second_entry_contraction (u v : Index m n) (A : 𝑀) (z : 𝒱) :
    contraction u v A (fun j i => if i=j then sg (π v) z else 0) =
      sg (π v) (supertrace A*z) := by
  unfold contraction
  have eq (i j : Index m n) :
      sg (traceSign u v i j) (A i j*(if i=j then sg (π v) z else 0)) =
        if j=i then sg (π v) (sg (π i) (A i i)*z) else 0 := by
    by_cases h : j=i
    · subst j
      simp only [eq_self, ite_true, sign_diagonal_entry, signed_mul_right, signed_mul_left]
      exact adjacent_signs_commute _ _ _
    · simp [h, Ne.symm h, Semiring.mul_zero, signed_zero]
  rw [doubleSum_congr eq, double_select_diagonal, signed_sum, rightSum]
  rfl

theorem secondZero_contraction (u v : Index m n) (A B : 𝑀)
    (h : ∀ x y, Covariant (mode (x,y) 0) x y B) :
    ModVacuum (contraction u v A (mMul (secondZeroTerm u v) B))
      (diagonalTerm u v A B-sg (π v) (supertrace A*B u v)) := by
  have he := contraction_mod u v A _ _ (secondZero_mod_term u v B h)
  rw [contraction_sub, diagonal_contraction, second_entry_contraction] at he
  exact he

private theorem secondScalar_product (u v : Index m n) (B : 𝑀) (j i : Index m n) :
    mMul (secondScalarTerm u v) B j i=if u=v then sg (π u) (B j i) else 0 := by
  unfold mMul secondScalarTerm
  by_cases h : u=v
  · simp only [h, true_and, ite_true]
    have localEq (l : Index m n) :
        (if j=l then coeff (S := AffineTranslation.relations K m n) (sg (π v) (1 : K)) else 0)*B l i =
          if l=j then sg (π v) (B l i) else 0 := by
      by_cases h' : l=j
      · subst l
        simp only [eq_self, ite_true]
        exact (signed_as_scalar _ _).symm
      · simp [h', Ne.symm h', Semiring.zero_mul]
    rw [List.map_congr_left (fun l _ => localEq l), sum_select j]
  · simp [h, Semiring.zero_mul, sumZeros]

theorem secondScalar_contraction (u v : Index m n) (A B : 𝑀) :
    contraction u v A (mMul (secondScalarTerm u v) B) = diagonalTerm u v A B := by
  have h : mMul (secondScalarTerm u v) B = fun j i =>
      if u=v then sg (π u) (B j i) else 0 :=
    funext fun j => funext (secondScalar_product u v B j)
  rw [h, diagonal_contraction]

def modeDerivative (u v : Index m n) : 𝑀 :=
  fun j l => bracket (ε u v) (ε j l) (mode (u,v) 1) (currentMatrix j l)

private theorem add_middle (u v : Index m n) (A F G B : 𝑀) :
    contraction u v A (mMul (fun j l => F j l+G j l) B) =
      contraction u v A (mMul F B)+contraction u v A (mMul G B) := by
  change contraction u v A (mMul (mAdd F G) B)=_
  rw [MatrixSuperalgebra.add_mMul, contraction_add]

private theorem sub_middle (u v : Index m n) (A F G B : 𝑀) :
    contraction u v A (mMul (fun j l => F j l-G j l) B) =
      contraction u v A (mMul F B)-contraction u v A (mMul G B) := by
  have h : mMul (fun j l => F j l-G j l) B = fun j i => mMul F B j i-mMul G B j i := by
    funext j i
    simp only [mMul, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul, sumAdd, sumNeg]
  rw [h, contraction_sub]

/-- At the critical level the mode-one contraction for a single
split of a trace power reduces to its flipped product and the two
products with one partial supertrace. -/
theorem modeOne_contraction (u v : Index m n) (A B : 𝑀)
    (h : ∀ x y, Covariant (mode (x,y) 0) x y B) :
    ModVacuum (contraction u v A (mMul (modeDerivative u v) B))
      ((flipped u v A B-sg (π v) (mMul A B u v))-sg (π v) (A u v*supertrace B)+
        sg (π v) (supertrace A*B u v)) := by
  have M : modeDerivative (K := K) u v = fun j l =>
      ((tauTerm u v j l+firstZeroTerm u v j l)-secondZeroTerm u v j l)+
        (firstScalarTerm u v j l+secondScalarTerm u v j l) :=
    funext fun j => funext (modeOne_currentMatrix u v j)
  rw [M, add_middle, sub_middle, add_middle, add_middle, firstScalar_contraction,
    secondScalar_contraction]
  have h1 := tau_contraction u v A B h
  have h2 := firstZero_contraction u v A B h
  have h3 := secondZero_contraction u v A B h
  have out := mod_add (mod_sub (mod_add h1 h2) h3)
    (mod_refl (coeff (negativeSuperdimension K m n)*flipped u v A B+diagonalTerm u v A B))
  have cancel : coeff (superdimension K m n)*flipped u v A B +
      coeff (negativeSuperdimension K m n)*flipped u v A B = 0 := by
    rw [← Semiring.right_distrib, ← coeff_add, superdimension_cancel, coeff_zero, Semiring.zero_mul]
  have gen {R : Type} [Ring R] (l a b c e d : R) (h : a+b=0) :
      ((l+(a-c))-(d-e))+(b+d) = l-c+e := by grind
  have eq := gen (flipped u v A B-sg (π v) (mMul A B u v))
    _ _ (sg (π v) (A u v*supertrace B)) (sg (π v) (supertrace A*B u v))
    (diagonalTerm u v A B) cancel
  rw [eq] at out
  exact out

end ModeOneContraction

#print axioms ModeOneContraction.tau_contraction

#print axioms ModeOneContraction.firstZero_contraction
#print axioms ModeOneContraction.firstScalar_contraction

#print axioms ModeOneContraction.modeOne_contraction
