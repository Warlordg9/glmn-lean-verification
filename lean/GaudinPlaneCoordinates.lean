import QuadraticBraidRelations

/-! Pair coordinates for the quadratic Gaudin plane, and its lift through
the quadratic filtration of the enveloping algebra. -/
namespace GaudinPlaneCoordinates

open Lean.Grind

variable {K : Type} [Field K] {N : Nat}

/-- The coordinate of a linear combination of the \(G_i\) at the pair
\(\{i,j\}\). Using both orientations leaves the same coordinate. -/
def pairCoefficient (mu a : Fin N → K) (i j : Fin N) : K :=
  (a i-a j)/(mu i-mu j)

private theorem div_cancel_nonzero {x y : K} (hy : y ≠ 0) : x/y*y=x :=
  Field.div_mul_cancel hy

theorem pairCoefficient_symm (mu a : Fin N → K)
    (regular : Function.Injective mu) (i j : Fin N) :
    pairCoefficient mu a i j=pairCoefficient mu a j i := by
  by_cases same : i=j
  · subst j
    rfl
  have d : mu i-mu j≠0 := by
    intro eq
    apply same
    apply regular
    grind
  have rev : mu j-mu i ≠ 0 := by
    intro eq
    apply d
    grind
  have hi := div_cancel_nonzero (x := a i-a j) d
  have hj := div_cancel_nonzero (x := a j-a i) rev
  unfold pairCoefficient
  have z : ((a i-a j)/(mu i-mu j)-(a j-a i)/(mu j-mu i))*(mu i-mu j)=0 :=
    by grind
  have eq := (Field.of_mul_eq_zero z).resolve_right d
  grind

/-- Pair coordinates have exactly the constant vectors in their kernel. -/
theorem kernel_eq_constants (mu a : Fin N → K) (regular : Function.Injective mu)
    (anchor : Fin N) :
    (∀ i j, i ≠ j → pairCoefficient mu a i j = 0) ↔
      ∀ i, a i=a anchor := by
  constructor
  · intro vanish i
    by_cases same : i=anchor
    · rw [same]
    have d : mu i-mu anchor≠0 := by
      intro eq
      apply same
      apply regular
      grind
    have mul := div_cancel_nonzero (x := a i-a anchor) d
    have coef := vanish i anchor same
    unfold pairCoefficient at coef
    rw [coef,Semiring.zero_mul] at mul
    grind
  · intro constant i j differs
    have h : a i-a j=0 := by rw [constant i,constant j,AddCommGroup.sub_self]
    unfold pairCoefficient
    rw [h,Field.div_eq_mul_inv,Semiring.zero_mul]

/-- Recover any vector normalized to zero at the anchor. In particular,
the non-anchor coefficients give \(N-1\) independent coordinates. -/
theorem recover_normalized (mu a : Fin N → K) (regular : Function.Injective mu)
    (anchor i : Fin N) (normalized : a anchor=0) :
    pairCoefficient mu a i anchor*(mu i-mu anchor)=a i := by
  by_cases same : i=anchor
  · rw [same,normalized,AddCommGroup.sub_self,Semiring.mul_zero]
  have d : mu i-mu anchor≠0 := by
    intro eq
    apply same
    apply regular
    grind
  unfold pairCoefficient
  rw [div_cancel_nonzero d,normalized]
  grind

/-- Changing the common affine coordinate is scalar multiplication of
the whole linear space of quadratic coefficients. -/
theorem affine_change (mu a : Fin N → K) (regular : Function.Injective mu)
    (c b : K) (nz : c≠0) (i j : Fin N) (different : i≠j) :
    c*pairCoefficient (fun k => c*mu k+b) a i j=pairCoefficient mu a i j := by
  have d : mu i-mu j≠0 := by
    intro eq
    apply different
    apply regular
    grind
  have scaled : (c*mu i+b)-(c*mu j+b)≠0 := by
    intro eq
    have mul : c*(mu i-mu j)=0 := by grind
    exact (Field.of_mul_eq_zero mul).elim nz d
  have h := div_cancel_nonzero (x := a i-a j) scaled
  have h' := div_cancel_nonzero (x := a i-a j) d
  unfold pairCoefficient
  have z : (c*((a i-a j)/((c*mu i+b)-(c*mu j+b)))-(a i-a j)/(mu i-mu j))*
      (mu i-mu j)=0 := by grind
  have eq := (Field.of_mul_eq_zero z).resolve_right d
  grind

section Enveloping

open TensorPresentation

variable {m n : Nat}
private abbrev Index := Fin (m+n)
private abbrev Env := Enveloping K m n
private abbrev u (i : Index (m := m) (n := n)) :=
  CanonicalTensor.envelopingUnits K i i
private abbrev sign (i : Index (m := m) (n := n)) : K :=
  PBWSupercommutator.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i) 1

def unnormalizedSymmetricPair (i j : Index (m := m) (n := n)) : Env (K := K) (m := m) (n := n) :=
  QuadraticBraidRelations.A i j+QuadraticBraidRelations.A j i

theorem symmetric_pair (i j : Index (m := m) (n := n)) :
    unnormalizedSymmetricPair (K := K) i j=unnormalizedSymmetricPair (K := K) j i := by
  unfold unnormalizedSymmetricPair
  exact AddCommMonoid.add_comm _ _

/-- Doubling an ordered quadratic term differs from its symmetric lift
by the explicitly specified Cartan element. -/
theorem cartan_correction (i j : Index (m := m) (n := n)) :
    QuadraticBraidRelations.A (K := K) i j+QuadraticBraidRelations.A i j =
      unnormalizedSymmetricPair i j + (coeff (sign j)*u i-coeff (sign i)*u j) := by
  have orientation := QuadraticBraidRelations.orientation (K := K) i j
  change QuadraticBraidRelations.A i j-QuadraticBraidRelations.A j i =
    coeff (sign j)*u i-coeff (sign i)*u j at orientation
  rw [← orientation]
  unfold unnormalizedSymmetricPair
  grind

end Enveloping
end GaudinPlaneCoordinates

#print axioms GaudinPlaneCoordinates.pairCoefficient_symm
#print axioms GaudinPlaneCoordinates.kernel_eq_constants
#print axioms GaudinPlaneCoordinates.recover_normalized
#print axioms GaudinPlaneCoordinates.affine_change
#print axioms GaudinPlaneCoordinates.cartan_correction
