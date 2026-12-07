import TraceTangentCoefficients
import HessenbergScalarPower
import TraceMomentsAssembly
import PoissonOddFiltration
import HessenbergSlice

/-! Construct the concrete transverse Hamiltonians from the actual
trace coefficients and the consecutive-window spectral profiles. -/
namespace HessenbergTraceTransverse

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricAffineSliceDetection
open SymmetricPoissonPencil SymmetricPoissonLaws SymmetricPoissonParity
open TraceTangentAtPoint TraceTangentCoefficients MatrixTraceAtPoint
open HessenbergPowerProfiles HessenbergScalarPower
open QuasiderivativeShiftAlgebra
open SymmetricTranslation (Offset shift diagonalOffset evenOffset)
open SpectralCoefficients (prefixSum)
open SugawaraLeadingSymbol (classicalTraceCoefficient matrixPower)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)

def upperCut (b : Root m n) : Bool :=
  decide (rootParity b=false ∧ b.1.val<b.2.val)

theorem upperCut_true (b : Root m n) :
    upperCut b=true ↔ rootParity b=false ∧ b.1.val<b.2.val := by
  unfold upperCut
  exact decide_eq_true_iff

/-- Scalar matrix recurrence on each actual even block, in the same
coordinate convention as the symmetric trace coefficients. -/
def MatrixProfile (mu : I → K) (c : Offset K m n) (nu : Nat → K) : Prop :=
  ∀ (t : K) (k : Nat) (b : Root m n), rootParity b=false →
    matrixPower (matrixAt (fun a => c a+t*diagonalOffset mu a)) k b.1 b.2 =
      entry nu t k b.1.val b.2.val

omit [IsCharP K 0] in
private theorem point_odd_word (c : Offset K m n) (w : RootList m n)
    (odd : PBWSupercommutator.wordParity w=true) : point c (sWord w)=0 := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    rw [sWord_cons,point_mul,point_gen]
    cases ha : rootParity a with
    | false =>
      have hw : PBWSupercommutator.wordParity w=true := by
        simpa [PBWSupercommutator.wordParity,PBWDeletion.wordParity,ha] using odd
      rw [ih hw,Semiring.mul_zero]
    | true => simp [evenOffset,ha,Semiring.zero_mul]

omit [IsCharP K 0] in
private theorem point_odd (c : Offset K m n) {x : S K m n} (odd : Homogeneous true x) : point c x=0 := by
  obtain ⟨xs,rfl,P⟩ := odd
  induction xs with
  | nil => exact point_coeff _ (0 : K)
  | cons a xs ih =>
    let W : S K m n := sWord a.2.val
    let V : S K m n := combination false xs
    change point c ((coeff a.1 : S K m n)*W+V)=0
    have e : point c W=0 := point_odd_word c a.2.val (P a (by simp))
    have tail : point c V=0 := ih (fun t ht => P t (by simp [ht]))
    rw [point_add,point_mul,e,tail,Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem odd_tangent_zero (mu : I → K) (c : Offset K m n) (b : Root m n)
    (odd : rootParity b=true) (k d : Nat) (hd : d≤k) :
    tangentCoeff mu c b k d=0 := by
  apply tangent_coeff_of_zero mu c b k _ d hd
  intro t
  have ht : Homogeneous false (shiftedTrace mu t k) :=
    homogeneous_shift _ false (PoissonShiftCommutation.classical_supertrace_homogeneous k)
  have hb : Homogeneous true (sGen (K := K) b) := odd ▸ homogeneous_generator b
  exact point_odd c (PoissonOddFiltration.poisson_homogeneous false true ht hb)

theorem coefficient_tangent_profile (mu : I → K) (c : Offset K m n) (nu : Nat → K)
    (profileLaw : MatrixProfile mu c nu)
    (b : Root m n) (k d : Nat) (hd : d≤k+1) :
    let r := b.2.val-b.1.val
    tangentCoeff mu c b (k+1) d =
      if upperCut b=true ∧ r≤k ∧ d=r then
        difference mu b*((k+1 : Nat) : K)*profile nu b.1.val r (k-r) else 0 := by
  let r := b.2.val-b.1.val
  change tangentCoeff mu c b (k+1) d = if upperCut b=true ∧ r≤k ∧ d=r then
    difference mu b*((k+1 : Nat) : K)*profile nu b.1.val r (k-r) else 0
  cases h : rootParity b with
  | true =>
    have no : ¬upperCut b=true := fun tr => by
      have impossible := (upperCut_true b).mp tr |>.1
      rw [h] at impossible
      exact Bool.noConfusion impossible
    rw [ite_eq_right (fun v => no v.1)]
    exact odd_tangent_zero mu c b h (k+1) d hd
  | false =>
    by_cases upper : b.1.val<b.2.val
    · have yes : upperCut b=true := (upperCut_true b).mpr ⟨h,upper⟩
      by_cases band : r≤k
      · let v := difference mu b*((k+1 : Nat) : K)*profile nu b.1.val r (k-r)
        have numeric (t : K) :
            point c (poisson (shiftedTrace mu t (k+1)) (sGen b))=t^(k+1-r)*v := by
          rw [shifted_trace_tangent mu t k c b h,profileLaw t k b h]
          have col : b.2.val=b.1.val+r := by dsimp [r]; omega
          conv => lhs; rhs; rhs; rw [col]
          rw [entry_profile,ite_eq_left band]
          have e : k+1-r=(k-r)+1 := by omega
          rw [e,Semiring.pow_succ]
          unfold v
          grind
        have he := tangent_coeff_of_monomial mu c b (k+1) r (by omega) v numeric d hd
        rw [he]
        simp only [yes,band,true_and,v]
      · have numeric (t : K) : point c (poisson (shiftedTrace mu t (k+1)) (sGen b))=0 := by
          rw [shifted_trace_tangent mu t k c b h,profileLaw t k b h]
          have col : b.2.val=b.1.val+r := by dsimp [r]; omega
          conv => lhs; rhs; rhs; rw [col]
          rw [entry_profile,ite_eq_right band,Semiring.mul_zero,Semiring.mul_zero]
        rw [tangent_coeff_of_zero mu c b (k+1) numeric d hd]
        simp [band]
    · have no : ¬upperCut b=true := fun tr => upper ((upperCut_true b).mp tr).2
      have numeric (t : K) : point c (poisson (shiftedTrace mu t (k+1)) (sGen b))=0 := by
        rw [shifted_trace_tangent mu t k c b h,profileLaw t k b h]
        by_cases same : b.1.val=b.2.val
        · have e := Fin.ext same
          have z : difference mu b=0 := by
            unfold difference
            rw [e,AddCommGroup.sub_self]
            cases coordinateParity b.2 <;> simp [PBWSupercommutator.signed,AddCommGroup.neg_zero]
          rw [z,Semiring.mul_zero,Semiring.zero_mul]
        · have below : b.2.val<b.1.val := by omega
          rw [entry_below nu t k _ _ below,Semiring.mul_zero,Semiring.mul_zero]
      rw [ite_eq_right (fun v => no v.1)]
      exact tangent_coeff_of_zero mu c b (k+1) numeric d hd

private noncomputable def blend (mu : I → K) (r : Nat) (weights : Nat → K) : Nat → S K m n
  | 0 => 0
  | s+1 => blend mu r weights s+
      (coeff (weights s/(((r+s+1 : Nat) : K))) : S K m n)*classicalTraceCoefficient mu (r+s+1) r

private theorem blend_generated (mu : I → K) (r : Nat) (weights : Nat → K) (size : Nat) :
    ClassicalGenerated mu r (blend mu r weights size) := by
  induction size with
  | zero =>
    have h := ClassicalGenerated.mul (.scalar (mu := mu) (0 : K)) (.differentiate (mu := mu) r 0)
    rw [Nat.zero_add] at h
    change ClassicalGenerated mu r ((coeff (0 : K) : S K m n)*classicalIterate mu r 0) at h
    rwa [coeff_zero,Semiring.zero_mul] at h
  | succ s ih =>
    have gen' : ClassicalGenerated mu r (classicalTraceCoefficient mu (r+s+1) r) :=
      TraceMomentsAssembly.trace_coefficient_generated mu r (s+1)
    have h := ClassicalGenerated.mul (.scalar (mu := mu) (weights s/(((r+s+1 : Nat) : K)))) gen'
    rw [Nat.zero_add] at h
    exact .add ih h

private theorem blend_eval (mu : I → K) (c : Offset K m n) (r : Nat) (weights : Nat → K)
    (size : Nat) (b : Root m n) :
    point c (poisson (blend mu r weights size) (sGen b)) =
      prefixSum (fun s => weights s/(((r+s+1 : Nat) : K))*tangentCoeff mu c b (r+s+1) r) size := by
  induction size with
  | zero =>
    change point c (poisson (coeff (0 : K)) (sGen b))=0
    rw [poisson_coeff_left]
    exact point_coeff _ (0 : K)
  | succ s ih =>
    rw [blend,poisson_add_left,poisson_scale_left,point_add,point_mul,point_coeff,ih,
      prefixSum,tangentCoeff]

omit [IsCharP K 0] in
private theorem prefix_scale (v : K) (f : Nat → K) (size : Nat) :
    prefixSum (fun s => v*f s) size=v*prefixSum f size := by
  induction size with
  | zero => exact (Semiring.mul_zero _).symm
  | succ s ih => simp only [prefixSum,ih,Semiring.left_distrib]

omit [IsCharP K 0] in
private theorem gap_nonzero (mu : I → K) (simple : Function.Injective mu) (b : Root m n)
    (upper : b.1.val<b.2.val) : difference mu b≠0 := by
  have mx : mu b.1-mu b.2≠0 := by
    intro z
    have eql := simple (AddCommGroup.sub_eq_zero_iff.mp z)
    have v := congrArg Fin.val eql
    omega
  unfold difference
  cases coordinateParity b.1
  · exact mx
  · intro z
    have q := congrArg (fun x : K => -x) z
    exact mx (by simpa only [PBWSupercommutator.signed,ite_true,AddCommGroup.neg_neg,AddCommGroup.neg_zero] using q)

/-- A checked bidiagonal matrix profile implies actual transversality
of the homogeneous trace-coefficient Hamiltonians at the affine slice. -/
theorem transverse_of_profile (mu : I → K) (simple : Function.Injective mu) (c : Offset K m n)
    (nu : Nat → K) (spectral : ∀ i : I, nu i.val=mu i)
    (matrix : MatrixProfile mu c nu) : Transverse mu upperCut c := by
  intro a ha
  have haUp := (upperCut_true a).mp ha |>.2
  let r := a.2.val-a.1.val
  let rows := m+n-r
  have rankEq : r+rows=m+n := by have v := a.2.isLt; dsimp [r,rows]; omega
  have nr : ∀ i j, i<r+rows → j<r+rows → nu i=nu j → i=j := by
    intro i j hi hj e
    rw [rankEq] at hi hj
    have eql : mu ⟨i,hi⟩=mu ⟨j,hj⟩ := by
      have left := spectral ⟨i,hi⟩
      have right := spectral ⟨j,hj⟩
      exact left.symm.trans (e.trans right)
    exact congrArg Fin.val (simple eql)
  let target (i : Nat) := if i=a.1.val then (difference mu a)⁻¹ else 0
  obtain ⟨weights,profileTargets⟩ := profile_span nu r rows nr target
  refine ⟨r,blend mu r weights rows,blend_generated mu r weights rows,?_⟩
  intro b
  rw [valueAt_eq_point,blend_eval]
  apply congrArg (fun k : K => (coeff k : S K m n))
  by_cases hb : upperCut b=true ∧ b.2.val-b.1.val=r
  · have hbUp := (upperCut_true b).mp hb.1 |>.2
    have row : b.1.val<rows := by
      have bound := b.2.isLt
      dsimp [rows]
      omega
    have image : prefixSum (fun s => weights s/(((r+s+1 : Nat) : K))*
        tangentCoeff mu c b (r+s+1) r) rows =
        prefixSum (fun s => difference mu b*(weights s*profile nu b.1.val r s)) rows := by
      apply HessenbergSlice.sum_congr
      intro s _
      have h := coefficient_tangent_profile mu c nu matrix b (r+s) r (by omega)
      dsimp only at h
      rw [hb.2] at h
      rw [h]
      have p : r+s-r=s := by omega
      simp only [hb.1,Nat.le_add_right r s,eq_self,and_self,ite_true,p]
      have nz : (((r+s+1 : Nat) : K))≠0 := Field.natCast_ne_zero (by omega)
      have norm := Field.div_mul_cancel (x := weights s) nz
      grind
    rw [image,prefix_scale,profileTargets _ row]
    by_cases same : b.1.val=a.1.val
    · have eq : b=a := by
        apply Prod.ext (Fin.ext same)
        apply Fin.ext
        dsimp [r] at hb
        omega
      subst b
      simp only [target,eq_self,ite_true,Field.mul_inv_cancel (gap_nonzero mu simple a haUp)]
    · have ne : b≠a := fun e => same (congrArg (fun b : Root m n => b.1.val) e)
      simp [target,same,ne,Semiring.mul_zero]
  · have ne : b≠a := fun eq => hb ⟨eq ▸ ha,(congrArg (fun u : Root m n => u.2.val-u.1.val) eq)⟩
    rw [ite_eq_right ne]
    apply HessenbergSlice.sum_zero
    intro s _
    have h := coefficient_tangent_profile mu c nu matrix b (r+s) r (by omega)
    dsimp only at h
    have notSupport : ¬(upperCut b=true ∧ b.2.val-b.1.val≤r+s ∧ r=b.2.val-b.1.val) :=
      fun x => hb ⟨x.1,x.2.2.symm⟩
    rw [h,ite_eq_right notSupport,Semiring.mul_zero]

end HessenbergTraceTransverse

#print axioms HessenbergTraceTransverse.coefficient_tangent_profile
#print axioms HessenbergTraceTransverse.transverse_of_profile
