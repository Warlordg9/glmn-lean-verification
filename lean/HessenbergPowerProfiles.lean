import SpectralCoefficients

/-! The consecutive-window complete homogeneous polynomials appearing
on each band of powers of an upper bidiagonal matrix. Window
differences give a constructive interpolation over a simple spectrum. -/
namespace HessenbergPowerProfiles

open Lean.Grind
open SpectralCoefficients (prefixSum)

variable {K : Type} [Field K]

def homogeneous : (variables : List K) → (degree : Nat) → K
  | _, 0 => 1
  | [], _+1 => 0
  | a::xs, d+1 => a*homogeneous (a::xs) d + homogeneous xs (d+1)
termination_by xs d => (d,xs.length)

theorem homogeneous_zero (xs : List K) : homogeneous xs 0=1 := by rw [homogeneous]

theorem homogeneous_cons (a : K) (xs : List K) (d : Nat) :
    homogeneous (a::xs) (d+1)=a*homogeneous (a::xs) d+homogeneous xs (d+1) := by
  rw [homogeneous]

/-- The recurrence can be taken from either end of the window. -/
theorem homogeneous_snoc (xs : List K) (b : K) (d : Nat) :
    homogeneous (xs++[b]) (d+1) = b*homogeneous (xs++[b]) d+homogeneous xs (d+1) := by
  induction d generalizing xs with
  | zero =>
    induction xs with
    | nil =>
      simp only [List.nil_append,homogeneous_cons,homogeneous_zero]
    | cons a xs ih =>
      change homogeneous (a::(xs++[b])) 1 =
        b*homogeneous (a::(xs++[b])) 0+homogeneous (a::xs) 1
      rw [homogeneous_cons,homogeneous_cons a xs,ih]
      simp only [homogeneous_zero,Semiring.mul_one]
      grind
  | succ d ih =>
    induction xs with
    | nil =>
      simp only [List.nil_append,homogeneous_cons]
    | cons a xs tail =>
      change homogeneous (a::(xs++[b])) (d+1+1) =
        b*homogeneous (a::(xs++[b])) (d+1)+homogeneous (a::xs) (d+1+1)
      rw [homogeneous_cons a (xs++[b]) (d+1),tail,homogeneous_cons a xs (d+1)]
      have s := ih (a::xs)
      change homogeneous (a::(xs++[b])) (d+1)=
        b*homogeneous (a::(xs++[b])) d+homogeneous (a::xs) (d+1) at s
      have l := homogeneous_cons a (xs++[b]) d
      grind

/-- Difference of neighboring complete homogeneous profiles as a
scalar gap times the profile on the joined window. -/
theorem neighbor_difference (a b : K) (xs : List K) (d : Nat) :
    homogeneous (a::xs) (d+1) - homogeneous (xs++[b]) (d+1) =
      (a-b)*homogeneous (a::(xs++[b])) d := by
  rw [homogeneous_cons a xs d,homogeneous_snoc xs b d]
  cases d with
  | zero =>
    simp only [homogeneous_zero,Semiring.mul_one]
    grind
  | succ d =>
    have l := homogeneous_snoc (a::xs) b d
    change homogeneous (a::(xs++[b])) (d+1)=
      b*homogeneous (a::(xs++[b])) d+homogeneous (a::xs) (d+1) at l
    have r := homogeneous_cons a (xs++[b]) d
    grind

def window (nu : Nat → K) (i : Nat) : Nat → List K
  | 0 => []
  | r+1 => nu i :: window nu (i+1) r

omit [Field K] in
theorem window_snoc (nu : Nat → K) (i r : Nat) :
    window nu i (r+1) = window nu i r ++ [nu (i+r)] := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    change nu i::window nu (i+1) (r+1) = (nu i::window nu (i+1) r)++[nu (i+(r+1))]
    have same : i+1+r=i+(r+1) := by omega
    rw [ih (i+1), same]
    rfl

/-- The d-th coefficient on the r-th upper band in row i. -/
def profile (nu : Nat → K) (i r d : Nat) : K := homogeneous (window nu i (r+1)) d

theorem profile_zero (nu : Nat → K) (i r : Nat) : profile nu i r 0=1 := homogeneous_zero _

theorem profile_difference (nu : Nat → K) (i r d : Nat) :
    profile nu i r (d+1)-profile nu (i+1) r (d+1) =
      (nu i-nu (i+r+1))*profile nu i (r+1) d := by
  unfold profile
  have left : window nu i (r+1)=nu i::window nu (i+1) r := rfl
  have next : window nu (i+1) (r+1)=window nu (i+1) r++[nu (i+r+1)] := by
    have same : i+1+r=i+r+1 := by omega
    rw [window_snoc,same]
  have large : window nu i (r+1+1)=nu i::(window nu (i+1) r++[nu (i+r+1)]) := by
    change nu i::window nu (i+1) (r+1)=_
    rw [next]
  rw [left,next,large]
  exact neighbor_difference _ _ _ _

private theorem prefix_head (f : Nat → K) (l : Nat) :
    prefixSum f (l+1)=f 0+prefixSum (fun j => f (j+1)) l := by
  induction l with
  | zero =>
    simp only [prefixSum,AddCommMonoid.zero_add,AddCommMonoid.add_zero]
  | succ l ih =>
    change prefixSum f (l+1)+f (l+1) =
      f 0+(prefixSum (fun j => f (j+1)) l+f (l+1))
    rw [ih,AddCommMonoid.add_assoc]

private theorem weighted_difference (nu : Nat → K) (r i l : Nat) (c : Nat → K) :
    prefixSum (fun d => c d*profile nu i r (d+1)) l -
    prefixSum (fun d => c d*profile nu (i+1) r (d+1)) l =
      (nu i-nu (i+r+1))*prefixSum (fun d => c d*profile nu i (r+1) d) l := by
  induction l with
  | zero => simp only [prefixSum,AddCommGroup.sub_self,Semiring.mul_zero]
  | succ l ih =>
    simp only [prefixSum]
    have diff := profile_difference nu i r l
    grind

/-- On every fixed upper band, first powers in the complete
homogeneous sequence span all row profiles of a simple spectrum. -/
theorem profile_span (nu : Nat → K) (r rows : Nat)
    (simple : ∀ i j, i<r+rows → j<r+rows → nu i=nu j → i=j)
    (target : Nat → K) :
    ∃ coefficients : Nat → K, ∀ i, i<rows →
      prefixSum (fun d => coefficients d*profile nu i r d) rows=target i := by
  induction rows generalizing r target with
  | zero => exact ⟨fun _ => 0,fun _ h => False.elim (by omega)⟩
  | succ rows ih =>
    let delta (i : Nat) := (target i-target (i+1))/(nu i-nu (i+r+1))
    have simple' : ∀ i j, i<(r+1)+rows → j<(r+1)+rows → nu i=nu j → i=j := by
      intro i j hi hj
      exact simple i j (by omega) (by omega)
    obtain ⟨c,solve⟩ := ih (r+1) simple' delta
    let base (i : Nat) := prefixSum (fun d => c d*profile nu i r (d+1)) rows
    have dif (i : Nat) (hi : i<rows) : base i-base (i+1)=target i-target (i+1) := by
      have nd : nu i-nu (i+r+1)≠0 := by
        intro z
        have impossible := simple i (i+r+1) (by omega) (by omega) (AddCommGroup.sub_eq_zero_iff.mp z)
        omega
      unfold base
      rw [weighted_difference,solve i hi]
      unfold delta
      rw [CommSemiring.mul_comm,Field.div_mul_cancel nd]
    let c0 := target 0-base 0
    have solved : ∀ i, i<rows+1 → c0+base i=target i := by
      intro i
      induction i with
      | zero =>
        intro _
        unfold c0
        grind
      | succ i previous =>
        intro hi
        have p := previous (by omega)
        have h := dif i (by omega)
        grind
    let answer : Nat → K := fun d => match d with | 0 => c0 | k+1 => c k
    refine ⟨answer,?_⟩
    intro i hi
    rw [prefix_head,profile_zero,Semiring.mul_one]
    exact solved i hi

end HessenbergPowerProfiles

#print axioms HessenbergPowerProfiles.profile_difference
#print axioms HessenbergPowerProfiles.profile_span
