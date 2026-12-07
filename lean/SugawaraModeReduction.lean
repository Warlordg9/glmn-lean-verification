import CriticalAffineVacuum

/-! Reduction from all nonnegative currents to low modes. The
commutator argument controls all off-diagonal modes and the weighted
diagonal differences in every rank. Recovering the remaining
diagonal direction from the identity requires nonzero superdimension. -/
namespace SugawaraModeReduction

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open CriticalAffineVacuum (Affine current identityCurrent VacuumIdeal Singular vacuumClass
  bracket_current_expanded scalarSign)
open MatrixSuperalgebra (sumAdd sumNeg rightSum)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {m n : Nat}

abbrev Index (m n : Nat) := Fin (m+n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev ep (i j : Index m n) := rootParity ((i,j) : Root m n)
private abbrev s (i : Index m n) := scalarSign K i
local notation "sg" => PBWSupercommutator.signed
local notation "𝒱" => Affine K m n
local notation "𝓛" => List.finRange (m+n)

def Kills (x u : 𝒱) : Prop := VacuumIdeal (x*u)

theorem kills_iff (x u : 𝒱) :
    Kills x u ↔ CriticalAffineVacuum.act x (vacuumClass u) = vacuumClass 0 := by
  change VacuumIdeal (x*u) ↔ vacuumClass (x*u) = vacuumClass 0
  have eq : VacuumIdeal (x*u-0) ↔ vacuumClass (x*u) = vacuumClass 0 := by
    unfold vacuumClass
    constructor
    · intro h
      exact Quotient.sound (s := CriticalAffineVacuum.vacuumSetoid K m n) h
    · intro h
      exact Quotient.exact h
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero] at eq
  exact eq

private theorem kills_zero (u : 𝒱) : Kills 0 u := by
  unfold Kills
  rw [Semiring.zero_mul]
  exact .zero

private theorem kills_add {a b u : 𝒱} (ha : Kills a u) (hb : Kills b u) : Kills (a+b) u := by
  unfold Kills
  rw [Semiring.right_distrib]
  exact .add ha hb

private theorem kills_neg {a u : 𝒱} (ha : Kills a u) : Kills (-a) u := by
  unfold Kills
  rw [Ring.neg_mul]
  exact .neg ha

private theorem kills_sub {a b u : 𝒱} (ha : Kills a u) (hb : Kills b u) : Kills (a-b) u := by
  rw [AddCommGroup.sub_eq_add_neg]
  exact kills_add ha (kills_neg hb)

private theorem kills_left_mul (b : 𝒱) {a u : 𝒱} (ha : Kills a u) : Kills (b*a) u := by
  unfold Kills
  rw [Semiring.mul_assoc]
  exact .leftMul b ha

private theorem kills_bracket (p q : Bool) {a b u : 𝒱} (ha : Kills a u) (hb : Kills b u) :
    Kills (bracket p q a b) u := by
  apply kills_sub (kills_left_mul a hb)
  cases p <;> cases q
  · exact kills_left_mul b ha
  · exact kills_left_mul b ha
  · exact kills_left_mul b ha
  · exact kills_neg (kills_left_mul b ha)

private theorem kills_sum {A : Type} (ls : List A) (f : A → 𝒱) (u : 𝒱)
    (h : ∀ a ∈ ls, Kills (f a) u) : Kills (ls.map f).sum u := by
  induction ls with
  | nil => exact kills_zero _
  | cons a rest ih =>
    exact kills_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem identity_commutes (r : Int) (x : 𝒱) :
    x*identityCurrent r = identityCurrent r*x := by
  refine Quot.inductionOn x ?_
  intro e
  change mk (S := CriticalAffineVacuum.relations K m n) e * identityCurrent r =
    identityCurrent r * mk e
  induction e with
  | scalar c => exact coeff_central _ c _
  | generator a => exact CriticalAffineVacuum.identityCurrent_commutes a.1 a.2 r
  | add a b ha hb =>
    rw [mk_add, Semiring.right_distrib, Semiring.left_distrib, ha, hb]
  | neg a ha => rw [mk_neg, Ring.neg_mul, Ring.mul_neg, ha]
  | mul a b ha hb =>
    rw [mk_mul, Semiring.mul_assoc, hb, ← Semiring.mul_assoc, ha, Semiring.mul_assoc]

theorem identity_nonnegative_kills (r : Int) (hr : 0 ≤ r) (u : 𝒱) :
    Kills (identityCurrent r) u := by
  unfold Kills
  rw [← identity_commutes]
  apply VacuumIdeal.leftMul
  unfold identityCurrent
  generalize 𝓛 = ls
  induction ls with
  | nil => exact .zero
  | cons i ls ih => exact .add (.generator (i,i) r hr) ih

private theorem offDiagonal_by_bracket (i j : Index m n) (h : i ≠ j) (r : Int) (hr : 2 ≤ r) :
    bracket false (ep i j) (current (K := K) (i,i) 1) (current (i,j) (r-1)) =
      current (i,j) r := by
  rw [← (show ep i i = false from Bool.xor_self _), bracket_current_expanded]
  have hsum : 1+(r-1) = r := by omega
  have hc : CriticalAffineVacuum.cocycle K (((i,i),1) : CriticalAffineVacuum.Mode m n)
      ((i,j),r-1) = 0 := by
    have nonzero : 1+(r-1) ≠ 0 := by omega
    unfold CriticalAffineVacuum.cocycle
    exact ite_eq_right nonzero
  rw [hc, coeff_zero, AddCommMonoid.add_zero, hsum]
  simp [Ne.symm h, PBWSupercommutator.signed, AddCommGroup.neg_zero,
    AddCommGroup.sub_eq_add_neg, AddCommMonoid.add_zero]

/-- Every off-diagonal positive mode follows from annihilation by the
degree-one modes, including when the two ranks are equal. -/
theorem offDiagonal_positive_kills (x : 𝒱)
    (low : ∀ a : Root m n, Kills (current a 1) x)
    (i j : Index m n) (h : i ≠ j) (r : Nat) (hr : 1 ≤ r) :
    Kills (current (i,j) (r : Int)) x := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r=0
    · subst r
      exact low _
    · have hprev : 1 ≤ r := by omega
      have hnext : 2 ≤ (r+1 : Nat) := by omega
      rw [← offDiagonal_by_bracket (K := K) i j h _ (by omega)]
      have eq : ((r+1 : Nat) : Int)-1 = (r : Int) := by omega
      rw [eq]
      exact kills_bracket _ _ (low _) (ih hprev)

private def weightedDiagonal (i : Index m n) (r : Int) : 𝒱 :=
  coeff (s i) * current (i,i) r

private theorem weightedDiagonal_by_bracket (i j : Index m n) (r : Int) (hr : 2 ≤ r) :
    coeff (s i) * bracket (ep i j) (ep j i) (current (K := K) (i,j) 1) (current (j,i) (r-1)) =
      weightedDiagonal i r - weightedDiagonal j r := by
  rw [bracket_current_expanded]
  have hsum : 1+(r-1) = r := by omega
  have hc : CriticalAffineVacuum.cocycle K (((i,j),1) : CriticalAffineVacuum.Mode m n)
      ((j,i),r-1) = 0 := by
    have nonzero : 1+(r-1) ≠ 0 := by omega
    unfold CriticalAffineVacuum.cocycle
    exact ite_eq_right nonzero
  rw [hc, coeff_zero, Semiring.add_zero, hsum]
  simp only [eq_self, ite_true]
  unfold weightedDiagonal
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
  congr 2
  generalize current (K := K) (j,j) r = z
  change coeff (sg (p i) (1 : K)) * sg (xor (p i) (p j) && xor (p j) (p i)) z =
    coeff (sg (p j) (1 : K)) * z
  cases p i <;> cases p j <;>
    simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul,
      AddCommGroup.neg_neg]

/-- With all degree-one modes zero, only one weighted diagonal direction
can remain in each degree `r≥2`. -/
theorem diagonalDifferences_positive_kill (x : 𝒱)
    (low : ∀ a : Root m n, Kills (current a 1) x)
    (i j : Index m n) (r : Nat) (hr : 2 ≤ r) :
    Kills (weightedDiagonal i r-weightedDiagonal j r) x := by
  by_cases h : i=j
  · subst j
    rw [AddCommGroup.sub_self]
    exact kills_zero _
  · rw [← weightedDiagonal_by_bracket (K := K) i j r (by omega)]
    apply kills_left_mul
    apply kills_bracket _ _ (low _)
    have hpos : 1 ≤ r-1 := by omega
    have heq : (r : Int)-1 = ((r-1 : Nat) : Int) := by omega
    rw [heq]
    exact offDiagonal_positive_kills x low j i (Ne.symm h) (r-1) hpos

private theorem scalarSign_square (i : Index m n) : s i * s i = (1 : K) := by
  change sg (p i) (1 : K)*sg (p i) 1 = 1
  cases p i <;>
    simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, Semiring.one_mul,
      AddCommGroup.neg_neg]

private theorem weighted_cancel (i : Index m n) (r : Int) :
    coeff (s i) * weightedDiagonal (K := K) i r = current (i,i) r := by
  unfold weightedDiagonal
  rw [← Semiring.mul_assoc, ← coeff_mul, scalarSign_square, coeff_one, Semiring.one_mul]

section NonzeroSuperdimension
variable {F : Type} [Field F] [IsCharP F 0]

private theorem superdimension_nonzero (h : m ≠ n) :
    Nat.cast (R := F) m - Nat.cast (R := F) n ≠ 0 := by
  intro hz
  have hc : Int.cast (R := F) ((m : Int)-(n : Int)) = 0 := by
    rw [Ring.intCast_sub, Ring.intCast_natCast, Ring.intCast_natCast, hz]
  have zero := (IsCharP.intCast_eq_zero_iff (α := F) (p := 0) _).1 hc
  change ((m : Int)-(n : Int)) % (0 : Int) = 0 at zero
  have hi : (m : Int)-(n : Int) = 0 := by
    simpa only [Int.emod_zero] using zero
  exact h (by omega)

theorem diagonal_positive_kills_of_unequal (h : m ≠ n) (x : Affine F m n)
    (low : ∀ a : Root m n, Kills (current a 1) x)
    (i : Index m n) (r : Nat) (hr : 2 ≤ r) :
    Kills (current (i,i) (r : Int)) x := by
  let c : F := Nat.cast (R := F) m - Nat.cast (R := F) n
  let y (j : Index m n) := weightedDiagonal (K := F) j (r : Int)
  have terms (j : Index m n) :
      Kills (coeff (s (K := F) j) * (y i-y j)) x :=
    kills_left_mul _ (diagonalDifferences_positive_kill x low i j r hr)
  have hsum := kills_sum 𝓛 (fun j => coeff (s (K := F) j)*(y i-y j)) x (fun j _ => terms j)
  have norm (j : Index m n) :
      coeff (s (K := F) j)*(y i-y j) =
        coeff (s (K := F) j)*y i - current (j,j) (r : Int) := by
    have hu : coeff (s (K := F) j)*(y i-y j) =
        coeff (s (K := F) j)*y i - coeff (s (K := F) j)*y j := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
    rw [hu]
    unfold y
    rw [weighted_cancel]
  have hex : ((𝓛).map (fun j => coeff (s (K := F) j)*(y i-y j))).sum =
      coeff c*y i - identityCurrent (r : Int) := by
    rw [List.map_congr_left (fun j _ => norm j)]
    simp only [AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg, rightSum, ← CriticalAffineVacuum.coeff_sum]
    change coeff (((𝓛).map (scalarSign F)).sum)*y i + -identityCurrent (r : Int) =
      coeff c*y i + -identityCurrent (r : Int)
    rw [CriticalAffineVacuum.scalarSign_sum]
  rw [hex] at hsum
  have hz := kills_add hsum (identity_nonnegative_kills (K := F) (r : Int) (by omega) x)
  rw [AddCommGroup.sub_add_cancel] at hz
  have hscale := kills_left_mul (coeff c⁻¹) hz
  have hc : c⁻¹*c = 1 := by
    rw [CommSemiring.mul_comm]
    exact Field.mul_inv_cancel (superdimension_nonzero h)
  rw [← Semiring.mul_assoc, ← coeff_mul, hc, coeff_one, Semiring.one_mul] at hscale
  have hfinal := kills_left_mul (coeff (s (K := F) i)) hscale
  unfold y at hfinal
  rwa [weighted_cancel] at hfinal

/-- At nonzero superdimension, the zero and degree-one modes suffice
for singularity in the actual critical vacuum. -/
theorem singular_of_modes_zero_one (h : m ≠ n) (x : Affine F m n)
    (zero : ∀ a : Root m n, Kills (current a 0) x)
    (one : ∀ a : Root m n, Kills (current a 1) x) :
    Singular (vacuumClass x) := by
  intro a r positive
  apply (kills_iff _ _).1
  cases r with
  | negSucc r => omega
  | ofNat r =>
    by_cases hr : r=0
    · subst r
      exact zero a
    · rcases a with ⟨i,j⟩
      by_cases hdiag : i=j
      · subst j
        by_cases hone : r=1
        · subst r
          exact one _
        · exact diagonal_positive_kills_of_unequal h x one i r (by omega)
      · exact offDiagonal_positive_kills x one i j hdiag r (by omega)

end NonzeroSuperdimension

end SugawaraModeReduction

#print axioms SugawaraModeReduction.offDiagonal_positive_kills
#print axioms SugawaraModeReduction.diagonalDifferences_positive_kill

#print axioms SugawaraModeReduction.singular_of_modes_zero_one
