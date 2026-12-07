import SugawaraZeroMode

/-! Quadratic Segal–Sugawara vector in the concrete vacuum quotient.
The computation uses only matrix-unit commutators and the normalized
critical cocycle, uniformly in the even and odd dimensions. -/
namespace AffineQuadraticSugawara

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open CriticalAffineVacuum (Affine current identityCurrent VacuumIdeal vacuumClass Singular
  traceOfUnit traceOfProduct criticalPairing cocycle scalarSign bracket_current_expanded
  bracket_sum_right)
open MatrixSuperalgebra (mMul sumAdd sumNeg sumZeros leftSum rightSum sumPoint)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {m n : Nat}

abbrev Index (m n : Nat) := Fin (m+n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev ep (i j : Index m n) := rootParity ((i,j) : Root m n)
private abbrev s (i : Index m n) := scalarSign K i
local notation "𝒱" => Affine K m n
local notation "sg" => PBWSupercommutator.signed
local notation "𝓛" => List.finRange (m+n)

private def ModVacuum (x y : 𝒱) : Prop := VacuumIdeal (x-y)

private theorem mod_refl (x : 𝒱) : ModVacuum x x := by
  unfold ModVacuum
  rw [AddCommGroup.sub_self]
  exact .zero

private theorem mod_of_ideal {x : 𝒱} (h : VacuumIdeal x) : ModVacuum x 0 := by
  unfold ModVacuum
  simpa only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero] using h

private theorem mod_add {x y u v : 𝒱} (h : ModVacuum x y) (h' : ModVacuum u v) :
    ModVacuum (x+u) (y+v) := by
  unfold ModVacuum at *
  have eq : (x+u)-(y+v) = (x-y)+(u-v) := by grind
  rw [eq]
  exact .add h h'

private theorem mod_neg {x y : 𝒱} (h : ModVacuum x y) : ModVacuum (-x) (-y) := by
  unfold ModVacuum at *
  have eq : -x - -y = -(x-y) := by
    simp only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]
  rw [eq]
  exact .neg h

private theorem mod_sub {x y u v : 𝒱} (h : ModVacuum x y) (h' : ModVacuum u v) :
    ModVacuum (x-u) (y-v) := by
  simp only [AddCommGroup.sub_eq_add_neg]
  exact mod_add h (mod_neg h')

private theorem mod_mul (c : 𝒱) {x y : 𝒱} (h : ModVacuum x y) :
    ModVacuum (c*x) (c*y) := by
  unfold ModVacuum at *
  have eq : c*x-c*y = c*(x-y) := by
    simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
  rw [eq]
  exact .leftMul c h

private theorem mod_signed (b : Bool) {x y : 𝒱} (h : ModVacuum x y) :
    ModVacuum (sg b x) (sg b y) := by
  cases b
  · exact h
  · exact mod_neg h

private theorem mod_sum {A : Type} (ls : List A) (f g : A → 𝒱)
    (h : ∀ a ∈ ls, ModVacuum (f a) (g a)) :
    ModVacuum (ls.map f).sum (ls.map g).sum := by
  induction ls with
  | nil => exact mod_refl _
  | cons a rest ih =>
    exact mod_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem sign_zero (b : Bool) : sg b (0 : 𝒱) = 0 := by
  cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_zero]

private theorem signed_mul_left (b : Bool) (x y : 𝒱) :
    sg b x*y = sg b (x*y) := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.neg_mul]

private theorem signed_mul_right (b : Bool) (x y : 𝒱) :
    x*sg b y = sg b (x*y) := by
  cases b <;> simp [PBWSupercommutator.signed, Ring.mul_neg]

private theorem signed_sub (b : Bool) (x y : 𝒱) :
    sg b (x-y) = sg b x-sg b y := by
  cases b <;>
    simp [PBWSupercommutator.signed, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]

private theorem signed_add (b : Bool) (x y : 𝒱) :
    sg b (x+y) = sg b x+sg b y := by
  cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_add]

private theorem mul_sub (x y z : 𝒱) : x*(y-z) = x*y-x*z := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

private theorem sub_mul (x y z : 𝒱) : (x-y)*z = x*z-y*z := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]

private theorem signed_eq_coeff (b : Bool) (x : 𝒱) :
    sg b x = coeff (sg b (1 : K)) * x := by
  cases b <;> simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul]

private theorem nonnegative_right_mod (a : Root m n) (r : Int) (hr : 0 ≤ r) (x : 𝒱) :
    ModVacuum (x * current a r) 0 :=
  mod_of_ideal (.leftMul x (.generator a r hr))

private theorem reorder_one (a b : Root m n) (r : Int) (hr : 0 ≤ r) :
    ModVacuum (current (K := K) a r * current b (-1))
      (bracket (rootParity a) (rootParity b) (current a r) (current b (-1))) := by
  unfold ModVacuum bracket
  have eq : current (K := K) a r * current b (-1) -
      (current a r * current b (-1) - sg (rootParity a && rootParity b) (current b (-1)*current a r)) =
      sg (rootParity a && rootParity b) (current b (-1)*current a r) := by grind
  rw [eq, signed_eq_coeff]
  exact .leftMul _ (.leftMul _ (.generator a r hr))

private def bracketMode (a b : Root m n) (r s : Int) : 𝒱 :=
  bracket (rootParity a) (rootParity b) (current a r) (current b s)

private def coc (u v i j : Index m n) (r : Int) : K :=
  cocycle K ((u,v),r) ((i,j),-1)

private def leftDouble (u v i j : Index m n) (r : Int) : 𝒱 :=
  (if i=v then bracketMode (u,j) (j,i) (r-1) (-1) else 0) -
    sg (ep u v && ep i j) (if j=u then bracketMode (i,v) (j,i) (r-1) (-1) else 0)

private def centralTerms (u v i j : Index m n) (r : Int) : 𝒱 :=
  coeff (coc u v i j r) * current (j,i) (-1) +
    sg (ep u v && ep i j) (coeff (coc u v j i r) * current (i,j) (-1))

/-- The order-independent correction in degree two is an identity
current of mode `-2`; the quadratic term itself is this element. -/
def quadraticElement : 𝒱 :=
  ((𝓛).map (fun i => ((𝓛).map (fun j => coeff (s j) *
    (current (i,j) (-1) * current (j,i) (-1)))).sum)).sum

private theorem left_reduce (u v i j : Index m n) (r : Int) (hr : 1 ≤ r) :
    ModVacuum (K := K)
      (bracketMode (u,v) (i,j) r (-1) * current (j,i) (-1))
      (leftDouble u v i j r + coeff (coc u v i j r) * current (j,i) (-1)) := by
  unfold bracketMode
  rw [bracket_current_expanded]
  change ModVacuum
    (((if i=v then current (u,j) (r-1) else 0) -
      sg (ep u v && ep i j) (if j=u then current (i,v) (r-1) else 0) +
      coeff (coc u v i j r)) * current (j,i) (-1)) _
  rw [Semiring.right_distrib, sub_mul, signed_mul_left]
  apply mod_add _ (mod_refl _)
  unfold leftDouble bracketMode
  apply mod_sub
  · by_cases h : i=v
    · simp only [h, ite_true]
      exact reorder_one _ _ _ (by omega)
    · simp only [h, ite_false, Semiring.zero_mul]
      exact mod_refl _
  · apply mod_signed
    by_cases h : j=u
    · simp only [h, ite_true]
      exact reorder_one _ _ _ (by omega)
    · simp only [h, ite_false, Semiring.zero_mul]
      exact mod_refl _

private theorem right_reduce (u v i j : Index m n) (r : Int) (hr : 1 ≤ r) :
    ModVacuum (K := K)
      (current (i,j) (-1) * bracketMode (u,v) (j,i) r (-1))
      (coeff (coc u v j i r) * current (i,j) (-1)) := by
  unfold bracketMode
  rw [bracket_current_expanded]
  change ModVacuum
    (current (i,j) (-1) * ((if j=v then current (u,i) (r-1) else 0) -
      sg (ep u v && ep j i) (if i=u then current (j,v) (r-1) else 0) +
      coeff (coc u v j i r))) _
  rw [Semiring.left_distrib, mul_sub, signed_mul_right,
    ← coeff_central (CriticalAffineVacuum.relations K m n) _ (current (i,j) (-1))]
  have lhs : ModVacuum (current (i,j) (-1) * (if j=v then current (u,i) (r-1) else 0)) (0 : 𝒱) := by
    by_cases h : j=v
    · simp only [h, ite_true]
      exact nonnegative_right_mod _ _ (by omega) _
    · simp only [h, ite_false, Semiring.mul_zero]
      exact mod_refl _
  have rhs : ModVacuum (current (i,j) (-1) * (if i=u then current (j,v) (r-1) else 0)) (0 : 𝒱) := by
    by_cases h : i=u
    · simp only [h, ite_true]
      exact nonnegative_right_mod _ _ (by omega) _
    · simp only [h, ite_false, Semiring.mul_zero]
      exact mod_refl _
  have h := mod_add (mod_sub lhs (mod_signed (ep u v && ep j i) rhs))
    (mod_refl (coeff (coc u v j i r) * current (i,j) (-1)))
  simpa only [sign_zero, AddCommGroup.sub_self, AddCommMonoid.zero_add] using h

private theorem positive_term (u v i j : Index m n) (r : Int) (hr : 1 ≤ r) :
    ModVacuum (bracket (ep u v) false (current (K := K) (u,v) r)
      (coeff (s j) * (current (i,j) (-1)*current (j,i) (-1))))
      (coeff (s j) * (leftDouble u v i j r + centralTerms u v i j r)) := by
  rw [PBWSupercommutator.bracket_central_right _ _ _ _ _ (coeff_central _ _)]
  apply mod_mul
  have odd : xor (ep i j) (ep j i) = false := by
    rw [show ep i j = ep j i from Bool.xor_comm _ _, Bool.xor_self]
  rw [← odd, PBWSupercommutator.bracket_product_right]
  change ModVacuum
    (bracketMode (u,v) (i,j) r (-1) * current (j,i) (-1) +
      sg (ep u v && ep i j) (current (i,j) (-1) * bracketMode (u,v) (j,i) r (-1))) _
  unfold centralTerms
  rw [← Semiring.add_assoc]
  exact mod_add (left_reduce u v i j r hr) (mod_signed _ (right_reduce u v i j r hr))

private theorem positive_bracket_normal_form (u v : Index m n) (r : Int) (hr : 1 ≤ r) :
    ModVacuum (bracket (ep u v) false (current (K := K) (u,v) r) quadraticElement)
      (((𝓛).map (fun i => ((𝓛).map (fun j => coeff (s j) * leftDouble u v i j r)).sum)).sum +
        ((𝓛).map (fun i => ((𝓛).map (fun j => coeff (s j) * centralTerms u v i j r)).sum)).sum) := by
  unfold quadraticElement
  simp only [bracket_sum_right, ← sumAdd, ← Semiring.left_distrib]
  apply mod_sum
  intro i _
  apply mod_sum
  intro j _
  exact positive_term u v i j r hr

private theorem weighted_reverse (u v i : Index m n) (r t : Int) :
    -(coeff (s u) * sg (ep u v && ep i u) (bracketMode (K := K) (i,v) (u,i) r t)) =
      coeff (s i) * bracketMode (u,i) (i,v) t r := by
  have h := PBWSupercommutator.bracket_superantisymm (ep i v) (ep u i)
    (current (K := K) (i,v) r) (current (u,i) t)
  change bracketMode (i,v) (u,i) r t =
    sg (!(ep i v && ep u i)) (bracketMode (u,i) (i,v) t r) at h
  rw [h]
  generalize bracketMode (K := K) (u,i) (i,v) t r = x
  change -(coeff (sg (p u) (1 : K)) * sg (xor (p u) (p v) && xor (p i) (p u))
    (sg (!(xor (p i) (p v) && xor (p u) (p i))) x)) = coeff (sg (p i) 1) * x
  cases p u <;> cases p v <;> cases p i <;>
    simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul,
      AddCommGroup.neg_neg]

private theorem leftDouble_point (u v i j : Index m n) (r : Int) :
    coeff (s j) * leftDouble (K := K) u v i j r =
      (if i=v then coeff (s j) * bracketMode (u,j) (j,v) (r-1) (-1) else 0) +
      (if j=u then coeff (s i) * bracketMode (u,i) (i,v) (-1) (r-1) else 0) := by
  unfold leftDouble
  rw [mul_sub, AddCommGroup.sub_eq_add_neg]
  congr 1
  · by_cases h : i=v <;> simp [h, Semiring.mul_zero]
  · by_cases h : j=u
    · subst j
      simp only [eq_self, ite_true]
      exact weighted_reverse u v i _ _
    · simp [h, sign_zero, Semiring.mul_zero, AddCommGroup.neg_zero]

private theorem leftDouble_sum (u v : Index m n) (r : Int) :
    (((𝓛).map (fun i => ((𝓛).map fun j => coeff (s j) * leftDouble (K := K) u v i j r).sum)).sum) =
      ((𝓛).map (fun i => coeff (s i) *
        (bracketMode (u,i) (i,v) (r-1) (-1) + bracketMode (u,i) (i,v) (-1) (r-1)))).sum := by
  simp only [leftDouble_point, sumAdd, SugawaraZeroMode.sum_constIte, Semiring.left_distrib]
  rw [sumPoint _ v _ (List.nodup_finRange _) (List.mem_finRange v)]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u)

private theorem paired_cocycle_cancel (x y : Root m n) (r t : Int) :
    cocycle K (x,r) (y,t)+cocycle K (x,t) (y,r)=0 := by
  by_cases h : r+t=0
  · have ht : t+r=0 := by omega
    simp only [cocycle, h, ht, ite_true]
    rw [← Semiring.right_distrib, ← Ring.intCast_add, h, Ring.intCast_zero, Semiring.zero_mul]
  · have ht : t+r≠0 := by omega
    simp [cocycle, h, ht, Semiring.add_zero]

private theorem weighted_pair_bracket (u v i : Index m n) (r t : Int) :
    coeff (s i) * (bracketMode (K := K) (u,i) (i,v) r t + bracketMode (u,i) (i,v) t r) =
      let a := coeff (s i) * current (u,v) (r+t) -
        (if v=u then coeff (s u) * current (i,i) (r+t) else 0)
      a+a := by
  unfold bracketMode
  rw [bracket_current_expanded, bracket_current_expanded, Int.add_comm t r]
  simp only [eq_self, ite_true]
  have hc : coeff (S := CriticalAffineVacuum.relations K m n) (cocycle K ((u,i),r) ((i,v),t)) +
      coeff (cocycle K ((u,i),t) ((i,v),r)) = 0 := by
    rw [← coeff_add, paired_cocycle_cancel, coeff_zero]
  have eq {A : Type} [Ring A] (x a b : A) (h : a+b=0) :
      (x+a)+(x+b)=x+x := by grind
  rw [eq _ _ _ hc, Semiring.left_distrib]
  simp only [mul_sub]
  congr 1 <;> congr 1
  all_goals
    by_cases h : v=u
    · subst v
      simp only [eq_self, ite_true]
      generalize current (K := K) (i,i) (r+t) = x
      change coeff (sg (p i) (1 : K)) * sg (xor (p u) (p i) && xor (p i) (p u)) x =
        coeff (sg (p u) (1 : K)) * x
      cases p u <;> cases p i <;>
        simp [PBWSupercommutator.signed, coeff_neg, coeff_one, Ring.neg_mul, Ring.mul_neg,
          Semiring.one_mul, AddCommGroup.neg_neg]
    · simp [h, sign_zero, Semiring.mul_zero]

private def loopRemainder (u v : Index m n) (r : Int) : 𝒱 :=
  coeff (Nat.cast (R := K) m - Nat.cast (R := K) n) * current (u,v) r -
    coeff (traceOfUnit K (u,v)) * identityCurrent r

private theorem leftDouble_sum_formula (u v : Index m n) (r : Int) :
    ((𝓛).map (fun i => ((𝓛).map (fun j => coeff (s j) * leftDouble (K := K) u v i j r)).sum)).sum =
      loopRemainder u v (r-2) + loopRemainder u v (r-2) := by
  rw [leftDouble_sum]
  simp only [weighted_pair_bracket, sumAdd]
  have eq : r-1+(-1 : Int) = r-2 := by omega
  rw [eq]
  suffices same : ((𝓛).map (fun i => coeff (s i) * current (u,v) (r-2) -
      (if v=u then coeff (s u) * current (i,i) (r-2) else 0))).sum =
        loopRemainder u v (r-2) by
    exact congrArg (fun x : 𝒱 => x+x) same
  simp only [AddCommGroup.sub_eq_add_neg, sumAdd, sumNeg]
  unfold loopRemainder
  rw [AddCommGroup.sub_eq_add_neg, rightSum, ← CriticalAffineVacuum.coeff_sum,
    CriticalAffineVacuum.scalarSign_sum]
  congr 1
  unfold identityCurrent
  by_cases h : v=u
  · subst v
    simp only [eq_self, ite_true, traceOfUnit, leftSum]
  · simp [h, Ne.symm h, traceOfUnit, coeff_zero, Semiring.zero_mul, sumZeros]

private theorem scalarSign_square (i : Index m n) : s i * s i = (1 : K) := by
  change sg (p i) (1 : K) * sg (p i) 1 = 1
  cases p i <;> simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg,
    Semiring.one_mul, AddCommGroup.neg_neg]

private theorem weighted_pairing_first (u v i j : Index m n) :
    s j * criticalPairing K (u,v) (i,j) =
      (if i=v ∧ j=u then Nat.cast (R := K) n - Nat.cast (R := K) m else 0) +
        (if j=i then traceOfUnit K (u,v) else 0) := by
  unfold criticalPairing traceOfProduct
  rw [Semiring.left_distrib]
  congr 1
  · have hflip : (v=i ∧ u=j) ↔ (i=v ∧ j=u) :=
      ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩
    simp only [hflip]
    by_cases h : i=v ∧ j=u
    · obtain ⟨hi,hj⟩ := h
      subst i
      subst j
      simp only [eq_self, and_self, ite_true]
      rw [CommSemiring.mul_comm (Nat.cast (R := K) n - Nat.cast (R := K) m) (s u),
        ← Semiring.mul_assoc, scalarSign_square, Semiring.one_mul]
    · simp [h, Semiring.mul_zero]
  · have hflip : (i=j) ↔ (j=i) := eq_comm
    change s j * (traceOfUnit K (u,v) * (if i=j then s i else 0)) = _
    simp only [hflip]
    by_cases h : j=i
    · subst j
      simp only [eq_self, ite_true]
      rw [CommSemiring.mul_comm (traceOfUnit K (u,v)), ← Semiring.mul_assoc,
        scalarSign_square, Semiring.one_mul]
    · simp [h, Semiring.mul_zero]

private theorem weighted_pairing_second (u v i j : Index m n) :
    (s j * sg (ep u v && ep i j) (1 : K)) * criticalPairing K (u,v) (j,i) =
      (if j=v ∧ i=u then Nat.cast (R := K) n - Nat.cast (R := K) m else 0) +
        (if j=i then traceOfUnit K (u,v) else 0) := by
  unfold criticalPairing traceOfProduct
  rw [Semiring.left_distrib]
  congr 1
  · have hflip : (v=j ∧ u=i) ↔ (j=v ∧ i=u) :=
      ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩
    simp only [hflip]
    by_cases h : j=v ∧ i=u
    · obtain ⟨hj,hi⟩ := h
      subst i
      subst j
      simp only [eq_self, and_self, ite_true, Bool.and_self]
      have hs : (s v * sg (ep u v) (1 : K)) * s u = 1 := by
        change (sg (p v) (1 : K) * sg (xor (p u) (p v)) 1) * sg (p u) 1 = 1
        cases p u <;> cases p v <;>
          simp [PBWSupercommutator.signed, Ring.mul_neg,
            Semiring.mul_one, AddCommGroup.neg_neg]
      rw [CommSemiring.mul_comm (Nat.cast (R := K) n - Nat.cast (R := K) m) (s u),
        ← Semiring.mul_assoc, hs, Semiring.one_mul]
    · simp [h, Semiring.mul_zero]
  · change (s j * sg (ep u v && ep i j) (1 : K)) *
      (traceOfUnit K (u,v) * (if j=i then s j else 0)) = _
    by_cases h : j=i
    · subst j
      have ep : ep i i = false := Bool.xor_self _
      simp only [eq_self, ite_true, ep, Bool.and_false]
      change (s i * 1) * (traceOfUnit K (u,v) * s i) = traceOfUnit K (u,v)
      rw [Semiring.mul_one, CommSemiring.mul_comm (traceOfUnit K (u,v)), ← Semiring.mul_assoc,
        scalarSign_square, Semiring.one_mul]
    · simp [h, Semiring.mul_zero]

private theorem coc_one (u v i j : Index m n) :
    coc (K := K) u v i j 1 = criticalPairing K (u,v) (i,j) := by
  unfold coc cocycle
  change (if (1 : Int) + -1 = 0 then Int.cast (R := K) 1 * _ else 0) = _
  rw [ite_eq_left (by decide), Ring.intCast_one, Semiring.one_mul]

private def centralRemainder (u v : Index m n) : 𝒱 :=
  coeff (Nat.cast (R := K) n - Nat.cast (R := K) m) * current (u,v) (-1) +
    coeff (traceOfUnit K (u,v)) * identityCurrent (-1)

private theorem centralTerms_point (u v i j : Index m n) :
    coeff (s j) * centralTerms (K := K) u v i j 1 =
      ((if i=v then if j=u then coeff (Nat.cast (R := K) n-Nat.cast (R := K) m) *
          current (u,v) (-1) else 0 else 0) +
        (if j=i then coeff (traceOfUnit K (u,v)) * current (i,i) (-1) else 0)) +
      ((if i=u then if j=v then coeff (Nat.cast (R := K) n-Nat.cast (R := K) m) *
          current (u,v) (-1) else 0 else 0) +
        (if j=i then coeff (traceOfUnit K (u,v)) * current (i,i) (-1) else 0)) := by
  unfold centralTerms
  rw [coc_one, coc_one, Semiring.left_distrib, signed_eq_coeff]
  simp only [← Semiring.mul_assoc, ← coeff_mul, weighted_pairing_first, weighted_pairing_second,
    coeff_add, Semiring.right_distrib]
  congr 1
  · congr 1
    · by_cases hi : i=v <;> by_cases hj : j=u <;>
        simp [hi, hj, coeff_zero, Semiring.zero_mul]
    · by_cases h : j=i <;> simp [h, coeff_zero, Semiring.zero_mul]
  · congr 1
    · by_cases hi : i=u <;> by_cases hj : j=v <;>
        simp [hi, hj, coeff_zero, Semiring.zero_mul]
    · by_cases h : j=i <;> simp [h, coeff_zero, Semiring.zero_mul]

private theorem centralTerms_sum_one (u v : Index m n) :
    ((𝓛).map (fun i => ((𝓛).map (fun j => coeff (s j) * centralTerms (K := K) u v i j 1)).sum)).sum =
      centralRemainder u v + centralRemainder u v := by
  simp only [centralTerms_point, sumAdd, SugawaraZeroMode.sum_constIte]
  unfold centralRemainder identityCurrent
  rw [← leftSum]
  congr 1 <;> congr 1
  · rw [sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u),
      sumPoint _ v _ (List.nodup_finRange _) (List.mem_finRange v)]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact sumPoint _ i _ (List.nodup_finRange _) (List.mem_finRange i)
  · rw [sumPoint _ v _ (List.nodup_finRange _) (List.mem_finRange v),
      sumPoint _ u _ (List.nodup_finRange _) (List.mem_finRange u)]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact sumPoint _ i _ (List.nodup_finRange _) (List.mem_finRange i)

private theorem centralTerms_sum_nonone (u v : Index m n) (r : Int) (hr : r ≠ 1) :
    ((𝓛).map (fun i => ((𝓛).map (fun j => coeff (s j) * centralTerms (K := K) u v i j r)).sum)).sum = 0 := by
  have hc : r+(-1 : Int) ≠ 0 := by omega
  simp [centralTerms, coc, cocycle, hc, coeff_zero, Semiring.zero_mul, sign_zero,
    AddCommMonoid.zero_add, Semiring.mul_zero, sumZeros]

private theorem critical_cancel (u v : Index m n) :
    loopRemainder (K := K) u v (-1) + centralRemainder u v = 0 := by
  have h : Nat.cast (R := K) n - Nat.cast (R := K) m =
      -(Nat.cast (R := K) m - Nat.cast (R := K) n) := by grind
  unfold loopRemainder centralRemainder
  rw [h, coeff_neg, Ring.neg_mul]
  grind

private theorem identityCurrent_in_ideal (r : Int) (hr : 0 ≤ r) :
    VacuumIdeal (identityCurrent (K := K) (m := m) (n := n) r) := by
  unfold identityCurrent
  generalize 𝓛 = ls
  induction ls with
  | nil => exact .zero
  | cons i ls ih => exact .add (.generator (i,i) r hr) ih

private theorem loopRemainder_in_ideal (u v : Index m n) (r : Int) (hr : 0 ≤ r) :
    VacuumIdeal (loopRemainder (K := K) u v r) := by
  unfold loopRemainder
  rw [AddCommGroup.sub_eq_add_neg]
  exact .add (.leftMul _ (.generator _ r hr)) (.neg (.leftMul _ (identityCurrent_in_ideal r hr)))

/-- The nonzero positive modes annihilate the quadratic vector in the
vacuum, including the trace direction in equal rank. -/
theorem quadratic_positive_mode (u v : Index m n) (r : Int) (hr : 1 ≤ r) :
    VacuumIdeal (bracket (ep u v) false (current (K := K) (u,v) r) quadraticElement) := by
  have h := positive_bracket_normal_form (K := K) u v r hr
  rw [leftDouble_sum_formula] at h
  by_cases h₁ : r=1
  · subst r
    rw [centralTerms_sum_one] at h
    change ModVacuum _ (loopRemainder u v (-1)+loopRemainder u v (-1)+
      (centralRemainder u v+centralRemainder u v)) at h
    have hc := critical_cancel (K := K) u v
    have hz : loopRemainder (K := K) u v (-1)+loopRemainder u v (-1)+
        (centralRemainder u v+centralRemainder u v) = 0 := by grind
    rw [hz] at h
    simpa only [ModVacuum, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero] using h
  · rw [centralTerms_sum_nonone _ _ _ h₁, Semiring.add_zero] at h
    have hloop := loopRemainder_in_ideal (K := K) u v (r-2) (by omega)
    have hsum : VacuumIdeal (loopRemainder (K := K) u v (r-2)+loopRemainder u v (r-2)) :=
      .add hloop hloop
    have htotal := VacuumIdeal.add h hsum
    rwa [AddCommGroup.sub_add_cancel] at htotal

private theorem sign_pair_value (a b : Bool) (x y : 𝒱) :
    sg a (sg b x * sg a y) = sg b (x*y) := by
  cases a <;> cases b <;>
    simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

theorem quadraticElement_eq_trace :
    quadraticElement (K := K) (m := m) (n := n) =
      SugawaraZeroMode.supertrace (mMul (SugawaraZeroMode.modeMatrix (-1))
        (SugawaraZeroMode.modeMatrix (-1))) := by
  unfold quadraticElement SugawaraZeroMode.supertrace mMul SugawaraZeroMode.modeMatrix
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← SugawaraZeroMode.signed_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [sign_pair_value, signed_eq_coeff]
  rfl

theorem quadratic_zero_mode (u v : Index m n) :
    bracket (ep u v) false (current (K := K) (u,v) 0) quadraticElement = 0 := by
  rw [quadraticElement_eq_trace]
  apply SugawaraZeroMode.supertrace_covariant_commutes
  exact SugawaraZeroMode.covariant_mul _ _ _ _ _
    (SugawaraZeroMode.covariant_modeMatrix u v (-1)) (SugawaraZeroMode.covariant_modeMatrix u v (-1))

private theorem quadratic_multiplication_in_ideal (u v : Index m n) (r : Int) (hr : 0 ≤ r) :
    VacuumIdeal (current (K := K) (u,v) r * quadraticElement) := by
  have hb : VacuumIdeal (bracket (ep u v) false (current (K := K) (u,v) r) quadraticElement) := by
    by_cases h : r=0
    · subst r
      rw [quadratic_zero_mode]
      exact .zero
    · exact quadratic_positive_mode u v r (by omega)
  have he := VacuumIdeal.add hb
    (.leftMul (quadraticElement (K := K) (m := m) (n := n)) (.generator (u,v) r hr))
  change VacuumIdeal (current (K := K) (u,v) r * quadraticElement -
    sg (ep u v && false) (quadraticElement * current (u,v) r) +
    quadraticElement * current (u,v) r) at he
  simpa only [Bool.and_false, PBWSupercommutator.signed, Bool.false_eq_true, ite_false,
    AddCommGroup.sub_add_cancel] using he

/-- The order-two Segal–Sugawara vector in the column-sign convention.
The right-normal-ordering correction is the identity current at `-2`. -/
def quadraticSugawara : 𝒱 := quadraticElement + identityCurrent (-2)

theorem quadratic_sugawara_singular :
    Singular (vacuumClass (quadraticSugawara (K := K) (m := m) (n := n))) := by
  intro a r hr
  rcases a with ⟨u,v⟩
  change vacuumClass (current (u,v) r * quadraticSugawara) = vacuumClass 0
  apply Quotient.sound
  change VacuumIdeal (current (u,v) r * quadraticSugawara - 0)
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero]
  unfold quadraticSugawara
  rw [Semiring.left_distrib, CriticalAffineVacuum.identityCurrent_commutes (u,v) r (-2)]
  exact .add (quadratic_multiplication_in_ideal _ _ _ hr) (.leftMul _ (.generator _ r hr))

end AffineQuadraticSugawara

#print axioms AffineQuadraticSugawara.positive_bracket_normal_form

#print axioms AffineQuadraticSugawara.leftDouble_sum_formula

#print axioms AffineQuadraticSugawara.quadratic_positive_mode

#print axioms AffineQuadraticSugawara.quadratic_sugawara_singular
