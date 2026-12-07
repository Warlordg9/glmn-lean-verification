import SymmetricOffDiagonal

/-! The actual paired Hamiltonian, split into its degree-preserving
diagonal operator and a strictly higher off-diagonal remainder. -/
namespace SymmetricOffDiagonalHamiltonian

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricHamiltonian
open SuperTensorTrace (summation)

attribute [local instance] Semiring.natCast
set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}
local notation "I" => Fin (m+n)
local notation "𝒮" => symmetricRelations (K := K) m n

abbrev unitDegree (a : Root m n) := ClassicalCentralizer.offDiagonalDegree a

/-- All terms have at least the indicated off-diagonal degree. -/
inductive High (k : Nat) : S K m n → Prop
  | zero : High k 0
  | add {x y : S K m n} : High k x → High k y → High k (x+y)
  | scale (a : K) {x : S K m n} : High k x → High k ((coeff a : S K m n)*x)
  | word (w : RootList m n) : k ≤ degree w → High k (sWord w)

omit [IsCharP K 0] in
theorem High.mono {k l : Nat} {x : S K m n} (h : High k x) (le : l ≤ k) : High l x := by
  induction h with
  | zero => exact .zero
  | add h₁ h₂ ih₁ ih₂ => exact .add ih₁ ih₂
  | scale a h ih => exact .scale a ih
  | word w hw => exact .word w (Nat.le_trans le hw)

omit [IsCharP K 0] in
theorem High.neg {k : Nat} {x : S K m n} (h : High k x) : High k (-x) := by
  have v := High.scale (-1 : K) h
  change High k ((coeff (-1 : K) : S K m n)*x) at v
  rwa [coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul] at v

omit [IsCharP K 0] in
theorem High.signed {k : Nat} {x : S K m n} (b : Bool) (h : High k x) :
    High k (usigned b x) := by
  cases b
  · exact h
  · exact h.neg

omit [IsCharP K 0] in
theorem High.mul_word {k : Nat} {x : S K m n} (h : High k x) (w : RootList m n) :
    High (k+degree w) (x*sWord w) := by
  induction h with
  | zero => rw [Semiring.zero_mul]; exact .zero
  | add h₁ h₂ ih₁ ih₂ => rw [Semiring.right_distrib]; exact .add ih₁ ih₂
  | scale a h ih => rw [Semiring.mul_assoc]; exact .scale a ih
  | word u hu =>
    rw [← sWord_append]
    exact .word _ (by rw [degree_append]; omega)

omit [IsCharP K 0] in
theorem High.word_mul {k : Nat} {x : S K m n} (h : High k x) (w : RootList m n) :
    High (degree w+k) (sWord w*x) := by
  induction h with
  | zero => rw [Semiring.mul_zero]; exact .zero
  | add h₁ h₂ ih₁ ih₂ => rw [Semiring.left_distrib]; exact .add ih₁ ih₂
  | scale a h ih =>
    rw [← Semiring.mul_assoc, ← coeff_central _ a (sWord w), Semiring.mul_assoc]
    exact .scale a ih
  | word u hu =>
    rw [← sWord_append]
    exact .word _ (by rw [degree_append]; omega)

theorem High.project_zero {k : Nat} {x : S K m n} (h : High k x)
    (P : RootList m n → Bool) (perm : ∀ a b, List.Perm a b → P a = P b)
    (below : ∀ w, P w = true → degree w < k) :
    project (fun w => P w.val) x = 0 := by
  induction h with
  | zero => exact SymmetricOffDiagonal.project_zero _
  | add h₁ h₂ ih₁ ih₂ => rw [project_add, ih₁, ih₂, AddCommMonoid.zero_add]
  | scale a h ih => rw [project_scale, ih, Semiring.mul_zero]
  | word a ha =>
    rw [project_word _ P (fun _ => rfl) perm]
    have no : P a = false := by
      cases h : P a
      · rfl
      · have hb := below a h
        omega
    rw [no]
    rfl

omit [IsCharP K 0] in
theorem diagonal_commutes (i : I) (x : S K m n) : sGen (i,i)*x = x*sGen (i,i) := by
  have h := generator_twist_commutes (K := K) (i,i) x
  have p : rootParity ((i,i) : Root m n) = false := Bool.xor_self _
  rw [p, twist_even] at h
  exact h

omit [IsCharP K 0] in
private theorem dcoord_commutes (i : I) (x : S K m n) :
    diagonalCoordinate i*x = x*diagonalCoordinate i := by
  have d := diagonal_commutes i x
  unfold diagonalCoordinate
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) i with
  | false => exact d
  | true =>
    simpa [PBWSpanning.signed, sGen, Ring.neg_mul, Ring.mul_neg] using congrArg (fun z : S K m n => -z) d

omit [IsCharP K 0] in
private theorem linear_terms (a b : Root m n) :
    linearBracket (K := K) a b =
      (if a.2=b.1 then sGen (a.1,b.2) else 0) +
      usigned (!(rootParity a && rootParity b)) (if b.2=a.1 then sGen (b.1,a.2) else 0) := by
  have s (p : Bool) (e : Expr K (Root m n)) :
      mk (S := 𝒮) (TensorPresentation.signed p e) = usigned p (mk (S := 𝒮) e) := by cases p <;> rfl
  unfold linearBracket bracketOfUnits
  rw [mk_add, s]
  by_cases h : a.2=b.1 <;> by_cases q : b.2=a.1 <;> simp only [h, q, ite_true, ite_false, mk_scalar, coeff_zero]
  all_goals rfl

omit [IsCharP K 0] in
private theorem high_pair_word (u z : Root m n) (hu : u.1 ≠ u.2) (hz : z.1 ≠ z.2) :
    High 2 (sGen (K := K) u*sGen z) := by
  have eq : sWord (K := K) [u,z] = sGen u*sGen z := by
    simp only [sWord_cons, show sWord (K := K) ([] : RootList m n) = 1 from rfl, Semiring.mul_one]
  rw [← eq]
  exact .word _ (by simp [degree_cons, degree_nil, ClassicalCentralizer.offDiagonalDegree, hu, hz])

omit [IsCharP K 0] in
private theorem high_factor_linear (u a b : Root m n) (hu : u.1 ≠ u.2) (notOpp : b ≠ (a.2,a.1)) :
    High 2 (sGen (K := K) u * linearBracket a b) := by
  rw [linear_terms, Semiring.left_distrib]
  apply High.add
  · by_cases eq : a.2=b.1
    · rw [ite_eq_left eq]
      apply high_pair_word _ _ hu
      intro diag
      exact notOpp (Prod.ext eq.symm diag.symm)
    · rw [ite_eq_right eq, Semiring.mul_zero]
      exact .zero
  · have right :
        High 2 (sGen (K := K) u * (if b.2=a.1 then sGen (b.1,a.2) else 0)) := by
      by_cases eq : b.2=a.1
      · rw [ite_eq_left eq]
        apply high_pair_word _ _ hu
        intro diag
        exact notOpp (Prod.ext diag eq)
      · rw [ite_eq_right eq, Semiring.mul_zero]
        exact .zero
    cases !(rootParity a && rootParity b)
    · exact right
    · simp only [PBWSupercommutator.signed, ite_true, Ring.mul_neg]
      exact right.neg

omit [IsCharP K 0] in
private theorem high_other_pair (i j : I) (h : i ≠ j) (a : Root m n)
    (hf : a ≠ (i,j)) (hr : a ≠ (j,i)) :
    High 2 (signedQuadraticHamiltonian (K := K) i j (sGen a)) := by
  unfold signedQuadraticHamiltonian
  change High 2 (usigned _ (quadraticHamiltonian i j (sGen (K := K) a)))
  apply High.signed
  change High 2 (quadraticHamiltonian i j (gen (S := 𝒮) a))
  rw [quadraticHamiltonian_generator]
  apply High.add
  · exact high_factor_linear (i,j) (j,i) a h hf
  · change High 2 (usigned _ (sGen (K := K) (j,i) * linearBracket (i,j) a))
    exact High.signed _ (high_factor_linear (j,i) (i,j) a (Ne.symm h) hr)

def pairWeight (i j : I) (w : RootList m n) : K :=
  (w.count (j,i) : K) - (w.count (i,j) : K)

def pairLead (i j : I) (w : RootList m n) : S K m n :=
  (coeff (pairWeight i j w) : S K m n)*(diagonalCoordinate i-diagonalCoordinate j)

omit [IsCharP K 0] in
private theorem lead_central (i j : I) (w : RootList m n) (x : S K m n) :
    pairLead i j w*x = x*pairLead i j w := by
  have comm : (diagonalCoordinate i-diagonalCoordinate j)*x =
      x*(diagonalCoordinate i-diagonalCoordinate j) := by
    simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Semiring.left_distrib,
      Ring.neg_mul, Ring.mul_neg, dcoord_commutes]
  unfold pairLead
  rw [Semiring.mul_assoc, comm, ← Semiring.mul_assoc (coeff _), coeff_central _ _ x, Semiring.mul_assoc]

omit [IsCharP K 0] in
private theorem signedQ_coeff (i j : I) (c : K) :
    signedQuadraticHamiltonian (K := K) i j (coeff c) = 0 := by
  unfold signedQuadraticHamiltonian
  rw [quadraticHamiltonian_coeff]
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) j <;>
    simp [PBWSpanning.signed, AddCommGroup.neg_zero]

omit [IsCharP K 0] in
theorem signedQ_leibniz (i j : I) (x y : S K m n) :
    signedQuadraticHamiltonian i j (x*y) =
      signedQuadraticHamiltonian i j x*y + x*signedQuadraticHamiltonian i j y := by
  unfold signedQuadraticHamiltonian
  rw [quadraticHamiltonian_leibniz]
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) j <;>
    simp [PBWSpanning.signed, AddCommGroup.neg_add, Ring.neg_mul, Ring.mul_neg]

omit [IsCharP K 0] in
private theorem lead_cons (i j : I) (a : Root m n) (w : RootList m n) :
    pairLead (K := K) i j (a::w) = pairLead i j [a] + pairLead i j w := by
  have weight : pairWeight (K := K) i j (a::w) = pairWeight i j [a] + pairWeight i j w := by
    unfold pairWeight
    by_cases h₁ : a=(j,i) <;> by_cases h₂ : a=(i,j) <;>
      simp [List.count_cons, h₁, h₂, Semiring.natCast_succ, Semiring.natCast_zero] <;> grind
  unfold pairLead
  rw [weight, coeff_add, Semiring.right_distrib]

omit [IsCharP K 0] in
private theorem generator_remainder (i j : I) (h : i≠j) (a : Root m n) :
    High (unitDegree a+1)
      (signedQuadraticHamiltonian i j (sGen (K := K) a) - pairLead i j [a]*sGen a) := by
  by_cases hf : a=(i,j)
  · subst a
    have e : (i,j) ≠ ((j,i) : Root m n) := fun h' => h (congrArg Prod.fst h')
    have weight : pairWeight (K := K) i j [(i,j)] = -1 := by
      simp [pairWeight, e, Semiring.natCast_zero, Semiring.natCast_one, AddCommGroup.sub_eq_add_neg,
        AddCommMonoid.zero_add]
    have rule : signedQuadraticHamiltonian i j (sGen (K := K) (i,j)) =
        sGen (i,j)*(diagonalCoordinate j-diagonalCoordinate i) := signedQuadraticHamiltonian_forward i j h
    unfold pairLead
    rw [weight, rule,
      coeff_neg, coeff_one, Ring.neg_mul, Semiring.one_mul, Ring.neg_mul]
    have e : sGen (K := K) (i,j)*(diagonalCoordinate j-diagonalCoordinate i) =
        -(diagonalCoordinate i-diagonalCoordinate j)*sGen (i,j) := by
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
        AddCommGroup.neg_add, AddCommGroup.neg_neg, Ring.neg_mul, Ring.mul_neg, dcoord_commutes]
      grind
    rw [e, Ring.neg_mul, AddCommGroup.sub_self]
    exact .zero
  · by_cases hr : a=(j,i)
    · subst a
      have e : (j,i) ≠ ((i,j) : Root m n) := fun h' => h (congrArg Prod.snd h')
      have weight : pairWeight (K := K) i j [(j,i)] = 1 := by
        simp [pairWeight, e, Semiring.natCast_zero, Semiring.natCast_one, AddCommGroup.sub_eq_add_neg,
          AddCommGroup.neg_zero, AddCommMonoid.add_zero]
      have rule : signedQuadraticHamiltonian i j (sGen (K := K) (j,i)) =
          sGen (j,i)*(diagonalCoordinate i-diagonalCoordinate j) := signedQuadraticHamiltonian_reverse i j h
      unfold pairLead
      rw [weight, rule, coeff_one, Semiring.one_mul]
      have e : sGen (K := K) (j,i)*(diagonalCoordinate i-diagonalCoordinate j) =
          (diagonalCoordinate i-diagonalCoordinate j)*sGen (j,i) := by
        simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
          Ring.neg_mul, Ring.mul_neg, dcoord_commutes]
      rw [e, AddCommGroup.sub_self]
      exact .zero
    · have weight : pairWeight (K := K) i j [a] = 0 := by
        simp [pairWeight, hf, hr, Semiring.natCast_zero, AddCommGroup.sub_self]
      unfold pairLead
      rw [weight, coeff_zero, Semiring.zero_mul, Semiring.zero_mul]
      have eq : ∀ x : S K m n, x-0=x := by
        intro x
        simp [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
      rw [eq]
      apply (high_other_pair i j h a hf hr).mono
      unfold unitDegree ClassicalCentralizer.offDiagonalDegree
      split <;> omega

omit [IsCharP K 0] in
/-- The diagonal linear multiplier determines the exact lowest
off-diagonal term of the paired quadratic Hamiltonian on each word. -/
theorem paired_word_remainder (i j : I) (h : i≠j) (w : RootList m n) :
    High (degree w+1)
      (signedQuadraticHamiltonian i j (sWord (K := K) w) - pairLead i j w*sWord w) := by
  induction w with
  | nil =>
    change High 1 (signedQuadraticHamiltonian i j (coeff (1 : K)) -
      pairLead i j ([] : RootList m n)*1)
    rw [signedQ_coeff]
    have weight : pairWeight (K := K) i j ([] : RootList m n) = 0 := by
      simp [pairWeight, Semiring.natCast_zero, AddCommGroup.sub_self]
    unfold pairLead
    rw [weight, coeff_zero, Semiring.zero_mul, Semiring.zero_mul, AddCommGroup.sub_self]
    exact .zero
  | cons a w ih =>
    let A : S K m n := sGen a
    let W : S K m n := sWord w
    let Q := signedQuadraticHamiltonian (K := K) i j
    let L := pairLead (K := K) i j [a]
    let M := pairLead (K := K) i j w
    have ha := (generator_remainder (K := K) i j h a).mul_word w
    have hw := ih.word_mul [a]
    have ha' : High (degree (a::w)+1) ((Q A-L*A)*W) := by
      rw [degree_cons]
      exact (by omega : (unitDegree a+1)+degree w = unitDegree a+degree w+1) ▸ ha
    have hw' : High (degree (a::w)+1) (A*(Q W-M*W)) := by
      have single : sWord (K := K) [a] = A := Semiring.mul_one _
      rw [single] at hw
      rw [degree_cons]
      change High (unitDegree a+(degree w+1)) _
      exact hw
    have eq : Q (A*W) - (L+M)*(A*W) = (Q A-L*A)*W + A*(Q W-M*W) := by
      have leibniz : Q (A*W) = Q A*W+A*Q W := signedQ_leibniz i j A W
      rw [leibniz]
      simp only [AddCommGroup.sub_eq_add_neg, Semiring.right_distrib, Semiring.left_distrib,
        Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc]
      have central : A*(M*W) = M*(A*W) := by
        rw [← Semiring.mul_assoc, ← lead_central i j w A, Semiring.mul_assoc]
      rw [central]
      grind
    rw [sWord_cons, lead_cons]
    change High (degree (a::w)+1) (Q (A*W)-(L+M)*(A*W))
    rw [eq]
    exact .add ha' hw'

end SymmetricOffDiagonalHamiltonian

#print axioms SymmetricOffDiagonalHamiltonian.paired_word_remainder
