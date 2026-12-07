import SymmetricHamiltonian

/-! Translations of the concrete symmetric superalgebra and the
ordinary and frozen actions of linear Hamiltonians. -/
namespace SymmetricTranslation

open Lean.Grind TensorPresentation SymmetricHamiltonian

variable {K : Type} [CommRing K] {m n : Nat}

local notation "𝒮" => symmetricRelations (K := K) m n

abbrev Offset (K : Type) (m n : Nat) := Root m n → K

def evenOffset (c : Offset K m n) (a : Root m n) : K :=
  if rootParity a then 0 else c a

def shiftModel (c : Offset K m n) : Model 𝒮 (Symmetric K m n) where
  c := coeff
  g a := gen a + coeff (evenOffset c a)
  map_zero := coeff_zero _
  map_one := coeff_one _
  map_add := coeff_add _
  map_neg := coeff_neg _
  map_mul := coeff_mul _
  central := coeff_central _
  equations a b := by
    let x := gen (S := 𝒮) a
    let y := gen (S := 𝒮) b
    change (x + coeff (evenOffset c a)) * (y + coeff (evenOffset c b)) =
      (if rootParity a && rootParity b then -((y + coeff (evenOffset c b)) * (x + coeff (evenOffset c a)))
       else (y + coeff (evenOffset c b)) * (x + coeff (evenOffset c a))) + 0
    have swap := defining_relation 𝒮 a b
    change x*y = (if rootParity a && rootParity b then -(y*x) else y*x) + 0 at swap
    cases ha : rootParity a <;> cases hb : rootParity b <;>
      simp only [evenOffset, ha, hb, Bool.false_eq_true, ite_false, ite_true, Bool.false_and,
        Bool.true_and, coeff_zero, AddCommMonoid.add_zero] at swap ⊢
    · simp only [Semiring.left_distrib, Semiring.right_distrib]
      rw [swap, coeff_central _ (c a) y, coeff_central _ (c b) x,
        coeff_central _ (c a) (coeff (c b))]
      grind
    · rw [Semiring.right_distrib, Semiring.left_distrib, swap, coeff_central _ (c a) y]
    · rw [Semiring.left_distrib, Semiring.right_distrib, swap, coeff_central _ (c b) x]
    · exact swap

def shift (c : Offset K m n) (x : Symmetric K m n) : Symmetric K m n :=
  realize 𝒮 (shiftModel c) x

theorem shift_coeff (c : Offset K m n) (k : K) :
    shift c (coeff (S := 𝒮) k) = coeff k :=
  realize_coeff _ _ _

theorem shift_gen (c : Offset K m n) (a : Root m n) :
    shift c (gen (S := 𝒮) a) = gen a + coeff (evenOffset c a) :=
  realize_gen _ _ _

theorem shift_add (c : Offset K m n) (x y : Symmetric K m n) :
    shift c (x+y) = shift c x + shift c y := realize_add _ _ _ _

theorem shift_mul (c : Offset K m n) (x y : Symmetric K m n) :
    shift c (x*y) = shift c x * shift c y := realize_mul _ _ _ _

theorem shift_neg (c : Offset K m n) (x : Symmetric K m n) :
    shift c (-x) = -shift c x := realize_neg _ _ _

private theorem offset_add (c d : Offset K m n) (a : Root m n) :
    evenOffset (fun i => c i+d i) a = evenOffset c a + evenOffset d a := by
  cases h : rootParity a <;> simp [evenOffset, h, AddCommMonoid.zero_add]

private theorem offset_neg (c : Offset K m n) (a : Root m n) :
    evenOffset (fun i => -c i) a = -evenOffset c a := by
  cases h : rootParity a <;> simp [evenOffset, h, AddCommGroup.neg_zero]

theorem shift_compose (c d : Offset K m n) (x : Symmetric K m n) :
    shift c (shift d x) = shift (fun i => c i+d i) x := by
  refine Quot.inductionOn x ?_
  intro e
  change shift c (shift d (mk (S := 𝒮) e)) = shift (fun i => c i+d i) (mk e)
  induction e with
  | scalar k => simp only [mk_scalar, shift_coeff]
  | generator a =>
    change shift c (shift d (gen (S := 𝒮) a)) = shift (fun i => c i+d i) (gen a)
    rw [shift_gen d, shift_add, shift_coeff, shift_gen c, shift_gen, offset_add, coeff_add,
      AddCommMonoid.add_assoc]
  | add x y hx hy => simp only [mk_add, shift_add, hx, hy]
  | neg x hx => simp only [mk_neg, shift_neg, hx]
  | mul x y hx hy => simp only [mk_mul, shift_mul, hx, hy]

theorem shift_zero (x : Symmetric K m n) :
    shift (fun _ => 0) x = x := by
  refine Quot.inductionOn x ?_
  intro e
  change shift (fun _ => 0) (mk (S := 𝒮) e) = mk e
  induction e with
  | scalar k => exact shift_coeff _ _
  | generator a =>
    change shift (fun _ => 0) (gen (S := 𝒮) a) = gen a
    rw [shift_gen]
    cases h : rootParity a <;> simp [evenOffset, h, AddCommMonoid.add_zero]
  | add x y hx hy => simp only [mk_add, shift_add, hx, hy]
  | neg x hx => simp only [mk_neg, shift_neg, hx]
  | mul x y hx hy => simp only [mk_mul, shift_mul, hx, hy]

theorem shift_inverse (c : Offset K m n) (x : Symmetric K m n) :
    shift c (shift (fun a => -c a) x) = x := by
  rw [shift_compose]
  simpa only [AddCommGroup.add_neg_cancel] using shift_zero x

theorem shift_twist (c : Offset K m n) (p : Bool) (x : Symmetric K m n) :
    shift c (twist p x) = twist p (shift c x) := by
  refine Quot.inductionOn x ?_
  intro e
  change shift c (twist p (mk (S := 𝒮) e)) = twist p (shift c (mk e))
  induction e with
  | scalar k => simp only [mk_scalar, twist_coeff, shift_coeff]
  | generator a =>
    change shift c (twist p (gen (S := 𝒮) a)) = twist p (shift c (gen a))
    rw [twist_gen, shift_gen, twist_add, twist_gen, twist_coeff]
    cases ha : rootParity a <;> cases p <;>
      simp [PBWSpanning.signed, evenOffset, ha, shift_gen, shift_neg, AddCommMonoid.add_zero]
  | add x y hx hy => simp only [mk_add, shift_add, twist_add, hx, hy]
  | neg x hx => simp only [mk_neg, shift_neg, twist_neg, hx]
  | mul x y hx hy => simp only [mk_mul, shift_mul, twist_mul, hx, hy]

/-- Conjugate the ordinary linear Hamiltonian by translation. -/
def transported (c : Offset K m n) (a : Root m n) (x : Symmetric K m n) :
    Symmetric K m n :=
  shift c (hamiltonian a (shift (fun b => -c b) x))

theorem transported_add (c : Offset K m n) (a : Root m n) (x y : Symmetric K m n) :
    transported c a (x+y) = transported c a x + transported c a y := by
  simp only [transported, shift_add, hamiltonian_add]

theorem transported_coeff (c : Offset K m n) (a : Root m n) (k : K) :
    transported c a (coeff (S := 𝒮) k) = 0 := by
  simp only [transported, shift_coeff, hamiltonian_coeff]
  exact shift_coeff _ 0

theorem transported_leibniz (c : Offset K m n) (a : Root m n) (x y : Symmetric K m n) :
    transported c a (x*y) =
      transported c a x * y + twist (rootParity a) x * transported c a y := by
  unfold transported
  rw [shift_mul, hamiltonian_leibniz, shift_add, shift_mul, shift_mul,
    shift_inverse, shift_twist, shift_inverse]

def bracketConstant (c : Offset K m n) (a b : Root m n) : K :=
  (if a.2 = b.1 then evenOffset c (a.1,b.2) else 0) +
  PBWSpanning.signed (!(rootParity a && rootParity b))
    (if b.2 = a.1 then evenOffset c (b.1,a.2) else 0)

private theorem shift_linearBracket (c : Offset K m n) (a b : Root m n) :
    shift c (linearBracket a b) = linearBracket a b + coeff (bracketConstant c a b) := by
  have move (d : Bool) (u v : Symmetric K m n) :
      PBWSpanning.signed d (u+v) = PBWSpanning.signed d u + PBWSpanning.signed d v := by
    cases d <;> simp [PBWSpanning.signed, AddCommGroup.neg_add]
  have sg (p : Bool) (e : Expr K (Root m n)) :
      mk (S := 𝒮) (TensorPresentation.signed p e) = PBWSpanning.signed p (mk e) := by
    cases p <;> rfl
  have sigShift (d : Bool) (x : Symmetric K m n) :
      shift c (PBWSpanning.signed d x) = PBWSpanning.signed d (shift c x) := by
    cases d <;> simp [PBWSpanning.signed, shift_neg]
  have sigCoeff (d : Bool) (k : K) :
      coeff (S := 𝒮) (PBWSpanning.signed d k) = PBWSpanning.signed d (coeff k) := by
    cases d <;> simp [PBWSpanning.signed, coeff_neg]
  have term (p : Prop) [Decidable p] (r : Root m n) :
      shift c (mk (S := 𝒮) (if p then .generator r else .scalar 0)) =
      mk (if p then .generator r else .scalar 0) + coeff (if p then evenOffset c r else 0) := by
    by_cases h : p
    · simp only [h, ite_true]
      exact shift_gen c r
    · simp only [h, ite_false, mk_scalar, coeff_zero, AddCommMonoid.zero_add]
      rfl
  unfold linearBracket bracketConstant
  simp only [mk_add, sg, shift_add, sigShift, term, move, coeff_add, sigCoeff]
  grind

theorem transported_generator (c : Offset K m n) (a b : Root m n) :
    transported c a (gen (S := 𝒮) b) = linearBracket a b + coeff (bracketConstant c a b) := by
  unfold transported
  rw [shift_gen, hamiltonian_add, hamiltonian_coeff, AddCommMonoid.add_zero,
    hamiltonian_generator, shift_linearBracket]


/-- The diagonal translation \(E \mapsto E+\mu\) in the column-sign convention. -/
def diagonalOffset (mu : Fin (m+n) → K) (a : Root m n) : K :=
  if a.1 = a.2 then
    PBWSpanning.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) a.1) (mu a.1)
  else 0

theorem even_diagonalOffset (mu : Fin (m+n) → K) (a : Root m n) :
    evenOffset (diagonalOffset mu) a = diagonalOffset mu a := by
  by_cases hab : a.1 = a.2
  · have ha : rootParity a = false := by simp [rootParity, hab]
    simp [evenOffset, ha]
  · simp [diagonalOffset, hab, evenOffset]

theorem diagonal_frozen_opposite (mu : Fin (m+n) → K) (i j : Fin (m+n)) :
    bracketConstant (diagonalOffset mu) (i,j) (j,i) =
      PBWSpanning.signed (MatrixSuperalgebra.coordinateParity (m := m) (n := n) i)
        (mu i - mu j) := by
  simp only [bracketConstant, eq_self, ite_true,
    even_diagonalOffset, diagonalOffset, rootParity]
  cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) i <;>
    cases MatrixSuperalgebra.coordinateParity (m := m) (n := n) j <;>
    simp [PBWSpanning.signed, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add,
      AddCommGroup.neg_neg]

/-- Difference of the translated and ordinary linear Hamiltonians. -/
def frozen (c : Offset K m n) (a : Root m n) (x : Symmetric K m n) : Symmetric K m n :=
  transported c a x - hamiltonian a x

theorem frozen_generator (c : Offset K m n) (a b : Root m n) :
    frozen c a (gen (S := 𝒮) b) = coeff (bracketConstant c a b) := by
  rw [frozen, transported_generator, hamiltonian_generator]
  grind

theorem frozen_add (c : Offset K m n) (a : Root m n) (x y : Symmetric K m n) :
    frozen c a (x+y) = frozen c a x + frozen c a y := by
  simp only [frozen, transported_add, hamiltonian_add]
  grind

theorem frozen_leibniz (c : Offset K m n) (a : Root m n) (x y : Symmetric K m n) :
    frozen c a (x*y) = frozen c a x * y + twist (rootParity a) x * frozen c a y := by
  simp only [frozen, transported_leibniz, hamiltonian_leibniz, AddCommGroup.sub_eq_add_neg,
    Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg]
  grind

theorem frozen_coeff (c : Offset K m n) (a : Root m n) (k : K) :
    frozen c a (coeff (S := 𝒮) k) = 0 := by
  rw [frozen, transported_coeff, hamiltonian_coeff, AddCommGroup.sub_self]


private theorem scale_bracketConstant (t : K) (c : Offset K m n) (a b : Root m n) :
    bracketConstant (fun i => t*c i) a b = t * bracketConstant c a b := by
  have offsets (i : Root m n) : evenOffset (fun i => t*c i) i = t*evenOffset c i := by
    cases h : rootParity i <;> simp [evenOffset, h, Semiring.mul_zero]
  have term (p : Prop) [Decidable p] (x : K) :
      (if p then t*x else 0) = t*(if p then x else 0) := by
    by_cases h : p <;> simp [h, Semiring.mul_zero]
  simp only [bracketConstant, offsets, term, Semiring.left_distrib]
  cases rootParity a && rootParity b <;> simp [PBWSpanning.signed, Ring.mul_neg]

private theorem additive_neg {R : Type} [Ring R] (f : R → R)
    (add : ∀ a b, f (a+b) = f a+f b) (zero : f 0 = 0) (x : R) :
    f (-x) = -f x := by
  have h := add x (-x)
  rw [AddCommGroup.add_neg_cancel, zero] at h
  have h' := congrArg (fun z => -f x + z) h
  rw [← AddCommMonoid.add_assoc, AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add,
    AddCommMonoid.add_zero] at h'
  exact h'.symm

/-- The transported pencil is affine in the parameter on every
polynomial, for each linear Hamiltonian. -/
theorem linear_pencil (t : K) (c : Offset K m n) (a : Root m n) (x : Symmetric K m n) :
    transported (fun i => t*c i) a x =
      hamiltonian a x + coeff t * frozen c a x := by
  have hn := additive_neg (hamiltonian (K := K) a) (hamiltonian_add a)
    (hamiltonian_coeff a (0 : K))
  have fn := additive_neg (frozen c a) (frozen_add c a) (frozen_coeff c a (0 : K))
  have tn := additive_neg (transported (fun i => t*c i) a) (transported_add _ a)
    (transported_coeff _ a (0 : K))
  refine Quot.inductionOn x ?_
  intro e
  change transported (fun i => t*c i) a (mk (S := 𝒮) e) =
    hamiltonian a (mk e) + coeff t * frozen c a (mk e)
  induction e with
  | scalar b =>
    simp only [mk_scalar, transported_coeff, hamiltonian_coeff, frozen_coeff, Semiring.mul_zero,
      AddCommMonoid.zero_add]
  | generator b =>
    change transported (fun i => t*c i) a (gen (S := 𝒮) b) =
      hamiltonian a (gen b) + coeff t * frozen c a (gen b)
    rw [transported_generator, hamiltonian_generator, frozen_generator, scale_bracketConstant, coeff_mul]
  | add x y hx hy =>
    simp only [mk_add, transported_add, hamiltonian_add, frozen_add, hx, hy, Semiring.left_distrib]
    grind
  | neg x hx =>
    simp only [mk_neg, tn, hn, fn, hx, AddCommGroup.neg_add, Ring.mul_neg]
  | mul x y hx hy =>
    simp only [mk_mul, transported_leibniz, hamiltonian_leibniz, frozen_leibniz, hx, hy,
      Semiring.right_distrib, Semiring.left_distrib]
    rw [← Semiring.mul_assoc (coeff t), ← Semiring.mul_assoc (coeff t),
      coeff_central _ t (twist (rootParity a) (mk x)), Semiring.mul_assoc]
    grind

end SymmetricTranslation

#print axioms SymmetricTranslation.shift_inverse
#print axioms SymmetricTranslation.shift_twist
#print axioms SymmetricTranslation.transported_leibniz
#print axioms SymmetricTranslation.transported_generator
#print axioms SymmetricTranslation.diagonal_frozen_opposite
#print axioms SymmetricTranslation.frozen_generator
#print axioms SymmetricTranslation.frozen_leibniz
#print axioms SymmetricTranslation.linear_pencil
