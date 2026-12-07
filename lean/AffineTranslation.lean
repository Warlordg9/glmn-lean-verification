import AffineQuadraticSugawara
import NegativeCurrentEvaluation

/-! The critical affine presentation with the translation generator.
The negative-current presentation maps into it, and its entire
supertrace family commutes with the zero modes. -/
namespace AffineTranslation

open Lean.Grind TensorPresentation
open PBWSupercommutator (bracket)
open MatrixSuperalgebra (Matrix mAdd mMul)
open BerezinianReduction (diagonal)
open CriticalAffineVacuum (Affine current)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {m n : Nat}

abbrev Mode (m n : Nat) := Option (CriticalAffineVacuum.Mode m n)
abbrev Index (m n : Nat) := Fin (m+n)
private abbrev p (i : Index m n) := MatrixSuperalgebra.coordinateParity (m := m) (n := n) i
private abbrev ep (i j : Index m n) := rootParity ((i,j) : Root m n)
local notation "sg" => PBWSupercommutator.signed

private def renameExpr {I J : Type} (f : I → J) : Expr K I → Expr K J
  | .scalar c => .scalar c
  | .generator i => .generator (f i)
  | .add x y => .add (renameExpr f x) (renameExpr f y)
  | .mul x y => .mul (renameExpr f x) (renameExpr f y)
  | .neg x => .neg (renameExpr f x)

private theorem rename_mk {I J : Type} {P : Presentation K J} (f : I → J) (e : Expr K I) :
    mk (S := P) (renameExpr f e) = evaluate coeff (fun i => gen (f i)) e := by
  induction e with
  | scalar _ => rfl
  | generator _ => rfl
  | add x y hx hy => simp only [renameExpr, mk_add, evaluate, hx, hy]
  | mul x y hx hy => simp only [renameExpr, mk_mul, evaluate, hx, hy]
  | neg x hx => simp only [renameExpr, mk_neg, evaluate, hx]

def parity : Mode m n → Bool
  | none => false
  | some (a,_) => rootParity a

private def state (a : Root m n) (r : Int) : Expr K (Mode m n) := .generator (some (a,r))

def modeBracket : Mode m n → Mode m n → Expr K (Mode m n)
  | none, none => .scalar 0
  | none, some (a,r) => .mul (.scalar (Int.cast (-r))) (state a (r-1))
  | some (a,r), none => .neg (.mul (.scalar (Int.cast (-r))) (state a (r-1)))
  | some a, some b => renameExpr some ((CriticalAffineVacuum.relations K m n).bracket a b)

theorem evaluate_base_bracket {R : Type} [Ring R]
    (c : K → R) (g : Mode m n → R) (a b : CriticalAffineVacuum.Mode m n) :
    evaluate c g (modeBracket (some a) (some b)) =
      evaluate c (fun i => g (some i)) ((CriticalAffineVacuum.relations K m n).bracket a b) := by
  change evaluate c g (renameExpr some ((CriticalAffineVacuum.relations K m n).bracket a b)) = _
  generalize (CriticalAffineVacuum.relations K m n).bracket a b = e
  induction e with
  | scalar _ => rfl
  | generator _ => rfl
  | add _ _ h₁ h₂ => simp only [renameExpr, evaluate, h₁, h₂]
  | mul _ _ h₁ h₂ => simp only [renameExpr, evaluate, h₁, h₂]
  | neg _ h => simp only [renameExpr, evaluate, h]

def relations (K : Type) [CommRing K] (m n : Nat) : Presentation K (Mode m n) :=
  ⟨parity, modeBracket⟩

abbrev Extended (K : Type) [CommRing K] (m n : Nat) := Algebra (relations K m n)

def mode (a : Root m n) (r : Int) : Extended K m n := gen (some (a,r))
def tau : Extended K m n := gen none

private def baseModel : Model (CriticalAffineVacuum.relations K m n) (Extended K m n) where
  c := coeff
  g := fun a => gen (some a)
  map_zero := coeff_zero _
  map_one := coeff_one _
  map_add := coeff_add _
  map_neg := coeff_neg _
  map_mul := coeff_mul _
  central := coeff_central _
  equations a b := by
    have h := defining_relation (relations K m n) (some a) (some b)
    change _ = _ + mk (renameExpr some ((CriticalAffineVacuum.relations K m n).bracket a b)) at h
    rw [rename_mk] at h
    exact h

def includeAffine (x : Affine K m n) : Extended K m n := realize _ baseModel x

theorem includeAffine_mode (a : Root m n) (r : Int) :
    includeAffine (current (K := K) a r) = mode a r := rfl

theorem includeAffine_add (x y : Affine K m n) :
    includeAffine (x+y) = includeAffine x + includeAffine y := realize_add _ _ x y

theorem includeAffine_mul (x y : Affine K m n) :
    includeAffine (x*y) = includeAffine x * includeAffine y := realize_mul _ _ x y

theorem includeAffine_neg (x : Affine K m n) : includeAffine (-x) = -includeAffine x :=
  realize_neg _ _ x

private theorem includeAffine_signed (b : Bool) (x : Affine K m n) :
    includeAffine (sg b x) = sg b (includeAffine x) := by
  cases b
  · rfl
  · exact includeAffine_neg x

private theorem includeAffine_bracket (p q : Bool) (x y : Affine K m n) :
    includeAffine (bracket p q x y) = bracket p q (includeAffine x) (includeAffine y) := by
  simp only [bracket, AddCommGroup.sub_eq_add_neg, includeAffine_add, includeAffine_mul,
    includeAffine_neg, includeAffine_signed]

theorem tau_commutator (a : Root m n) (r : Int) :
    tau * mode (K := K) a r =
      mode a r * tau + coeff (Int.cast (R := K) (-r)) * mode a (r-1) := by
  have h := defining_relation (relations K m n) none (some (a,r))
  change tau * mode (K := K) a r = mode a r * tau +
    mk (S := relations K m n) (.mul (.scalar (Int.cast (R := K) (-r))) (state a (r-1))) at h
  rw [mk_mul, mk_scalar] at h
  exact h

theorem includeAffine_zero : includeAffine (0 : Affine K m n) = 0 := rfl
theorem includeAffine_one : includeAffine (1 : Affine K m n) = 1 := rfl

theorem includeAffine_coeff (c : K) :
    includeAffine (coeff (S := CriticalAffineVacuum.relations K m n) c) = coeff c := rfl

private theorem includeAffine_sub (x y : Affine K m n) :
    includeAffine (x-y) = includeAffine x-includeAffine y := by
  simp only [AddCommGroup.sub_eq_add_neg, includeAffine_add, includeAffine_neg]

theorem tau_zero_mode_commutes (u v : Index m n) :
    bracket (ep u v) false (mode (K := K) (u,v) 0) tau = 0 := by
  have h := tau_commutator (K := K) (u,v) 0
  simp only [Int.neg_zero, Ring.intCast_zero, coeff_zero, Semiring.zero_mul, Semiring.add_zero] at h
  simp only [bracket, Bool.and_false, PBWSupercommutator.signed, Bool.false_eq_true, ite_false,
    h, AddCommGroup.sub_self]

/-- Column-signed generators of a given integral mode. -/
def modeMatrix (r : Int) : Matrix m n (Extended K m n) :=
  fun i j => sg (p j) (mode (i,j) r)

theorem covariant_modeMatrix (u v : Index m n) (r : Int) :
    SugawaraZeroMode.Covariant (mode (K := K) (u,v) 0) u v (modeMatrix r) := by
  intro i j
  have h := SugawaraZeroMode.covariant_modeMatrix (K := K) u v r i j
  have hm := congrArg includeAffine h
  by_cases hi : i=v <;> by_cases hj : j=u <;>
    simpa only [SugawaraZeroMode.modeMatrix, modeMatrix, includeAffine_sub, includeAffine_bracket,
      includeAffine_signed, includeAffine_mode, includeAffine_zero, hi, hj, ite_true, ite_false]
      using hm

/-- The current and translation matrix for the critical vacuum,
written with the column sign. -/
def currentMatrix : Matrix m n (Extended K m n) :=
  mAdd (diagonal fun _ => tau) (modeMatrix (-1))

def currentSupertrace (k : Nat) : Extended K m n :=
  SugawaraZeroMode.supertrace (SugawaraLeadingSymbol.matrixPower currentMatrix k)

/-- All affine trace powers, before normal ordering, commute with all
matrix-unit zero modes at the critical level. -/
theorem currentSupertrace_zero_mode (u v : Index m n) (k : Nat) :
    bracket (ep u v) false (mode (K := K) (u,v) 0) (currentSupertrace k) = 0 := by
  apply SugawaraZeroMode.supertrace_covariant_commutes
  apply SugawaraZeroMode.covariant_power
  exact SugawaraZeroMode.covariant_add _ _ _ _ _
    (SugawaraZeroMode.covariant_scalar_diagonal _ _ _ _ (tau_zero_mode_commutes u v))
    (covariant_modeMatrix u v (-1))

section Negative

variable {F : Type} [Field F]

private def negativeMode : NegativeCurrentEvaluation.Mode m n → Mode m n
  | none => none
  | some (a,r) => some (a,-(((r+1 : Nat) : Int)))

private theorem negative_parity (x : NegativeCurrentEvaluation.Mode m n) :
    NegativeCurrentEvaluation.parity x = parity (negativeMode x) := by
  cases x with
  | none => rfl
  | some a => cases a; rfl

omit [Field F] in
private theorem rename_sign {I J : Type} (f : I → J) (t : Bool) (x : Expr F I) :
    renameExpr f (TensorPresentation.signed t x) =
      TensorPresentation.signed t (renameExpr f x) := by
  cases t <;> rfl

private theorem negative_bracket (x y : NegativeCurrentEvaluation.Mode m n) :
    evaluate (coeff (S := relations F m n)) (fun a => gen (negativeMode a))
        (NegativeCurrentEvaluation.modeBracket x y) =
      mk (S := relations F m n) (modeBracket (negativeMode x) (negativeMode y)) := by
  rw [← rename_mk]
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some a =>
      rcases a with ⟨a,r⟩
      have idx : -(((r+1 : Nat) : Int))-1 = -(((r+1+1 : Nat) : Int)) := by omega
      change coeff (Nat.cast (R := F) (r+1)) * mode a (-(((r+1+1 : Nat) : Int))) =
        coeff (Int.cast (R := F) (- -(((r+1 : Nat) : Int)))) * mode a (-(((r+1 : Nat) : Int))-1)
      rw [idx, Int.neg_neg]
      have h := Ring.intCast_natCast (α := F) (r+1)
      rw [h]
  | some a =>
    rcases a with ⟨a,r⟩
    cases y with
    | none =>
      have idx : -(((r+1 : Nat) : Int))-1 = -(((r+1+1 : Nat) : Int)) := by omega
      change -(coeff (Nat.cast (R := F) (r+1)) * mode a (-(((r+1+1 : Nat) : Int)))) =
        -(coeff (Int.cast (R := F) (- -(((r+1 : Nat) : Int)))) * mode a (-(((r+1 : Nat) : Int))-1))
      rw [idx, Int.neg_neg]
      have h := Ring.intCast_natCast (α := F) (r+1)
      rw [h]
    | some b =>
      rcases b with ⟨b,t⟩
      have idx : -(((r+1 : Nat) : Int)) + -(((t+1 : Nat) : Int)) = -(((r+t+1+1 : Nat) : Int)) := by omega
      have h0 := CriticalAffineVacuum.negative_cocycle_zero (K := F) a b
        (-(((r+1 : Nat) : Int))) (-(((t+1 : Nat) : Int))) (by omega) (by omega)
      unfold negativeMode modeBracket
      simp only [CriticalAffineVacuum.relations, CriticalAffineVacuum.loopBracket, h0, renameExpr,
        mk_add, mk_scalar, coeff_zero, Semiring.add_zero, idx]
      unfold NegativeCurrentEvaluation.modeBracket
      simp only [renameExpr, rename_sign, mk_add]
      by_cases hl : a.2=b.1 <;> by_cases hr : b.2=a.1 <;>
        simp [hl, hr, renameExpr] <;> rfl

private def negativeModel : Model (NegativeCurrentEvaluation.relations F m n) (Extended F m n) where
  c := coeff
  g := fun a => gen (negativeMode a)
  map_zero := coeff_zero _
  map_one := coeff_one _
  map_add := coeff_add _
  map_neg := coeff_neg _
  map_mul := coeff_mul _
  central := coeff_central _
  equations x y := by
    have h := defining_relation (relations F m n) (negativeMode x) (negativeMode y)
    change _ = (if parity (negativeMode x) && parity (negativeMode y)
      then -(gen (S := relations F m n) (negativeMode y) * gen (negativeMode x))
      else gen (S := relations F m n) (negativeMode y) * gen (negativeMode x)) +
        mk (modeBracket (negativeMode x) (negativeMode y)) at h
    rw [← negative_parity, ← negative_parity, ← negative_bracket] at h
    exact h

def includeNegative (x : NegativeCurrentEvaluation.Source F m n) : Extended F m n :=
  realize _ negativeModel x

theorem includeNegative_mul (x y : NegativeCurrentEvaluation.Source F m n) :
    includeNegative (x*y) = includeNegative x * includeNegative y := realize_mul _ _ x y

theorem includeNegative_mode (a : Root m n) (r : Nat) :
    includeNegative (gen (S := NegativeCurrentEvaluation.relations F m n) (some (a,r))) =
      mode a (-(((r+1 : Nat) : Int))) := rfl

theorem includeNegative_tau :
    includeNegative (gen (S := NegativeCurrentEvaluation.relations F m n) none) = tau := rfl

theorem includeNegative_zero : includeNegative (0 : NegativeCurrentEvaluation.Source F m n) = 0 := rfl
theorem includeNegative_one : includeNegative (1 : NegativeCurrentEvaluation.Source F m n) = 1 := rfl

theorem includeNegative_add (x y : NegativeCurrentEvaluation.Source F m n) :
    includeNegative (x+y) = includeNegative x + includeNegative y := realize_add _ _ x y

theorem includeNegative_neg (x : NegativeCurrentEvaluation.Source F m n) :
    includeNegative (-x) = -includeNegative x := realize_neg _ _ x

private theorem includeNegative_signed (b : Bool) (x : NegativeCurrentEvaluation.Source F m n) :
    includeNegative (sg b x) = sg b (includeNegative x) := by
  cases b
  · rfl
  · exact includeNegative_neg x

theorem includeNegative_currentMatrix (i j : Index m n) :
    includeNegative (SugawaraLeadingSymbol.Source.currentMatrix i j) =
      currentMatrix (K := F) i j := by
  unfold SugawaraLeadingSymbol.Source.currentMatrix currentMatrix mAdd diagonal modeMatrix
  rw [includeNegative_add]
  change includeNegative (if i=j then gen none else 0) +
    includeNegative (sg (p j) (gen (some ((i,j),0)))) =
      (if i=j then tau else 0) + sg (p j) (mode (i,j) (-1))
  rw [includeNegative_signed, includeNegative_mode]
  by_cases h : i=j <;> simp only [h, ite_true, ite_false, includeNegative_tau, includeNegative_zero] <;> rfl

private theorem includeNegative_sum {A : Type} (ls : List A) (f : A → NegativeCurrentEvaluation.Source F m n) :
    includeNegative (ls.map f).sum = (ls.map (fun x => includeNegative (f x))).sum := by
  induction ls with
  | nil => exact includeNegative_zero
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, includeNegative_add, ih]

theorem includeNegative_currentPower (k : Nat) (i j : Index m n) :
    includeNegative (SugawaraLeadingSymbol.matrixPower
      (SugawaraLeadingSymbol.Source.currentMatrix (K := F)) k i j) =
      SugawaraLeadingSymbol.matrixPower currentMatrix k i j := by
  induction k generalizing i j with
  | zero =>
    simp only [SugawaraLeadingSymbol.matrixPower, BerezinianReduction.identity, diagonal]
    split <;> first | exact includeNegative_one | exact includeNegative_zero
  | succ k ih =>
    simp only [SugawaraLeadingSymbol.matrixPower, mMul, includeNegative_sum,
      includeNegative_mul, includeNegative_currentMatrix, ih]

theorem includeNegative_currentSupertrace (k : Nat) :
    includeNegative (SugawaraLeadingSymbol.Source.currentSupertrace (K := F) (m := m) (n := n) k) =
      currentSupertrace k := by
  unfold SugawaraLeadingSymbol.Source.currentSupertrace currentSupertrace SugawaraZeroMode.supertrace
  rw [includeNegative_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [includeNegative_signed, includeNegative_currentPower]

end Negative

end AffineTranslation

#print axioms AffineTranslation.tau_commutator
#print axioms AffineTranslation.includeNegative_mul

#print axioms AffineTranslation.currentSupertrace_zero_mode
#print axioms AffineTranslation.includeNegative_currentSupertrace
