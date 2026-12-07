import OddFiltration

/-!
# Quotient by the fourth power of the odd ideal

The fourth odd filtration term is a two-sided ideal of the concrete
symmetric superalgebra. Its quotient is a literal ring in which products
of four first-order odd-ideal classes vanish.
-/
namespace TwoSidedIdealQuotient

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

structure Ideal (A : Type) [Ring A] where
  mem : A → Prop
  zero : mem 0
  add : ∀ a b, mem a → mem b → mem (a + b)
  neg : ∀ a, mem a → mem (-a)
  mulLeft : ∀ a b, mem b → mem (a * b)
  mulRight : ∀ a b, mem a → mem (a * b)

variable {A : Type} [Ring A] (I : Ideal A)

def Rel (a b : A) : Prop := I.mem (a - b)

theorem rel_refl (a : A) : Rel I a a := by
  show I.mem (a - a)
  have eq : a - a = 0 := by grind only
  rw [eq]
  exact I.zero

theorem rel_symm {a b : A} (h : Rel I a b) : Rel I b a := by
  show I.mem (b - a)
  have eq : b - a = -(a - b) := by grind only
  rw [eq]
  exact I.neg _ h

theorem rel_trans {a b c : A} (h : Rel I a b) (g : Rel I b c) : Rel I a c := by
  show I.mem (a - c)
  have eq : a - c = (a - b) + (b - c) := by grind only
  rw [eq]
  exact I.add _ _ h g

theorem rel_add {a b c d : A} (h : Rel I a b) (g : Rel I c d) :
    Rel I (a + c) (b + d) := by
  show I.mem ((a + c) - (b + d))
  have eq : (a + c) - (b + d) = (a - b) + (c - d) := by grind only
  rw [eq]
  exact I.add _ _ h g

theorem rel_neg {a b : A} (h : Rel I a b) : Rel I (-a) (-b) := by
  show I.mem (-a - (-b))
  have eq : -a - (-b) = -(a - b) := by grind only
  rw [eq]
  exact I.neg _ h

theorem rel_mul {a b c d : A} (h : Rel I a b) (g : Rel I c d) :
    Rel I (a * c) (b * d) := by
  show I.mem (a * c - b * d)
  have eq : a * c - b * d = (a - b) * c + b * (c - d) := by grind only
  rw [eq]
  exact I.add _ _ (I.mulRight _ _ h) (I.mulLeft _ _ g)

def setoid : Setoid A where
  r := Rel I
  iseqv := ⟨rel_refl I, rel_symm I, rel_trans I⟩

abbrev Factor := Quotient (setoid I)

def mk (a : A) : Factor I := Quotient.mk _ a

theorem mk_eq_mk {a b : A} : mk I a = mk I b ↔ Rel I a b :=
  ⟨fun h => @Quotient.exact A (setoid I) a b h,
    fun h => @Quotient.sound A (setoid I) a b h⟩

private def unary (op : A → A) (wellDef : ∀ a b, Rel I a b → Rel I (op a) (op b)) :
    Factor I → Factor I :=
  Quotient.lift (fun a => mk I (op a)) (fun a b h => Quotient.sound (wellDef a b h))

private def binary (op : A → A → A)
    (wellDef : ∀ a b c d, Rel I a b → Rel I c d → Rel I (op a c) (op b d)) :
    Factor I → Factor I → Factor I :=
  let g (a : A) := unary I (op a) (fun c d h => wellDef _ _ c d (rel_refl I a) h)
  Quotient.lift g (fun a b h => by
    funext c
    refine Quotient.inductionOn c ?_
    intro x
    exact Quotient.sound (wellDef a b x x h (rel_refl I x)))

def qadd : Factor I → Factor I → Factor I :=
  binary I (· + ·) (fun _ _ _ _ => rel_add I)

def qmul : Factor I → Factor I → Factor I :=
  binary I (· * ·) (fun _ _ _ _ => rel_mul I)

def qneg : Factor I → Factor I := unary I Neg.neg (fun _ _ => rel_neg I)

def qpow (a : Factor I) : Nat → Factor I
  | 0 => mk I 1
  | n + 1 => qmul I (qpow a n) a

instance : Ring (Factor I) where
  add := qadd I
  mul := qmul I
  neg := qneg I
  sub a b := qadd I a (qneg I b)
  natCast := ⟨fun n => mk I (Nat.cast n)⟩
  ofNat n := ⟨mk I (OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => qmul I (mk I (Nat.cast n)) a⟩
  npow := ⟨qpow I⟩
  intCast := ⟨fun i => mk I (Int.cast i)⟩
  zsmul := ⟨fun i a => qmul I (mk I (Int.cast i)) a⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg (mk I) (Semiring.add_zero x))
  add_comm a b := Quotient.inductionOn a (fun x => Quotient.inductionOn b
    (fun y => congrArg (mk I) (Semiring.add_comm x y)))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y z => congrArg (mk I) (Semiring.add_assoc x y z))
  mul_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y z => congrArg (mk I) (Semiring.mul_assoc x y z))
  mul_one a := Quotient.inductionOn a (fun x => congrArg (mk I) (Semiring.mul_one x))
  one_mul a := Quotient.inductionOn a (fun x => congrArg (mk I) (Semiring.one_mul x))
  mul_zero a := Quotient.inductionOn a (fun x => congrArg (mk I) (Semiring.mul_zero x))
  zero_mul a := Quotient.inductionOn a (fun x => congrArg (mk I) (Semiring.zero_mul x))
  left_distrib a b c := Quotient.inductionOn₃ a b c
    (fun x y z => congrArg (mk I) (Semiring.left_distrib x y z))
  right_distrib a b c := Quotient.inductionOn₃ a b c
    (fun x y z => congrArg (mk I) (Semiring.right_distrib x y z))
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := congrArg (mk I) (Semiring.ofNat_succ (α := A) n)
  ofNat_eq_natCast n := congrArg (mk I) (Semiring.ofNat_eq_natCast (α := A) n)
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := Quotient.inductionOn a (fun x => congrArg (mk I) (Ring.neg_add_cancel x))
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := Quotient.inductionOn a (fun x => congrArg (mk I) (by
    change (Int.cast (R := A) (-i)) * x = -((Int.cast (R := A) i) * x)
    rw [Ring.intCast_neg, Ring.neg_mul]))
  zsmul_natCast_eq_nsmul n a := Quotient.inductionOn a (fun x =>
    congrArg (fun z => mk I (z * x))
      ((Ring.intCast_ofNat (α := A) n).trans (Semiring.ofNat_eq_natCast (α := A) n)))
  intCast_ofNat n := congrArg (mk I) (Ring.intCast_ofNat (α := A) n)
  intCast_neg i := congrArg (mk I) (Ring.intCast_neg (α := A) i)

instance {B : Type} [CommRing B] (J : Ideal B) : CommRing (Factor J) where
  mul_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg (mk J) (CommSemiring.mul_comm x y))

theorem mk_surjective (q : Factor I) : ∃ a : A, mk I a = q :=
  Quotient.inductionOn q (fun a => ⟨a, rfl⟩)

theorem mk_zero : mk I 0 = 0 := rfl
theorem mk_one : mk I 1 = 1 := rfl
theorem mk_add (a b : A) : mk I (a + b) = mk I a + mk I b := rfl
theorem mk_mul (a b : A) : mk I (a * b) = mk I a * mk I b := rfl
theorem mk_neg (a : A) : mk I (-a) = -mk I a := rfl

theorem mk_sub (a b : A) : mk I (a - b) = mk I a - mk I b := by
  rw [Ring.sub_eq_add_neg, mk_add, mk_neg, ← Ring.sub_eq_add_neg]

theorem mk_eq_zero {a : A} : mk I a = 0 ↔ I.mem a := by
  rw [← mk_zero I, mk_eq_mk, Rel]
  have zeroSub : a - 0 = a := by grind only
  rw [zeroSub]

end TwoSidedIdealQuotient

namespace OddTruncatedAlgebra

open Lean.Grind
open TensorPresentation
open OddFiltration
open TwoSidedIdealQuotient (Ideal Factor)

variable {K : Type} [Field K] {m n : Nat}

def stage (k : Nat) : Ideal (Symmetric K m n) where
  mem := OddSpan k
  zero := OddSpan.zero
  add _ _ := OddSpan.add
  neg _ := OddSpan.neg
  mulLeft a _ h := by simpa only [Nat.zero_add] using oddSpan_mul (exhaustive_at_zero a) h
  mulRight _ b h := by simpa only [Nat.add_zero] using oddSpan_mul h (exhaustive_at_zero b)

abbrev Truncated (K : Type) [Field K] (m n k : Nat) :=
  Factor (stage (K := K) (m := m) (n := n) k)

def project {k : Nat} (a : Symmetric K m n) : Truncated K m n k :=
  TwoSidedIdealQuotient.mk (stage k) a

theorem project_eq_zero {k : Nat} {a : Symmetric K m n} :
    (project (k := k) a = 0) ↔ OddSpan k a :=
  TwoSidedIdealQuotient.mk_eq_zero (stage k)

theorem project_mul {k : Nat} (a b : Symmetric K m n) :
    project (k := k) (a * b) = project a * project b := rfl

def FromOddIdeal {k : Nat} (q : Truncated K m n k) : Prop :=
  ∃ a : Symmetric K m n, OddSpan 1 a ∧ project a = q

theorem odd_generator_image (k : Nat) {a : Root m n} (odd : rootParity a = true) :
    FromOddIdeal (project (K := K) (k := k) (E a)) :=
  ⟨E a, odd_generator_in_ideal a odd, rfl⟩

theorem four_odd_factors_zero (a b c d : Truncated K m n 4)
    (ha : FromOddIdeal a) (hb : FromOddIdeal b) (hc : FromOddIdeal c)
    (hd : FromOddIdeal d) : a * (b * (c * d)) = 0 := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨d, hd, rfl⟩ := hd
  rw [← project_mul, ← project_mul, ← project_mul]
  exact project_eq_zero.mpr (oddSpan_mul ha (oddSpan_mul hb (oddSpan_mul hc hd)))

end OddTruncatedAlgebra

#print axioms TwoSidedIdealQuotient.mk_eq_zero
#print axioms OddTruncatedAlgebra.project_eq_zero
#print axioms OddTruncatedAlgebra.four_odd_factors_zero
