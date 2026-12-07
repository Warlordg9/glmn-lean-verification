import Lean

/-! The quotient of a commutative tensor algebra by the radical of
the product pairing L(xy). This construction needs an additive
functional, for instance the top alternant. The quotient is an actual
commutative ring and its descended pairing has zero radical. Constant
rank and compatibility with change of base are separate questions. -/

namespace AlternatingRadicalQuotient
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

structure AdditiveFunctional (A L : Type) [CommRing A] [Ring L] where
  run : A → L
  map_zero : run 0 = 0
  map_add : ∀ a b, run (a + b) = run a + run b

variable {A L : Type} [CommRing A] [Ring L]
variable (f : AdditiveFunctional A L)

theorem map_neg (a : A) : f.run (-a) = -f.run a := by
  have h := f.map_add (-a) a
  rw [Ring.neg_add_cancel, f.map_zero] at h
  grind

theorem map_sub (a b : A) : f.run (a - b) = f.run a - f.run b := by
  rw [Ring.sub_eq_add_neg, f.map_add, map_neg, ← Ring.sub_eq_add_neg]

def InRadical (a : A) : Prop := ∀ b, f.run (a * b) = 0

theorem radical_zero : InRadical f 0 := by
  intro b
  rw [Semiring.zero_mul, f.map_zero]

theorem radical_add {a b : A} (ha : InRadical f a) (hb : InRadical f b) :
    InRadical f (a + b) := by
  intro c
  rw [Semiring.right_distrib, f.map_add, ha, hb, Semiring.add_zero]

theorem radical_neg {a : A} (ha : InRadical f a) : InRadical f (-a) := by
  intro c
  rw [Ring.neg_mul, map_neg, ha]
  grind

theorem radical_mul {a : A} (ha : InRadical f a) (b : A) : InRadical f (a * b) := by
  intro c
  rw [Semiring.mul_assoc, ha]

def Rel (a b : A) : Prop := InRadical f (a - b)

theorem rel_refl (a : A) : Rel f a a := by
  show InRadical f (a - a)
  have h : a - a = 0 := by grind
  rw [h]
  exact radical_zero f

theorem rel_symm {a b : A} (h : Rel f a b) : Rel f b a := by
  show InRadical f (b - a)
  have eq : b - a = -(a - b) := by grind
  rw [eq]
  exact radical_neg f h

theorem rel_trans {a b c : A} (h : Rel f a b) (g : Rel f b c) : Rel f a c := by
  show InRadical f (a - c)
  have eq : a - c = (a - b) + (b - c) := by grind
  rw [eq]
  exact radical_add f h g

theorem rel_add {a b c d : A} (h : Rel f a b) (g : Rel f c d) :
    Rel f (a + c) (b + d) := by
  show InRadical f ((a + c) - (b + d))
  have eq : (a + c) - (b + d) = (a - b) + (c - d) := by grind
  rw [eq]
  exact radical_add f h g

theorem rel_neg {a b : A} (h : Rel f a b) : Rel f (-a) (-b) := by
  show InRadical f (-a - (-b))
  have eq : -a - (-b) = -(a - b) := by grind
  rw [eq]
  exact radical_neg f h

theorem rel_mul {a b c d : A} (h : Rel f a b) (g : Rel f c d) :
    Rel f (a * c) (b * d) := by
  show InRadical f (a * c - b * d)
  have eq : a * c - b * d = (a - b) * c + (c - d) * b := by grind
  rw [eq]
  exact radical_add f (radical_mul f h c) (radical_mul f g b)

abbrev PairingQuotient := Quot (Rel f)

def mk (a : A) : PairingQuotient f := Quot.mk _ a

private def unary (op : A → A) (wellDef : ∀ a b, Rel f a b → Rel f (op a) (op b)) :
    PairingQuotient f → PairingQuotient f :=
  Quot.lift (fun a => mk f (op a)) (fun a b h => Quot.sound (wellDef a b h))

private def binary (op : A → A → A)
    (wellDef : ∀ a b c d, Rel f a b → Rel f c d → Rel f (op a c) (op b d)) :
    PairingQuotient f → PairingQuotient f → PairingQuotient f :=
  let g (a : A) := unary f (op a) (fun c d h => wellDef _ _ c d (rel_refl f a) h)
  Quot.lift g (fun a b h => by
    funext c
    refine Quot.inductionOn c ?_
    intro x
    exact Quot.sound (wellDef a b x x h (rel_refl f x)))

def qadd : PairingQuotient f → PairingQuotient f → PairingQuotient f :=
  binary f (· + ·) (fun _ _ _ _ => rel_add f)

def qmul : PairingQuotient f → PairingQuotient f → PairingQuotient f :=
  binary f (· * ·) (fun _ _ _ _ => rel_mul f)

def qneg : PairingQuotient f → PairingQuotient f := unary f Neg.neg (fun _ _ => rel_neg f)

def qpow (a : PairingQuotient f) : Nat → PairingQuotient f
  | 0 => mk f 1
  | n + 1 => qmul f (qpow a n) a

instance : CommRing (PairingQuotient f) where
  add := qadd f
  mul := qmul f
  neg := qneg f
  sub a b := qadd f a (qneg f b)
  natCast := ⟨fun n => mk f (Nat.cast n)⟩
  ofNat n := ⟨mk f (OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => qmul f (mk f (Nat.cast n)) a⟩
  npow := ⟨qpow f⟩
  intCast := ⟨fun i => mk f (Int.cast i)⟩
  zsmul := ⟨fun i a => qmul f (mk f (Int.cast i)) a⟩
  add_zero a := Quot.inductionOn a (fun x => congrArg (mk f) (Semiring.add_zero x))
  add_comm a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (mk f) (Semiring.add_comm x y)))
  add_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => Quot.inductionOn c (fun z => congrArg (mk f) (Semiring.add_assoc x y z))))
  mul_comm a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (mk f) (CommSemiring.mul_comm x y)))
  mul_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => Quot.inductionOn c (fun z => congrArg (mk f) (Semiring.mul_assoc x y z))))
  mul_one a := Quot.inductionOn a (fun x => congrArg (mk f) (Semiring.mul_one x))
  one_mul a := Quot.inductionOn a (fun x => congrArg (mk f) (Semiring.one_mul x))
  mul_zero a := Quot.inductionOn a (fun x => congrArg (mk f) (Semiring.mul_zero x))
  zero_mul a := Quot.inductionOn a (fun x => congrArg (mk f) (Semiring.zero_mul x))
  left_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => Quot.inductionOn c (fun z => congrArg (mk f) (Semiring.left_distrib x y z))))
  right_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => Quot.inductionOn c (fun z => congrArg (mk f) (Semiring.right_distrib x y z))))
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := congrArg (mk f) (Semiring.ofNat_succ (α := A) n)
  ofNat_eq_natCast n := congrArg (mk f) (Semiring.ofNat_eq_natCast (α := A) n)
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := Quot.inductionOn a (fun x => congrArg (mk f) (Ring.neg_add_cancel x))
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := Quot.inductionOn a (fun x => congrArg (mk f) (by
    change (Int.cast (R := A) (-i)) * x = -((Int.cast (R := A) i) * x)
    rw [Ring.intCast_neg, Ring.neg_mul]))
  zsmul_natCast_eq_nsmul n a := Quot.inductionOn a (fun x =>
    congrArg (fun z => mk f (z * x))
      ((Ring.intCast_ofNat (α := A) n).trans (Semiring.ofNat_eq_natCast (α := A) n)))
  intCast_ofNat n := congrArg (mk f) (Ring.intCast_ofNat (α := A) n)
  intCast_neg i := congrArg (mk f) (Ring.intCast_neg (α := A) i)

theorem mk_surjective (q : PairingQuotient f) : ∃ a : A, mk f a = q :=
  Quot.inductionOn q (fun a => ⟨a, rfl⟩)

def descendedFunctional : PairingQuotient f → L :=
  Quot.lift f.run (fun a b h => by
    have eq := h 1
    rw [Semiring.mul_one, map_sub f] at eq
    grind)

def pairing (a b : PairingQuotient f) : L := descendedFunctional f (a * b)

theorem pairing_on_representatives (a b : A) :
    pairing f (mk f a) (mk f b) = f.run (a * b) := rfl

theorem descendedFunctional_zero : descendedFunctional f 0 = 0 := f.map_zero

theorem descendedFunctional_add (a b : PairingQuotient f) :
    descendedFunctional f (a + b) = descendedFunctional f a + descendedFunctional f b := by
  refine Quot.inductionOn a ?_
  intro x
  refine Quot.inductionOn b ?_
  intro y
  exact f.map_add x y

/-- Every annihilator of the descended pairing already lies in the
defining ideal. This does not imply perfectness under specialization. -/
theorem quotient_pairing_nondegenerate (a : PairingQuotient f)
    (zero : ∀ b, pairing f a b = 0) : a = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective f a
  apply Quot.sound
  show InRadical f (x - 0)
  have h : x - 0 = x := by grind
  rw [h]
  intro y
  exact zero (mk f y)

/-- A transformation compatible with the functional and surjective on
the algebra preserves the radical. This applies to permutations acting
on an alternating trace up to their sign. -/
theorem radical_stable (act : A → A) (targetAct : L → L)
    (surj : ∀ a, ∃ b, act b = a)
    (mul : ∀ a b, act (a * b) = act a * act b)
    (equivariance : ∀ z, f.run (act z) = targetAct (f.run z))
    (fixZero : targetAct 0 = 0) {a : A} (ha : InRadical f a) :
    InRadical f (act a) := by
  intro b
  obtain ⟨z, rfl⟩ := surj b
  rw [← mul, equivariance, ha, fixZero]

def descendAction (act : A → A) (targetAct : L → L)
    (surj : ∀ a, ∃ b, act b = a)
    (mul : ∀ a b, act (a * b) = act a * act b)
    (sub : ∀ a b, act (a - b) = act a - act b)
    (equivariance : ∀ z, f.run (act z) = targetAct (f.run z))
    (fixZero : targetAct 0 = 0) :
    PairingQuotient f → PairingQuotient f :=
  unary f act (fun a b h => by
    change InRadical f (act a - act b)
    rw [← sub]
    exact radical_stable f act targetAct surj mul equivariance fixZero h)

section Idempotent

variable {A : Type} [CommRing A] (p : AdditiveFunctional A A)

def projected (x : PairingQuotient p) : PairingQuotient p :=
  mk p (descendedFunctional p x)

theorem projected_on_representatives (a : A) : projected p (mk p a) = mk p (p.run a) := rfl

/-- For an idempotent trace, the quotient value of the projection still
detects the pairing: applying the descended trace recovers its actual
value in the ambient trace space. -/
theorem projected_pairing_nondegenerate (idempotent : ∀ a, p.run (p.run a) = p.run a)
    (x : PairingQuotient p) (vanishes : ∀ y, projected p (x * y) = 0) :
    x = 0 := by
  apply quotient_pairing_nondegenerate p x
  intro y
  have recover (q : PairingQuotient p) :
      descendedFunctional p (projected p q) = descendedFunctional p q := by
    refine Quot.inductionOn q ?_
    intro a
    exact idempotent a
  have h := congrArg (descendedFunctional p) (vanishes y)
  rw [recover, descendedFunctional_zero] at h
  exact h

end Idempotent

end AlternatingRadicalQuotient

#print axioms AlternatingRadicalQuotient.radical_add
#print axioms AlternatingRadicalQuotient.radical_mul
#print axioms AlternatingRadicalQuotient.rel_mul
#print axioms AlternatingRadicalQuotient.pairing_on_representatives
#print axioms AlternatingRadicalQuotient.quotient_pairing_nondegenerate
#print axioms AlternatingRadicalQuotient.radical_stable
#print axioms AlternatingRadicalQuotient.projected_pairing_nondegenerate
