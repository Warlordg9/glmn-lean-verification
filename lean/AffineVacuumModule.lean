import AffineCurrentLocality
import SingularVacuumClosure
import AffineNegativeEnergy

/-! Additive operations and the two commuting actions available in the
concrete affine vacuum. The current action is restricted on every vector. -/
namespace AffineVacuumModule

open Lean.Grind TensorPresentation
open CriticalAffineVacuum (Vacuum Affine VacuumIdeal vacuumClass vacuumVector act current
  bracket_current_expanded cocycle vacuumSetoid)
open SingularVacuumClosure (SingularRep ideal_mul_singular)
open PBWSupercommutator (bracket signed)

variable {K : Type} [CommRing K] {m n : Nat}
local notation "𝒜" => Affine K m n
local notation "𝒱" => Vacuum K m n

private def add (v w : 𝒱) : 𝒱 := Quotient.liftOn₂ v w
  (fun x y => vacuumClass (x+y)) (by
    intro x y a b hx hy
    apply Quotient.sound
    change VacuumIdeal (x+y-(a+b))
    rw [show x+y-(a+b)=(x-a)+(y-b) from by grind]
    exact .add hx hy)

private def neg (v : 𝒱) : 𝒱 := Quotient.liftOn v
  (fun x => vacuumClass (-x)) (by
    intro x y h
    apply Quotient.sound
    change VacuumIdeal (-x - -y)
    rw [show -x - -y = -(x-y) from by grind]
    exact .neg h)

instance vacuumAddGroup : AddCommGroup 𝒱 where
  zero := vacuumClass 0
  add := add
  neg := neg
  sub a b := add a (neg b)
  add_zero v := Quotient.inductionOn v fun x => congrArg vacuumClass (AddCommMonoid.add_zero x)
  add_comm v w := Quotient.inductionOn₂ v w fun x y => congrArg vacuumClass (AddCommMonoid.add_comm x y)
  add_assoc v w z := Quotient.inductionOn v fun x => Quotient.inductionOn₂ w z fun y t =>
    congrArg vacuumClass (AddCommMonoid.add_assoc x y t)
  neg_add_cancel v := Quotient.inductionOn v fun x => congrArg vacuumClass (AddCommGroup.neg_add_cancel x)
  sub_eq_add_neg _ _ := rfl

theorem class_add (x y : 𝒜) : vacuumClass (x+y)=vacuumClass x+vacuumClass y := rfl

theorem class_neg (x : 𝒜) : vacuumClass (-x)= -vacuumClass x := rfl

theorem class_sub (x y : 𝒜) : vacuumClass (x-y)=vacuumClass x-vacuumClass y := rfl

theorem class_zero : vacuumClass (0 : 𝒜) = (0 : 𝒱) := rfl

theorem class_eq_zero_iff (x : 𝒜) : vacuumClass x=0 ↔ VacuumIdeal x := by
  have sub : x-0=x := by grind
  constructor
  · intro h
    have g : VacuumIdeal (x-0) := Quotient.exact h
    rwa [sub] at g
  · intro h
    apply Quotient.sound
    change VacuumIdeal (x-0)
    rwa [sub]

theorem act_add_vector (x : 𝒜) (v w : 𝒱) : act x (v+w)=act x v+act x w :=
  Quotient.inductionOn₂ v w fun a b => congrArg vacuumClass (Semiring.left_distrib x a b)

theorem add_act (x y : 𝒜) (v : 𝒱) : act (x+y) v=act x v+act y v :=
  Quotient.inductionOn v fun a => congrArg vacuumClass (Semiring.right_distrib x y a)

theorem neg_act (x : 𝒜) (v : 𝒱) : act (-x) v= -act x v :=
  Quotient.inductionOn v fun a => congrArg vacuumClass (Ring.neg_mul x a)

theorem sub_act (x y : 𝒜) (v : 𝒱) : act (x-y) v=act x v-act y v := by
  simp only [AddCommGroup.sub_eq_add_neg,add_act,neg_act]

theorem zero_act (v : 𝒱) : act 0 v=0 :=
  Quotient.inductionOn v fun a => congrArg vacuumClass (Semiring.zero_mul a)

theorem act_zero (x : 𝒜) : act x (0 : 𝒱)=0 :=
  congrArg vacuumClass (Semiring.mul_zero x)

/-- Right multiplication by a singular state descends to the vacuum
because it preserves the left ideal on the right. -/
def rightAct (x : 𝒜) (hx : SingularRep x) (v : 𝒱) : 𝒱 :=
  Quotient.liftOn v (fun a => vacuumClass (a*x)) (by
    intro a b h
    apply Quotient.sound
    change VacuumIdeal (a*x-b*x)
    have eq : a*x-b*x=(a-b)*x := by
      simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
    rw [eq]
    exact ideal_mul_singular h hx)

theorem rightAct_commutes_act (x y : 𝒜) (hx : SingularRep x) (v : 𝒱) :
    rightAct x hx (act y v)=act y (rightAct x hx v) :=
  Quotient.inductionOn v fun a => congrArg vacuumClass (Semiring.mul_assoc y a x)

theorem rightAct_vacuum (x : 𝒜) (hx : SingularRep x) :
    rightAct x hx (vacuumVector : 𝒱)=vacuumClass x :=
  congrArg vacuumClass (Semiring.one_mul x)

local notation "Mode" => CriticalAffineVacuum.Mode m n

private def modeWord (xs : List Mode) : 𝒜 :=
  PBWSpanning.wordValue (fun x => current x.1 x.2) xs

private def absEnergy : List Mode → Nat
  | [] => 0
  | a::xs => a.2.natAbs+absEnergy xs

private theorem ideal_signed (b : Bool) {x : 𝒜} (hx : VacuumIdeal x) : VacuumIdeal (signed b x) := by
  cases b
  · exact hx
  · exact .neg hx

private theorem signed_mul (b : Bool) (x y : 𝒜) : signed b x*y=signed b (x*y) := by
  cases b <;> simp [PBWSupercommutator.signed,Ring.neg_mul]

private theorem word_high_mode_in_ideal (a : Root m n) (r : Int) (xs : List Mode)
    (hr : (absEnergy xs : Int)<r) : VacuumIdeal (current (K := K) a r*modeWord xs) := by
  induction xs generalizing a r with
  | nil =>
    change VacuumIdeal (current a r*1)
    rw [Semiring.mul_one]
    exact .generator a r (by simp [absEnergy] at hr; omega)
  | cons b tail ih =>
    rcases a with ⟨u,v⟩
    rcases b with ⟨⟨i,j⟩,s⟩
    have lower : -(s.natAbs : Int)≤s := by omega
    have bound : ((s.natAbs+absEnergy tail : Nat) : Int)<r := hr
    have hsmall : (absEnergy tail : Int)<r+s := by omega
    have hbig : (absEnergy tail : Int)<r := by omega
    have hz : r+s≠0 := by omega
    have hc : cocycle K (((u,v),r) : Mode) ((i,j),s)=0 := by
      unfold cocycle
      exact ite_eq_right hz
    let X : 𝒜 := current (u,v) r
    let Y : 𝒜 := current (i,j) s
    let p : Bool := rootParity ((u,v) : Root m n)
    let q : Bool := rootParity ((i,j) : Root m n)
    have move : X*Y = signed (p && q) (Y*X) + bracket p q X Y := by
      unfold bracket
      grind
    change VacuumIdeal (X*(Y*modeWord tail))
    rw [← Semiring.mul_assoc,move,Semiring.right_distrib,signed_mul,Semiring.mul_assoc]
    apply VacuumIdeal.add (ideal_signed _ (.leftMul _ (ih _ _ hbig)))
    change VacuumIdeal (bracket p q (current (u,v) r) (current (i,j) s)*modeWord tail)
    rw [bracket_current_expanded,hc,coeff_zero,Semiring.add_zero]
    simp only [AddCommGroup.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul,signed_mul]
    apply VacuumIdeal.add
    · by_cases h : i=v
      · rw [ite_eq_left h]
        exact ih _ _ hsmall
      · rw [ite_eq_right h,Semiring.zero_mul]
        exact .zero
    · apply VacuumIdeal.neg
      apply ideal_signed
      by_cases h : j=u
      · rw [ite_eq_left h]
        exact ih _ _ hsmall
      · rw [ite_eq_right h,Semiring.zero_mul]
        exact .zero

private def wordCombination (xs : List (K × List Mode)) : 𝒜 :=
  (xs.map (fun x => coeff x.1 * modeWord x.2)).sum

private theorem combination_append (xs ys : List (K × List Mode)) :
    wordCombination (xs++ys)= wordCombination xs+wordCombination ys := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons x xs ih =>
    simp only [wordCombination,List.cons_append,List.map_cons,List.sum_cons,AddCommMonoid.add_assoc] at *
    rw [ih]

private theorem combination_neg (xs : List (K × List Mode)) :
    wordCombination (xs.map (fun x => (-x.1,x.2))) = -wordCombination xs := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons x xs ih =>
    simp only [wordCombination,List.map_cons,List.sum_cons,coeff_neg,Ring.neg_mul,
      AddCommGroup.neg_add] at *
    rw [ih]

private theorem word_append (xs ys : List Mode) :
    modeWord (K := K) (xs++ys)=modeWord xs*modeWord ys :=
  PBWSpanning.wordValue_append _ xs ys

private theorem combination_mul (xs ys : List (K × List Mode)) :
    wordCombination (xs.flatMap fun x => ys.map fun y => (x.1*y.1,x.2++y.2)) =
      wordCombination xs*wordCombination ys := by
  have mulTerm (x : K × List Mode) (ys : List (K × List Mode)) :
      wordCombination (ys.map fun y => (x.1*y.1,x.2++y.2)) =
        (coeff x.1 * modeWord x.2)*wordCombination ys := by
    induction ys with
    | nil => exact (Semiring.mul_zero _).symm
    | cons y ys ih =>
      change coeff (x.1*y.1)*modeWord (x.2++y.2)+
        wordCombination (ys.map fun z => (x.1*z.1,x.2++z.2)) =
        (coeff x.1 * modeWord x.2)*(coeff y.1*modeWord y.2+wordCombination ys)
      rw [ih,Semiring.left_distrib,word_append,coeff_mul]
      congr 1
      have hc := coeff_central (S := CriticalAffineVacuum.relations K m n) y.1 (modeWord (K := K) x.2)
      rw [Semiring.mul_assoc (coeff x.1) (modeWord x.2),
        ← Semiring.mul_assoc (modeWord x.2) (coeff y.1),← hc,Semiring.mul_assoc (coeff y.1),Semiring.mul_assoc (coeff x.1) (coeff y.1)]

  induction xs with
  | nil => exact (Semiring.zero_mul _).symm
  | cons x xs ih =>
    change wordCombination ((ys.map fun y => (x.1*y.1,x.2++y.2)) ++ _) =
      (coeff x.1*modeWord x.2+wordCombination xs)*wordCombination ys
    change wordCombination ((xs.map (fun x => ys.map fun y => (x.1*y.1,x.2++y.2))).flatten) =
      wordCombination xs*wordCombination ys at ih
    rw [combination_append,mulTerm,ih,Semiring.right_distrib]

private theorem every_element_combination (x : 𝒜) : ∃ xs, wordCombination xs=x := by
  refine Quot.inductionOn x ?_
  intro t
  induction t with
  | scalar c => exact ⟨[(c,[])],by
      change coeff c*1+0=coeff c
      rw [Semiring.mul_one,Semiring.add_zero]⟩
  | generator a => exact ⟨[(1,[a])],by
      change (coeff (1 : K):𝒜)*(current a.1 a.2*1)+0=current a.1 a.2
      rw [coeff_one,Semiring.one_mul,Semiring.mul_one,Semiring.add_zero]⟩
  | add a b ia ib =>
    obtain ⟨xs,hx⟩ := ia
    obtain ⟨ys,hy⟩ := ib
    exact ⟨xs++ys,by rw [combination_append,hx,hy]; rfl⟩
  | neg a ia =>
    obtain ⟨xs,hx⟩ := ia
    exact ⟨xs.map fun x => (-x.1,x.2),by rw [combination_neg,hx]; rfl⟩
  | mul a b ia ib =>
    obtain ⟨xs,hx⟩ := ia
    obtain ⟨ys,hy⟩ := ib
    exact ⟨xs.flatMap (fun x => ys.map fun y => (x.1*y.1,x.2++y.2)),by rw [combination_mul,hx,hy]; rfl⟩

omit [CommRing K] in
private theorem all_absEnergy_bound (xs : List (K × List Mode)) :
    ∃ B : Nat, ∀ x∈xs, absEnergy x.2≤B := by
  induction xs with
  | nil => exact ⟨0,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max (absEnergy x.2) B,?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hB y hy) (Nat.le_max_right _ _)

private theorem wordCombination_high (xs : List (K × List Mode)) (a : Root m n) (r : Int)
    (h : ∀ t∈xs, (absEnergy t.2 : Int)<r) :
    VacuumIdeal (current a r * wordCombination xs) := by
  induction xs with
  | nil =>
    change VacuumIdeal (current a r * (0 : 𝒜))
    rw [Semiring.mul_zero]
    exact .zero
  | cons t xs ih =>
    change VacuumIdeal (current a r*(coeff t.1*modeWord t.2+wordCombination xs))
    rw [Semiring.left_distrib,← Semiring.mul_assoc,← coeff_central _ t.1,
      Semiring.mul_assoc]
    exact .add (.leftMul _ (word_high_mode_in_ideal a r t.2 (h t List.mem_cons_self)))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- Each vector is killed by all sufficiently high modes, uniformly in
the matrix unit. No PBW independence is required for this truncation. -/
theorem current_action_restricted (v : 𝒱) :
    ∃ B : Int, ∀ (a : Root m n) (r : Int), B≤r → act (current a r) v=0 := by
  refine Quotient.inductionOn v ?_
  intro x
  obtain ⟨xs,rfl⟩ := every_element_combination x
  obtain ⟨B,hB⟩ := all_absEnergy_bound xs
  refine ⟨(B : Int)+1,?_⟩
  intro a r hr
  apply (class_eq_zero_iff _).2
  apply wordCombination_high
  intro t ht
  have h := hB t ht
  omega

end AffineVacuumModule

#print axioms AffineVacuumModule.rightAct_commutes_act
#print axioms AffineVacuumModule.current_action_restricted
