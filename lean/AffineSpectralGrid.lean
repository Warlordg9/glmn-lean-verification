import QuadraticPlanarContraction

/-! Simultaneous intersections of two affine line arrangements with
invertible crosswise slope gaps. The product of the pairwise time
coordinates belongs to the defining ideal over an arbitrary test ring.
Over a field, the points of the geometric intersection are exactly the
pairwise crossings. -/
namespace AffineSpectralGrid
open Lean.Grind

structure Line (R : Type) where
  slope : R
  intercept : R

variable {R : Type} [CommRing R]

def value (x t : R) (a : Line R) : R := x - a.slope*t - a.intercept

def gap (a b : Line R) : R := a.slope - b.slope

def crossTime (inv : R) (a b : Line R) : R := inv*(b.intercept-a.intercept)

def crossValue (inv : R) (a b : Line R) : R := a.slope*crossTime inv a b+a.intercept

def product {X : Type} (ls : List X) (f : X → R) : R := (ls.map f).prod

@[simp] theorem product_nil {X : Type} (f : X → R) : product [] f = 1 := rfl
@[simp] theorem product_cons {X : Type} (a : X) (ls : List X) (f : X → R) :
    product (a::ls) f = f a * product ls f := rfl

def lineProduct (x t : R) (ls : List (Line R)) : R := product ls (value x t)

def timeRow (t : R) (inverse : Line R → Line R → R) (a : Line R) (bs : List (Line R)) : R :=
  product bs (fun b => t - crossTime (inverse a b) a b)

def timeProduct (t : R) (inverse : Line R → Line R → R)
    (as bs : List (Line R)) : R := product as (fun a => timeRow t inverse a bs)

theorem factor_cross (x t inv : R) (a b : Line R) (unit : inv*gap a b = 1) :
    value x t b = value x t a + gap a b*(t-crossTime inv a b) := by
  unfold value crossTime gap at *
  grind

theorem crossing_lies_on_lines (inv : R) (a b : Line R) (unit : inv*gap a b = 1) :
    value (crossValue inv a b) (crossTime inv a b) a = 0 ∧
      value (crossValue inv a b) (crossTime inv a b) b = 0 := by
  have left : value (crossValue inv a b) (crossTime inv a b) a = 0 := by
    unfold value crossValue
    grind
  refine ⟨left,?_⟩
  rw [factor_cross _ _ inv a b unit,left,AddCommGroup.sub_self,Semiring.mul_zero,
    Semiring.add_zero]

theorem crossing_unique (x t inv : R) (a b : Line R) (unit : inv*gap a b = 1)
    (left : value x t a = 0) (right : value x t b = 0) :
    t = crossTime inv a b ∧ x = crossValue inv a b := by
  have h := factor_cross x t inv a b unit
  rw [left,right,AddCommMonoid.zero_add] at h
  have eq := congrArg (inv*·) h
  rw [Semiring.mul_zero,← Semiring.mul_assoc,unit,Semiring.one_mul] at eq
  have ht : t = crossTime inv a b := by grind
  refine ⟨ht,?_⟩
  unfold value at left
  unfold crossValue
  rw [← ht]
  grind

private theorem product_mul {X : Type} (ls : List X) (f g : X → R) :
    product ls (fun a => f a*g a) = product ls f*product ls g := by
  induction ls with
  | nil => simp [Semiring.one_mul]
  | cons a rest ih => simp only [product_cons,ih]; grind only

private theorem product_congr {X : Type} (ls : List X) (f g : X → R)
    (eq : ∀ a ∈ ls, f a = g a) : product ls f = product ls g := by
  unfold product
  rw [List.map_congr_left eq]

private theorem product_one {X : Type} (ls : List X) : product ls (fun _ => (1 : R)) = 1 := by
  induction ls with
  | nil => rfl
  | cons a rest ih => rw [product_cons,ih,Semiring.one_mul]

/-- Congruence of products modulo a principal generator, with a
literal multiple as the certificate. -/
private theorem product_mod {X : Type} (ls : List X) (f g : X → R) (p : R)
    (hq : ∀ a ∈ ls, ∃ q : R, f a = g a + p*q) :
    ∃ q : R, product ls f = product ls g + p*q := by
  induction ls with
  | nil => exact ⟨0,by simp [Semiring.mul_zero,Semiring.add_zero]⟩
  | cons a rest ih =>
    obtain ⟨h,hh⟩ := hq a List.mem_cons_self
    obtain ⟨q,hq⟩ := ih (fun z hz => hq z (List.mem_cons_of_mem _ hz))
    refine ⟨g a*q + h*product rest g + p*h*q,?_⟩
    simp only [product_cons,hh,hq]
    grind

private theorem row_ideal (x t : R) (inverse : Line R → Line R → R)
    (a : Line R) (bs : List (Line R)) (unit : ∀ b ∈ bs, inverse a b*gap a b = 1) :
    ∃ q : R, timeRow t inverse a bs = value x t a*q +
      lineProduct x t bs*product bs (inverse a) := by
  let rest := fun b => gap a b*(t-crossTime (inverse a b) a b)
  obtain ⟨q,eq⟩ := product_mod bs (value x t) rest (value x t a) (fun b hb =>
    ⟨1,by rw [Semiring.mul_one,factor_cross _ _ _ a b (unit b hb),Semiring.add_comm]⟩)
  have unitProduct : product bs (inverse a) * product bs (gap a) = 1 := by
    rw [← product_mul,product_congr bs _ (fun _ => 1) unit,product_one]
  change lineProduct x t bs = product bs rest + value x t a*q at eq
  have fac : product bs rest = product bs (gap a)*timeRow t inverse a bs :=
    product_mul bs _ _
  rw [fac] at eq
  refine ⟨-(product bs (inverse a)*q),?_⟩
  have divided := congrArg (product bs (inverse a)*·) eq
  rw [Semiring.left_distrib,← Semiring.mul_assoc,unitProduct,Semiring.one_mul] at divided
  grind

/-- The monic polynomial in the projected time coordinate is a
concrete member of the ideal of the two line products. -/
theorem timeProduct_mem_ideal (x t : R) (inverse : Line R → Line R → R)
    (as bs : List (Line R)) (unit : ∀ a ∈ as, ∀ b ∈ bs, inverse a b*gap a b = 1) :
    QuadraticPlanarContraction.InIdeal (lineProduct x t as) (lineProduct x t bs)
      (timeProduct t inverse as bs) := by
  classical
  have ex (a : Line R) : ∃ q : R, a ∈ as → timeRow t inverse a bs = value x t a*q +
      lineProduct x t bs*product bs (inverse a) := by
    by_cases h : a ∈ as
    · obtain ⟨q,eq⟩ := row_ideal x t inverse a bs (unit a h)
      exact ⟨q,fun _ => eq⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  let q := fun a => Classical.choose (ex a)
  obtain ⟨g,eq⟩ := product_mod as (fun a => timeRow t inverse a bs)
    (fun a => value x t a*q a) (lineProduct x t bs)
    (fun a ha => ⟨product bs (inverse a),(Classical.choose_spec (ex a)) ha⟩)
  change timeProduct t inverse as bs = product as (fun a => value x t a*q a) +
    lineProduct x t bs*g at eq
  rw [product_mul] at eq
  refine ⟨product as q,g,?_⟩
  simpa only [lineProduct, CommSemiring.mul_comm] using eq

section Field
variable {K : Type} [Field K]

private theorem zero_product_iff {X : Type} (ls : List X) (f : X → K) :
    product ls f = 0 ↔ ∃ a ∈ ls, f a = 0 := by
  induction ls with
  | nil => simp [Ne.symm (Field.zero_ne_one (α := K))]
  | cons a tail ih =>
    rw [product_cons]
    constructor
    · intro h
      rcases Field.of_mul_eq_zero h with h | h
      · exact ⟨a,List.mem_cons_self,h⟩
      · obtain ⟨b,hb,h⟩ := ih.1 h
        exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
    · rintro ⟨b,hb,h⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [h,Semiring.zero_mul]
      · rw [ih.2 ⟨b,hb,h⟩,Semiring.mul_zero]

theorem field_solutions_are_crossings (x t : K) (as bs : List (Line K))
    (disjoint : ∀ a ∈ as, ∀ b ∈ bs, a.slope ≠ b.slope) :
    (lineProduct x t as = 0 ∧ lineProduct x t bs = 0) ↔
    ∃ a ∈ as, ∃ b ∈ bs, t = crossTime (gap a b)⁻¹ a b ∧ x = crossValue (gap a b)⁻¹ a b := by
  have units (a : Line K) (ha : a ∈ as) (b : Line K) (hb : b ∈ bs) :
      (gap a b)⁻¹*gap a b = 1 := by
    apply Field.inv_mul_cancel
    intro zero
    apply disjoint a ha b hb
    unfold gap at zero
    grind
  constructor
  · intro ⟨p,q⟩
    obtain ⟨a,ha,pa⟩ := (zero_product_iff as (value x t)).1 p
    obtain ⟨b,hb,pb⟩ := (zero_product_iff bs (value x t)).1 q
    exact ⟨a,ha,b,hb,crossing_unique x t (gap a b)⁻¹ a b (units a ha b hb) pa pb⟩
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩
    obtain ⟨pa,pb⟩ := crossing_lies_on_lines (gap a b)⁻¹ a b (units a ha b hb)
    exact ⟨(zero_product_iff _ _).2 ⟨a,ha,pa⟩,(zero_product_iff _ _).2 ⟨b,hb,pb⟩⟩

/-- The order on the projected crossings is by right-hand line first. -/
def projectedTimes (leftSlopes : List K) (rightLines : List (Line K)) : List K :=
  rightLines.flatMap (fun b => leftSlopes.map (fun a => (a-b.slope)⁻¹*b.intercept))

theorem projectedTimes_length (leftSlopes : List K) (rightLines : List (Line K)) :
    (projectedTimes leftSlopes rightLines).length = leftSlopes.length*rightLines.length := by
  induction rightLines with
  | nil => simp [projectedTimes]
  | cons b tail ih =>
    simp only [projectedTimes,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    rw [ih,Nat.mul_succ,Nat.add_comm]

private theorem fresh_outside {X : Type} (sequence : Nat → X) (injective : Function.Injective sequence)
    (forbidden : List X) : ∃ z, z ∉ forbidden := by
  classical
  have bounds : ∃ n, ∀ k, n ≤ k → sequence k ∉ forbidden := by
    induction forbidden with
    | nil => exact ⟨0,by simp⟩
    | cons h tail ih =>
      obtain ⟨n,hn⟩ := ih
      by_cases exists_eq : ∃ i, sequence i = h
      · obtain ⟨i,hi⟩ := exists_eq
        refine ⟨max n (i+1),?_⟩
        intro k hk inList
        rcases List.mem_cons.1 inList with eq | inTail
        · have sameIndex := injective (eq.trans hi.symm)
          omega
        · exact hn k (by omega) inTail
      · refine ⟨n,?_⟩
        intro k hk inList
        rcases List.mem_cons.1 inList with eq | inTail
        · exact exists_eq ⟨k,eq⟩
        · exact hn k hk inTail
  obtain ⟨k,hk⟩ := bounds
  exact ⟨sequence k,hk k (Nat.le_refl k)⟩

private theorem col_distinct (leftSlopes : List K) (distinct : leftSlopes.Nodup) (b v : K)
    (vNonzero : v ≠ 0) :
    (leftSlopes.map (fun a => (a-b)⁻¹*v)).Nodup := by
  induction leftSlopes with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨ha,htail⟩ := List.nodup_cons.1 distinct
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih htail⟩
    intro h
    obtain ⟨a',hm,same⟩ := List.mem_map.1 h
    have vv := Field.mul_inv_cancel vNonzero
    have e : (a'-b)⁻¹ = (a-b)⁻¹ := by grind
    have eq : a'-b = a-b := by
      have := congrArg (fun x : K => x⁻¹) e
      simpa only [Field.inv_inv] using this
    exact ha ((show a' = a by grind) ▸ hm)

/-- For any fixed disjoint slopes, intercepts can be chosen so all
crossing time coordinates are distinct. At each step the explicitly
listed forbidden intercepts are zero and gap times previous roots. -/
theorem exists_distinct_projectedTimes (sequence : Nat → K)
    (injective : Function.Injective sequence) (leftSlopes rightSlopes : List K)
    (distinct : leftSlopes.Nodup)
    (disjoint : ∀ a ∈ leftSlopes, ∀ b ∈ rightSlopes, a ≠ b) :
    ∃ rightLines : List (Line K), rightLines.map Line.slope = rightSlopes ∧
      (projectedTimes leftSlopes rightLines).Nodup := by
  induction rightSlopes with
  | nil => exact ⟨[],rfl,by simp [projectedTimes]⟩
  | cons b tail ih =>
    obtain ⟨old,slopes,noRepeat⟩ := ih (fun a ha c hc =>
      disjoint a ha c (List.mem_cons_of_mem _ hc))
    let previous := projectedTimes leftSlopes old
    let forbidden := 0::(leftSlopes.flatMap (fun a => previous.map (fun t => (a-b)*t)))
    obtain ⟨v,fresh⟩ := fresh_outside sequence injective forbidden
    have vNonzero : v ≠ 0 := by
      intro eq
      exact fresh (eq ▸ List.mem_cons_self)
    refine ⟨⟨b,v⟩::old,by simp only [List.map_cons,slopes],?_⟩
    rw [projectedTimes,List.flatMap_cons,List.nodup_append]
    refine ⟨col_distinct leftSlopes distinct b v vNonzero,noRepeat,?_⟩
    intro t ht u hu collision
    obtain ⟨a,ha,eq⟩ := List.mem_map.1 ht
    have gapNonzero : a-b ≠ 0 := by
      intro zero
      exact disjoint a ha b List.mem_cons_self (by grind)
    have unit := Field.mul_inv_cancel gapNonzero
    have valueEq : (a-b)*u = v := by grind
    apply fresh
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.2 ⟨a,ha,List.mem_map.2 ⟨u,hu,valueEq⟩⟩

section CharacteristicZero
variable [IsCharP K 0]
attribute [local instance] Semiring.natCast

/-- The construction applies in every characteristic-zero field. -/
theorem exists_distinct_projectedTimes_charZero (leftSlopes rightSlopes : List K)
    (distinct : leftSlopes.Nodup)
    (disjoint : ∀ a ∈ leftSlopes, ∀ b ∈ rightSlopes, a ≠ b) :
    ∃ rightLines : List (Line K), rightLines.map Line.slope = rightSlopes ∧
      (projectedTimes leftSlopes rightLines).Nodup := by
  apply exists_distinct_projectedTimes (fun n => (Nat.cast n : K))
  · intro a b eq
    have same := (IsCharP.natCast_ext_iff (α := K) 0).mp eq
    simpa only [Nat.mod_zero] using same
  · exact distinct
  · exact disjoint

end CharacteristicZero
end Field
end AffineSpectralGrid

#print axioms AffineSpectralGrid.timeProduct_mem_ideal
#print axioms AffineSpectralGrid.field_solutions_are_crossings
#print axioms AffineSpectralGrid.projectedTimes_length
#print axioms AffineSpectralGrid.exists_distinct_projectedTimes

#print axioms AffineSpectralGrid.exists_distinct_projectedTimes_charZero
