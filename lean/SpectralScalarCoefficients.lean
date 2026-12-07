import BivariateDehomogenization
import RectangleCoordinateAlgebra

/-!
# Spectral coefficient calculations over a scalar algebra

Polynomial coefficients range in a commutative ring (R) equipped with
a unital map from a characteristic-zero field (K). The roots and all
division operations come from (K). No integral-domain assumption on
(R) is used.
-/
namespace SpectralScalarCoefficients

open Lean.Grind
open RectangleCoordinateAlgebra (CoefficientMap)
open BivariateDehomogenization (evaluate)
open SpectralCoefficients (characteristic)

variable {K R : Type} [Field K] [CommRing R] (f : CoefficientMap K R)

theorem map_neg (x : K) : f.run (-x) = -f.run x := by
  have eq := f.add (-x) x
  rw [Ring.neg_add_cancel,f.zero] at eq
  grind only

theorem map_sub (x y : K) : f.run (x-y) = f.run x-f.run y := by
  simp only [Ring.sub_eq_add_neg, f.add, map_neg]

theorem cancel_scalar {x : K} (unit : x≠0) {r : R} (eq : f.run x*r=0) : r=0 := by
  have h := congrArg (fun z => f.run x⁻¹*z) eq
  have inv : f.run x⁻¹ * f.run x = 1 := by
    rw [← f.mul, CommSemiring.mul_comm, Field.mul_inv_cancel unit, f.one]
  change f.run x⁻¹*(f.run x*r)=f.run x⁻¹*0 at h
  rwa [← Semiring.mul_assoc,inv,Semiring.one_mul,Semiring.mul_zero] at h

def characteristicOver (roots : List K) (x : R) : R :=
  (roots.map fun a => x-f.run a).prod

theorem characteristic_at_scalar (roots : List K) (x : K) :
    characteristicOver f roots (f.run x) = f.run (characteristic roots x) := by
  induction roots with
  | nil => exact f.one.symm
  | cons a roots ih =>
    change (f.run x-f.run a)*characteristicOver f roots (f.run x) =
      f.run ((x-a)*characteristic roots x)
    rw [ih,← map_sub, f.mul]

theorem characteristic_root_iff (roots : List K) (x : K) :
    characteristic roots x = 0 ↔ x ∈ roots := by
  induction roots with
  | nil => simp [characteristic, Ne.symm (Field.zero_ne_one (α := K))]
  | cons a roots ih =>
    change (x-a)*characteristic roots x=0 ↔ x ∈ a::roots
    constructor
    · intro eq
      rcases Field.of_mul_eq_zero eq with h | h
      · exact List.mem_cons.mpr (.inl (by grind only))
      · exact List.mem_cons_of_mem _ (ih.mp h)
    · intro hx
      rcases List.mem_cons.mp hx with same | tail
      · subst x
        rw [AddCommGroup.sub_self,Semiring.zero_mul]
      · rw [ih.mpr tail,Semiring.mul_zero]

def divideLinear (root : R) : List R → List R
  | [] => []
  | [_] => []
  | _::b::cs => evaluate root (b::cs) :: divideLinear root (b::cs)

theorem evaluate_divideLinear (xs : List R) (x root : R) :
    evaluate x xs = evaluate root xs+(x-root)*evaluate x (divideLinear root xs) := by
  induction xs with
  | nil => simp [evaluate,divideLinear,Semiring.mul_zero,AddCommMonoid.zero_add]
  | cons c xs ih =>
    cases xs with
    | nil => simp [evaluate,divideLinear,Semiring.mul_zero,AddCommMonoid.add_zero]
    | cons b xs =>
      change c+x*evaluate x (b::xs) = c+root*evaluate root (b::xs) +
        (x-root)*(evaluate root (b::xs)+x*evaluate x (divideLinear root (b::xs)))
      rw [ih]
      grind only

theorem divide_length (root : R) (xs : List R) :
    (divideLinear root xs).length = xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [divideLinear,List.length_cons] at ih ⊢
      omega

private theorem coefficients_from_division (root : R) (xs : List R)
    (remainder : evaluate root xs=0) (quotient : ∀ c ∈ divideLinear root xs,c=0) :
    ∀ c ∈ xs,c=0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil =>
      have ha : a=0 := by
        simpa [evaluate,Semiring.mul_zero,AddCommMonoid.add_zero] using remainder
      simp [ha]
    | cons b xs =>
      have rest : evaluate root (b::xs)=0 := quotient _ (by simp [divideLinear])
      have divRest : ∀ c ∈ divideLinear root (b::xs),c=0 := by
        intro c hc
        exact quotient _ (by simp [divideLinear,hc])
      have ha : a=0 := by
        change a+root*evaluate root (b::xs)=0 at remainder
        simpa only [rest,Semiring.mul_zero,AddCommMonoid.add_zero] using remainder
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact ih rest divRest c hc

private theorem division_preserves_zeros (xs : List R) (a : K) {b : K} (diff : b≠a)
    (ha : evaluate (f.run a) xs=0) (hb : evaluate (f.run b) xs=0) :
    evaluate (f.run b) (divideLinear (f.run a) xs)=0 := by
  have eq := evaluate_divideLinear xs (f.run b) (f.run a)
  rw [ha,hb,AddCommMonoid.zero_add,← map_sub] at eq
  have nz : b-a≠0 := by intro h; exact diff (by grind only)
  exact cancel_scalar f nz eq.symm

/-- Scalar-valued node labels separate the bounded polynomials with
coefficients in (R). Each division step only uses a scalar unit. -/
theorem coefficients_vanish (roots : List K) (xs : List R) (distinct : roots.Nodup)
    (length : xs.length≤roots.length)
    (zero : ∀ a ∈ roots,evaluate (f.run a) xs=0) : ∀ c ∈ xs,c=0 := by
  induction roots generalizing xs with
  | nil =>
    have empty : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using length)
    simp [empty]
  | cons a roots ih =>
    obtain ⟨outside,unique⟩ := List.nodup_cons.mp distinct
    have headZero := zero a List.mem_cons_self
    have divLength : (divideLinear (f.run a) xs).length ≤ roots.length := by
      rw [divide_length]
      simp only [List.length_cons] at length
      omega
    have divZero : ∀ b ∈ roots, evaluate (f.run b) (divideLinear (f.run a) xs)=0 := by
      intro b hb
      exact division_preserves_zeros f xs a (fun eq => outside (eq ▸ hb))
        headZero (zero b (List.mem_cons_of_mem _ hb))
    exact coefficients_from_division _ _ headZero (ih _ unique divLength divZero)

def divideAll (xs : List R) : List K → List R
  | [] => xs
  | a::roots => divideAll (divideLinear (f.run a) xs) roots

theorem divide_all_length (xs : List R) (roots : List K) :
    (divideAll f xs roots).length = xs.length-roots.length := by
  induction roots generalizing xs with
  | nil => rfl
  | cons a roots ih =>
    simp only [divideAll,List.length_cons,ih,divide_length]
    omega

theorem factor_at_roots (xs : List R) (roots : List K) (distinct : roots.Nodup)
    (zero : ∀ a ∈ roots,evaluate (f.run a) xs=0) :
    ∀ x : R,evaluate x xs = characteristicOver f roots x*evaluate x (divideAll f xs roots) := by
  induction roots generalizing xs with
  | nil =>
    intro x
    simp [characteristicOver,divideAll,Semiring.one_mul]
  | cons a roots ih =>
    obtain ⟨outside,unique⟩ := List.nodup_cons.mp distinct
    have headZero := zero a List.mem_cons_self
    have divZero : ∀ b ∈ roots,evaluate (f.run b) (divideLinear (f.run a) xs)=0 := by
      intro b hb
      exact division_preserves_zeros f xs a (fun eq => outside (eq ▸ hb))
        headZero (zero b (List.mem_cons_of_mem _ hb))
    intro x
    rw [evaluate_divideLinear xs x (f.run a),headZero,AddCommMonoid.zero_add,
      ih _ unique divZero x]
    exact (Semiring.mul_assoc _ _ _).symm

def addCoefficients : List R → List R → List R
  | [], g => g
  | g, [] => g
  | a::p,b::q => (a+b)::addCoefficients p q

theorem evaluate_add (a b : List R) (x : R) :
    evaluate x (addCoefficients a b) = evaluate x a+evaluate x b := by
  induction a generalizing b with
  | nil => simp [addCoefficients,evaluate,AddCommMonoid.zero_add]
  | cons a p ih =>
    cases b with
    | nil => simp [addCoefficients,evaluate,AddCommMonoid.add_zero]
    | cons b q =>
      simp only [addCoefficients,evaluate,ih]
      grind only

theorem evaluate_scale (c x : R) (a : List R) :
    evaluate x (a.map (c * ·)) = c*evaluate x a := by
  induction a with
  | nil => simp [evaluate,Semiring.mul_zero]
  | cons a p ih =>
    simp only [List.map_cons,evaluate,ih]
    grind only

def multiplyLinear (a : R) (xs : List R) : List R :=
  addCoefficients (0::xs) (xs.map (-a * ·))

theorem evaluate_multiply_linear (a x : R) (xs : List R) :
    evaluate x (multiplyLinear a xs) = (x-a)*evaluate x xs := by
  rw [multiplyLinear,evaluate_add,evaluate_scale,evaluate]
  grind only

def multiplyCharacteristic : List K → List R → List R
  | [], xs => xs
  | a::roots,xs => multiplyLinear (f.run a) (multiplyCharacteristic roots xs)

theorem evaluate_multiply_characteristic (roots : List K) (xs : List R) (x : R) :
    evaluate x (multiplyCharacteristic f roots xs) = characteristicOver f roots x*evaluate x xs := by
  induction roots with
  | nil => simp [characteristicOver,multiplyCharacteristic,Semiring.one_mul]
  | cons a roots ih =>
    rw [multiplyCharacteristic,evaluate_multiply_linear,ih]
    exact (Semiring.mul_assoc _ _ _).symm

theorem evaluate_zero_coefficients (xs : List R) (zero : ∀ c ∈ xs,c=0) (x : R) :
    evaluate x xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [evaluate,zero a List.mem_cons_self,ih (fun c hc => zero c (List.mem_cons_of_mem _ hc)),
      Semiring.mul_zero,AddCommMonoid.zero_add]

variable [IsCharP K 0]
attribute [local instance] Semiring.natCast

theorem nat_cast_inj : Function.Injective (Nat.cast : Nat → K) := by
  intro a b eq
  simpa only [Nat.mod_zero] using (IsCharP.natCast_ext_iff (α := K) 0).mp eq

theorem linear_cancel_zero (xs : List R) (a : K)
    (zero : ∀ x : R,(x-f.run a)*evaluate x xs=0) : ∀ x : R,evaluate x xs=0 := by
  let node (i : Nat) := a+((i+1 : Nat) : K)
  have unique : Function.Injective node := by
    intro i j eq
    have same : ((i+1 : Nat) : K)=((j+1 : Nat) : K) := by
      dsimp [node] at eq
      grind only
    have h := nat_cast_inj same
    omega
  have outside (i : Nat) : node i≠a := by
    intro eq
    have same : ((i+1 : Nat) : K)=((0 : Nat) : K) := by
      dsimp [node] at eq
      rw [Semiring.natCast_zero]
      grind only
    have h := nat_cast_inj same
    omega
  let roots := (List.range xs.length).map node
  have distinct : roots.Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun ne eq => ne (unique eq))
  have size : xs.length≤roots.length := by simp [roots]
  have zeroAt : ∀ x ∈ roots,evaluate (f.run x) xs=0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have eq := zero (f.run (node i))
    rw [← map_sub] at eq
    apply cancel_scalar f (eq := eq)
    intro neq
    exact outside i (by grind only)
  exact evaluate_zero_coefficients xs (coefficients_vanish f roots xs distinct size zeroAt)

private theorem characteristic_cancel (roots : List K) (xs : List R)
    (zero : ∀ x : R,characteristicOver f roots x*evaluate x xs=0) :
    ∀ x : R,evaluate x xs=0 := by
  induction roots with
  | nil =>
    intro x
    simpa [characteristicOver,Semiring.one_mul] using zero x
  | cons a roots ih =>
    apply ih
    intro x
    rw [← evaluate_multiply_characteristic]
    apply linear_cancel_zero f (multiplyCharacteristic f roots xs) a
    intro z
    rw [evaluate_multiply_characteristic,← Semiring.mul_assoc]
    exact zero z

/-- The actual leading syzygy persists after any commutative scalar
extension of a characteristic-zero field. -/
theorem common_multiplier (p q : List K) (a b : List R) (pDistinct : p.Nodup)
    (disjoint : ∀ t ∈ p,t∉q)
    (cancel : ∀ x : R,characteristicOver f q x*evaluate x a =
      characteristicOver f p x*evaluate x b) :
    ∃ h : List R,h.length=a.length-p.length ∧
      (∀ x : R,evaluate x a=characteristicOver f p x*evaluate x h) ∧
      (∀ x : R,evaluate x b=characteristicOver f q x*evaluate x h) := by
  let h := divideAll f a p
  have roots : ∀ t ∈ p,evaluate (f.run t) a=0 := by
    intro t ht
    have eq := cancel (f.run t)
    rw [characteristic_at_scalar,characteristic_at_scalar,(characteristic_root_iff _ _).mpr ht,
      f.zero,Semiring.zero_mul] at eq
    exact cancel_scalar f (fun bad => disjoint t ht ((characteristic_root_iff _ _).mp bad)) eq
  have factors : ∀ x : R,evaluate x a=characteristicOver f p x*evaluate x h :=
    factor_at_roots f a p pDistinct roots
  refine ⟨h,divide_all_length f a p,factors,?_⟩
  let diff := addCoefficients b ((multiplyCharacteristic f q h).map ((-1 : R)* ·))
  have evalDiff (x : R) : evaluate x diff=evaluate x b-characteristicOver f q x*evaluate x h := by
    dsimp [diff]
    rw [evaluate_add,evaluate_scale,evaluate_multiply_characteristic]
    grind only
  have vanish : ∀ x : R,characteristicOver f p x*evaluate x diff=0 := by
    intro x
    have eq := cancel x
    rw [factors x] at eq
    rw [evalDiff]
    grind only
  intro x
  have eq := characteristic_cancel f p diff vanish x
  rw [evalDiff] at eq
  grind only

end SpectralScalarCoefficients

#print axioms SpectralScalarCoefficients.coefficients_vanish
#print axioms SpectralScalarCoefficients.common_multiplier
