import FinitePairingCoordinates

/-! Base change on the actual multiplication-pairing quotients. A
specialization is specified on the original algebras and on their
basis vectors. The map then induces the expected semilinear ring map
between the split radical quotients, even when the map on coefficients
is neither injective nor surjective. -/
namespace PairingSpecialization
open Lean.Grind
open SaturatedImage ConstantRankPivot AlternatingRadicalQuotient FinitePairingCoordinates

variable {R S A B I E : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {b : SplitBasis R A I E} {b' : SplitBasis S B I E}
variable {f : AdditiveFunctional A R} {g : AdditiveFunctional B S}

structure Specialization (s : RingMap R S) (b : SplitBasis R A I E)
    (b' : SplitBasis S B I E) (f : AdditiveFunctional A R) (g : AdditiveFunctional B S) where
  algebra : RingMap A B
  trace : ∀ a : A, g.run (algebra.run a) = s.run (f.run a)
  left : ∀ i, algebra.run (b.left i) = b'.left i
  right : ∀ e, algebra.run (b.right e) = b'.right e
  scalars : ∀ r, algebra.run (b.scalars.run r) = b'.scalars.run (s.run r)
  pivotList : b'.pivots = b.pivots

variable {s : RingMap R S} (sp : Specialization s b b' f g)

private theorem map_sub_of_ringMap (φ : RingMap A B) (a c : A) :
    φ.run (a - c) = φ.run a - φ.run c := by
  have h := φ.add (a - c) c
  have eq : a - c + c = a := by grind
  rw [eq] at h
  grind

theorem testVector_map (j : I ⊕ E) :
    sp.algebra.run (testVector b j) = testVector b' j := by
  cases j with
  | inl i => exact sp.left i
  | inr e => exact sp.right e

theorem traceColumn_map (a : A) :
    traceColumn b' g (sp.algebra.run a) = fun j => s.run (traceColumn b f a j) := by
  funext j
  change g.run (sp.algebra.run a * testVector b' j) = s.run (f.run (a * testVector b j))
  rw [← testVector_map sp, ← sp.algebra.mul, sp.trace]

include sp in
theorem pivotMatrix_map : pivotMatrix b' g = mapMatrix s (pivotMatrix b f) := by
  funext j i
  have h := congrFun (traceColumn_map sp (b.left i)) j
  rw [sp.left] at h
  exact h

include sp in
theorem extraMatrix_map : extraMatrix b' g = mapMatrix s (extraMatrix b f) := by
  funext j e
  have h := congrFun (traceColumn_map sp (b.right e)) j
  rw [sp.right] at h
  exact h

variable (linear' : ∀ r : S, ∀ z : B, g.run (b'.scalars.run r * z) = r * g.run z)

include linear' in
theorem radical_map {a : A} (h : InRadical f a) : InRadical g (sp.algebra.run a) := by
  apply (radical_iff_trace_zero b' g linear' _).2
  rw [traceColumn_map sp]
  funext j
  exact (congrArg s.run (h (testVector b j))).trans s.zero

include linear' in
theorem rel_map {a c : A} (h : Rel f a c) : Rel g (sp.algebra.run a) (sp.algebra.run c) := by
  change InRadical g (sp.algebra.run a - sp.algebra.run c)
  rw [← map_sub_of_ringMap]
  exact radical_map sp linear' h

/-- Quotient specialization is an actual ring map on representatives. -/
def quotientMap : RingMap (PairingQuotient f) (PairingQuotient g) where
  run := Quot.lift (fun a => mk g (sp.algebra.run a)) (fun _ _ h => Quot.sound (rel_map sp linear' h))
  zero := congrArg (mk g) sp.algebra.zero
  one := congrArg (mk g) sp.algebra.one
  add := by
    intro q q'
    obtain ⟨a, rfl⟩ := mk_surjective f q
    obtain ⟨c, rfl⟩ := mk_surjective f q'
    exact congrArg (mk g) (sp.algebra.add a c)
  mul := by
    intro q q'
    obtain ⟨a, rfl⟩ := mk_surjective f q
    obtain ⟨c, rfl⟩ := mk_surjective f q'
    exact congrArg (mk g) (sp.algebra.mul a c)

theorem quotientMap_scalar (r : R) :
    (quotientMap sp linear').run (mk f (b.scalars.run r)) = mk g (b'.scalars.run (s.run r)) :=
  congrArg (mk g) (sp.scalars r)

section Pivot
variable [DecidableEq I]
variable (p : UnitPivot b.pivots (pivotMatrix b f))
variable (factor : extraMatrix b f = mulMatrix b.pivots (pivotMatrix b f)
  (p.extraCoordinates (extraMatrix b f)))

include sp p factor in
/-- A pivot chart and its full column factorization specialize together. -/
theorem has_specialized_chart : ∃ p' : UnitPivot b'.pivots (pivotMatrix b' g),
    extraMatrix b' g = mulMatrix b'.pivots (pivotMatrix b' g)
      (p'.extraCoordinates (extraMatrix b' g)) := by
  rw [sp.pivotList, pivotMatrix_map sp, extraMatrix_map sp]
  exact ⟨p.specialize s, p.specialize_factorization _ factor s⟩

variable (linear : ∀ r : R, ∀ z : A, f.run (b.scalars.run r * z) = r * f.run z)
variable (complete : ∀ i, i ∈ b.pivots) (nodup : b.pivots.Nodup)
variable (p' : UnitPivot b'.pivots (pivotMatrix b' g))
variable (complete' : ∀ i, i ∈ b'.pivots) (nodup' : b'.pivots.Nodup)
variable (factor' : extraMatrix b' g = mulMatrix b'.pivots (pivotMatrix b' g)
  (p'.extraCoordinates (extraMatrix b' g)))

/-- In split coordinates, specialization is entrywise on the
coefficient vectors, even when the target uses a different set of
pivot rows. -/
theorem quotientMap_coordinates (q : PairingQuotient f) :
    quotientCoordinates b' g linear' p' complete' nodup' factor' ((quotientMap sp linear').run q) =
      fun i => s.run (quotientCoordinates b f linear p complete nodup factor q i) := by
  obtain ⟨a, rfl⟩ := mk_surjective f q
  change p'.readCoordinates (traceColumn b' g (sp.algebra.run a)) =
    fun i => s.run (reducedCoordinates b f p a i)
  have h : applyMatrix b'.pivots (pivotMatrix b' g)
      (fun i => s.run (reducedCoordinates b f p a i)) = traceColumn b' g (sp.algebra.run a) := by
    funext j
    rw [sp.pivotList, pivotMatrix_map sp, ← map_apply, traceColumn_map sp]
    exact congrArg s.run (congrFun (reconstructed_trace b f linear p complete nodup factor a) j)
  rw [← h, p'.read_image complete' nodup']

include p factor linear complete nodup p' complete' nodup' factor' in
theorem quotientMap_reconstruct (v : I → R) :
    (quotientMap sp linear').run (reconstructQuotient b f v) =
      reconstructQuotient b' g (fun i => s.run (v i)) := by
  have eq := quotientMap_coordinates sp linear' p factor linear complete nodup p' complete' nodup'
    factor' (reconstructQuotient b f v)
  rw [read_reconstructed b f linear p complete nodup factor] at eq
  have exactEq := congrArg (reconstructQuotient b' g) eq
  rwa [reconstruct_read b' g linear' p' complete' nodup' factor'] at exactEq

end Pivot
end PairingSpecialization

#print axioms PairingSpecialization.radical_map
#print axioms PairingSpecialization.quotientMap_scalar
#print axioms PairingSpecialization.has_specialized_chart
#print axioms PairingSpecialization.quotientMap_coordinates
#print axioms PairingSpecialization.quotientMap_reconstruct
