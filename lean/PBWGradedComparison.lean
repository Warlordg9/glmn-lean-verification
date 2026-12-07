import PBWGradedPieces
import PBWGradedMultiplication
import PBWBasisCoordinates

/-! A common presentation of corresponding degree pieces by ordered
words of fixed length. All the operations are those of the filtration
quotients, including multiplication between different degrees. -/
namespace PBWGradedComparison

open Lean.Grind TensorPresentation MatrixPBWSpanning PBWFiltration PBWGradedPieces

variable {K : Type} [Field K] {m n : Nat}

abbrev Exact (d : Nat) (xs : List (K × RootWord m n)) : Prop :=
  ∀ t ∈ xs, t.2.val.length = d

def top (q : Bool) (d : Nat) (xs : List (K × RootWord m n)) (len : Exact d xs) :
    Piece (K := K) (m := m) (n := n) q d :=
  combinationSymbol q d xs (fun t ht => Nat.le_of_eq (len t ht))

abbrev Agreement : Prop :=
  ∀ (d : Nat) (xs ys : List (K × RootWord m n)) (hx : Exact d xs) (hy : Exact d ys),
    top true d xs hx = top true d ys hy ↔ top false d xs hx = top false d ys hy

def Paired (d : Nat) (x : Piece (K := K) (m := m) (n := n) true d)
    (y : Piece (K := K) (m := m) (n := n) false d) : Prop :=
  ∃ (xs : List (K × RootWord m n)) (len : Exact d xs),
    top true d xs len = x ∧ top false d xs len = y

theorem top_add (q : Bool) (d : Nat) (xs ys : List (K × RootWord m n))
    (hx : Exact d xs) (hy : Exact d ys) :
    add q d (top q d xs hx) (top q d ys hy) =
      top q d (xs ++ ys) (fun t ht => (List.mem_append.1 ht).elim (hx t) (hy t)) := by
  apply congrArg (symbol q d)
  apply Subtype.ext
  exact (combination_append q xs ys).symm

theorem top_smul (q : Bool) (d : Nat) (c : K) (xs : List (K × RootWord m n))
    (len : Exact d xs) :
    smul q d c (top q d xs len) =
      top q d (xs.map (fun x => (c*x.1, x.2))) (by
        intro t ht
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
        exact len v hv) := by
  apply congrArg (symbol q d)
  apply Subtype.ext
  exact (combination_scale q c xs).symm

theorem paired_zero (d : Nat) :
    Paired d (zero (K := K) (m := m) (n := n) true d) (zero false d) :=
  ⟨[], by simp, rfl, rfl⟩

theorem paired_add {d : Nat} {x x' : Piece (K := K) (m := m) (n := n) true d}
    {y y' : Piece (K := K) (m := m) (n := n) false d}
    (h : Paired d x y) (h' : Paired d x' y') : Paired d (add true d x x') (add false d y y') := by
  obtain ⟨xs, hx, rfl, rfl⟩ := h
  obtain ⟨ys, hy, rfl, rfl⟩ := h'
  exact ⟨xs ++ ys, fun t ht => (List.mem_append.1 ht).elim (hx t) (hy t),
    (top_add true d xs ys hx hy).symm, (top_add false d xs ys hx hy).symm⟩

theorem paired_smul {d : Nat} {x : Piece (K := K) (m := m) (n := n) true d}
    {y : Piece (K := K) (m := m) (n := n) false d} (c : K) (h : Paired d x y) :
    Paired d (smul true d c x) (smul false d c y) := by
  obtain ⟨xs, len, rfl, rfl⟩ := h
  exact ⟨_, _, (top_smul true d c xs len).symm, (top_smul false d c xs len).symm⟩

theorem paired_total (d : Nat) (x : Piece (K := K) (m := m) (n := n) true d) :
    ∃ y, Paired d x y := by
  obtain ⟨xs, len, h⟩ := symbol_represented true d x
  exact ⟨top false d xs len, ⟨xs, len, h, rfl⟩⟩

theorem paired_total_inverse (d : Nat) (y : Piece (K := K) (m := m) (n := n) false d) :
    ∃ x, Paired d x y := by
  obtain ⟨xs, len, h⟩ := symbol_represented false d y
  exact ⟨top true d xs len, ⟨xs, len, rfl, h⟩⟩

theorem paired_unique (agree : Agreement (K := K) (m := m) (n := n)) {d : Nat}
    {x x' : Piece (K := K) (m := m) (n := n) true d}
    {y y' : Piece (K := K) (m := m) (n := n) false d}
    (h : Paired d x y) (h' : Paired d x' y') : x = x' ↔ y = y' := by
  obtain ⟨xs, hx, rfl, rfl⟩ := h
  obtain ⟨ys, hy, rfl, rfl⟩ := h'
  exact agree d xs ys hx hy

noncomputable def pieceMap (d : Nat) (x : Piece (K := K) (m := m) (n := n) true d) :
    Piece (K := K) (m := m) (n := n) false d := Classical.choose (paired_total d x)

theorem pieceMap_bijective (agree : Agreement (K := K) (m := m) (n := n)) (d : Nat) :
    (Function.Injective (pieceMap (K := K) (m := m) (n := n) d)) ∧
      Function.Surjective (pieceMap (K := K) (m := m) (n := n) d) := by
  constructor
  · intro x x' h
    exact (paired_unique agree (Classical.choose_spec (paired_total d x))
      (Classical.choose_spec (paired_total d x'))).mpr h
  · intro y
    obtain ⟨x, h⟩ := paired_total_inverse d y
    exact ⟨x, (paired_unique agree (Classical.choose_spec (paired_total d x)) h).mp rfl⟩

theorem pieceMap_eq_iff (agree : Agreement (K := K) (m := m) (n := n)) {d : Nat}
    (x : Piece (K := K) (m := m) (n := n) true d) (y : Piece (K := K) (m := m) (n := n) false d) :
    pieceMap d x = y ↔ Paired d x y := by
  have paired : Paired d x (pieceMap d x) := Classical.choose_spec (paired_total d x)
  constructor
  · intro h
    exact h ▸ paired
  · intro h
    exact (paired_unique agree paired h).mp rfl

theorem pieceMap_add (agree : Agreement (K := K) (m := m) (n := n)) (d : Nat)
    (x y : Piece (K := K) (m := m) (n := n) true d) :
    pieceMap d (add true d x y) =
      add false d (pieceMap d x) (pieceMap d y) :=
  (pieceMap_eq_iff agree _ _).mpr
    (paired_add ((pieceMap_eq_iff agree _ _).mp rfl) ((pieceMap_eq_iff agree _ _).mp rfl))

theorem pieceMap_smul (agree : Agreement (K := K) (m := m) (n := n)) (d : Nat) (c : K)
    (x : Piece (K := K) (m := m) (n := n) true d) :
    pieceMap d (smul true d c x) = smul false d c (pieceMap d x) :=
  (pieceMap_eq_iff agree _ _).mpr (paired_smul c ((pieceMap_eq_iff agree _ _).mp rfl))

open PBWBasisCoordinates in
theorem agreement_of_independent
    (hu : Independent (K := K) (m := m) (n := n) true)
    (hs : Independent (K := K) (m := m) (n := n) false) :
    Agreement (K := K) (m := m) (n := n) := by
  intro d xs ys hx hy
  let diff := xs ++ ys.map (fun x => (-x.1, x.2))
  have characterize (q : Bool) (ind : Independent (K := K) (m := m) (n := n) q) :
      top q d xs hx = top q d ys hy ↔ ∀ w, d ≤ w.val.length → sumAt diff w = 0 := by
    change symbol q d _ = symbol q d _ ↔ _
    rw [symbol_eq_iff]
    change Below q d (combination q xs - combination q ys) ↔ _
    have eq : combination q diff = combination q xs - combination q ys := by
      dsimp only [diff]
      rw [combination_append, combination_neg, AddCommGroup.sub_eq_add_neg]
    rw [← eq, below_combination_iff_sumAt q ind]
  exact (characterize true hu).trans (characterize false hs).symm

section
variable [IsCharP K 0]

theorem paired_mul {d e : Nat} {x : Piece (K := K) (m := m) (n := n) true d}
    {x' : Piece (K := K) (m := m) (n := n) true e}
    {y : Piece (K := K) (m := m) (n := n) false d}
    {y' : Piece (K := K) (m := m) (n := n) false e}
    (h : Paired d x y) (h' : Paired e x' y') :
    Paired (d+e) (mul true d e x x') (mul false d e y y') := by
  obtain ⟨xs, hx, rfl, rfl⟩ := h
  obtain ⟨ys, hy, rfl, rfl⟩ := h'
  obtain ⟨zs, hzs, hs, hu⟩ :=
    PBWGradedMultiplication.combination_mul_straightens_at_top d e xs ys hx hy
  refine ⟨zs, hzs, ?_, ?_⟩
  · symm
    apply Quotient.sound
    exact hu
  · apply congrArg (symbol false (d+e))
    apply Subtype.ext
    exact hs

theorem pieceMap_mul (agree : Agreement (K := K) (m := m) (n := n)) (d e : Nat)
    (x : Piece (K := K) (m := m) (n := n) true d)
    (y : Piece (K := K) (m := m) (n := n) true e) :
    pieceMap (d+e) (mul true d e x y) = mul false d e (pieceMap d x) (pieceMap e y) :=
  (pieceMap_eq_iff agree _ _).mpr
    (paired_mul ((pieceMap_eq_iff agree _ _).mp rfl) ((pieceMap_eq_iff agree _ _).mp rfl))

end

end PBWGradedComparison

#print axioms PBWGradedComparison.pieceMap_bijective
#print axioms PBWGradedComparison.pieceMap_add
#print axioms PBWGradedComparison.pieceMap_smul
#print axioms PBWGradedComparison.pieceMap_mul
