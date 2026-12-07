import SymmetricPoissonPencil

/-! The signed Leibniz, skew-symmetry and Jacobi identities for the actual
symmetric operation, proved by lifting to the matrix enveloping algebra. -/
namespace SymmetricPoissonIdentities

open Lean.Grind TensorPresentation PBWFiltration HamiltonianPBWComparison
open SymmetricPoissonPencil PBWSupercommutator

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] [IsCharP K 0] {m n : Nat}

private abbrev Homogeneous (p : Bool) (x : U K m n) :=
  PBWPoissonBracket.Homogeneous p x

omit [IsCharP K 0] in
theorem product_parity (p q : Bool) {x y : U K m n}
    (px : Homogeneous p x) (py : Homogeneous q y) : Homogeneous (xor p q) (x*y) := by
  change EnvelopingParity.parityAutomorphism (x*y) = signed (xor p q) (x*y)
  rw [EnvelopingParity.parity_mul, px, py]
  cases p <;> cases q <;> simp [PBWSupercommutator.signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

omit [IsCharP K 0] in
private theorem regrade {d e : Nat} {x : U K m n} (same : d=e) (hx : Span true d x) :
    Span true e x := same ▸ hx

omit [IsCharP K 0] in
private theorem symbol_at {d e : Nat} {x : U K m n} (same : d=e)
    (hx : Span true d x) (he : Span true e x) : σ d x hx = σ e x he := by
  subst e
  rfl

omit [IsCharP K 0] in
private theorem signed_span' (p : Bool) {d : Nat} {x : U K m n} (hx : Span true d x) :
    Span true d (signed p x) := by
  cases p
  · exact hx
  · exact .neg hx

private theorem symbol_signed' (p : Bool) {d : Nat} {x : U K m n} (hx : Span true d x)
    (hs : Span true d (signed p x)) : σ d (signed p x) hs = signed p (σ d x hx) :=
  symbol_signed p hx

/-- Graded skew symmetry on the symmetric symbols of filtered
homogeneous elements. Degree zero is included. -/
theorem poisson_skew (p q : Bool) {d e : Nat} {x y : U K m n}
    (hx : Span true d x) (hy : Span true e y)
    (px : Homogeneous p x) (py : Homogeneous q y) :
    poisson (σ d x hx) (σ e y hy) = signed (!(p && q)) (poisson (σ e y hy) (σ d x hx)) := by
  rw [poisson_symbol_lifts p q hx hy px py, poisson_symbol_lifts q p hy hx py px]
  let B : U K m n := bracket q p y x
  have hb : Span true (e+d-1) B := bracket_span q p hy hx py px
  have hs := signed_span' (!(p && q)) hb
  calc
    _ = σ (d+e-1) (signed (!(p && q)) B) (regrade (by omega) hs) :=
      symbol_congr _ _ (bracket_superantisymm p q x y)
    _ = σ (e+d-1) (signed (!(p && q)) B) hs := symbol_at (by omega) _ _
    _ = _ := symbol_signed' _ hb hs

/-- The super-Leibniz rule on actual symmetric symbols, for arbitrary
filtered homogeneous lifts. Their respective degrees need not be exact. -/
theorem poisson_leibniz_right (p q r : Bool) {d e f : Nat} {x y z : U K m n}
    (hx : Span true d x) (hy : Span true e y) (hz : Span true f z)
    (px : Homogeneous p x) (py : Homogeneous q y) (pz : Homogeneous r z)
    (hd : 0 < d) :
    poisson (σ d x hx) (σ e y hy * σ f z hz) =
      poisson (σ d x hx) (σ e y hy) * σ f z hz +
      signed (p && q) (σ e y hy * poisson (σ d x hx) (σ f z hz)) := by
  let xy : U K m n := bracket p q x y
  let xz : U K m n := bracket p r x z
  have hxy : Span true (d+e-1) xy := bracket_span p q hx hy px py
  have hxz : Span true (d+f-1) xz := bracket_span p r hx hz px pz
  have hyz := span_mul true hy hz
  have h1 : Span true (d+(e+f)-1) (xy*z) :=
    regrade (by omega) (span_mul true hxy hz)
  have h2 : Span true (d+(e+f)-1) (y*xz) :=
    regrade (by omega) (span_mul true hy hxz)
  have h2s := signed_span' (p && q) h2
  rw [← symbol_mul_at hy hz rfl hyz,
    poisson_symbol_lifts p (xor q r) hx hyz px (product_parity q r py pz),
    poisson_symbol_lifts p q hx hy px py, poisson_symbol_lifts p r hx hz px pz]
  calc
    _ = σ (d+(e+f)-1) (xy*z + signed (p && q) (y*xz)) (.add h1 h2s) :=
      symbol_congr _ _ (bracket_product_right p q r x y z)
    _ = σ (d+(e+f)-1) (xy*z) h1 + signed (p && q) (σ (d+(e+f)-1) (y*xz) h2) := by
      rw [symbol_add h1 h2s, symbol_signed' _ h2 h2s]
    _ = _ := by
      rw [symbol_mul_at hxy hz (by omega) h1, symbol_mul_at hy hxz (by omega) h2]

/-- The graded Jacobi identity on the concrete symmetric symbols of
arbitrary homogeneous filtered lifts of positive degrees. -/
theorem poisson_jacobi (p q r : Bool) {d e f : Nat} {x y z : U K m n}
    (hx : Span true d x) (hy : Span true e y) (hz : Span true f z)
    (px : Homogeneous p x) (py : Homogeneous q y) (pz : Homogeneous r z)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    poisson (σ d x hx) (poisson (σ e y hy) (σ f z hz)) =
      poisson (poisson (σ d x hx) (σ e y hy)) (σ f z hz) +
      signed (p && q) (poisson (σ e y hy) (poisson (σ d x hx) (σ f z hz))) := by
  let xy : U K m n := bracket p q x y
  let xz : U K m n := bracket p r x z
  let yz : U K m n := bracket q r y z
  have hxy : Span true (d+e-1) xy := bracket_span p q hx hy px py
  have hxz : Span true (d+f-1) xz := bracket_span p r hx hz px pz
  have hyz : Span true (e+f-1) yz := bracket_span q r hy hz py pz
  have pxy : Homogeneous (xor p q) xy := bracket_parity p q x y px py
  have pxz : Homogeneous (xor p r) xz := bracket_parity p r x z px pz
  have pyz : Homogeneous (xor q r) yz := bracket_parity q r y z py pz
  let A : U K m n := bracket (xor p q) r xy z
  let B : U K m n := bracket q (xor p r) y xz
  have a : Span true ((d+e-1)+f-1) A := bracket_span _ _ hxy hz pxy pz
  have b : Span true (e+(d+f-1)-1) B := bracket_span _ _ hy hxz py pxz
  have a' : Span true (d+(e+f-1)-1) A := regrade (by omega) a
  have b' : Span true (d+(e+f-1)-1) B := regrade (by omega) b
  have bs := signed_span' (p && q) b'
  rw [poisson_symbol_lifts q r hy hz py pz, poisson_symbol_lifts p q hx hy px py,
    poisson_symbol_lifts p r hx hz px pz, poisson_symbol_lifts p (xor q r) hx hyz px pyz,
    poisson_symbol_lifts (xor p q) r hxy hz pxy pz, poisson_symbol_lifts q (xor p r) hy hxz py pxz]
  calc
    _ = σ (d+(e+f-1)-1) (A + signed (p && q) B) (.add a' bs) :=
      symbol_congr _ _ (bracket_superJacobi p q r x y z)
    _ = σ (d+(e+f-1)-1) A a' + signed (p && q) (σ (d+(e+f-1)-1) B b') := by
      rw [symbol_add a' bs, symbol_signed' _ b' bs]
    _ = _ := by
      rw [symbol_at (by omega) a' a, symbol_at (by omega) b' b]

end SymmetricPoissonIdentities

#print axioms SymmetricPoissonIdentities.poisson_skew
#print axioms SymmetricPoissonIdentities.poisson_leibniz_right
#print axioms SymmetricPoissonIdentities.poisson_jacobi
