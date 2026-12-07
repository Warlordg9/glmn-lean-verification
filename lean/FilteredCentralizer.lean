import Lean

/-! The descending-symbol argument in §5.1, for an actual commutant of a
family in an associative ring. The PBW symbol calculations for the intended
ring must be proved separately. The filtration is indexed starting at zero
with F₀ = 0, so that the usual degree-d part is F_(d+1). -/
namespace FilteredCentralizer
open Lean.Grind

section
variable {U I : Type} [Ring U]

def centralizes (t : I → U) (x : U) : Prop := ∀ i, t i * x = x * t i

theorem centralizes_sub (t : I → U) {x y : U}
    (hx : centralizes t x) (hy : centralizes t y) : centralizes t (x-y) := by
  intro i
  have xi := hx i
  have yi := hy i
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Ring.neg_mul, Ring.mul_neg, xi, yi]

/-- Injectivity of an actual leading-symbol map on a quotient is expressed
here by its exact difference criterion. A classical symbol lift at every
degree identifies a subalgebra inside the quantum commutant. -/
theorem eq_of_symbol_lifts (t : I → U) (A : U → Prop)
    (F : Nat → U → Prop) (Symbol : Nat → Type) (symbol : (n : Nat) → U → Symbol n)
    (zero : A 0) (add : ∀ a b, A a → A b → A (a+b))
    (inside : ∀ a, A a → centralizes t a)
    (bottom : ∀ x, F 0 x → x = 0) (exhaustive : ∀ x, ∃ n, F n x)
    (difference : ∀ n x y, F (n+1) x → F (n+1) y →
      symbol n x = symbol n y → F n (x-y))
    (lifts : ∀ n x, centralizes t x → F (n+1) x →
      ∃ y, A y ∧ F (n+1) y ∧ symbol n x = symbol n y) :
    ∀ x, A x ↔ centralizes t x := by
  have descend : ∀ n x, centralizes t x → F n x → A x := by
    intro n
    induction n with
    | zero =>
      intro x _ h
      rw [bottom x h]
      exact zero
    | succ n ih =>
      intro x hx h
      obtain ⟨y, hy, hf, he⟩ := lifts n x hx h
      have hxy := ih (x-y) (centralizes_sub t hx (inside y hy)) (difference n x y h hf he)
      have hsum : (x-y)+y = x := by grind
      rw [← hsum]
      exact add (x-y) y hxy hy
  intro x
  exact ⟨inside x, fun hx => by
    obtain ⟨n, hn⟩ := exhaustive x
    exact descend n x hx hn⟩

/-- A commutative subalgebra equal to the commutant of a family it contains
is maximal amongst commutative subalgebras. -/
theorem maximal_of_eq_commutant (t : I → U) (A : U → Prop)
    (contains : ∀ i, A (t i)) (eq : ∀ x, A x ↔ centralizes t x) :
    ∀ (B : U → Prop), (∀ x, A x → B x) →
      (∀ a b, B a → B b → a*b = b*a) → ∀ x, B x → A x := by
  intro B incl comm x hx
  apply (eq x).2
  intro i
  exact comm (t i) x (incl _ (contains i)) hx

end
end FilteredCentralizer

#print axioms FilteredCentralizer.centralizes_sub
#print axioms FilteredCentralizer.eq_of_symbol_lifts
#print axioms FilteredCentralizer.maximal_of_eq_commutant
