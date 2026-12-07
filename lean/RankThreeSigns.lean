import Lean

namespace RankThreeSigns

/-! A concrete symbolic check over Z. Variables 0–8 are the matrix units
in row-major order. Variable 9 is the even scalar parameter ρ. -/

abbrev Monomial := List Nat
abbrev Polynomial := List (Monomial × Int)

def odd (i : Nat) : Bool := i < 9 && ((i / 3 == 2) != (i % 3 == 2))

def sign (negative : Bool) : Int := if negative then -1 else 1

def parity (m : Monomial) : Bool := m.foldl (fun p i => p != odd i) false

def insertVariable (i : Nat) : Monomial → Option (Monomial × Int)
  | [] => some ([i], 1)
  | j :: js =>
    if i < j then
      some (i :: j :: js, 1)
    else if i == j && odd i then
      none
    else do
      let (tail, coefficient) ← insertVariable i js
      pure (j :: tail, sign (odd i && odd j) * coefficient)

def normalizeMonomial : Monomial → Option (Monomial × Int)
  | [] => some ([], 1)
  | i :: is => do
    let (tail, tailSign) ← normalizeMonomial is
    let (monomial, headSign) ← insertVariable i tail
    pure (monomial, headSign * tailSign)

def insertTerm (m : Monomial) (a : Int) : Polynomial → Polynomial
  | [] => if a == 0 then [] else [(m, a)]
  | (n, b) :: terms =>
    if a == 0 then
      (n, b) :: terms
    else
      match compare m n with
      | .lt => (m, a) :: (n, b) :: terms
      | .eq => if a + b == 0 then terms else (n, a + b) :: terms
      | .gt => (n, b) :: insertTerm m a terms

def add (f g : Polynomial) : Polynomial :=
  g.foldl (fun acc (m, a) => insertTerm m a acc) f

def scale (a : Int) (f : Polynomial) : Polynomial :=
  if a == 0 then [] else f.map (fun (m, b) => (m, a * b))

def mul (f g : Polynomial) : Polynomial :=
  f.foldl (fun acc (m, a) =>
    g.foldl (fun inner (n, b) =>
      match normalizeMonomial (m ++ n) with
      | none => inner
      | some (w, c) => insertTerm w (a * b * c) inner) acc) []

def var (i : Nat) : Polynomial := [([i], 1)]

def one : Polynomial := [([], 1)]

scoped infixl:65 " +ₛ " => add
scoped infixl:70 " *ₛ " => mul
scoped infixr:73 " •ₛ " => scale

def sub (f g : Polynomial) : Polynomial := f +ₛ (-1 •ₛ g)

scoped infixl:65 " -ₛ " => sub

def unitBracket (i j : Nat) : Polynomial :=
  if i >= 9 || j >= 9 then [] else
    let a := i / 3
    let b := i % 3
    let c := j / 3
    let d := j % 3
    let left := if b == c then var (3 * a + d) else []
    let right := if a == d then var (3 * c + b) else []
    left -ₛ (sign (odd i && odd j) •ₛ right)

def bracketWithVariable (i : Nat) : Monomial → Polynomial
  | [] => []
  | j :: js =>
    unitBracket i j *ₛ [(js, 1)] +ₛ
      (sign (odd i && odd j) •ₛ (var j *ₛ bracketWithVariable i js))

def monomialBracket (right : Monomial) : Monomial → Polynomial
  | [] => []
  | i :: is =>
    var i *ₛ monomialBracket right is +ₛ
      (sign (parity is && parity right) •ₛ (bracketWithVariable i right *ₛ [(is, 1)]))

def bracket (f g : Polynomial) : Polynomial :=
  f.foldl (fun acc (m, a) =>
    g.foldl (fun inner (n, b) => inner +ₛ ((a * b) •ₛ monomialBracket n m)) acc) []

def a := var 0
def x := var 1
def u := var 2
def y := var 3
def b := var 4
def r := var 5
def v := var 6
def s := var 7
def c := var 8
def rho := var 9
def t := x *ₛ y
def P := u *ₛ v
def Q := r *ₛ s
def B := x *ₛ r *ₛ v
def C := y *ₛ u *ₛ s
def H := t -ₛ rho *ₛ P
def delta := a -ₛ b -ₛ rho *ₛ (a +ₛ c)
def K := (one -ₛ rho) *ₛ P +ₛ Q
def J := delta *ₛ P +ₛ B +ₛ C

def square (f : Polynomial) : Polynomial := f *ₛ f
def cube (f : Polynomial) : Polynomial := f *ₛ f *ₛ f

def indices : List Nat := [0, 1, 2]

def entry (i j : Nat) : Polynomial := sign (j == 2) •ₛ var (3 * i + j)

def sum (terms : List Polynomial) : Polynomial := terms.foldl add []

def matrixPowerOf (matrix : Nat → Nat → Polynomial) : Nat → Nat → Nat → Polynomial
  | 0, i, j => if i == j then one else []
  | n + 1, i, j => sum (indices.map fun k => matrixPowerOf matrix n i k *ₛ matrix k j)

def matrixPower : Nat → Nat → Nat → Polynomial := matrixPowerOf entry

def supertraceOf (matrix : Nat → Nat → Polynomial) : Polynomial :=
  sum (indices.map fun i => sign (i == 2) •ₛ matrix i i)

def supertracePower (n : Nat) : Polynomial := supertraceOf (matrixPower n)

def offDiagonalEntry (i j : Nat) : Polynomial := if i == j then [] else entry i j

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem bracket_table :
    bracket H P = B -ₛ C ∧
    bracket H Q = (one -ₛ rho) *ₛ (C -ₛ B) ∧
    bracket H B = (-1 •ₛ (delta *ₛ B)) +ₛ H *ₛ ((one -ₛ rho) *ₛ P -ₛ Q) ∧
    bracket H C = delta *ₛ C -ₛ H *ₛ ((one -ₛ rho) *ₛ P -ₛ Q) ∧
    bracket H (P *ₛ Q) = [] := by decide

theorem supertrace_two :
    supertracePower 2 = square a +ₛ square b -ₛ square c +ₛ (2 •ₛ (H -ₛ K)) := by decide

theorem supertrace_three :
    supertracePower 3 = cube a +ₛ cube b +ₛ cube c +ₛ (3 •ₛ ((a +ₛ b) *ₛ H))
      -ₛ (3 •ₛ J) -ₛ (3 •ₛ ((b -ₛ c) *ₛ K)) := by decide

theorem supertrace_four_off_diagonal :
    supertraceOf (matrixPowerOf offDiagonalEntry 4) =
      (2 •ₛ square t) -ₛ (4 •ₛ (t *ₛ (P +ₛ Q))) -ₛ (4 •ₛ (P *ₛ Q)) := by decide

theorem nilpotent_products :
    square K = 2 •ₛ ((one -ₛ rho) *ₛ P *ₛ Q) ∧
    K *ₛ J = delta *ₛ P *ₛ Q ∧
    square J = -2 •ₛ (H *ₛ P *ₛ Q) ∧
    cube K = [] := by decide

section Jordan

def totalEven := a +ₛ b
def differenceEven := a -ₛ b
def jordanK := P +ₛ Q +ₛ r *ₛ v
def fourH := (4 •ₛ t) +ₛ square differenceEven -ₛ (4 •ₛ (P +ₛ Q))
def twoKappa := totalEven +ₛ (2 •ₛ c)
def twoJ :=
  (2 •ₛ (y *ₛ u *ₛ s)) +ₛ differenceEven *ₛ (P -ₛ Q) +ₛ
    ((2 •ₛ x) +ₛ twoKappa) *ₛ r *ₛ v

theorem jordan_invariants :
    2 •ₛ supertracePower 2 = square totalEven -ₛ (2 •ₛ square c) +ₛ fourH ∧
    4 •ₛ supertracePower 3 = cube totalEven +ₛ (4 •ₛ cube c) +ₛ
      (3 •ₛ (totalEven *ₛ fourH)) +ₛ (6 •ₛ (twoKappa *ₛ jordanK)) -ₛ (6 •ₛ twoJ) := by
  decide

theorem jordan_products :
    square jordanK = 2 •ₛ (P *ₛ Q) ∧
    jordanK *ₛ twoJ = -2 •ₛ (y *ₛ P *ₛ Q) ∧
    square twoJ = -2 •ₛ ((fourH +ₛ (2 •ₛ (twoKappa *ₛ y))) *ₛ P *ₛ Q) := by
  decide

theorem jordan_brackets :
    bracket y jordanK = [] ∧ bracket c jordanK = [] ∧
    bracket y twoJ = [] ∧ bracket c twoJ = [] ∧ bracket jordanK twoJ = [] := by
  decide

end Jordan

end RankThreeSigns

#print axioms RankThreeSigns.bracket_table
#print axioms RankThreeSigns.supertrace_two
#print axioms RankThreeSigns.supertrace_three
#print axioms RankThreeSigns.supertrace_four_off_diagonal
#print axioms RankThreeSigns.nilpotent_products
#print axioms RankThreeSigns.jordan_invariants
#print axioms RankThreeSigns.jordan_products
#print axioms RankThreeSigns.jordan_brackets
