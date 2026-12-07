import SuperTensorTrace

/-!
# Quadratic correction in the Berezinian

The odd first-order blocks of a block-normalizing change of basis obey
two Sylvester equations. The resulting difference of the two normalized
diagonal traces equals the Schur-complement trace with its negative
sign. The proof uses ordinary rectangular matrix multiplication over a
possibly noncommutative ring and entrywise anticommutation of the two
odd blocks.
-/
namespace QuadraticBerezinianCorrection

open Lean.Grind
open SuperTensorTrace (summation)

variable {R : Type} [Ring R]

abbrev Matrix (R : Type) (m n : Nat) := Fin m → Fin n → R

def mul {i j k : Nat} (a : Matrix R i j) (b : Matrix R j k) : Matrix R i k :=
  fun x y => summation (List.finRange j) (fun z => a x z * b z y)

def matrixSub {m n : Nat} (a b : Matrix R m n) : Matrix R m n :=
  fun i j => a i j - b i j

local infixl:65 " -ₘ " => matrixSub

def trace {n : Nat} (a : Matrix R n n) : R :=
  summation (List.finRange n) (fun i => a i i)

def identity (n : Nat) : Matrix R n n :=
  fun i j => if i = j then 1 else 0

def Central {m n : Nat} (a : Matrix R m n) : Prop :=
  ∀ i j x, a i j * x = x * a i j

def Anti {m n k l : Nat} (a : Matrix R m n) (b : Matrix R k l) : Prop :=
  ∀ i j k l, a i j * b k l = -(b k l * a i j)

private theorem sum_congr {I : Type} (xs : List I) (f g : I → R)
    (h : ∀ i, f i = g i) : summation xs f = summation xs g :=
  congrArg List.sum (List.map_congr_left (fun i _ => h i))

private theorem sum_add {I : Type} (xs : List I) (f g : I → R) :
    summation xs (fun i => f i + g i) = summation xs f + summation xs g := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i xs ih =>
    change (f i + g i) + summation xs (fun i => f i + g i) =
      (f i + summation xs f) + (g i + summation xs g)
    rw [ih]
    grind only

private theorem sum_neg {I : Type} (xs : List I) (f : I → R) :
    summation xs (fun i => -f i) = -summation xs f := by
  induction xs with
  | nil => exact AddCommGroup.neg_zero.symm
  | cons i xs ih =>
    change -f i + summation xs (fun i => -f i) = -(f i + summation xs f)
    rw [ih]
    grind only

private theorem sum_sub {I : Type} (xs : List I) (f g : I → R) :
    summation xs (fun i => f i - g i) = summation xs f - summation xs g := by
  simp only [Ring.sub_eq_add_neg, sum_add, sum_neg]

private theorem sum_zero {I : Type} (xs : List I) : summation xs (fun _ => (0 : R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 0 + summation xs (fun _ => 0) = 0
    rw [ih, AddCommMonoid.zero_add]

private theorem sum_mul_left {I : Type} (xs : List I) (a : R) (f : I → R) :
    a * summation xs f = summation xs (fun i => a * f i) := by
  induction xs with
  | nil => exact Semiring.mul_zero a
  | cons i xs ih =>
    change a * (f i + summation xs f) = a * f i + summation xs (fun i => a * f i)
    rw [Semiring.left_distrib, ih]

private theorem sum_mul_right {I : Type} (xs : List I) (a : R) (f : I → R) :
    summation xs f * a = summation xs (fun i => f i * a) := by
  induction xs with
  | nil => exact Semiring.zero_mul a
  | cons i xs ih =>
    change (f i + summation xs f) * a = f i * a + summation xs (fun i => f i * a)
    rw [Semiring.right_distrib, ih]

private theorem sum_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → R) :
    summation xs (fun i => summation ys (f i)) =
      summation ys (fun j => summation xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons i xs ih =>
    change summation ys (f i) + summation xs (fun k => summation ys (f k)) =
      summation ys (fun j => f i j + summation xs (fun k => f k j))
    rw [ih, sum_add]

private theorem sum_point {I : Type} [DecidableEq I] (xs : List I) (a : I) (v : R)
    (unique : xs.Nodup) (present : a ∈ xs) :
    summation xs (fun i => if i = a then v else 0) = v := by
  induction xs with
  | nil => simp at present
  | cons i xs ih =>
    obtain ⟨notmem, tailUnique⟩ := List.nodup_cons.mp unique
    by_cases h : i = a
    · subst i
      have zero : summation xs (fun j => if j = a then v else 0) = 0 := by
        have noHit : ∀ j ∈ xs, (if j = a then v else 0) = 0 := by
          intro j hj
          have ne : j ≠ a := fun h => notmem (h ▸ hj)
          simp [ne]
        apply (congrArg List.sum (List.map_congr_left noHit)).trans
        exact sum_zero xs
      change (if a = a then v else 0) + summation xs _ = _
      simp only [ite_true, zero, AddCommMonoid.add_zero]
    · have mem : a ∈ xs := by simpa [List.mem_cons, Ne.symm h] using present
      change (if i = a then v else 0) + summation xs _ = _
      simp only [h, ite_false, ih tailUnique mem, AddCommMonoid.zero_add]

theorem mul_assoc {i j k l : Nat} (a : Matrix R i j) (b : Matrix R j k)
    (c : Matrix R k l) : mul (mul a b) c = mul a (mul b c) := by
  funext x y
  simp only [mul, sum_mul_left, sum_mul_right]
  rw [sum_swap (List.finRange k) (List.finRange j)]
  apply sum_congr
  intro t
  apply sum_congr
  intro u
  exact Semiring.mul_assoc _ _ _

theorem identity_mul {m n : Nat} (a : Matrix R m n) : mul (identity m) a = a := by
  funext i j
  unfold mul identity
  calc
    _ = summation (List.finRange m) (fun k => if k = i then a i j else 0) := by
      apply sum_congr
      intro k
      by_cases h : k = i
      · subst k
        simp only [ite_true, Semiring.one_mul]
      · simp only [h, Ne.symm h, ite_false, Semiring.zero_mul]
    _ = _ := sum_point (List.finRange m) i _ (List.nodup_finRange _) (List.mem_finRange _)

theorem mul_identity {m n : Nat} (a : Matrix R m n) : mul a (identity n) = a := by
  funext i j
  unfold mul identity
  calc
    _ = summation (List.finRange n) (fun k => if k = j then a i j else 0) := by
      apply sum_congr
      intro k
      by_cases h : k = j
      · subst k
        simp only [ite_true, Semiring.mul_one]
      · simp only [h, ite_false, Semiring.mul_zero]
    _ = _ := sum_point (List.finRange n) j _ (List.nodup_finRange _) (List.mem_finRange _)

theorem mul_sub {i j k : Nat} (a : Matrix R i j) (b c : Matrix R j k) :
    mul a (b -ₘ c) = mul a b -ₘ mul a c := by
  funext x y
  simp only [mul, matrixSub, Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg,
    sum_add, sum_neg]

theorem sub_mul {i j k : Nat} (a b : Matrix R i j) (c : Matrix R j k) :
    mul (a -ₘ b) c = mul a c -ₘ mul b c := by
  funext x y
  simp only [mul, matrixSub, Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul,
    sum_add, sum_neg]

theorem trace_sub {m : Nat} (a b : Matrix R m m) :
    trace (a -ₘ b) = trace a - trace b := by
  simp only [trace, matrixSub, sum_sub]

theorem trace_cycle {m n : Nat} (a : Matrix R m n) (b : Matrix R n m)
    (central : Central a) : trace (mul a b) = trace (mul b a) := by
  unfold trace mul
  rw [sum_swap (List.finRange m) (List.finRange n)]
  exact sum_congr _ _ _ (fun j => sum_congr _ _ _ (fun i => central i j _))

theorem trace_odd_cycle {m n : Nat} (a : Matrix R m n) (b : Matrix R n m)
    (anti : Anti a b) : trace (mul a b) = -trace (mul b a) := by
  unfold trace mul
  rw [sum_swap (List.finRange m) (List.finRange n), ← sum_neg]
  exact sum_congr _ _ _ (fun j =>
    (sum_congr _ _ _ (fun i => anti i j j i)).trans (sum_neg _ _))

theorem anti_mul_left {m n k l p : Nat} {a : Matrix R m n} {u : Matrix R n k}
    {v : Matrix R l p} (ca : Central a) (hu : Anti u v) : Anti (mul a u) v := by
  intro i j k l
  simp only [mul, sum_mul_right, sum_mul_left, ← sum_neg]
  apply sum_congr
  intro z
  calc
    (a i z * u z j) * v k l = a i z * (u z j * v k l) := Semiring.mul_assoc _ _ _
    _ = a i z * -(v k l * u z j) := by rw [hu]
    _ = -((v k l * a i z) * u z j) := by
      rw [Ring.mul_neg, ← Semiring.mul_assoc, ca]
    _ = -(v k l * (a i z * u z j)) := by rw [Semiring.mul_assoc]

theorem anti_mul_right {m n k l p : Nat} {a : Matrix R n k} {u : Matrix R m n}
    {v : Matrix R l p} (ca : Central a) (hu : Anti u v) : Anti (mul u a) v := by
  intro i j k l
  simp only [mul, sum_mul_right, sum_mul_left, ← sum_neg]
  apply sum_congr
  intro z
  calc
    (u i z * a z j) * v k l = u i z * (a z j * v k l) := Semiring.mul_assoc _ _ _
    _ = (u i z * v k l) * a z j := by rw [ca z j (v k l), Semiring.mul_assoc]
    _ = -(v k l * u i z) * a z j := by rw [hu]
    _ = -(v k l * (u i z * a z j)) := by rw [Ring.neg_mul, Semiring.mul_assoc]

/-- The trace corrections from the two diagonal blocks obtained by
solving the odd Sylvester equations give the quadratic Schur term. -/
theorem sylvester_trace_correction {m n : Nat}
    (a aInv : Matrix R m m) (d dInv : Matrix R n n)
    (b u : Matrix R m n) (c v : Matrix R n m)
    (aCentral : Central a) (dInvCentral : Central dInv)
    (aRight : mul a aInv = identity m)
    (dRight : mul d dInv = identity n) (dLeft : mul dInv d = identity n)
    (odd : Anti u v)
    (upper : b = mul u d -ₘ mul a u) (lower : c = mul v a -ₘ mul d v) :
    trace (mul aInv (mul b v)) - trace (mul dInv (mul c u)) =
      -trace (mul aInv (mul b (mul dInv c))) := by
  have vEq : v = mul (mul dInv v) a -ₘ mul dInv c := by
    conv => rhs; rw [lower]
    rw [mul_sub, ← mul_assoc dInv v a, ← mul_assoc dInv d v, dLeft, identity_mul]
    funext i j
    simp only [matrixSub]
    grind only
  have leftTrace :
      trace (mul aInv (mul b v)) =
        trace (mul b (mul dInv v)) - trace (mul aInv (mul b (mul dInv c))) := by
    conv => lhs; rw [vEq]
    rw [mul_sub, mul_sub, trace_sub]
    congr 1
    calc
      _ = trace (mul (mul aInv (mul b (mul dInv v))) a) := by
        simp only [mul_assoc]
      _ = trace (mul a (mul aInv (mul b (mul dInv v)))) :=
        (trace_cycle a _ aCentral).symm
      _ = _ := by rw [← mul_assoc a aInv, aRight, identity_mul]
  have rightTrace : trace (mul b (mul dInv v)) = trace (mul dInv (mul c u)) := by
    calc
      _ = trace (mul u v) - trace (mul (mul (mul a u) dInv) v) := by
        rw [upper, sub_mul, trace_sub, mul_assoc u d, ← mul_assoc d dInv v, dRight,
          identity_mul, mul_assoc (mul a u) dInv]
      _ = -trace (mul v u) + trace (mul v (mul (mul a u) dInv)) := by
        rw [trace_odd_cycle u v odd,
          trace_odd_cycle _ v (anti_mul_right dInvCentral (anti_mul_left aCentral odd))]
        grind only
      _ = -trace (mul v u) + trace (mul (mul dInv (mul v a)) u) := by
        rw [← mul_assoc v (mul a u) dInv,
          ← trace_cycle dInv (mul v (mul a u)) dInvCentral]
        simp only [mul_assoc]
      _ = _ := by
        rw [← mul_assoc dInv c u, lower, mul_sub, ← mul_assoc dInv d v, dLeft,
          identity_mul, sub_mul, trace_sub]
        grind only
  rw [leftTrace, rightTrace]
  grind only

def matrixAdd {m n : Nat} (a b : Matrix R m n) : Matrix R m n :=
  fun i j => a i j + b i j

local infixl:65 " +ₘ " => matrixAdd

theorem mul_add {i j k : Nat} (a : Matrix R i j) (b c : Matrix R j k) :
    mul a (b +ₘ c) = mul a b +ₘ mul a c := by
  funext x y
  simp only [mul, matrixAdd, Semiring.left_distrib, sum_add]

theorem add_mul {i j k : Nat} (a b : Matrix R i j) (c : Matrix R j k) :
    mul (a +ₘ b) c = mul a c +ₘ mul b c := by
  funext x y
  simp only [mul, matrixAdd, Semiring.right_distrib, sum_add]

theorem zero_mul {i j k : Nat} (b : Matrix R j k) :
    mul (fun (_ : Fin i) (_ : Fin j) => 0) b = (fun (_ : Fin i) (_ : Fin k) => 0) := by
  funext x y
  simp only [mul, Semiring.zero_mul, sum_zero]

theorem mul_zero {i j k : Nat} (a : Matrix R i j) :
    mul a (fun (_ : Fin j) (_ : Fin k) => 0) = (fun (_ : Fin i) (_ : Fin k) => 0) := by
  funext x y
  simp only [mul, Semiring.mul_zero, sum_zero]

structure Blocks (R : Type) (m n : Nat) where
  evenBlock : Matrix R m m
  upperBlock : Matrix R m n
  lowerBlock : Matrix R n m
  oddBlock : Matrix R n n

def blockMul {m n : Nat} (x y : Blocks R m n) : Blocks R m n where
  evenBlock := mul x.evenBlock y.evenBlock +ₘ mul x.upperBlock y.lowerBlock
  upperBlock := mul x.evenBlock y.upperBlock +ₘ mul x.upperBlock y.oddBlock
  lowerBlock := mul x.lowerBlock y.evenBlock +ₘ mul x.oddBlock y.lowerBlock
  oddBlock := mul x.lowerBlock y.upperBlock +ₘ mul x.oddBlock y.oddBlock

def normalizedChange {m n : Nat} (u : Matrix R m n) (v : Matrix R n m) :
    Blocks R m n := ⟨identity m, u, v, identity n⟩

def blockDiagonal {m n : Nat} (a : Matrix R m m) (d : Matrix R n n) :
    Blocks R m n := ⟨a, fun _ _ => 0, fun _ _ => 0, d⟩

private theorem eq_sub_add_iff {m n : Nat} {b x y z : Matrix R m n} :
    x +ₘ b = y +ₘ z ↔ b = (y -ₘ x) +ₘ z := by
  constructor <;> intro h <;> funext i j
  · have eq := congrFun (congrFun h i) j
    simp only [matrixAdd, matrixSub] at eq ⊢
    grind only
  · have eq := congrFun (congrFun h i) j
    simp only [matrixAdd, matrixSub] at eq ⊢
    grind only

/-- The diagonal corrections and off-diagonal equations from a normalized
intertwiner, with its cubic terms retained. -/
theorem normalized_intertwining_equations {m n : Nat}
    (a aNew : Matrix R m m) (d dNew : Matrix R n n)
    (b u : Matrix R m n) (c v : Matrix R n m)
    (h : blockMul ⟨a, b, c, d⟩ (normalizedChange u v) =
      blockMul (normalizedChange u v) (blockDiagonal aNew dNew)) :
    aNew = a +ₘ mul b v ∧ dNew = d +ₘ mul c u ∧
      b = (mul u d -ₘ mul a u) +ₘ mul u (mul c u) ∧
      c = (mul v a -ₘ mul d v) +ₘ mul v (mul b v) := by
  have ha := congrArg Blocks.evenBlock h
  have hd := congrArg Blocks.oddBlock h
  have hb := congrArg Blocks.upperBlock h
  have hc := congrArg Blocks.lowerBlock h
  have simplify_add_zero {i j : Nat} (x : Matrix R i j) :
      x +ₘ (fun _ _ => 0) = x := by
    funext i j
    exact AddCommMonoid.add_zero _
  have simplify_zero_add {i j : Nat} (x : Matrix R i j) :
      (fun _ _ => 0) +ₘ x = x := by
    funext i j
    exact AddCommMonoid.zero_add _
  have swap_add {i j : Nat} (x y : Matrix R i j) : x +ₘ y = y +ₘ x := by
    funext i j
    exact AddCommMonoid.add_comm _ _
  simp only [blockMul, normalizedChange, blockDiagonal, mul_identity, identity_mul,
    mul_zero, simplify_add_zero, simplify_zero_add] at ha hd hb hc
  rw [swap_add (mul c u) d] at hd
  refine ⟨ha.symm, hd.symm, ?_, ?_⟩
  · rw [← eq_sub_add_iff]
    simpa only [← hd, mul_add] using hb
  · rw [← eq_sub_add_iff, ← swap_add c (mul d v)]
    simpa only [← ha, mul_add] using hc

/-- All four odd factors vanish in the fourth-order quotient, even
with one central matrix inserted among them. -/
theorem four_factors_zero {i j k l p q : Nat}
    (x : Matrix R i j) (y : Matrix R j k) (z : Matrix R k l)
    (h : Matrix R l p) (w : Matrix R p q) (central : Central h)
    (vanish : ∀ a b c d e f g t,
      x a b * (y c d * (z e f * w g t)) = 0) :
    mul x (mul y (mul z (mul h w))) = fun _ _ => 0 := by
  funext a t
  simp only [mul, sum_mul_left]
  calc
    _ = summation (List.finRange j) (fun _ => (0 : R)) := by
      apply sum_congr
      intro b
      calc
        _ = summation (List.finRange k) (fun _ => (0 : R)) := by
          apply sum_congr
          intro d
          calc
            _ = summation (List.finRange l) (fun _ => (0 : R)) := by
              apply sum_congr
              intro f
              calc
                _ = summation (List.finRange p) (fun _ => (0 : R)) := by
                  apply sum_congr
                  intro g
                  calc
                    _ = h f g * (x a b * (y b d * (z d f * w g t))) := by
                      rw [← Semiring.mul_assoc (z d f), ← central f g (z d f),
                        Semiring.mul_assoc (h f g), ← Semiring.mul_assoc (y b d),
                        ← central f g (y b d), Semiring.mul_assoc (h f g),
                        ← Semiring.mul_assoc (x a b), ← central f g (x a b),
                        Semiring.mul_assoc (h f g)]
                    _ = 0 := by rw [vanish, Semiring.mul_zero]
                _ = 0 := sum_zero _
            _ = 0 := sum_zero _
        _ = 0 := sum_zero _
    _ = 0 := sum_zero _

theorem identity_central (m : Nat) : Central (identity (R := R) m) := by
  intro i j x
  unfold identity
  split
  · rw [Semiring.one_mul, Semiring.mul_one]
  · rw [Semiring.zero_mul, Semiring.mul_zero]

/-- The diagonal corrections of the literal normalized block product
give the negative Schur trace in any ring where four odd factors
vanish. Cubic terms in the outgoing block equations are eliminated
only after multiplying by the fourth odd factor. -/
theorem schur_trace_of_intertwining {m n : Nat}
    (a aNew aInv : Matrix R m m) (d dNew dInv : Matrix R n n)
    (b u : Matrix R m n) (c v : Matrix R n m)
    (evenA : Central a) (evenDInv : Central dInv)
    (aRight : mul a aInv = identity m)
    (dRight : mul d dInv = identity n) (dLeft : mul dInv d = identity n)
    (anti : Anti u v)
    (odd : R → Prop) (bOdd : ∀ i j, odd (b i j)) (cOdd : ∀ i j, odd (c i j))
    (uOdd : ∀ i j, odd (u i j)) (vOdd : ∀ i j, odd (v i j))
    (vanish : ∀ x y z w, odd x → odd y → odd z → odd w → x * (y * (z * w)) = 0)
    (h : blockMul ⟨a, b, c, d⟩ (normalizedChange u v) =
      blockMul (normalizedChange u v) (blockDiagonal aNew dNew)) :
    trace (mul aInv (aNew -ₘ a)) - trace (mul dInv (dNew -ₘ d)) =
      -trace (mul aInv (mul b (mul dInv c))) := by
  obtain ⟨ha, hd, hb, hc⟩ := normalized_intertwining_equations a aNew d dNew b u c v h
  let b₀ := mul u d -ₘ mul a u
  let c₀ := mul v a -ₘ mul d v
  let b₃ := mul u (mul c u)
  let c₃ := mul v (mul b v)
  have lin := sylvester_trace_correction a aInv d dInv b₀ u c₀ v evenA evenDInv
    aRight dRight dLeft anti rfl rfl
  change b = b₀ +ₘ b₃ at hb
  change c = c₀ +ₘ c₃ at hc
  have vanishBlocks {i j k l p q : Nat}
      (w₁ : Matrix R i j) (w₂ : Matrix R j k) (w₃ : Matrix R k l)
      (z : Matrix R l p) (w₄ : Matrix R p q) (central : Central z)
      (o₁ : ∀ a b, odd (w₁ a b)) (o₂ : ∀ a b, odd (w₂ a b))
      (o₃ : ∀ a b, odd (w₃ a b)) (o₄ : ∀ a b, odd (w₄ a b)) :
      mul w₁ (mul w₂ (mul w₃ (mul z w₄))) = fun _ _ => 0 :=
    four_factors_zero w₁ w₂ w₃ z w₄ central
      (fun a b c d e f g t => vanish _ _ _ _ (o₁ a b) (o₂ c d) (o₃ e f) (o₄ g t))
  have b₃v : mul b₃ v = fun _ _ => 0 := by
    simpa only [identity_mul, b₃, mul_assoc] using
      vanishBlocks u c u (identity n) v (identity_central n) uOdd cOdd uOdd vOdd
  have c₃u : mul c₃ u = fun _ _ => 0 := by
    simpa only [identity_mul, c₃, mul_assoc] using
      vanishBlocks v b v (identity m) u (identity_central m) vOdd bOdd vOdd uOdd
  have b₃c : mul b₃ (mul dInv c) = fun _ _ => 0 := by
    simpa only [b₃, mul_assoc] using
      vanishBlocks u c u dInv c evenDInv uOdd cOdd uOdd cOdd
  have b₃vInv : mul b₃ (mul dInv v) = fun _ _ => 0 := by
    simpa only [b₃, mul_assoc] using
      vanishBlocks u c u dInv v evenDInv uOdd cOdd uOdd vOdd
  have bc₃ : mul b (mul dInv c₃) = fun _ _ => 0 := by
    -- Here the central factor occurs immediately after the first matrix.
    funext a t
    simp only [c₃, mul, sum_mul_left]
    have sumVanish : ∀ k j l, summation (List.finRange n)
          (fun s => b a k * (dInv k j * (v j l * (b l s * v s t)))) = 0 := by
      intro k j l
      calc
        _ = summation (List.finRange n) (fun _ => (0 : R)) := by
          apply sum_congr
          intro s
          rw [← Semiring.mul_assoc (b a k), ← evenDInv k j (b a k),
            Semiring.mul_assoc (dInv k j), vanish _ _ _ _ (bOdd a k) (vOdd j l)
              (bOdd l s) (vOdd s t), Semiring.mul_zero]
        _ = 0 := sum_zero _
    simp only [sumVanish, sum_zero]
  have b₃c₃ : mul b₃ (mul dInv c₃) = fun _ _ => 0 := by
    change mul b₃ (mul dInv (mul v (mul b v))) = _
    rw [← mul_assoc dInv v, ← mul_assoc b₃, b₃vInv, zero_mul]
  have subOfAdd {i j : Nat} {x y z : Matrix R i j} (h : x = y +ₘ z) :
      y = x -ₘ z := by
    rw [h]
    funext a b
    simp only [matrixAdd, matrixSub]
    grind only
  have subCorrection {i j : Nat} {x y z : Matrix R i j} (h : x = y +ₘ z) :
      x -ₘ y = z := by
    rw [h]
    funext a b
    simp only [matrixAdd, matrixSub]
    grind only
  have subZero {i j : Nat} (x : Matrix R i j) : x -ₘ (fun _ _ => 0) = x := by
    funext a b
    simp only [matrixSub, Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
  have b₀v : mul b₀ v = mul b v := by
    rw [subOfAdd hb, sub_mul, b₃v, subZero]
  have c₀u : mul c₀ u = mul c u := by
    rw [subOfAdd hc, sub_mul, c₃u, subZero]
  have b₀c₃ : mul b₀ (mul dInv c₃) = fun _ _ => 0 := by
    rw [subOfAdd hb, sub_mul, bc₃, b₃c₃, subZero]
  have mixed : mul b₀ (mul dInv c₀) = mul b (mul dInv c) := by
    rw [subOfAdd hc, mul_sub dInv, mul_sub b₀, b₀c₃, subZero,
      subOfAdd hb, sub_mul, b₃c, subZero]
  rw [b₀v, c₀u, mixed] at lin
  rw [subCorrection ha, subCorrection hd]
  exact lin

def rescale {m n : Nat} (s : R) (a : Matrix R m n) : Matrix R m n :=
  fun i j => s * a i j

theorem trace_rescale {n : Nat} (s : R) (a : Matrix R n n) :
    trace (rescale s a) = s * trace a := by
  simp only [trace, rescale, sum_mul_left]

theorem rescale_mul {m n k : Nat} (s : R) (a : Matrix R m n) (b : Matrix R n k) :
    mul (rescale s a) b = rescale s (mul a b) := by
  funext i j
  simp only [mul, rescale, sum_mul_left, Semiring.mul_assoc]

theorem mul_rescale {m n k : Nat} (s : R) (a : Matrix R m n) (b : Matrix R n k)
    (central : ∀ x, s * x = x * s) :
    mul a (rescale s b) = rescale s (mul a b) := by
  funext i j
  simp only [mul, rescale, sum_mul_left]
  apply sum_congr
  intro k
  rw [← Semiring.mul_assoc, ← central (a i k), Semiring.mul_assoc]

/-- Denominator clearing for the quadratic identity. The two normalized
determinant-tangent identities are explicit inputs. The determinant
numerator on the right is formed with the scaled inverse matrices
(`p aInv` and `q dInv`). -/
theorem clear_schur_trace_denominators {m n : Nat}
    (aInv aDelta : Matrix R m m) (dInv dDelta : Matrix R n n)
    (b : Matrix R m n) (c : Matrix R n m) (p q pNew qNew : R)
    (qCentral : ∀ x, q * x = x * q)
    (normP : pNew - p = p * trace (mul aInv aDelta))
    (normQ : qNew - q = q * trace (mul dInv dDelta))
    (schur : trace (mul aInv aDelta) - trace (mul dInv dDelta) =
      -trace (mul aInv (mul b (mul dInv c)))) :
    pNew * q - p * qNew =
      -trace (mul (rescale p aInv) (mul b (mul (rescale q dInv) c))) := by
  simp only [rescale_mul, mul_rescale q _ _ qCentral, trace_rescale]
  calc
    _ = (pNew - p) * q - p * (qNew - q) := by grind only
    _ = p * q * (trace (mul aInv aDelta) - trace (mul dInv dDelta)) := by
      rw [normP, normQ, Semiring.mul_assoc p _ q,
        ← qCentral (trace (mul aInv aDelta))]
      grind only
    _ = _ := by
      rw [schur, ← Semiring.mul_assoc q p, qCentral p, Ring.mul_neg]

end QuadraticBerezinianCorrection

#print axioms QuadraticBerezinianCorrection.sylvester_trace_correction
#print axioms QuadraticBerezinianCorrection.normalized_intertwining_equations
#print axioms QuadraticBerezinianCorrection.schur_trace_of_intertwining
#print axioms QuadraticBerezinianCorrection.clear_schur_trace_denominators
