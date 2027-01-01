import OMAReductions.R_oeis_a067874_R1_H1_R1_H2_R1_H1_R1

/-!
For 45 primes `p` in (300, 600], `primorial p - 1` is a product of distinct primes. The factorizations
are from factordb. Each prime factor carries an elliptic curve primality certificate checked in the kernel.
-/

namespace OMA.S_oeis_a067874_R1_H1_R1_H2_R1_H1_R1_H1

/-!
Elliptic curve primality certificates, checked in the kernel. Let `q` be prime and let `Q` be a
point with `q • Q = 0`, `Q ≠ 0` on the curve `y ^ 2 = x ^ 3 + a x + b` modulo every prime factor `p`
of `N`. Then `Q` has order `q`, and a curve over `ZMod p` has at most `2 (p + 1)` points, so
`q ≤ 2 (p + 1)`. If `4 N < (q - 2) ^ 2`, this leaves no prime factor with `p ^ 2 ≤ N`.
The multiple `(q - 1) • Q = -Q` is computed modulo `N` in Jacobian coordinates; every denominator
divides the last `Z`, so a single gcd covers the whole computation.
-/

namespace Ecpp

open WeierstrassCurve

section Curve

variable {F : Type*} [Field F] [DecidableEq F]

/-- The curve `y ^ 2 = x ^ 3 + a x + b`. -/
def crv (a b : F) : Affine F := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

omit [DecidableEq F] in
theorem some_congr {W : Affine F} {x y x' y' : F} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h', Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

/-- `(X : Y : Z)` are Jacobian coordinates of the affine point `P`. -/
def Rep (a b X Y Z : F) (P : (crv a b).Point) : Prop :=
  Z ≠ 0 ∧ ∃ h, P = Affine.Point.some (X / Z ^ 2) (Y / Z ^ 3) h

theorem Rep.dbl {a b X Y Z : F} {P : (crv a b).Point} (h : Rep a b X Y Z P) (hz : 2 * Y * Z ≠ 0) :
    Rep a b ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 8 * X * Y ^ 2)
      ((3 * X ^ 2 + a * Z ^ 4) * (4 * X * Y ^ 2 -
        ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 8 * X * Y ^ 2)) - 8 * Y ^ 4) (2 * Y * Z) (P + P) := by
  obtain ⟨z0, h, rfl⟩ := h
  have t0 : (2 : F) ≠ 0 := fun h => hz (by rw [h]; ring)
  have y0 : Y ≠ 0 := fun h => hz (by rw [h]; ring)
  have hy : Y / Z ^ 3 ≠ (crv a b).negY (X / Z ^ 2) (Y / Z ^ 3) := by
    intro h
    have e : (crv a b).negY (X / Z ^ 2) (Y / Z ^ 3) = -(Y / Z ^ 3) := by
      simp [Affine.negY, crv]
    rw [e] at h
    have : 2 * (Y / Z ^ 3) = 0 := by linear_combination h
    exact (mul_ne_zero t0 (div_ne_zero y0 (pow_ne_zero _ z0))) this
  rw [Affine.Point.add_self_of_Y_ne hy]
  refine ⟨hz, ?_⟩
  have sl : (crv a b).slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3) =
      (3 * X ^ 2 + a * Z ^ 4) / (2 * Y * Z) := by
    rw [Affine.slope_of_Y_ne rfl hy]
    have e : Y / Z ^ 3 - (crv a b).negY (X / Z ^ 2) (Y / Z ^ 3) = 2 * Y / Z ^ 3 := by
      simp only [Affine.negY, crv]
      ring
    rw [e]
    simp only [crv]
    field_simp
    ring
  have ex : (crv a b).addX (X / Z ^ 2) (X / Z ^ 2) ((3 * X ^ 2 + a * Z ^ 4) / (2 * Y * Z)) =
      ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 8 * X * Y ^ 2) / (2 * Y * Z) ^ 2 := by
    simp only [Affine.addX, crv]
    field_simp
    ring
  apply some_congr
  · rw [sl, ex]
  · rw [sl, Affine.addY, Affine.negAddY, ex]
    simp only [Affine.negY, crv]
    field_simp
    ring

theorem Rep.add {a b X Y Z x y : F} {P : (crv a b).Point} {hQ : (crv a b).Nonsingular x y}
    (h : Rep a b X Y Z P) (hz : Z * (x * Z ^ 2 - X) ≠ 0) :
    Rep a b ((y * Z ^ 3 - Y) ^ 2 - (x * Z ^ 2 - X) ^ 3 - 2 * X * (x * Z ^ 2 - X) ^ 2)
      ((y * Z ^ 3 - Y) * (X * (x * Z ^ 2 - X) ^ 2 -
        ((y * Z ^ 3 - Y) ^ 2 - (x * Z ^ 2 - X) ^ 3 - 2 * X * (x * Z ^ 2 - X) ^ 2)) -
        Y * (x * Z ^ 2 - X) ^ 3) (Z * (x * Z ^ 2 - X)) (P + Affine.Point.some x y hQ) := by
  obtain ⟨z0, h, rfl⟩ := h
  have h0 : x * Z ^ 2 - X ≠ 0 := right_ne_zero_of_mul hz
  have hx : X / Z ^ 2 ≠ x := by
    intro h
    apply h0
    rw [← h]
    field_simp
    ring
  rw [Affine.Point.add_of_X_ne hx]
  refine ⟨hz, ?_⟩
  have sl : (crv a b).slope (X / Z ^ 2) x (Y / Z ^ 3) y =
      (y * Z ^ 3 - Y) / (Z * (x * Z ^ 2 - X)) := by
    rw [Affine.slope_of_X_ne hx]
    have h1 : X - x * Z ^ 2 ≠ 0 := fun h => h0 (by linear_combination -h)
    have e : X / Z ^ 2 - x = (X - x * Z ^ 2) / Z ^ 2 := by field_simp
    have e' : Y / Z ^ 3 - y = (Y - y * Z ^ 3) / Z ^ 3 := by field_simp
    rw [e, e', div_div_div_eq, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 z0) h1) hz]
    ring
  obtain ⟨H, hH⟩ : ∃ H, H = x * Z ^ 2 - X := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = y * Z ^ 3 - Y := ⟨_, rfl⟩
  have xe : x = (H + X) / Z ^ 2 := by rw [hH]; field_simp; ring
  rw [← hH, ← hR] at sl ⊢
  rw [← hH] at h0
  have ex : (crv a b).addX (X / Z ^ 2) x (R / (Z * H)) =
      (R ^ 2 - H ^ 3 - 2 * X * H ^ 2) / (Z * H) ^ 2 := by
    simp only [Affine.addX, crv]
    rw [xe]
    field_simp
    ring
  apply some_congr
  · rw [sl, ex]
  · rw [sl, Affine.addY, Affine.negAddY, ex]
    simp only [Affine.negY, crv]
    field_simp
    ring

/-- A point of prime order `q` forces `q ≤ 2 (#F + 1)`. -/
theorem order_le [Fintype F] {W : Affine F} {Q : W.Point} {q : ℕ} (hq : q.Prime) (h0 : Q ≠ 0)
    (h : q • Q = 0) : q ≤ 2 * (Fintype.card F + 1) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have ord : addOrderOf Q = q := addOrderOf_eq_prime h h0
  let S : Finset W.Point := (Finset.range q).image fun i => i • Q
  have cS : S.card = q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < addOrderOf Q := ord ▸ Finset.mem_range.mp hi
    have hj' : j < addOrderOf Q := ord ▸ Finset.mem_range.mp hj
    exact nsmul_injOn_Iio_addOrderOf hi' hj' hij
  let g : W.Point → Option F := fun P => match P with
    | .zero => none
    | .some x _ _ => some x
  have fib : ∀ o ∈ S.image g, (S.filter fun P => g P = o).card ≤ 2 := by
    intro o ho
    obtain ⟨P, _, hP⟩ := Finset.mem_image.mp ho
    refine (Finset.card_le_card (t := {P, -P}) ?_).trans Finset.card_le_two
    intro R hR
    have hR' : g R = g P := (Finset.mem_filter.mp hR).2.trans hP.symm
    rw [Finset.mem_insert, Finset.mem_singleton]
    apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
    cases R with
    | zero => cases P with
      | zero => rfl
      | some x y h => exact absurd hR' (by simp [g])
    | some x y h => cases P with
      | zero => exact absurd hR' (by simp [g])
      | some x' y' h' =>
        have : x = x' := Option.some.inj hR'
        subst this
        rfl
  have b := Finset.card_le_mul_card_image S 2 fib
  have c : (S.image g).card ≤ Fintype.card F + 1 := by
    rw [← Fintype.card_option]
    exact Finset.card_le_univ _
  rw [cS] at b
  omega

end Curve

/-- Evaluate a natural number before substituting it. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

/-- Substitute without evaluating; the kernel shares the value between its uses. -/
def lazy (n : ℕ) (f : ℕ → Bool) : Bool := f n

/-- Evaluate `n`, then continue with `b`. -/
def strict (n : ℕ) (b : Bool) : Bool := cond (Nat.beq n 0) b b

theorem strict_eq (n : ℕ) (b : Bool) : strict n b = b := by
  unfold strict
  cases Nat.beq n 0 <;> rfl

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

def dstep (N a X Y Z : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Bool :=
  lazy (Nat.mod (Nat.mul Y Y) N) fun V => lazy (Nat.mod (Nat.mul 4 (Nat.mul X V)) N) fun S =>
  lazy (Nat.mod (Nat.mul Z Z) N) fun T =>
  lazy (Nat.mod (Nat.add (Nat.mul 3 (Nat.mul X X)) (Nat.mul a (Nat.mul T T))) N) fun M =>
  lazy (Nat.mod (Nat.add (Nat.mul M M) (Nat.mul 2 (Nat.sub N S))) N) fun X' =>
  lazy (Nat.mod (Nat.add (Nat.mul M (Nat.add S (Nat.sub N X')))
    (Nat.mul 8 (Nat.mul V (Nat.sub N V)))) N) fun Y' =>
  lazy (Nat.mod (Nat.mul 2 (Nat.mul Y Z)) N) fun Z' => strict Z' (g X' Y' Z')

def astep (N x y X Y Z : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Bool :=
  lazy (Nat.mod (Nat.mul Z Z) N) fun T =>
  lazy (Nat.mod (Nat.add (Nat.mul x T) (Nat.sub N X)) N) fun H =>
  lazy (Nat.mod (Nat.add (Nat.mul y (Nat.mul Z T)) (Nat.sub N Y)) N) fun R =>
  lazy (Nat.mod (Nat.mul H H) N) fun H2 => lazy (Nat.mod (Nat.mul H H2) N) fun H3 =>
  lazy (Nat.mod (Nat.mul X H2) N) fun V =>
  lazy (Nat.mod (Nat.add (Nat.mul R R) (Nat.add (Nat.sub N H3) (Nat.mul 2 (Nat.sub N V)))) N)
    fun X' =>
  lazy (Nat.mod (Nat.add (Nat.mul R (Nat.add V (Nat.sub N X'))) (Nat.mul Y (Nat.sub N H3))) N)
    fun Y' =>
  lazy (Nat.mod (Nat.mul Z H) N) fun Z' => strict Z' (g X' Y' Z')

section Cast

variable {F : Type*} [Field F] {N : ℕ}

theorem cast_mod' (hN : (N : F) = 0) (v : ℕ) : ((v % N : ℕ) : F) = v := by
  conv_rhs => rw [← Nat.div_add_mod v N]
  rw [Nat.cast_add, Nat.cast_mul, hN, zero_mul, zero_add]

theorem cast_sub' (hN : (N : F) = 0) {v : ℕ} (h : v ≤ N) : ((N - v : ℕ) : F) = -v := by
  rw [Nat.cast_sub h, hN, zero_sub]

theorem dstep_spec (N0 : 0 < N) (hN : (N : F) = 0) (a X Y Z : ℕ) (g : ℕ → ℕ → ℕ → Bool) :
    ∃ X' Y' Z' : ℕ, X' ≤ N ∧ Y' ≤ N ∧ dstep N a X Y Z g = g X' Y' Z' ∧
      (X' : F) = (3 * (X : F) ^ 2 + a * (Z : F) ^ 4) ^ 2 - 8 * X * (Y : F) ^ 2 ∧
      (Y' : F) = (3 * (X : F) ^ 2 + a * (Z : F) ^ 4) * (4 * X * (Y : F) ^ 2 -
        ((3 * (X : F) ^ 2 + a * (Z : F) ^ 4) ^ 2 - 8 * X * (Y : F) ^ 2)) - 8 * (Y : F) ^ 4 ∧
      (Z' : F) = 2 * Y * Z := by
  have le : ∀ v, v % N ≤ N := fun v => (Nat.mod_lt v N0).le
  obtain ⟨V, hV⟩ : ∃ V, V = Y * Y % N := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 4 * (X * V) % N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Z * Z % N := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (3 * (X * X) + a * (T * T)) % N := ⟨_, rfl⟩
  obtain ⟨X', hX⟩ : ∃ X', X' = (M * M + 2 * (N - S)) % N := ⟨_, rfl⟩
  obtain ⟨Y', hY⟩ : ∃ Y', Y' = (M * (S + (N - X')) + 8 * (V * (N - V))) % N := ⟨_, rfl⟩
  obtain ⟨Z', hZ⟩ : ∃ Z', Z' = 2 * (Y * Z) % N := ⟨_, rfl⟩
  have cV : (V : F) = Y * Y := by rw [hV, cast_mod' hN, Nat.cast_mul]
  have cS : (S : F) = 4 * (X * V) := by rw [hS, cast_mod' hN]; push_cast; ring
  have cT : (T : F) = Z * Z := by rw [hT, cast_mod' hN, Nat.cast_mul]
  have cM : (M : F) = 3 * (X * X) + a * (T * T) := by rw [hM, cast_mod' hN]; push_cast; ring
  have cX : (X' : F) = M * M + 2 * -S := by
    rw [hX, cast_mod' hN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cast_sub' hN (hS ▸ le _)]
    push_cast
    ring
  have cY : (Y' : F) = M * (S + -X') + 8 * (V * -V) := by
    rw [hY, cast_mod' hN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
      cast_sub' hN (hX ▸ le _), cast_sub' hN (hV ▸ le _)]
    push_cast
    ring
  have cZ : (Z' : F) = 2 * (Y * Z) := by rw [hZ, cast_mod' hN]; push_cast; ring
  refine ⟨X', Y', Z', hX ▸ le _, hY ▸ le _, ?_, ?_, ?_, ?_⟩
  · simp only [dstep, lazy, strict_eq]
    subst hZ hY hX hM hT hS hV
    rfl
  · rw [cX, cM, cS, cT, cV]; ring
  · rw [cY, cX, cM, cS, cT, cV]; ring
  · rw [cZ]; ring

theorem astep_spec (N0 : 0 < N) (hN : (N : F) = 0) (x y X Y Z : ℕ) (lX : X ≤ N) (lY : Y ≤ N)
    (g : ℕ → ℕ → ℕ → Bool) :
    ∃ X' Y' Z' : ℕ, X' ≤ N ∧ Y' ≤ N ∧ astep N x y X Y Z g = g X' Y' Z' ∧
      (X' : F) = ((y : F) * (Z : F) ^ 3 - Y) ^ 2 - ((x : F) * (Z : F) ^ 2 - X) ^ 3 -
        2 * X * ((x : F) * (Z : F) ^ 2 - X) ^ 2 ∧
      (Y' : F) = ((y : F) * (Z : F) ^ 3 - Y) * (X * ((x : F) * (Z : F) ^ 2 - X) ^ 2 -
        (((y : F) * (Z : F) ^ 3 - Y) ^ 2 - ((x : F) * (Z : F) ^ 2 - X) ^ 3 -
        2 * X * ((x : F) * (Z : F) ^ 2 - X) ^ 2)) - Y * ((x : F) * (Z : F) ^ 2 - X) ^ 3 ∧
      (Z' : F) = Z * ((x : F) * (Z : F) ^ 2 - X) := by
  have le : ∀ v, v % N ≤ N := fun v => (Nat.mod_lt v N0).le
  obtain ⟨T, hT⟩ : ∃ T, T = Z * Z % N := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (x * T + (N - X)) % N := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (y * (Z * T) + (N - Y)) % N := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2, H2 = H * H % N := ⟨_, rfl⟩
  obtain ⟨H3, hH3⟩ : ∃ H3, H3 = H * H2 % N := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = X * H2 % N := ⟨_, rfl⟩
  obtain ⟨X', hX⟩ : ∃ X', X' = (R * R + ((N - H3) + 2 * (N - V))) % N := ⟨_, rfl⟩
  obtain ⟨Y', hY⟩ : ∃ Y', Y' = (R * (V + (N - X')) + Y * (N - H3)) % N := ⟨_, rfl⟩
  obtain ⟨Z', hZ⟩ : ∃ Z', Z' = Z * H % N := ⟨_, rfl⟩
  have cT : (T : F) = Z * Z := by rw [hT, cast_mod' hN, Nat.cast_mul]
  have cH : (H : F) = x * T + -X := by
    rw [hH, cast_mod' hN, Nat.cast_add, Nat.cast_mul, cast_sub' hN lX]
  have cR : (R : F) = y * (Z * T) + -Y := by
    rw [hR, cast_mod' hN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cast_sub' hN lY]
  have cH2 : (H2 : F) = H * H := by rw [hH2, cast_mod' hN, Nat.cast_mul]
  have cH3 : (H3 : F) = H * H2 := by rw [hH3, cast_mod' hN, Nat.cast_mul]
  have cV : (V : F) = X * H2 := by rw [hV, cast_mod' hN, Nat.cast_mul]
  have cX : (X' : F) = R * R + (-H3 + 2 * -V) := by
    rw [hX, cast_mod' hN, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
      cast_sub' hN (hH3 ▸ le _), cast_sub' hN (hV ▸ le _)]
    push_cast
    ring
  have cY : (Y' : F) = R * (V + -X') + Y * -H3 := by
    rw [hY, cast_mod' hN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
      cast_sub' hN (hX ▸ le _), cast_sub' hN (hH3 ▸ le _)]
  have cZ : (Z' : F) = Z * H := by rw [hZ, cast_mod' hN, Nat.cast_mul]
  refine ⟨X', Y', Z', hX ▸ le _, hY ▸ le _, ?_, ?_, ?_, ?_⟩
  · simp only [astep, lazy, strict_eq]
    subst hZ hY hX hV hH3 hH2 hR hH hT
    rfl
  · rw [cX, cV, cH3, cH2, cR, cH, cT]; ring
  · rw [cY, cX, cV, cH3, cH2, cR, cH, cT]; ring
  · rw [cZ, cH, cT]; ring

end Cast

/-- Double and add over the lowest `k` bits of `n`, starting from `(X : Y : Z)`. -/
def loop (N a x y n : ℕ) (f : ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec f (fun i ih X Y Z => dstep N a X Y Z fun X' Y' Z' =>
    cond (Nat.beq (Nat.mod (Nat.shiftRight n i) 2) 1) (astep N x y X' Y' Z' ih) (ih X' Y' Z')) k

theorem loop_spec {F : Type*} [Field F] [DecidableEq F] {N : ℕ} (N0 : 0 < N) (hN : (N : F) = 0)
    (a x y n : ℕ) (b : F) (hQ : (crv (a : F) b).Nonsingular (x : F) (y : F))
    (f : ℕ → ℕ → ℕ → Bool) : ∀ k X Y Z : ℕ, ∃ X' Y' Z' : ℕ,
      loop N a x y n f k X Y Z = f X' Y' Z' ∧ ((Z' : F) ≠ 0 → (Z : F) ≠ 0 ∧
        ∀ m : ℕ, Rep (a : F) b X Y Z (m • Affine.Point.some (x : F) (y : F) hQ) →
          Rep (a : F) b X' Y' Z'
            ((m * 2 ^ k + n % 2 ^ k) • Affine.Point.some (x : F) (y : F) hQ)) := by
  intro k
  induction k with
  | zero =>
    intro X Y Z
    refine ⟨X, Y, Z, rfl, fun h => ⟨h, fun m hm => ?_⟩⟩
    have e : m * 2 ^ 0 + n % 2 ^ 0 = m := by rw [pow_zero, Nat.mod_one, mul_one, add_zero]
    rw [e]
    exact hm
  | succ k ih =>
    intro X Y Z
    have hb : n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * (n / 2 ^ k % 2) := Nat.mod_pow_succ
    have un : loop N a x y n f (k + 1) X Y Z = dstep N a X Y Z fun X' Y' Z' =>
        cond (Nat.beq ((n >>> k) % 2) 1) (astep N x y X' Y' Z' (loop N a x y n f k))
          (loop N a x y n f k X' Y' Z') := rfl
    rw [un, Nat.shiftRight_eq_div_pow]
    obtain ⟨X1, Y1, Z1, l1, l2, e1, cx, cy, cz⟩ := dstep_spec N0 hN a X Y Z fun X' Y' Z' =>
        cond (Nat.beq ((n / 2 ^ k) % 2) 1) (astep N x y X' Y' Z' (loop N a x y n f k))
          (loop N a x y n f k X' Y' Z')
    rw [e1]
    by_cases h : n / 2 ^ k % 2 = 1
    · have hb' : Nat.beq (n / 2 ^ k % 2) 1 = true := beq_iff.mpr h
      obtain ⟨X2, Y2, Z2, _, _, e2, cx', cy', cz'⟩ :=
        astep_spec N0 hN x y X1 Y1 Z1 l1 l2 (loop N a x y n f k)
      obtain ⟨X3, Y3, Z3, e3, r⟩ := ih X2 Y2 Z2
      refine ⟨X3, Y3, Z3, ?_, fun h3 => ?_⟩
      · simp only [hb', cond_true]
        rw [e2, e3]
      · obtain ⟨z2, r⟩ := r h3
        rw [cz'] at z2
        have z1 : (Z1 : F) ≠ 0 := left_ne_zero_of_mul z2
        rw [cz] at z1
        refine ⟨right_ne_zero_of_mul z1, fun m hm => ?_⟩
        have d := hm.dbl z1
        rw [← cy, ← cx, ← cz] at d
        have s := d.add (hQ := hQ) z2
        rw [← cy', ← cx', ← cz'] at s
        have e : m • Affine.Point.some (x : F) (y : F) hQ + m • Affine.Point.some (x : F) (y : F) hQ +
            Affine.Point.some (x : F) (y : F) hQ =
            (2 * m + 1) • Affine.Point.some (x : F) (y : F) hQ := by
          rw [succ_nsmul, two_mul, add_nsmul]
        rw [e] at s
        have t := r _ s
        have e' : (2 * m + 1) * 2 ^ k + n % 2 ^ k = m * 2 ^ (k + 1) + n % 2 ^ (k + 1) := by
          rw [hb, h, pow_succ]
          ring
        rwa [e'] at t
    · have hb' : Nat.beq (n / 2 ^ k % 2) 1 = false := by
        rw [← Bool.not_eq_true]
        exact fun h' => h (beq_iff.mp h')
      obtain ⟨X3, Y3, Z3, e3, r⟩ := ih X1 Y1 Z1
      refine ⟨X3, Y3, Z3, ?_, fun h3 => ?_⟩
      · simp only [hb', cond_false]
        rw [e3]
      · obtain ⟨z1, r⟩ := r h3
        rw [cz] at z1
        refine ⟨right_ne_zero_of_mul z1, fun m hm => ?_⟩
        have d := hm.dbl z1
        rw [← cy, ← cx, ← cz, ← add_nsmul] at d
        have t := r _ d
        have h0 : n / 2 ^ k % 2 = 0 := by omega
        have e' : (m + m) * 2 ^ k + n % 2 ^ k = m * 2 ^ (k + 1) + n % 2 ^ (k + 1) := by
          rw [hb, h0, pow_succ]
          ring
        rwa [e'] at t

/-- `(X : Y : Z)` is the point `(x, -y)` and `Z` is a unit modulo `N`. -/
def fin (N x y X Y Z : ℕ) : Bool :=
  force (Nat.mod (Nat.mul Z Z) N) fun T =>
  Bool.and (Nat.beq (Nat.mod (Nat.mul x T) N) (Nat.mod X N)) <|
  Bool.and (Nat.beq (Nat.mod (Nat.add (Nat.mul y (Nat.mul Z T)) Y) N) 0) <|
  Nat.beq (Nat.gcd Z N) 1

/-- One step: `N` is prime if `q` is. -/
def test (N q a x y : ℕ) : Bool :=
  Bool.and (Nat.ble (Nat.succ (Nat.mul 4 N)) (Nat.pow (Nat.sub q 2) 2)) <|
  Bool.and (Nat.ble 3 q) <| Bool.and (Nat.ble 2 N) <|
  Bool.and (Nat.beq (Nat.gcd (Nat.mul 2 y) N) 1) <|
  force (Nat.pred q) fun n => force (Nat.log2 n) fun k => loop N a x y n (fin N x y) k x y 1

theorem ne_zero_of_gcd {N p v : ℕ} (hp : p.Prime) (h : p ∣ N) (hg : Nat.gcd v N = 1) :
    (v : ZMod p) ≠ 0 := by
  intro h0
  have d : p ∣ Nat.gcd v N := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp h0) h
  rw [hg] at d
  exact hp.one_lt.ne' (Nat.dvd_one.mp d)

theorem test_prime {N q a x y : ℕ} (hq : q.Prime) (h : test N q a x y = true) : N.Prime := by
  simp only [test, force_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  change 4 * N + 1 ≤ (q - 2) ^ 2 at h1
  change Nat.gcd (2 * y) N = 1 at h4
  change loop N a x y (q - 1) (fin N x y) (Nat.log2 (q - 1)) x y 1 = true at h5
  by_contra hp
  have hp1 := Nat.minFac_prime (show N ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < N) hp
  have hd := N.minFac_dvd
  generalize N.minFac = p at hp1 sq hd
  have : Fact p.Prime := ⟨hp1⟩
  have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have y2 : (2 : ZMod p) * y ≠ 0 := by
    have := ne_zero_of_gcd hp1 hd h4
    rwa [Nat.cast_mul] at this
  let b : ZMod p := (y : ZMod p) ^ 2 - (x : ZMod p) ^ 3 - a * x
  have hQ : (crv (a : ZMod p) b).Nonsingular (x : ZMod p) (y : ZMod p) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    constructor
    · simp only [crv, b]
      ring
    · right
      simp only [crv]
      intro h
      exact y2 (by linear_combination h)
  obtain ⟨X, Y, Z, e, r⟩ := loop_spec (by omega : 0 < N) hN a x y (q - 1) b hQ (fin N x y)
    (Nat.log2 (q - 1)) x y 1
  rw [e] at h5
  simp only [fin, force_eq, Bool.and_eq_true] at h5
  obtain ⟨f1, f2, f3⟩ := h5
  have f1 := Nat.eq_of_beq_eq_true f1
  have f2 := Nat.eq_of_beq_eq_true f2
  have f3 := Nat.eq_of_beq_eq_true f3
  change x * (Z * Z % N) % N = X % N at f1
  change (y * (Z * (Z * Z % N)) + Y) % N = 0 at f2
  have z0 := ne_zero_of_gcd hp1 hd f3
  have g1 : (x : ZMod p) * (Z * Z) = X := by
    have := congrArg (Nat.cast (R := ZMod p)) f1
    rwa [cast_mod' hN, cast_mod' hN, Nat.cast_mul, cast_mod' hN, Nat.cast_mul] at this
  have g2 : (y : ZMod p) * (Z * (Z * Z)) + Y = 0 := by
    have := congrArg (Nat.cast (R := ZMod p)) f2
    rwa [cast_mod' hN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cast_mod' hN, Nat.cast_mul,
      Nat.cast_zero] at this
  have st : Rep (a : ZMod p) b (x : ℕ) (y : ℕ) (1 : ℕ) ((1 : ℕ) • Affine.Point.some _ _ hQ) := by
    rw [one_nsmul, Nat.cast_one]
    exact ⟨one_ne_zero, some_congr (by simp) (by simp) hQ⟩
  have q1 : q - 1 ≠ 0 := by omega
  have val : 1 * 2 ^ Nat.log2 (q - 1) + (q - 1) % 2 ^ Nat.log2 (q - 1) = q - 1 := by
    have l1 := Nat.log2_self_le q1
    have l2 := Nat.lt_log2_self (n := q - 1)
    rw [pow_succ] at l2
    have d : (q - 1) / 2 ^ Nat.log2 (q - 1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have := Nat.div_add_mod (q - 1) (2 ^ Nat.log2 (q - 1))
    rw [d] at this
    omega
  obtain ⟨_, hh, hP⟩ := (r z0).2 1 st
  rw [val] at hP
  have neg : (q - 1) • Affine.Point.some _ _ hQ = -Affine.Point.some _ _ hQ := by
    rw [hP, Affine.Point.neg_some]
    obtain ⟨h', e'⟩ := some_congr (x' := (x : ZMod p))
      (y' := (crv (a : ZMod p) b).negY (x : ZMod p) (y : ZMod p))
      (by rw [← g1]; field_simp) (by
        have : (Y : ZMod p) = -(y * (Z * (Z * Z))) := by linear_combination g2
        rw [this]
        simp only [Affine.negY, crv]
        field_simp
        ring) hh
    exact e'
  have zero : q • Affine.Point.some _ _ hQ = 0 := by
    have : q = q - 1 + 1 := by omega
    rw [this, succ_nsmul, neg, neg_add_cancel]
  have bd := order_le hq (Affine.Point.some_ne_zero hQ) zero
  rw [ZMod.card] at bd
  have : (q - 2) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e4 : (2 * p) ^ 2 = 4 * p ^ 2 := by ring
  omega

/-- `m` has a divisor `d` with `2 ≤ d < i + 2` and `d < m`. -/
def np (m i : ℕ) : Bool :=
  Nat.rec false (fun d b => Bool.or (Bool.and (Nat.beq (Nat.mod m (d + 2)) 0)
    (Nat.ble (d + 3) m)) b) i

theorem np_of {m i d : ℕ} (h1 : 2 ≤ d) (h2 : d < i + 2) (h3 : d ∣ m) (h4 : d < m) :
    np m i = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    have e : np m (i + 1) = ((Nat.beq (m % (i + 2)) 0 && Nat.ble (i + 3) m) || np m i) := rfl
    rw [e, Bool.or_eq_true]
    rcases Nat.lt_or_ge d (i + 2) with h | h
    · exact Or.inr (ih h)
    · have : d = i + 2 := by omega
      subst this
      rw [Bool.and_eq_true, beq_iff, Nat.ble_eq]
      exact Or.inl ⟨Nat.mod_eq_zero_of_dvd h3, by omega⟩

theorem prime_of_np {m : ℕ} (h2 : 2 ≤ m) (hm : m < 1024) (h : np m 30 = false) : m.Prime := by
  by_contra hp
  have hp1 := Nat.minFac_prime (show m ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
  have l32 : m.minFac < 32 := by
    by_contra hc
    have : 32 * 32 ≤ m.minFac ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have : np m 30 = true := np_of hp1.two_le l32 m.minFac_dvd ((Nat.not_prime_iff_minFac_lt h2).mp hp)
  rw [h] at this
  exact Bool.noConfusion this

/-- `(a, w, s, u)`: the point is `(w, w)` and the next prime is `(N + u - 2 ^ h) / s`, where
`h` is half the bit length of `N` plus two. -/
abbrev Step := ℕ × ℕ × ℕ × ℕ

def chain (L : List Step) : ℕ → Bool :=
  List.rec (fun N => Bool.and (Nat.ble 2 N) (Bool.and (Nat.ble N 1023) (Bool.not (np N 30))))
    (fun c _ ih N => force (Nat.div (Nat.sub (Nat.add N c.2.2.2)
      (Nat.pow 2 (Nat.add (Nat.div (Nat.log2 N) 2) 2))) c.2.2.1) fun q =>
      Bool.and (test N q c.1 c.2.1 c.2.1) (ih q)) L

theorem chain_prime : ∀ (L : List Step) (N : ℕ), chain L N = true → N.Prime := by
  intro L
  induction L with
  | nil =>
    intro N h
    have e : chain [] N = (Nat.ble 2 N && (Nat.ble N 1023 && !(np N 30))) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Bool.not_eq_true'] at h
    exact prime_of_np h.1 (by omega) h.2.2
  | cons c L ih =>
    intro N h
    obtain ⟨q, hq⟩ : ∃ q, q = (N + c.2.2.2 - 2 ^ (Nat.log2 N / 2 + 2)) / c.2.2.1 := ⟨_, rfl⟩
    have e : chain (c :: L) N = force q fun q => test N q c.1 c.2.1 c.2.1 && chain L q := by
      rw [hq]
      rfl
    rw [e, force_eq, Bool.and_eq_true] at h
    exact test_prime (ih q h.2) h.1

/-- A block of steps that ends at the prime `p` instead of a small number. -/
def seg (p : ℕ) (L : List Step) : ℕ → Bool :=
  List.rec (fun N => Nat.beq N p)
    (fun c _ ih N => force (Nat.div (Nat.sub (Nat.add N c.2.2.2)
      (Nat.pow 2 (Nat.add (Nat.div (Nat.log2 N) 2) 2))) c.2.2.1) fun q =>
      Bool.and (test N q c.1 c.2.1 c.2.1) (ih q)) L

theorem seg_prime {p : ℕ} (hp : p.Prime) : ∀ (L : List Step) (N : ℕ), seg p L N = true →
    N.Prime := by
  intro L
  induction L with
  | nil =>
    intro N h
    have e : N = p := Nat.eq_of_beq_eq_true h
    rw [e]
    exact hp
  | cons c L ih =>
    intro N h
    obtain ⟨q, hq⟩ : ∃ q, q = (N + c.2.2.2 - 2 ^ (Nat.log2 N / 2 + 2)) / c.2.2.1 := ⟨_, rfl⟩
    have e : seg p (c :: L) N = force q fun q => test N q c.1 c.2.1 c.2.1 && seg p L q := by
      rw [hq]
      rfl
    rw [e, force_eq, Bool.and_eq_true] at h
    exact test_prime (ih q h.2) h.1

end Ecpp

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

def F307 : List ℕ := [1571,
  1847,
  46499920734701574780956751713981,
  4650259363702349457361134214308129104057050712996780271476630865740615078822621739277]

def F311 : List ℕ := [166661291,
  4886278425797257511145616469,
  239618257910022422067744520659156141986799288400519732643514534194268961208837534286635111]

def F313 : List ℕ := [917337320621,
  11992468992157,
  5551873073839304457312475873688077920201758709775348217412041291052410170299893656084209521665349037097]

def F317 : List ℕ := [19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976569]

def F331 : List ℕ := [7037216702504839,
  542761405340834519889048924121682813868448697091022417,
  1677855548635040965457455394319465295335704380797332131732933163]

def F337 : List ℕ := [2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453789]

def F347 : List ℕ := [1609,
  136590594005536078038547663661165417,
  70480562484942995076658042377709050174599947903,
  48381310515443473764559893110550856049139646739260231]

def F349 : List ℕ := [33409,
  799061970203966354110000819243663473649157421587047735581050983639,
  9797275393748948991247954808211468962576734174673201179712531608023719]

def F353 : List ℕ := [18422659,
  41160337,
  183289461261013,
  216281814742687,
  3071391829051848474318894038685885430403491999700985024658180139355114817979905579646958381906393233]

def F359 : List ℕ := [1069,
  227252621,
  3220975490939318218453,
  50469098962422028923887,
  839303106701516241927350070961470165316327013450030225647697865450348128106894420411951551]

def F367 : List ℕ := [1880785297,
  14117210027,
  3570547671926024135523469081,
  128310305649476963331793010122913252286578230195482715427105160468130159262749504546276373384857175611]

def F373 : List ℕ := [2705777831,
  2849239123772750489371,
  4031389227737966152277566222678451802323683596427367857829,
  145988128065023933910587503652577811757715968363775638362701641]

def F379 : List ℕ := [6361,
  14215086019,
  62792061476751488746157,
  195266286094155838540091,
  149039245305638880318701790537479430494077,
  10406986143569714915172866363166762354879420648117149]

def F383 : List ℕ := [5407,
  46274172247987,
  389804042062703,
  30384465170048145022609,
  222248237336995427226453412995595873722539914081031437733159768838129602009599319635678429513283935003]

def F389 : List ℕ := [104707,
  104718299011,
  213872651865626627,
  54496482711407011638269026866819335399040522210245953393,
  2004743740513969024598652933965389730587650480106717331406973239829627]

def F397 : List ℕ := [599,
  132169,
  1284739182812282778447561744246505759263498802903415870621254394650387533437883311385335066662310734592499559543950851790989683925956850547281684630355919]

def F401 : List ℕ := [4139,
  3035507,
  580921563293,
  5588195693772698605454078933586992781765528162738509992379971587376990912813011827787100960429971665658574126069231056357045325275814463739301]

def F409 : List ℕ := [35447,
  1046871190981073158010761424147857,
  449537931653876513386220300493629652637368172789591495458418391907812451252766061151744940558688457383885474570527193203330508071]

def F419 : List ℕ := [1986323,
  7107593640109421533,
  6674582810019315719043672155983,
  74174821983669077907159555535703215990801470918001592876440267376741333104604803254418683704065562174471064289837]

def F421 : List ℕ := [761,
  192699873029,
  8881908402042853,
  2259242349721344148818617490542776302539397164343678508317491143121396974812346932740111478197969006172153932052372396145537655801328537745277]

def F431 : List ℕ := [234277373353,
  178545722262071151482152751,
  30320242477182881160219656310285535731534381181867287878774554146791285225224264504676036310867177626461684528569153704333003862145376263]

def F433 : List ℕ := [1447641166619113176017,
  129264659095401435055266029834790541947246421,
  45898718716440636206866279639797919472732283044407787227,
  63938003365896934592276553936189944723957123752924390471]

def F439 : List ℕ := [33073,
  7289391760269168888460515204115812418349564840835587191438049948801412287143180743907694350015536573870027747114188218549264475403377023671539868666179731862103524028415022573]

def F443 : List ℕ := [16054891,
  655434840668053073728154994129346913485884418128724135229,
  10149197970859936619947614444175165532163068418397976021150814462475811442188105273986989821240845475338675041283963351]

def F449 : List ℕ := [1594387,
  6566983041745360901,
  3849821945755297700069276502505219,
  1189637556684698747565091073363640408460918656192308353018449063606469878820247822075107345051121071049123570173392064935350653]

def F457 : List ℕ := [4012079,
  90710124413,
  563246585673404032021,
  106907295583372353557714965939488243579729276818777894363301507774932356298989831741469899437791985726558264539939244051152111553307701118142629210007]

def F461 : List ℕ := [23107891172756940484396791068944577893302431569651,
  77098682931426841505300786722746403361806923380574191,
  5670545015493947409048128570590300568420987574419794543227855765612508971630047212798309]

def F463 : List ℕ := [631,
  647,
  31536908305027,
  434131516805761,
  836833379978598607191078065553725373215476261967318937986824603048517520582512366101016656262451881111159953821401750956184607379769161227219220941535393161871]

def F467 : List ℕ := [11379319098532079,
  5609579787465154595799805307759566490414969773,
  1756183307980802269727138578347679764898569146415808901453,
  19485587120325755278768508387246943402198432910615208963924812568401368267119]

def F479 : List ℕ := [2609,
  4481,
  10627,
  4073334782976241614987382168853459236198534017674709773325179,
  2067548237405961059308379301252876906102702474472627612568041822965676959846915169561532706001176051139776282390032553116068597]

def F487 : List ℕ := [494441,
  18299730308381,
  389582295794232168674263739917,
  243810604583099404695859309054374271993455289,
  592902732487179117200767901393074072096217907381402920110153085391261272071452441934015310882547695228770433]

def F491 : List ℕ := [17929,
  40163137549,
  205335958836311,
  779980872607823,
  2169418055785582725191433774133500368241228839278840877208531847075069635478996425592856079132176325462248447475801377356646976706137663533881095098448301385393]

def F499 : List ℕ := [569,
  9806549,
  812046160972930842046175176626574726520219,
  27552897236506535682235340974034201304544588474699516965961962581059843824906847058830504380802812293344380526319670501955923640566179503768526468635868551]

def F503 : List ℕ := [3300480581931696902302732092200380863444990184404360359,
  19026866111477801070916699735878783031987115660097298467813199122738944442964340921038484767966415276456551110453671303411052152334068176767503629903425091]

def F509 : List ℕ := [593759939,
  4893826436623,
  11000255470631186647845472924605460623263720963121227259268263872191097090171102571132566853405212249640916455517577389583885724177534202876635164756225873715796610337376047991577000409892657]

def F521 : List ℕ := [3666321961,
  35806575047,
  126854701421415423005722221258913923293159222203492610698334841539835196684373491147518873602321681864863267650007849966793767819786891771387858321107220130411597303756242483224394480318610098387]

def F523 : List ℕ := [563,
  225889,
  306587,
  715834581677,
  10418196554442817047806293540750981,
  92652652358338027441793024490911721607621,
  323281867970993977783809081897877479544850652894137062773178465898647806746635511493120926634064979187016427070659173]

def F547 : List ℕ := [1777,
  748371367,
  104001413863,
  545012941449887,
  18969792870295254937433709703595027,
  23776763267381090759847375174634572660954764428121358779851278617939,
  75808911083961690360417750388585160628633728600773891903116678001847077588713433267]

def F557 : List ℕ := [53563779143263213754862638009468737,
  7516041202205203365829856242410078083,
  82602029648398188445386287742234111403,
  43170824554563778543954012893292726573573914583070159291706566047481518155928638841550438499893617689248620663398493]

def F569 : List ℕ := [12101,
  83295975985520577647,
  35593901058734517633723601126029371,
  280367566115438935876634762771125711453422668815131062486514382615454438561682383,
  45720760315161497694605363106351154772085652231386002972936301599342973621259859343528062639]

def F571 : List ℕ := [10753,
  579079,
  1164394344083,
  51826588622905609,
  69179370134379301,
  10101861715292380339637150275992956979308656117687563506333378314076947837382756551232525982268999596309993900720987704443175571089989466953873809371034725018314923525608599451821]

def F577 : List ℕ := [1093,
  1447932044030080907,
  171608868874990994549,
  4679858465715580416972078704975736281349052195746339141038660414743436824846711897326781,
  119215635673088863728249657802783457558937874885548703477278172096543101012226513217410033304811696976359131]

def F587 : List ℕ := [2113,
  7036640657,
  13249058166170065954638883746672779,
  451504654777480332725514621461529908680110632399071787534123806875964925120699863737099864782732659889124100266729075092169882366533558604949193789517993608378275807510054738171188398074333211]

def F593 : List ℕ := [10859,
  2238203923,
  31961871189065801,
  4925989017548114581010994897383,
  13783251496479885430957456778805521255392464571813210905088653394232509926145755365611464896597473024611529114301443590189920995430229414644920118219866294123024966367675930542476919]

def F599 : List ℕ := [4003709,
  11938207,
  430796819021,
  11018763384934495865972010864539786178354205492867055425983821,
  15349245483664962694915837573625943870210590714494426858059543881004170455787,
  9071928917023649885514973876857816224811826610777483719931600366483700200824102829]

def T : List (ℕ × List ℕ) := [(307, F307), (311, F311), (313, F313), (317, F317), (331, F331), (337, F337),
  (347, F347), (349, F349), (353, F353), (359, F359), (367, F367), (373, F373),
  (379, F379), (383, F383), (389, F389), (397, F397), (401, F401), (409, F409),
  (419, F419), (421, F421), (431, F431), (433, F433), (439, F439), (443, F443),
  (449, F449), (457, F457), (461, F461), (463, F463), (467, F467), (479, F479),
  (487, F487), (491, F491), (499, F499), (503, F503), (509, F509), (521, F521),
  (523, F523), (547, F547), (557, F557), (569, F569), (571, F571), (577, F577),
  (587, F587), (593, F593), (599, F599)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primes_ok : ∀ r ∈ T, ∀ q ∈ r.2, Nat.Prime q := by
  have r307 : ∀ q ∈ F307, Nat.Prime q := by
    have c0 : Nat.Prime 1571 := by
      have b0 : Nat.Prime 0x623 := Ecpp.chain_prime
        [(916, 1428, 12, 129)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 1847 := by
      have b0 : Nat.Prime 0x737 := Ecpp.chain_prime
        [(1208, 1505, 12, 165)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 46499920734701574780956751713981 := by
      have b0 : Nat.Prime 0x24ae958eac05c2bbc4c1a6c56bd := Ecpp.chain_prime
        [(0x4a68e466fb9199147e61090b0d, 0x18b49cc3ea60ef923b318eca69c, 223682, 0x2abf1b96e7f9cd),
  (0x9731ac5dfd6ea1d628ece7, 0x9a9392207e06ab4710404e, 2098, 0xa1ca5b9854d),
  (0, 0x1253ca4d8117de895209, 1261, 0xd8d3a8071a),
  (0, 0x8b9d90bebfd405ff, 0x17a49795, 0xae735936e),
  (0xdcb5f4156, 0xa4be1b350, 162500, 837139),
  (10402, 435204, 416, 2667),
  (1792, 2395, 15, 66)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 4650259363702349457361134214308129104057050712996780271476630865740615078822621739277 := by
      have b0 : Nat.Prime 0x264cca7b099562b2000dedbdcc36a04718119d4cee64f7ae3c1204acab5118e98ebf90d := Ecpp.chain_prime
        [(0xba0992c47ab22194b9f54f1cc9ceb8556282258e0d8097ed38c33b4bf26e4d928f7a3e, 0xbe267d435030a63882ee57f4b23ea451d26d5c3a21dfd3bf83a41fc1c14cf8c722a650, 169, 0x43faa162a0a488da1c8fd8efa9e4c1c4ddea),
  (0x1e5bc98fc7f969cee667fb01ede9f3e5f7365eef154f05b1ff472a022816142a33886, 0x20fdf52bb97aad475ff9d75c1817a230d483d5b81655833dfa3a0042f4ddfe5a5e014, 8, 0x3afe578ce95c176c4a6c257df9d30bd63b9),
  (0x1ab5beb8c7c653907127fb0e5f29cf171137d4177167a371ea6a7b54b08d524e10a4, 0x3e70bbf46b3a9b785ed6daf30afbfa0182c33f26b57d69005470d3b24a6f27b19c1e, 6, 0x111be019cdc5e9384dad5a8633f2edd2ddb),
  (0, 0x466b34cfbf16ad38bb62d143b000b1f8b5ccc136ea79a3880c7e5b3a33f76836b26, 0x4ff744f, 0xb983607e77167677cee4031c2ef16222b8),
  (0x252dd1ad7048c7cd58f5b84d52670ac2fd5e95873f270518f1f331b5e64c, 0x3c7a1632c2b371b830f88f5e0113f6d62ea1a76e63000994972d16037daf1, 0xa58bb7e7, 0x421407452d5ca660d194a04095364de),
  (0x5274b41d7f2134416845b3bf1fba246705011cc750f0cc1841920, 0x5d856c9028466ef0c979981520722efbb1fea53dbb40aa81652f, 0x21ed0ff, 0x82b604b627ba36a7f2e611d65dc),
  (0, 0x2ba123e3ab89cc22bd2f7901c28d818479c361104953bc7, 0x1539007, 0x41f93acba15bf33d51b9d95e),
  (0, 0x33d1ca38acce04220ee8e7132adc0588c31ee3a8, 0x17ae2d353a1, 0x65c01775748574f106044),
  (0, 0xa340282f9341455675a984d44e3005, 13117, 0x399880853f4201ac),
  (0, 0x82342493c8700579afb7a5e6b2, 0xf38492527cb, 0xc34ae25c1621d6),
  (0x460ddfb6d6d52ac, 0x2b8e518a61df980d, 0x336e514b, 0x1df1f3fda),
  (0xef05c85e, 0x3c79a416, 39600, 228311),
  (191830, 106944, 37, 202),
  (1137, 2941, 30, 383)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r311 : ∀ q ∈ F311, Nat.Prime q := by
    have c0 : Nat.Prime 166661291 := by
      have b0 : Nat.Prime 0x9ef0cab := Ecpp.chain_prime
        [(0x1a8fe71, 0x3b62a57, 2169, 30930),
  (75871, 49383, 84, 711)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 4886278425797257511145616469 := by
      have b0 : Nat.Prime 0xfc9d5b43b1db1faf71cb455 := Ecpp.chain_prime
        [(0x2a3fb55614b363a0d93616a, 0xe5c4ae37d770c21ec0f49b0, 0x1c077b4fff9c, 0x66675b8f41b7),
  (0x2559fe91b79a, 0x2d7c06f41b27, 0x556b58, 0xbca873),
  (0x1637939, 0x11c4271, 92, 15463),
  (128272, 195342, 162, 2167),
  (1025, 185, 20, 167)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 239618257910022422067744520659156141986799288400519732643514534194268961208837534286635111 := by
      have b0 : Nat.Prime 0x1e1d0e0d23d0bdb75330e7041b0f1f3220413d498fbeab5bd9bed3e9d11dd6a490066d06067 := Ecpp.chain_prime
        [(0x144bdbbff46b230a34ae771d53d426a5c10c950deec116afc3d767ff66c203d704b3e853c51, 0x17c98d4b85058be9c6fbfd3c5ccec8e1fd114d597942fcc7c92182f6b2ab362da34805c21be, 10, 0x478889f302f4dcd09e2ada788b9516e661e913),
  (0, 0x16acf5fc298e237be4fee8cdb0485e88c29dab75a7fbc7946ea9c8b3fba88238066b85e4a8, 0x691d2f281, 0x1c1b185b9c1e553a254f42b1cbb7acecd8f568),
  (0, 0x1fc3152d3658b010451b256081a407e4f05d4af1c73d0f45417896d9c2e604e02, 0xba83eab0, 0x67b93fc5a2a53d2a266ad4c8dc5cfaeaf),
  (0x5f3fbf210b8be2167191987b9ea967a7746f6f85c2ed599970fac9f7e, 0x60ad4960ceac08465d253a20ba1f21e5cb548e2abb05a8c543233251a, 0x5e3328f88, 0x9d23faeec89295c0919792d34fcfb),
  (0x4970c218e144d749a10a692529c3f4ff6b41d553275281f3, 0xb52b34f637e224f564711d7d81011dc19ecbd0ef3db7283b, 0x197c27c04c68, 0x69bfc9df132986f3e7fcff143),
  (0, 0x8a881ee169386798d7902455e92e85a8853ee, 0x10380bb9, 0x7bf007cd0f24fdf9a18),
  (0, 0x8d4713da58fb3cb079ea3c8a8355f3, 0xfc88479, 0x30c7c2564f4fb7fe),
  (0, 0x1042bb57f6a50e2039e49cb2, 989121, 0x88802aa4bec6),
  (0, 0x347f2e3e277461df9a, 17563, 0x278f3d252a),
  (0xa112a4a9c2839, 0x1c227a4305967bc, 0x8c6ae46, 0xa811826d),
  (0xd87343a, 0x1c5a04c2, 8766, 136213),
  (196581, 91150, 217, 698),
  (301, 409, 12, 105)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r313 : ∀ q ∈ F313, Nat.Prime q := by
    have c0 : Nat.Prime 917337320621 := by
      have b0 : Nat.Prime 0xd59590acad := Ecpp.chain_prime
        [(0x5696152c8b, 0x3476395e0a, 259125, 0x1a8d7c),
  (201058, 0x291a83, 456, 1155),
  (5492, 3297, 40, 379)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 11992468992157 := by
      have b0 : Nat.Prime 0xae836dab09d := Ecpp.chain_prime
        [(0x144086870a8, 0x4e86ee93a6a, 0x1578b6, 0xa92be1),
  (0x29765e, 0x231f94, 1302, 9909),
  (3925, 2521, 15, 354)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 5551873073839304457312475873688077920201758709775348217412041291052410170299893656084209521665349037097 := by
      have b0 : Nat.Prime 0x27a9274a166b175969527edf95f6fd56576fa22cd79d665796739a064a689fcb800e1afa0faf35afb0ac29 := Ecpp.chain_prime
        [(0, 0x9c0b782cc5be9e5f0fdf27c1fea9468c9c563025c04f0d135fb536d6f32c4ed3a05295b33f261b914d837, 0x982a2caae23db, 0xc8f5cc7ffd934b0cc2f28a12f581d282fb35e9d39b6),
  (0x1670230e640d6fc2828075e1a55295f2f3ebce9127456a84dbdd80b4218c4b6791e761304, 0x17e7b02d98f31c5fc2289b7747764478ad2057d98c60caa54e064a9744eeca8c83c247abb, 0x64d82e50c, 0x3ee26181fb89e09d8c11282fa248ea5fe2b37),
  (0x704316a1b67ab56309f3d4111870d81907b4da88deac6b20a1db2b0774ec56c5, 0x9592e2cf461c1a4d15cb95d1fe9e5e3ab68761f6993c607a1fa499c49e28034, 0x64c1ab545756e4, 0x1c6ff151a7cb1b4d8c754ad8764207579),
  (0xe232ac0f779852a9c0a136016644c0182bedae90b37e4481d0, 0x229b32c9c14065bedb4058f8382e5798e00a2e66aa24541336, 0xef5576a, 0x269d7eb9d3b151b2f5ea496149),
  (0xe5deedc560cb212de0c2b6f50c51039e12647723118, 0xc8747556feb7b2b1e75d46302427a566ec85fc0cdf6, 0x18ed78b34e7017ad4, 0x98220e39d1930b79df3b17),
  (0xd49c71337885b30aa5b1e8100bd, 0xbc3372a5b23760a6dc6673d8870, 0x170f890, 0x87cfbecf66ab0f),
  (0x3b5ca751894d778f0bac, 0x16dd3608a6d3f1c1f346e, 0xf41f77a, 0x18a37212765),
  (0x46dff3a68ae920, 0x768d3415ecca9f, 0x20688b4, 0x2c13a62f),
  (0x4c7003c5, 0x8c29ff3, 8339, 133222),
  (29651, 160612, 200, 1291),
  (827, 650, 15, 154)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r317 : ∀ q ∈ F317, Nat.Prime q := by
    have c0 : Nat.Prime 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976569 := by
      have b1 : Nat.Prime 0xd3e92f424ccbde2ffdc883d23bd54ca679c3d42c80f9df91ff5908bcf26cda17 := Ecpp.chain_prime
        [(0x78e2afbce5164d603c9342a21e240b3cc6c151fbfcaccf34aff2e37a7aaa52bc, 0xe18b99fb8695b227ce2bff99647875444655feb4efb70ab4f09dce1362e20b4, 7960, 0x784326d2f83ebd6e5a4aca0e07f3ae71),
  (0x7be1193a8e8a7a4ee09f6fa03ff2f8b3bf72cba59561edefd2523807f68, 0x672b773d9eafe4d980d190ffc6914d879087b6a6e5351458fd031089dac39, 3250, 0x75f798f010032cc0f9b77916d4a969f),
  (0, 0x179595bbbad864e089a151f34cbd89be87aeca248f1901f1d5b4d33, 0x9a551a1b, 0x19ca72ed8e1b28c0569b39b331eb9e),
  (0, 0x94720004f65cb55af295a9b1495525eaff8c698b91a5363adb, 226128, 0x379748b15e7680ca385828f587),
  (0, 0x2f51d97907ad6431e99c9e1acb3ee808fc51db0a10a36e, 36081, 0x2aedbcd2218b0d01203670a4),
  (0, 0x65704e132dd9aa2416ce0e1361ffab9a31cad74731, 118123, 0xefdc3084c1a50afb76b9a),
  (0, 0xd9052e0ec443e5efb19619bb4a2e94bcd7a8e, 0xa56ffcf, 0x23e79b451b24be091e98),
  (0, 0x127ead08c09b2c4c01ac462b74ecaed, 0xc73d9f2f383, 0xcf33c9431aa39daa),
  (0, 0x2c1f50701aae616dea23, 0xd7f366224, 0xefa5db9951),
  (0x4f9088db9a1, 0x96737435658, 897717, 0x76dd8e),
  (0xae6fb5, 276833, 1644, 8619),
  (5181, 5866, 17, 310)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x1bee87df8814520ab6a2b4ad45a8fafbd9003084538cec6070961c4661ef14c7e3c5c7ee5b67d8887efb4d8c6a49c260548077ba44079 := Ecpp.seg_prime b1
        [(0x1198b43ab861a811b4498ec7c27598e1d1914479b9fd95b2dbd7a970b8831484f60754ee7b8025d7a7563e804dc3ce0a72eedfa8cc4e9, 0x8ad4d137a57d33afa86aa068214a9bff2d7bd3c1ab6afdac6878dcae8576844577135890376a1d57b1eae90cb3e484f5d491b09d62f5, 2454, 0x1a3a823a878768789c6b63e318362ee377779a195682d22e4f53d6d),
  (0x1ee1fc106292d6c8ac52d48e489949901dcc7159fb39b3ee09471c51c433924390ee7e0b2869775673137966fdad3717f2ae463b23, 0x2b44763dbdcd4ca5d9bf74ea935fa891667e210c80057cafa9e5e8954f707be26a8a67d031d53d497150731a6daa93f73dc5b5054b, 309, 0x1577fc18124ef1fcdcee6974ebf926dff7f831fee4c99db317fe08),
  (0, 0x1e9a4439ba176970043fd43141b4a46702ae110e561be4eb6ceb55407b08d9bbb2478ec8bdc95e3cb7c2297dff34cec69d00ab34, 0x49ef889, 0xbf0648d7f47fec2d303a7b0c83380fee60d804b44290cb4b2cae),
  (0x5167657625e7c442a2878f7d09d323895875b26239e907ea2224e87096615feac2977c8edbc9ab6862d1e3eae65c516ed, 0x14ccf6faf68c66011263f89504026439735903755de8a7a3431f1ea10b5a74ba04ba226ad8da42b940a977f38cc404856, 0x3aac92, 0x8edb541bc15a42797fa469e76c3e4444ffbfedbb822005ba3),
  (0, 0x16aae4d536fd656b883f729392c8dc68143dd81a145c667f29a962c9fb6520725ea740b2494c5b0de9c4c1ce6ab6, 0x34478c2b7, 0x1a3f9860cbc8d95f963d7b3f4211cc383efb3b7cb0d5a0e),
  (0, 0xa299712cf66485a1bdf4ddcca3390543159a87ebab62f879441dfb20a2143af9e691f2c81ea77132156, 0xca990bb4, 0xbed9067c729ef754f5e901bc44f5efad0128057ff5),
  (0xc921d0b9983b40dc891bc975003895a4aea14b3c164af134f47d7eab36a4a97487a272d994c, 0xa3f128f63b37a4aab5a1a1f7b7b8f6555ef2069a5ff33487d88bd7762f58ce4ca8c3b858a53, 21783, 0x42d05024c452472fdcef219bec2cac6ff2346c),
  (0x1f9e75cff1c4abb8f550317ab99cfa6ae83511b62673dd2b107c2ba6115e033f4cbc19cc, 0x194ecacd1a063679158bbcf58ccf5bad00e57800ffbf06f639af23fb135851a6d00dc3f3, 106, 0x342750bcba07ae19ab97a202708216586691),
  (0x2d8a21a87a94af7bad945b0753dadf3f5e9669839754e70223917f4b1cfe17e2edfa19, 0x51ff6f62ad26debf9c1d9785360478724684ac1fd8607491fc4c80ffb89a18ca7a31c6, 244, 0x10befd7559abd1479d9c8c6c24a2cb68b923),
  (0, 0x29014e8325d97748da40c6cb24af80d075b1e470891d7162a99a940082a0cc1e0789, 19, 0x2925aa8ac425808ffa280c4937e0c564198),
  (0x41d46ce0955b2db4d1920280e2ac8a0f9a3080652346f95b847446af17e3529f264, 0x58fee59e602784d941ae78b7c8abc7f0f6cbf9185da1cfbfbe392cca608b0ba6790, 1750, 0x40defb4daaa99841d6646283b1eb7dee8b)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_nil _⟩
  have r331 : ∀ q ∈ F331, Nat.Prime q := by
    have c0 : Nat.Prime 7037216702504839 := by
      have b0 : Nat.Prime 0x19004fb1c29f87 := Ecpp.chain_prime
        [(0x174402c731276f, 0x8398cc74b0bf2, 0x663caa, 0x14a3a2fb),
  (0x2083749b, 0x1d238f34, 4743, 89460),
  (173568, 8280, 157, 790),
  (227, 1050, 17, 130)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 542761405340834519889048924121682813868448697091022417 := by
      have b0 : Nat.Prime 0x5aaac6c799083d0889ec7c6c82c96dbb033674796de51 := Ecpp.chain_prime
        [(0x39ccfb8068608049b7a3adcaddbaabbb185ba503f2ab3, 0x1520c249b5a8ac92e1616cb7eded71525e8d0d95182, 0x20f4329690, 0x46aa672e9398c916445f1bf),
  (0, 0x4642967aa401489e144490e0e9597022fc7, 325, 0xe53fefeee5b71d0852),
  (0, 0x15f8d8eebb72cd8dfd57f95d56be1c13a2, 119457, 0x1972934ba325877d46),
  (0, 0x18076270bd24cfcae32dc56dd809, 0x29d277cb2d, 0xaf1deafd9e263c4),
  (0, 0xeff6013ef2a6c984826, 546627, 0x21fd5fae8fe),
  (0xf24e6b35e56a86, 0x8b32f52ab3f0f4e, 0x14c181b7, 0x9b7ef542),
  (0x61e69ab7, 0x11bc5b0, 6006, 74385),
  (16405, 150742, 97, 1888),
  (1998, 2963, 12, 327)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 1677855548635040965457455394319465295335704380797332131732933163 := by
      have b0 : Nat.Prime 0x41421cf6d101dfcc6d3ee9c1408bb079d3b850810fd6367624a2b := Ecpp.chain_prime
        [(0x2c18c1e5c1a7b545b4fa6feee1dd821513fb645fa4c744489b89d, 0x311ae05adba8e21fc1029ca3035a032923d20db6de3b74b1ddf2c, 0x276153c64805b, 0x45fba2c3cd725c79a094b5a9c88),
  (0x186967644564e998f4bec33367482956c50ee2b71, 0x15398d1515a76f478cfde5a19966c95ec7e5cc7a1, 2, 0x3bad329d8e5d9e1abd769),
  (0, 0xbbee7526338b7b744d2c70adf4124de30a4a0b93, 0xec178c7b2aaedf, 0x190c738df1ca01e8fef78),
  (0, 0x113eaa800c18c5174f1ccc9545, 0x2922609e7, 0x2696e23603447a),
  (0, 0x1d0c4746a9900f3559, 428052, 0x185187cc6d),
  (0xb26f70f69f2d2, 0x920287b326b53, 0x70c781, 0xb7955f2),
  (0xa8b3a8b, 0xe3c764f, 9922, 52601),
  (32412, 4437, 54, 699)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r337 : ∀ q ∈ F337, Nat.Prime q := by
    have c0 : Nat.Prime 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453789 := by
      have b1 : Nat.Prime 0x5fdc88190d229fe7c7abc2b44a3fe7e5a892be4cd7b0ac8ec89a7dba9 := Ecpp.chain_prime
        [(0, 0x51477ab9b97a2a37a80789be46b14a926fa964c263ac61af6e87eca1e, 0xfcbf6640, 0x7a48837db2b0560fc538453aa2b97),
  (0, 0x5d98e5fa4121cc09fbbfa5c68875b908d343615e328c9c303, 0x2da49d, 0x6822c14d4fb99b87d8d0c6f34),
  (0x1b357d520d97a7814d1e5111b08dd3d90c0393d92631, 0x1fd6c8fe7edb2bae65fb258b639b01ad3d171602265b, 0x100527872, 0x1984c90ba5e426f922a0855),
  (0x108cee98dec94d5734156f02085ce9c4782, 0x5452548bbe7439b68e333110bec462ceb0d, 100, 0x129188b4f703c8a9a0b),
  (0, 0x234e5cf5fe332ddbfe4098526874ac6cc0, 0x21cc4bae37, 0xe3f417d844302ab20),
  (0, 0x290798664e875826ff5a6dcba, 0x1180bc, 0x370f02e1e1141),
  (0, 0x14d8bd9a785827b52a7c, 12547, 0x1c01de7db16),
  (0xbcc9aecbb3bbdab5, 0xa5bd4758a3eed574, 0x24fb161c, 0xf9bd1991),
  (0x2dbdefa14, 0x2f75eeedf, 24060, 389617),
  (8197, 789970, 161, 2918),
  (5615, 483, 24, 377)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x2f8ab81e1482ee402229e1dc67f004e947b2d5944aa17d9889c14fb23fd2c9f3d60c7433106e39cb1b79c6573e2cf92aabf40548f6a8a671d := Ecpp.seg_prime b1
        [(0x2bb1a6725ce65951156272488e68a48d19b3001784ed3aafeccce47d9d6f660b68da3da03fdbbbabfbcdfcddcc52a8b86c4b5ae59dd6f3ff7, 0x29cf85d237d441af1fb84e069ca24217373bf7bf083604f1e11d37dd238b0cd224187867dc604c77a58c1af134bdd9bef2939f107c23eeccc, 0xa1f7c91e, 0x768bb08ba3eb9e45f4782ac1eec268491f49ba9fa829adfa904850711),
  (0x5caae3f9542f94e2ccceea79a69d61b26ddf173da40f5973903ae63317457a9ad2a4ff6fda8bd7595d48d463360b0b6793c71400, 0x4d1269719ffecd112460fcb95d871415d1016973903991d1b8b7503647f58e26034eb08d2c61ecffb1eb410f9c1743676b30cb67, 4676, 0x3c3cf39ceffa1d0ce8126a54eabb1796ea5b07768883c606bba6b),
  (0x323169f60e81e303c81c306a913a436b2f3360946ea50b8b0884c8c0247332f2ee33b22ac604c6a40215bbdac6ac8d3eda342, 0x57b7fc0e83416517fabfbb0aa528dfea661fb49e4e551aa0ff230f5d8fd99c377c3f092b4590964dc6c3d79904cdad87bdaf2, 0x8baeddf4d33c, 0x15d9701d252c35de1b8f4ebdc60bdebb8f521961c6830e8db34b),
  (0x325f74269585fa7f82a4fc77ad6ff8dcc76f45fb5af1d096aeea7dcda2cc45517ea10a758d10245f84aaeddc8, 0x2f16d25c5fbef9a85992033e4deff7432aaa96ec1f966764c2b1d2be1556f8eebd92321d47f4ab926ca7fce7c7, 44, 0x27225865750c8fcbb300f785890574aff09beac69f33d1),
  (0x108b9b8f69cb2e8e4f89dae82ad25870b50978d1eb6c05b86973b2f2c410346209f0054ec3853a434fdef2ef2, 0xbe622b9befd90abfe2d0def5a7c2e6abf690835f9b3ce445016f99fbd9216147b57e0979e5850cbf67e9c236, 32, 0xbb0a949187220a6a50860203c382a4d880a7e7e6b283),
  (0x14cdaa9245b831312bb1e951b7848bfaad8d00fed015b1cced03b6bc01fdb524d9d68b73f516f6140819c765, 0x21c70c11b982fdcabd4e06f05a474460ba429a7b7dcfcf3302f7de06f48176219a2bfdfc52a19d4e3ccd2ba, 4, 0xbd8c36716d71885ff64245b54be6f140ea74ff4fefd1),
  (0x29b18855c33472d06e4c856b3f1e4d171021dea5ddff2cf63669f44051d9667d7b616ace3089c07a4cb1121, 0xfe6eb84adc74ebe3e63ca32e86b26bc889c27b26fee3cdb00c8dc3c6561533a3f1dfd1319d7ecc4dfa90ea, 0x9d0b1d12, 0xb75c5387abcef6636f3e4de0f43f36df5522f229dbe9),
  (0x7ac5fafffbcd306e32ef7cf58096b2cd87e0a409cfb77fc27504075aeb3fc68f7c1464352d8dd59, 0x882fedbf8b4f56e45f50cc12fae92b0d1da2520c893d0aced1b32533c597e436702320c3f632e5b, 0x32c8d2, 0x34435cd2cdd58151d456a8dd7a065d8261e237e1),
  (0x14331b5514473c0e1e735ba60275465ecb327914f02092a9dde73db40f531a0d1eaff7a32b, 0x15a862824beca3af5917bed351bda145f07276bb80f7660017889ff070327f7422cb7a4c6c, 35755, 0x17514afe37c4f8d602074761acdb75bcdf4d64),
  (0, 0x28a7e32051ba9f9c05693108e4f34df41ad33e2c3f8468c991f384cf814a086e31dc37, 0xdc8dcc102825f, 0x2f5a3a47a5cf7fd0e5969658741a9366f250)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_nil _⟩
  have r347 : ∀ q ∈ F347, Nat.Prime q := by
    have c0 : Nat.Prime 1609 := by
      have b0 : Nat.Prime 0x649 := Ecpp.chain_prime
        [(805, 587, 19, 96)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 136590594005536078038547663661165417 := by
      have b0 : Nat.Prime 0x1a4e6fac927b32be4cb1126be9eb69 := Ecpp.chain_prime
        [(0x11fd202b54bc5d00be13a856ca5582, 0x14cafa63c2101c32004ba05d418b1a, 43600, 0x104114079cf86227),
  (0x24c249ac3e7053852b17347ffe, 0x15e07c90d33b16cd6c5e70f075, 71650, 0x848722b21509d),
  (0, 0x18d8a265e175586dd5b373, 0x2e9650, 0x13f68c25ce3f),
  (0x718d70f09bbbdfb, 0x1f26fb7d88c86c04, 0x2ce0d68, 0xa83ca8d1),
  (0x293bb39d69, 0xc973b9103, 132890, 0x2c78f9),
  (157754, 465544, 702, 1865),
  (1947, 143, 18, 91)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 70480562484942995076658042377709050174599947903 := by
      have b0 : Nat.Prime 0xc58752d9c0cbc854b040bb793b4fec80379667f := Ecpp.chain_prime
        [(0, 0x720c985e905e2923a313f7aa27578f34927db96, 0xffac5e11, 0xe5dbaf9196ab28e5ab4e),
  (0, 0x218c75eeaf4da26d53b6b54a6ddc2a4, 0xa5d0194618a0f50, 0x336409070a03d333),
  (0, 0xb378d0942cdc613c, 0x643a217, 0x1e9467a5a),
  (0x127732ba9c, 0x1410843a3b, 188816, 0xfb3e9),
  (106119, 150910, 96, 3977),
  (4481, 9402, 41, 228)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 48381310515443473764559893110550856049139646739260231 := by
      have b0 : Nat.Prime 0x814fd60412f2d895322159393a5b947d6b0dcc682347 := Ecpp.chain_prime
        [(0, 0x75c44f9bb58c373d8bf08e49dc6bb1f119ac6884781d, 0x1596ffc611c7c, 0x291c8614fb7d9f874965005),
  (0, 0x1c2803565d8a4b6128d20e7950a8dd13, 0x4c9e75, 0x335c61aa889c4971a),
  (0, 0x4ffaa98389867d0a0071281c51, 0xf254b46f1, 0x3411c2c2975134),
  (0, 0x9ad6c28ec0ab80ab3, 0x1f6e0dc15, 0x14e010f8cc),
  (0x7844840f6, 0x2a406f8b1, 10496, 390225),
  (0x18370d, 0x406ec3, 800, 6711),
  (3203, 3356, 37, 340)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r349 : ∀ q ∈ F349, Nat.Prime q := by
    have c0 : Nat.Prime 33409 := by
      have b0 : Nat.Prime 0x8281 := Ecpp.chain_prime
        [(11622, 16391, 60, 523)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 799061970203966354110000819243663473649157421587047735581050983639 := by
      have b0 : Nat.Prime 0x796697c1f5f6eced54712fffa0691310e8f9d9220bce824241cd4d7 := Ecpp.chain_prime
        [(0x491b9640cbbe19521fa3acdee69bb908b2b43ff94bf95a8f0cd5a8f, 0xc5e28afca82dcfd43616f00bd55239b55bb582dc190f151bfcfb4c, 0x209064, 0x65099e236f57542fc686b23b19c5),
  (0x87b8c47df6551620f966ad7a0b5d6abb84b59e6c7fd275fa2, 0xffa873a633a00ea8bf2b0a5932d1dfb50858f7abb0ffad558, 15, 0x145ad67d98c3bfb6c1aaf6dcfe),
  (0xb6530af6040c7681244c06ee6aeaab0e68b997cfa1b9600b, 0x37402b1f46e0c78ba1fc6adf4407b72d8d6d5da8ce5eaebb3, 0x180dea39, 0x73f612b6c6db6118e2bae410),
  (0, 0xd90037bf82f555ff4f373255ce3cb35178d6b38f9, 0xaf81d4, 0xa35b54664f97083340101),
  (0, 0x16087dcc54efc0d10b9038a2dd68ddccb8f5, 604, 0xcf020bd7e97ca57741),
  (0, 0xcca81dc12f51ac38f49c33660b5566b39, 0x23152797f, 0xe546c182774bf2aa2),
  (0, 0x1acb5b63aabaac56d2c813745, 0x998c92f, 0xee2c25b97f6ca),
  (0, 0x1ce2d79b9ec4d59762, 0x49ad74a19, 0x31f6682de8),
  (0x1e5bb8681d, 0x3198336f98, 53740, 0x1844b7),
  (0x23e6b0, 348732, 990, 8881),
  (3545, 427, 20, 295)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 9797275393748948991247954808211468962576734174673201179712531608023719 := by
      have b0 : Nat.Prime 0x16b66b135abd8a0cebdb871e8a51410d0c0063bf4e8ba82175db652b2a7 := Ecpp.chain_prime
        [(0x429347a8dbde3ce06075dac6858cbe8e9c76029eaa670a25090bc6571b, 0xf3f0cc8b1db522af27e8f547daa76549e3b7c7a0e41160f353895f4d9a, 3, 0x2f4474c6880784681d5bea6d029ff4),
  (0, 0x15731866c50dde4a7a48bbc3c840214c21ca0269c63729a1d3d28abbc5, 219, 0x30d8100c38ef2d72dac4ad15161ef8),
  (0x77569dec34a1fff9ae4bd35dc632aad28ecc49a9efd17682897a773f, 0x6924c28538cf19a2ae3b6e0265a64d3dad91f451b6fdcae3dbc06667, 0xfa947debf33c3b0, 0x21bc39dd79cc6a2efbf8e0cfd1add),
  (0x895be7cd8b81274cfcf17777ff778d41774393fff, 0x264b2649bd6e74b08ac28dcbac4fc0829d7dd92ce, 266594, 0xd5d0563fec7cbc61d9ab1),
  (0, 0x2a7fb2ecfed28350ad208766431b34e169d1, 0x1a4f084cf, 0x6b843ecb946fdb6b4aa),
  (0, 0x47e0f8b1b04da37c1e2e531f3d40, 0x654f69f08ad, 0x513b706e60b651c),
  (0, 0x334e8f97cb6f823df0, 0x126f4ebaf, 0xe86c2bd48),
  (0x1f3ff28fea, 0x2369a46cfd, 43018, 0x1bea8f),
  (0x125cfc, 31351, 482, 4289),
  (3336, 3920, 41, 238)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r353 : ∀ q ∈ F353, Nat.Prime q := by
    have c0 : Nat.Prime 18422659 := by
      have b0 : Nat.Prime 0x1191b83 := Ecpp.chain_prime
        [(0x7af203, 0x3a7d37, 1176, 22821),
  (9764, 15518, 45, 290)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 41160337 := by
      have b0 : Nat.Prime 0x2740e91 := Ecpp.chain_prime
        [(0x25f32f7, 0xc11f42, 1866, 25605),
  (20524, 16851, 44, 405)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 183289461261013 := by
      have b0 : Nat.Prime 0xa6b3673ac2d5 := Ecpp.chain_prime
        [(0x95d6dba155f0, 0x45c53c102fe1, 0x213697, 0x31b2c12),
  (0x29ca574, 0x41b29dc, 2096, 37119),
  (16285, 7820, 79, 546)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 216281814742687 := by
      have b0 : Nat.Prime 0xc4b508bd369f := Ecpp.chain_prime
        [(0xb0a4cc7f44f9, 0xb3dbe755994b, 129324, 0x115f0a5),
  (0x62f0bdf4, 0x1dd20548, 5493, 121716),
  (37228, 220997, 260, 2049),
  (613, 550, 14, 119)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 3071391829051848474318894038685885430403491999700985024658180139355114817979905579646958381906393233 := by
      have b0 : Nat.Prime 0x59ded1ebbc9a1592cbf0fc6e339ecc0488430213ee75ccd6a564c21df8ed8aa039b02795a09afc9f891 := Ecpp.chain_prime
        [(0x422bb7959f49a7139f682ce094e9a03949b88092b1f06d54875714a950f10ab2d52e10e814649e1f1c9, 0x4e1cc0517e4c97a467ed5cda5cf1a332d7eb0539d63148f3b9faa90fc067cfaaed4510bd2f8df7eb1c6, 230164, 0xad6d0b470ee30e94edfe1925ddf3f454a9d3948d23),
  (0x17976ece3618e91ae461e0c6cdee02d9a35872c88c07ef32ab9988ff50f35539f8ef37c9f5b1a22, 0xd7183c6faa06ed1c218496458d5c0ce546ae230e4816032262a7b22018a52c6a8409f012c0e2b4, 0x3aafa2b0, 0x1ce6ac13cf0ac74c57193a49ede86723edbf0887),
  (0x475acd9d4c659e73ac0ff7ebf1ffbf31d43253fd256870bbfffded6b9eeca9043ca4a6a, 0x6631263319975df00174a1ba76d485a7a31e0aa184e3f77d613d237af018f8a02f8cca6, 8, 0x66c02246bf9ac63dce5ea0e8576accc9d555),
  (0x6f4441073f887b028e8c61c4cbbe6bc8e5fa96a72f98cfb306083cb7a545bb9800480e, 0x4420d3eb48e0bce7f78a38cc49ba023e3a667f3ae13d1204c4577ef9b71b45365d7c64, 2956, 0x87abc0b622ce2a19f72eb69f40fe4641013),
  (0x3b562241c984c0c2facd01f2b4fd27971ad6e24d6c328a262bdf6c9a69f718ee54e, 0x124ccf6403558e324b1c34c5aa389922fad316c05df592f98487dcf958270ad0af57, 202005, 0xbc8c62b4e49fc046e1d56a908d703f6728),
  (0x581de00341f56c33bacc0aac332ad3d6568013fcad2515016a9c6f253930881, 0x4647c8bd1be00365eadd79404b7f28909a987b65e9918bb20fd4d1f4604b6fa, 0xa666fec, 0x5e7045eb6568854bbe600578df5b5c19),
  (0, 0x39039a57ff5f4cd8c56af3cb3770812bd944befb93f6aaeca072c5c5, 156688, 0x1d1ee3481e6122e3d3c331c08a1ff),
  (0, 0x13b354b9cdc2b03ba6ca70b35d74cee90948be7dc4c9ee8eae36, 0x2fe76483cb, 0x2051161cc4314d1e526873b5b5c),
  (0, 0x92377acb1f5d6507de69380f34c976f09572f8f967, 6811, 0x5a2381c39b93ce5a25aa22),
  (0, 0xdc1ebe7fd72d7db01065c7379411e76a8c22a0, 0x276754, 0xc32d7c9476becd503547),
  (0, 0x2b16ccf52eaa5ba0942860dfd793834eb2, 1087, 0x2349597c8320dc036c),
  (0, 0xc293ab61a570d44956d69f3b886213a, 0x3589a683b5af, 0xd833919bde3e310c),
  (0, 0xfec7c5377d0c3203e4a, 0x27f191ed1, 0x19fd5b7ae30),
  (0x14820a98ad3a, 0x1c00a5807174, 0x17b5b2, 0x888b83),
  (0x959ae7, 0x141c64a, 1120, 22265),
  (17448, 6245, 76, 581)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r359 : ∀ q ∈ F359, Nat.Prime q := by
    have c0 : Nat.Prime 1069 := by
      have b0 : Nat.Prime 0x42d := Ecpp.chain_prime
        [(790, 230, 12, 127)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 227252621 := by
      have b0 : Nat.Prime 0xd8b998d := Ecpp.chain_prime
        [(0x2fe2743, 0x8551bbf, 4788, 13839),
  (34844, 7937, 6, 351),
  (7454, 1794, 36, 401)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 3220975490939318218453 := by
      have b0 : Nat.Prime 0xae9c03af8cbd7caed5 := Ecpp.chain_prime
        [(0, 0x2e4cdb9f96d47cc6b4, 0x7d6a370, 0x1e11a2529b),
  (0x49f8e48d350, 0x15706b9df44f, 443606, 0x1496375),
  (0x20e3aec, 0x2d32032, 3544, 29575),
  (9810, 13985, 56, 409)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 50469098962422028923887 := by
      have b0 : Nat.Prime 0xaafef723d93909973ef := Ecpp.chain_prime
        [(0x4d391f263cd4517ce68, 0x6ff7c949476bdf87a3f, 493453, 0xc8524917ec),
  (0x23fe9f85a55cbb, 0x8e46b2b498e4ad, 0x1039206, 0x23ff4d07),
  (0x8c84520e, 0xabc79cc1, 19660, 347503),
  (112319, 108431, 219, 2608),
  (72, 654, 12, 85)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 839303106701516241927350070961470165316327013450030225647697865450348128106894420411951551 := by
      have b0 : Nat.Prime 0x697a41b90b0b64614c3370490590e1eb5f2a31356e1b921862740b41a9b54d08f5632a029bf := Ecpp.chain_prime
        [(0x2347073a983dc8f1ee41dbb7dafdf29e1986d03b41ca7521da0dd835e63442bb119da6f843d, 0x64276944bbf98c4ea08808672ccc0180cf3a98ccb4c4ac8cf362cb9862ec40770b514412170, 115693, 0xae64e43a7f79e4deb77fcb6c327e2e24ca5f18),
  (0, 0x1b6f17db2711e11049a9ec88401d7977d66493c24e5d2c7ebb7974ba3afe7cee9e53ad7, 0x237970deb, 0x4578e8c2d4e48b1a8351a56601b5ae02a86a),
  (0x155f1654c81f17148f6f186be9276e862988b40038a2d5b3600cf18ef2fdf0e, 0x16bc0ef34f4f4eca6666258862bcbdac9426f5278ea199d3584831fd7a509f1, 0x1008c6490aab, 0x3355f7851e25ae0f2c8e3c2686c798fc),
  (0, 0x74af8cfde2b1dcfb5f1d7623458e746cb414f5d3a257b8e0c93, 0x1d3958dcc, 0x5e21474d0de5b40b6f3113750b),
  (0x3fe8251528f547390f06498e826c8768dad0f7edf03, 0x9e0c627569da735c3c0e06e537fe4e691d1133d49f1, 0x8be2d0c, 0xd951764ab1ad5c16c5ca49),
  (0, 0x178de59aa1baf742319d9a181bad4685aecdc, 788473, 0x1a52333fc251ac7492c),
  (0, 0x2ac2d0969ca0156869584fa02ca6a63, 0x16f5fec5ad, 0x19900f8069fcfbdc6),
  (0, 0x16c78e26a6d6c9a1d1c4479, 0x14f4ed, 0x548e5db6dcc8),
  (0, 0xe52717e540008d69a, 0x316c74, 0x16c2d6c521),
  (0x266446428e18, 0x28fcf63655a1, 0x231440, 0x1f3cc17),
  (0xac98aa, 0x2780eb3, 632, 20185),
  (58485, 30587, 76, 547)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r367 : ∀ q ∈ F367, Nat.Prime q := by
    have c0 : Nat.Prime 1880785297 := by
      have b0 : Nat.Prime 0x701a8191 := Ecpp.chain_prime
        [(0x6199689, 0x33ed88bc, 21419, 169584),
  (35671, 25967, 72, 837),
  (88, 176, 15, 156)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 14117210027 := by
      have b0 : Nat.Prime 0x3497387ab := Ecpp.chain_prime
        [(0x3107763e8, 0x1805829de, 53346, 377519),
  (46802, 235961, 183, 2212),
  (1028, 1330, 6, 115)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 3570547671926024135523469081 := by
      have b0 : Nat.Prime 0xb897ce124acde89244c8719 := Ecpp.chain_prime
        [(0, 0x7db6d30684175eacff625e4, 0x689b0ddc1b, 0x59f615744ba8),
  (0x1758b9e58ebb75, 0x139a21fa6cb0f3, 0xa65756, 0x13e2754f),
  (0x9e5d466, 0x113a76ba, 9895, 117988),
  (29826, 8098, 96, 1167)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 128310305649476963331793010122913252286578230195482715427105160468130159262749504546276373384857175611 := by
      have b0 : Nat.Prime 0xeaa6bb7eb6b8dd0078e7fc11a9068135e9b70931221769db757f78fed013ed1a7259db39b741a110c63b := Ecpp.chain_prime
        [(0, 0x71b91a80e8432bd8b1f4e8fc157bf95e3be9ef82f7334ee14aef746e255fff8ac5f59be5dd99ec509e9f, 0x7a68359, 0x28029c0a88d54a3847866ebbedcf249fa79d8f93f34),
  (0, 0x17a5efbe773c4fe11628778b40eefb0a9661d744e9d61c501a5b7913da462f5fb73a8356d16a07, 12, 0x12a8503feb6ca2acae195ef428f2aa16227f5c0d),
  (0, 0x17f58c1ec008a7966c083d53360c34250ba21b5fb9d0b6daaa87d2bc0494a9ff81e4ad273ecbf, 0x35a677b81b, 0x71aa5696a5a82d25e49b9107c1caeab4b852630),
  (0, 0x30d02bad6f059ba2af845d5a0f133fdf7b293dd5ab50c482ed1a28fba1987e6c985, 285789, 0x1053589e388fdff83b0d0dcfabf63f3f26),
  (0x25431d9b642d463eae94f22395bcddc3063e0d2a21ed7ff152c55b690217045, 0xe13ec2b9ad8ef4689826d9d4fc5e2b7de989fe0169320e1861d77d498215db, 0x2d30dd22, 0x63ad295eedc3d74d4f832da1d0a3bf27),
  (0x8a88b197bd1b937a803d3368fe5dcbd750ac0edba726f789d5dd3b1, 0x1315ac1c7015e1c2a4b7603cf2f1b8fe64f5583193aa31fbd9a0fb6, 3424, 0x273161a63a1695e4e32cf7e030e9),
  (0, 0xe7029324fdaa84b4c8c16bb532c3a95175478a7c885d95b296f7, 0x91ee74, 0x62c84e03d3d3674384e1d8b3357),
  (0, 0x4f6633ee9cb7852859d49d23ac515c89d4f002e714eafc, 28, 0x600728902867dcdacac97511),
  (0, 0xf045a14d8c190866b1e7aaf25d0acd8ef0c4f0dc1be21, 0x5b5654d, 0x751445c45a2f2c307a3c7d2),
  (0, 0x137be7d0fcc8654b172ba54fe2484de53600b22, 0x2b11f1aef8f94, 0x781f0d303899bd36f3c9),
  (0, 0x11692ce5a1f386d0ff56fffdbc6, 0x4c8039, 0x26ce4060dbb16a),
  (0, 0x9f944cdb737c002067fc, 0x20629ad, 0x61f2ccaf3fc),
  (0x152f1818331d5d5, 0x1217a29224ab85, 0x15e4672, 0x4bd2252f),
  (0x5df425ee, 0x50a6f661, 36514, 377163),
  (30423, 65213, 20, 1441),
  (6422, 3991, 33, 392)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r373 : ∀ q ∈ F373, Nat.Prime q := by
    have c0 : Nat.Prime 2705777831 := by
      have b0 : Nat.Prime 0xa146e4a7 := Ecpp.chain_prime
        [(0x802ea275, 0x483f7499, 14132, 164885),
  (38476, 165841, 96, 309),
  (463, 1787, 18, 67)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 2849239123772750489371 := by
      have b0 : Nat.Prime 0x9a7522cf27cc08e71b := Ecpp.chain_prime
        [(0, 0x8a8bce7e4d960a60b2, 0x171cd5, 0x11c703f442),
  (0x44a50476b2129, 0x4665341f02122, 0xc28bf7, 0x6e4b15a),
  (0x810bf45, 0x12bda67, 1900, 26815),
  (55656, 9975, 104, 649)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 4031389227737966152277566222678451802323683596427367857829 := by
      have b0 : Nat.Prime 0xa469aadc4c9a4f7f8e32012cbde0fd40dc0c3b646668bea5 := Ecpp.chain_prime
        [(0x2d92122d83a16c653e2848a5d46a0955b7b2cf4151670560, 0x1bd3fd6ba257d645d5278010ec401ff1346a4cfeb8a75fc4, 1268, 0x38df6664c630248a65a1a461f),
  (0, 0x1ca6d018aa69462ca3140b22f0d83dd214948f42e521d7, 0xcd144f0733dbb, 0x8631c46518f86ffa5309bba),
  (0, 0x1fa74c52a712bcd91e9f5d8406357ff79, 0xe9725a890, 0x3a1610bf957bebce3),
  (0, 0x27ed07309e98d725034f2f65, 0x3613030e994, 0x2dba16352a19),
  (0x54dea8c33057c, 0x5f683cb3c3cd4, 0xa94651, 0x9aa3a86),
  (0x4e3df2e, 0x7ec5382, 8294, 73009),
  (31699, 8115, 63, 898)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 145988128065023933910587503652577811757715968363775638362701641 := by
      have b0 : Nat.Prime 0x5ad94026f09db3db83ffc8e416ef44b1b31f6a7d60fc0e8cbf49 := Ecpp.chain_prime
        [(0x280f36fa096e4bce63c9eabaf0405fe5c606106dd773366aa15c, 0x497c37fab83203b2a3d521596bead93619546a3580b880905e58, 32, 0x1bcdb3a4bb9e686720a57f888d7),
  (0x2b1f086a124d6cd9bb532e81e27ad63a042b0060ba5288d5221, 0x36bd6768e1d11f6487169cf44eb3765701c92340748280a99a, 0x3c75d5, 0x1a8e6f490637e79015a067029e),
  (0, 0x29046f97250eacb404f7cf78d6645250f3cbc5b73e693, 0x2e3c0a8c, 0x1ee600f4ccbf54281112db9),
  (0, 0x13ea857e0bfb9bd0262698dd56d7f5ec2a5f0e, 4683, 0x10770b4e488c1014f98a),
  (0, 0x23154d8414084b04f8745e5c3ec44f4f974, 15253, 0x16060b583cc7430178),
  (0, 0xb423d1005ebc47846f9d803a50ce7c7, 112, 0xfb426869b9f59ec7),
  (0, 0x1183b4dc460144ec492714e4cb33a9, 66900, 0x8f663028cc7fdfd),
  (0, 0x8cab205edb0a503bd98711dbc, 0x8c64d6752d, 0x12ec4cf4c6a872),
  (0x1bb3dab79fa97015, 0x47c114fd9f4093f, 0x3c0e5433, 0xf6cf0a78),
  (0x6fa69bb8, 0x84aadbc7, 18383, 367504),
  (141292, 151225, 216, 1317),
  (1073, 921, 9, 120)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r379 : ∀ q ∈ F379, Nat.Prime q := by
    have c0 : Nat.Prime 6361 := by
      have b0 : Nat.Prime 0x18d9 := Ecpp.chain_prime
        [(4055, 5882, 36, 123)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 14215086019 := by
      have b0 : Nat.Prime 0x34f48ffc3 := Ecpp.chain_prime
        [(0x33b3270cf, 0x24a7cb432, 11136, 291261),
  (0x12c693, 217123, 246, 4089),
  (4824, 3834, 26, 241)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 62792061476751488746157 := by
      have b0 : Nat.Prime 0xd4bf6e7ba81668e82ad := Ecpp.chain_prime
        [(0x559356daf6c9f225ceb, 0x52c0013d87e290affc6, 0xff5a7e4a, 0xb4bed83f9d),
  (0x6d4954513ce, 0x363db5f8167, 0x19bf68, 0x714857),
  (0x2e47dc, 0x3a6229, 582, 10767),
  (8958, 7452, 43, 334)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 195266286094155838540091 := by
      have b0 : Nat.Prime 0x295968159d82f4da493b := Ecpp.chain_prime
        [(0x38cd82f41e8c618d8b6, 0x153dd19d079ee49460c2, 747992, 0x1bf9713439d),
  (0xf12e8ac2092595, 0x2b811a1b64bd557, 0xa1c70e, 0x1e652fc9),
  (0x3da0bc4b0, 0x1df0c48d6, 48034, 687167),
  (409265, 497416, 142, 2485),
  (1850, 1056, 10, 45)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 149039245305638880318701790537479430494077 := by
      have b0 : Nat.Prime 0x1b5fcaa8ad4341b5e75d52ee49df2aa577d := Ecpp.chain_prime
        [(0, 0xc486c5daac9da460e3133f08b98284b54f, 507207, 0x3c34dfbac38e377b14),
  (0, 0x8633056ee16fcc4f997b978cbde02, 2548, 0x1edb8a7f378ef45d),
  (0, 0x554ff37f40c915495a0ee1acd10, 461244, 0x91391681be2d97),
  (0, 0x79cd4adb6ec88e7f913397, 0x5b62adb, 0x390a2262a852),
  (0xe39ef24b63ac43a, 0x237c4a13ebda5b74, 0x17e7801, 0xa1a45d96),
  (0x16585f5388, 0x924951fb9, 47362, 0x11224b),
  (910467, 0x1caf19, 532, 4979),
  (2351, 3651, 27, 362)] _ (by decide +kernel)
      exact b0
    have c5 : Nat.Prime 10406986143569714915172866363166762354879420648117149 := by
      have b0 : Nat.Prime 0x1bd0bfb670820efc5f4736e437cca3296c3fa43bd39d := Ecpp.chain_prime
        [(0x1a2d2a0e900e19895f6cea4b9742e9857f6af58b1974, 0x1a964f4f16351a6d10c9dc59edeb9923b46c36b259b5, 439720, 0x76d6e22d83e23b3727ea4b),
  (0, 0x3f49dbb616edf8cd93c673adb20c86439d4738d, 0x42d8773040, 0xbd6520d5f66779d2bcd7),
  (0, 0xee292544d2a237a8a1efb4d8da048, 0x385fb2435c538d, 0x1758bf821e8325e),
  (0x39a08942fcc3a21a, 0x1401231ea1e56972, 0x1db1fbe, 0x1419dec31),
  (0x1ec94e7cee, 0xcf8e1b7ea, 184977, 701804),
  (825723, 285933, 198, 3153),
  (448, 900, 20, 355)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_cons.mpr ⟨c5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  have r383 : ∀ q ∈ F383, Nat.Prime q := by
    have c0 : Nat.Prime 5407 := by
      have b0 : Nat.Prime 0x151f := Ecpp.chain_prime
        [(3878, 437, 32, 385)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 46274172247987 := by
      have b0 : Nat.Prime 0x2a160b995fb3 := Ecpp.chain_prime
        [(0x2596dbe2e336, 0x67bd7797668, 0x25d86c, 0x1980979),
  (0xfa493e, 0x9cb320, 1344, 17967),
  (8175, 9421, 32, 229)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 389804042062703 := by
      have b0 : Nat.Prime 0x1628653758b6f := Ecpp.chain_prime
        [(0x12b5af51bb3a, 0xeb3cb39ed3a9, 886521, 0x5fc2046),
  (0x8428566, 0x125fb005, 8864, 45635),
  (16159, 14121, 70, 539)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 30384465170048145022609 := by
      have b0 : Nat.Prime 0x66f2529085ce495de91 := Ecpp.chain_prime
        [(0, 0x3e8af583b68124177de, 0x8528389, 0xba8cb6c6ac),
  (0x733fc3a6e50, 0x80420b38fa61, 0x3c3e49, 0x2bf2d06),
  (0x14b1911, 0x2352084, 1248, 23133),
  (11475, 32961, 32, 533),
  (200, 902, 13, 86)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 222248237336995427226453412995595873722539914081031437733159768838129602009599319635678429513283935003 := by
      have b0 : Nat.Prime 0x196716e87e7f8d0654c4561b968a89ea16cba28ef2a649f0cffde19a5b62cd271221f3f0f42a93dda1b1b := Ecpp.chain_prime
        [(0, 0x18624aa7fa5eef324a4ff230903d4be1df513c450aa2a396272068ed05ccf3af40aa134c7a7cabd601ad4, 6516, 0x61bb897cd483eddb57613abd9097bf62d45160554f1),
  (0, 0xa20149e3f06c3fddb9180d7b1580646bcdaba0a813a9bea99b34e2101e37d69a70cf9a9fef317231f, 28, 0xdf78113bc748a90b2073c2874cb4613cc043d118d),
  (0x6a8ab200195c6e73613d840f1a21b3e14ebd74d0e912175a69658989214e6d047a6c7f7415e91ceb, 0x49daf6b54ef5055028837f151d2bbbf98f0798692d839707248eccd86fde6178dff14fe9cc8b317f, 0x105c82ca, 0x37ff715453c28c4f4f42583ead1d0211213f6f875),
  (0, 0x32443ae8740444fe0aa6ab9d2df12b5ca08e8b3256ba1daeee56a6ea9924ff33a988ed08d, 2863, 0xdc305ec62612b8801c6537f0ff838a6e82ae4),
  (0x2ecd5adb444aed6823a13f4ada7aca6b20eb6209ac5cd232f95830fce6449ca5d33333, 0x1904dbbeca96c4a05439f77da0d2e8b868c991f68a3100a9d96925a5ad4837f0e01ad2, 0x13a4af8, 0x5a43b4f39ff14b9814b6b1dbe00c8bd30a9),
  (0, 0xa309d8b24b55373efc7fe98b77756d104e3e90e4f02ccd5fdeee69c1bf208059, 0x24787f, 0x22c92adcc70a5893806b0b98889fef184),
  (0, 0x48b19b99a74eeacb934a574573d84e4f17fb60c7c653a2e821a8ed8d2ea, 0x58922af85ae5, 0xc453694433c831b35a82974c0c54ba),
  (0x9726001d15c57b51e47776065254c5f369b00a63939fc3a, 0xb982b7b54587d0c8965df9ad1c8fe07797c1583944534cd, 16, 0xa9a7ea7d43e34d1b6c631081),
  (0x380e9c6b565a8d1dcda866435fb94ef90f4a1c150633e, 0x99c3135dd23d2bb889ccb1dacee0a098a7676c024bf270, 0x1241a43217c, 0x27333ad61ff1f80c425dee5f),
  (0, 0xaf5c133dd8e5816203738e0be3cc2646c378, 0xead609, 0x16c188ba4e3a7660d50),
  (0, 0x4d1cd72f6362a68c479963f7252ea5, 174748, 0x1396e65fadb0df01),
  (0, 0x21d37f423db24873abff776603, 0x2e6cfb6fa8d0, 0x311484d5dae913),
  (0xb02b7efd7f066d, 0x137aebc44a38214, 0x7f37969, 0x5c141434),
  (0x3d36434, 0x2b47f461, 14277, 78104),
  (58148, 29719, 72, 757)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r389 : ∀ q ∈ F389, Nat.Prime q := by
    have c0 : Nat.Prime 104707 := by
      have b0 : Nat.Prime 0x19903 := Ecpp.chain_prime
        [(89280, 1058, 82, 1031),
  (1262, 480, 12, 63)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 104718299011 := by
      have b0 : Nat.Prime 0x1861b26f83 := Ecpp.chain_prime
        [(0xaed207caa, 0x71da2cefb, 116800, 0x1064bd),
  (701682, 888955, 454, 1229),
  (1111, 410, 12, 159)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 213872651865626627 := by
      have b0 : Nat.Prime 0x2f7d40b319f1803 := Ecpp.chain_prime
        [(0x2307476e9f0d558, 0xb4431edb9f3c88, 0x17380e0, 0x66274d5d),
  (0x2e162960, 0x20b485a21, 28382, 168037),
  (130516, 2820, 267, 3066),
  (746, 251, 8, 61)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 54496482711407011638269026866819335399040522210245953393 := by
      have b0 : Nat.Prime 0x238f8469bd327a33b841618a07f6fc4a576599be6754771 := Ecpp.chain_prime
        [(0, 0xee9072127d0b0b52c1e627202b806dec1b783400c6ae78, 403, 0x3cd31163e6fe6815f70cfc5a),
  (0xfa758de63b40f96443bc493951bdd229333c57231eb1, 0xc744b08e4e49ecfa62bf94ed82968765167754936dc0, 0x4a16b480cd10, 0x1d67188eceaebb9c85af2e7),
  (0x1b5b1869bbdd44b22253cec99c63aceee, 0x231ad3bf207fd08938399b0f188cd3221, 0x163e8e4, 0xb2c6938a2b8a2ad77),
  (0x22243470c81dd8e3fb333ecbbb4, 0x1bd6cf311abf0361b90d9f3f4c7, 0x7a0cf72b24, 0x1b0f12591b6987),
  (0x20dc71ff846fefd60, 0x734c094125cec246f, 0x25c18cb2, 0xa46f23dbd),
  (0xcf8da12c4, 0xc26e2aa0c, 125, 667414),
  (0x2316dfa5, 0x62014934, 7098, 126855),
  (109737, 5957, 183, 1200),
  (1244, 1152, 14, 165)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 2004743740513969024598652933965389730587650480106717331406973239829627 := by
      have b0 : Nat.Prime 0x4a5c2e148a9f3acb7bb86c560be73c346ad0f41601f72540a49560247b := Ecpp.chain_prime
        [(0x3a695463c0894e23ebcc608e155e34f5452d3c66b2ac709e55ec850591, 0x42b9655a01775d50d256b9475e82b7d8bde32df7d60ee7e701e2d2a117, 6678, 0xf2c186299e9b91bbeb79a17ca2feb),
  (0x1abd19f08919773fec7b27dd667a3f2fcecb5fcb51549e7da1f5977, 0x18819c2055b76353b8d7b5e15cbdf3f74ec833f347f3be377ecb063, 0x12273d327c0013aefb956c2, 0x44b1b314d23a559f1f2a0a5eba59),
  (0, 0x103a605396b903f0e19348a9d24eab073, 0x2a6097cca70fed0, 0x1182461a4442b7907),
  (0, 0x4670677ca6dae262e0, 5956, 0x8547d3db7),
  (0x3001ba0662b73db, 0x66f0f1fbf4ef5b2, 0x6886e0, 0x3adf1529),
  (0x133adb3c9c, 0x9e30f94a6, 101064, 0x1254d1),
  (545196, 789762, 240, 2265),
  (4058, 4107, 25, 262)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r397 : ∀ q ∈ F397, Nat.Prime q := by
    have c0 : Nat.Prime 599 := by
      have b0 : Nat.Prime 0x257 := Ecpp.chain_prime
        [] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 132169 := by
      have b0 : Nat.Prime 0x20449 := Ecpp.chain_prime
        [(38267, 28335, 134, 577)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 1284739182812282778447561744246505759263498802903415870621254394650387533437883311385335066662310734592499559543950851790989683925956850547281684630355919 := by
      have b1 : Nat.Prime 0x1620fe7f5bb1469cc9eb3c4d19f6ce7a02c0557c40bb44fa2341cc654d5afa0cba97ab291e7b1e54fc5d54832a5aa9 := Ecpp.chain_prime
        [(0, 0x1adf450d43e3c7cbab070c9caa7cfdc168f2c020bebbfb0356e3794cf4af7599fa4bb12c6abbb1836a0741ddb2c02, 0x48befd6c40, 0x177a1cf47c95b883fe619a98ed49faa3537d83ecaee91097),
  (0, 0x2f5f189deb6a5bfb71c9af3a9773d59115d91dd8d2e18b44890901c2fd8e1f03cf2167ae87472ac55689, 0x1c1ffc5e4, 0x268054b9498fc8bab03291ec72754a04c2db2f6460f),
  (0x14ee1a7515362292c870e42a66051d0e173ac63c673de38d8d92ec5715a456ef50d086a515be, 0x44815a5568c589fadf10467d6c1837500b4f704bbb0474faff2ba662884e2a59ca51938fa01, 3554, 0x118e88f4316ca3f480d9e6d85baffec2b03d52b),
  (0x2ba2218215ab7e490f9e753859f2574a3e3564d3127779963fb16360dc1371e346736c336, 0x22d5c4e9fdaeb379966a239752a3901e72b3d2cf6b8fa461518ca87749ab46f2e3850e2a1, 667, 0xb1af52455e5504afdbb9f9dd713a12dbc2c0),
  (0, 0x11733d7c565593cf83e0b3398f90f240a637385884222989249b7c9b483060aa9bb7db0, 0x379b042a3, 0x5dd71da2b2016278aaf120696db2a169b546),
  (0, 0x3149ecbad2ecfd62c5fb9089b823c706fc102340512c294142c42744d78fbf, 0x5c16d810, 0x2e6238aa1bb98c7d50c61ec23be0fe93),
  (0, 0xd89124392745cb52ff3bc95d21a61e5798f01d37bcc041917f70fd, 63, 0x4b764985f636f06228427a8c978),
  (0x4d6f8572b99f7ecceaa0b680100e3a37eb9cf94278d4c8559991, 0x15bec1780063269f9bb1dec09cfdf3164201bdb3b5b877b7caee0, 0x83e538, 0x170c6b6ef59817e28f1287784b1),
  (0x2a90e6362dbc63d79626ae3b5e4c7e05a186ca63bd9f162, 0xeaa8e3bd29c37d0636d21dfd3f5a20e70827294bb157c2, 0x316034ed, 0x96002027622b9587e3bb6bc4),
  (0x187238ab241dd50562d416cb4edd7624f82728ce, 0xb0eb6bdc515461eead17c1836feee38f84a6028, 10013, 0x6c5081b532887b7cd178),
  (0x79456c0ab9261907209b359889dd59aa6af2, 0x2385b96845b4662faa9f305daa94956ddb9f, 0xd7590b6, 0x4f19f1e436ea0485a47),
  (0x91db29ee066567c3e855ef136f201, 0x96dd97f0433b33350d035cae64d3, 3, 0x7835d69c8d7a216),
  (0x192c88cf4e1de937788f0fd151aa5, 0x63ee7217ceb7750bee324347cd2ac, 0x20bdc6c4, 0xac1ca82404cc261),
  (0x19866a82faa8ce3288a295, 0x3922943b484ed1c1a4d8a, 0x2f2b2f5462, 0x1a2e726c84e5),
  (0x4c04b614f1a, 0xc71f9d2afdab, 0x72aec0, 0x296e5b3),
  (0x15e9711, 0x6109e1, 1853, 18668),
  (20026, 11726, 23, 536)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x1887ac9ff0c1708be1d5f2538bc3ce107776f357c1e138cae1f23acc85c53ad4228577b36fe39f0bdb3e5cda47b69a4bbdc4174846c260d310b04e5b01003fcf := Ecpp.seg_prime b1
        [(0x10f974fc94a622b5ae29fec527124c9af7d720ddccf2c100d368c08462695641cd53d7e436a51970ca9ca0ec502b27b258fdb68a17bf467b076438f312136ea3, 0xc2ce819497835e0b9ea6caa44928e1c0809333169673af4e1ac2be3968035aacf4dd5f02e380c3c9342cf8b96b9738ba854bf51cd6986b15979eb07fb7f68b3, 0x2aa97dc, 0x170c9debae6179c6d41fa503862bb493b1b05a48d027617b5850d96730b9506f5),
  (0x627d94a023ce8b6d747564b9502b60881abaacee525a03d5b431c615c3ef4c270fa9b1298f8fa9751d9c08e3eda30e77aa36676061eace4a54382098c, 0x1aa4e27ba7aa3babaff66cb4cdc1028bc5253e2bca5d8e5b7f44631e6a3bbfacf1bf62087904e1df0f93341f5f2d047f5e72e014d94d0e8d66963fe02, 0x29c2f8444, 0xdf726c6e11d29690d646b7682723ad505bf57ed33a4e4254cb58144b985e5),
  (0x5eac6eea6131c753fd5c7e1cc1e532749bd23256f5b309c76605b55191bee0c66ad43b824b2f2fc3541342af5d151b47924ac6aa78c385a7, 0x2b1d585debd2c7ff4c7a70b9f92710204eeb6a807844d2fa04883527f598f04cc885e7b0496cf576f33dc18739a85bc705fa815213fd024a8, 22, 0x7b8072d18536511c0c4ce72d45e0677ae40f584b69f6bc98517c6ce43),
  (0, 0x242b8ae529c9c5b60833469601ef73bd7cc8ba72a6ad328fc3a4ddcf1468d0391495d0dd1a3267a2eb48a8a6a72b1aadbf8d19ef87ffc46f, 0x49dfec, 0x33b5ea057be6eb5bd8b3fa5f5db460bc633dffef1341f5d89fba3a29),
  (0, 0x1b950a37b1647816d9761d7041e99e29d99c3544f635ff4efa1eb9ee89eaa4d2a1fd7ea8219b61a917267f6b5dca3a8ff38f070773, 84, 0x358c5c1b844339af0a3e817f8b1f3fae75aa595838e125250bb2dd),
  (0, 0xd5623d9337ffc01970a696be4d1486728cf8fea3a5a0b504de0730f344e07e7e8b2ed7a82b7a200a8f11097454a32d173902831c, 1629, 0x3b79df8da5ce4a062fa6a2a9b3a103feb4df4a8195e3bd0f30e4e),
  (0x6ff654dbb100aec41020937d2015b48672bba308ebedf6bfe780834e2f5fc102fd0128a97512ebd824256c41589065d755d18, 0x36bba451fa6e67c1279fba164d9834200e388724cf992a4c1d966ef668c06c97cd96865c509b49d4c04372f5bdef89669df2bf, 267, 0x2a33ef70e0bfca071413c95cbb9b0fce5e633d312b2fe4a94bb6),
  (0, 0x3cb7193f44a60620937d7f466ad559868e36c4c1587f9a7b433240fe2bbedfb39b485403aa6077e480ec0212cb74e4d19d2f, 0x2f3097f, 0x2d7849fb86b34fd5fedba52ba036fc0b12708bacb6e88912222)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r401 : ∀ q ∈ F401, Nat.Prime q := by
    have c0 : Nat.Prime 4139 := by
      have b0 : Nat.Prime 0x102b := Ecpp.chain_prime
        [(3373, 2004, 28, 289)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 3035507 := by
      have b0 : Nat.Prime 0x2e5173 := Ecpp.chain_prime
        [(340042, 0x1016ca, 654, 5111),
  (852, 305, 29, 166)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 580921563293 := by
      have b0 : Nat.Prime 0x87419f989d := Ecpp.chain_prime
        [(0x153cec3c3, 0x3691bc2944, 271420, 0x30de4f),
  (16609, 0x1ffa74, 453, 3306),
  (1932, 2355, 32, 301)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 5588195693772698605454078933586992781765528162738509992379971587376990912813011827787100960429971665658574126069231056357045325275814463739301 := by
      have b1 : Nat.Prime 0x1efe85a1e18b142650e35c990905daaf53dad348952b3fff35755449540c82427b2e0465 := Ecpp.chain_prime
        [(0, 0xfc309572dff059b91a96b022c4018c01e4165270b80a8bd60981458b5a09a48a55d63ff, 0x218f06c5530, 0x860faa8e96516299e6c1f5346b1489c5922b),
  (0, 0x99147319c06b316c534bf0366c873b71a9fe7882d19444d4facfb7775d42b, 12, 0x2d013e4e40aebcc0aa17f8392f4a021),
  (0x299f61f3a33edd6a2a76bc097a9326908dcbc5f62f273c8cd8c2d6cfa5db, 0xa33a6486190fa150b277f69861562af728aca57126f4e30d290e41017d3e, 0x1d522444, 0x52b3935d02a2d5a742389589c22ec5d),
  (0x175c54d3cda5d01fac4e39295a5cf096ad195ad7795fc2d925db, 0x370db29e88cf3b850790a2b37b6ce1ae7b2be0c407d92757cb23c, 0x4a47fd2fd71, 0x53b78233600c2679b14a944476e),
  (0xc8e3fb8d295fa42297a8f26c757db340804ea426c5, 0x23d6d52559eee3b153b5adb2707915b4e4cf490bd6a, 20, 0x513480e8eabd106ace7d8f),
  (0x7c78286331d002b21c57fc69a4fdecdb4e7d224c7, 0x77bec2197497e4a8ba826ad7aedb917944e611acf, 4768, 0x194cbdc8a7e89715be7473),
  (0, 0x11a63f20dbc17aef83b67f3eac1c250f07363e2, 15321, 0x535098a55d6429a66c02),
  (0, 0x4ec1e255c5b8b2dc74f1706f292d11f6505, 0x68a0c3e5, 0xafe7690da4e68024d2),
  (0, 0xc26355f59411e50ec33851260cc, 147, 0x1046a3c7da28494),
  (0, 0x1c38a43050b9e98b47116b3918, 0xe4a666157fd1, 0x53bebd8d2ac52),
  (0x1471590edc0721, 0x5252b6e2489f9, 922725, 0x1085ef68),
  (0x1fb1b00e3, 0x1447b80e3, 39948, 429701),
  (183195, 64565, 104, 1459),
  (1644, 201, 14, 77)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x7550a523354a21045879040aa384506f2ce30b0d5c39e433cd03310f532269648f1dec55e17d258d80f50ba2ec430e84b6e8bdf69ca804f0d715a5 := Ecpp.seg_prime b1
        [(0x682387a2fa275db2e11e60fe9dcae8d686317b6a72e0788c6b13be8023f395e39df84110337109052219ce47ccd558770ee68df5dc2dd9e5b8dc1d, 0x6366d56badbcaf1393156dbd3bd4130ae383a18b38f458fab9569887ef37903e39d6e5114e1b68a7d4f4d04721b02b3649bdfb3c2e3db7338457b1, 2, 0xa6d8fa198bbfc1fce575f83ce8a6e3bdbea1c22899447a385bc1c11fab5),
  (0x2fe2ae7f34cc714a22903f1b146ec9e9f2da82e7a744e6761c9387e19b4d6b0d92af5b92dc0c6e1a2e5c5f8a8149fdd3fd3c8c9cadbd0328f30cd7, 0x33a6c1938828e6cf977f2fc9be536d2571038ab48b8b3dc66c27dd5166af7249d83e0bb7beb5e6806ec41801b2eab6e60f85f8767e989fdfc2edee, 0x3ba4478e, 0x1810f4cf4ab91233f259e8539b254f76b67b0268f04b89816e2071fd43b1),
  (0x5a86dcdd519f528d0ce1d8e15d3ca853661c4e177d0ba7ad4ec0347a4e677355e5779ac10c29dd4592b63fe7144a3b8ba638879c8696e, 0x60fed763d7a0f3e33e05f587fa37d02b9651da9638adce1de5ef1bd8ace10b86bf0a5488a006cd42c38a0a7e5cf4672570575ec8b224b9, 0x12bcb8c, 0x74a9a5769e40b725b4ef938110a062f23b631c56f4f2f388d6f0853),
  (0x9329e8dab4b55ffe27cb381af1e7ec539960491a52d4d2b24b0173330bbf41f5b72ed610eb4628823bb3fd61edb085a07aadc2e7, 0x62e076bc937322bbbf4fb8dd935758fa5d417c9734c7d6fc04f4458598c3d6de5d4cfd4036c69c02ecb8af2d612416d0282a7559, 0x6e11233d0, 0x3d47ff08a923c6c998d128cc42d09b6cac5b2a79982963d705107),
  (0xd7bbe17d3f380c10f95c8bf6f339549cf1418eee5e5a6c37079ece9af2775eb56576546e621ce0b7275a723cdcf4ea3, 0x122adea5db6c8b0817d0d9a6df7f3663577b8a7722ca0200ef2159190b28b8b98491ca7968891de650a2bd07c1f53733, 0x5c95694, 0x1342cf67d5dd5867d1980bcf548e57c547db03fa6b515b503),
  (0x3d665164d70e3214dacf077d02da30c88e4f4a521fe173a6e588264f13e4d28fbdd6d8b09fafb4389f8623ae5, 0xb593f06ac11dcb3ad20028523863aa79c2946a6bfc35c0f9e7c18ae8c1e6c590e69835a3f4cd2e619a7b8633, 909, 0xaff0b5051dfaeb629f757640dad7e4f90c605038179de),
  (0x1617e1a9a9ae64bd643e3d295064b8c31704fc36521e08551219dc6b7b70da01be263b5e77bd0982a04293f, 0x11a02ada4571eb0b3c90ff29cf76926928d78855c494a4c9470a68b6865868ba24dd56dd04ae8dc6c25cf36, 4119, 0x24e75de9e3a05ad5478193b8fcc03c7150f7b2922be4),
  (0x9a86c5d3a9eb9ef821520f5498f682940db2f60047db62abad57ac4dac7a6393b084d8a36251ceced8d, 0x484d7e6b1dc91eefd25ee6815b3219b086e002723be7adda1e882096809498d4860dbc47d4e74d6b46a, 0xa68d3e54a, 0xf73b8181eb8203941e3ceabe78e5fe6ff9678ba239),
  (0xf5e09b5d7b868f840c50774001c5079aab670767ce9547fe89f763ea914c9b5e152732d4d0, 0xa82ea44ca1a2afbaacca510bbea05ada3ff95823f05314c8314141d82e8f278c63ea9f517d, 4916, 0x706b6ffe8137699617226e48a0b7e1a48b91af)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r409 : ∀ q ∈ F409, Nat.Prime q := by
    have c0 : Nat.Prime 35447 := by
      have b0 : Nat.Prime 0x8a77 := Ecpp.chain_prime
        [(9571, 23095, 54, 327)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 1046871190981073158010761424147857 := by
      have b0 : Nat.Prime 0x339d5f41051458c0e12476041591 := Ecpp.chain_prime
        [(0, 0x2efcc230cd8d428ad39cfb24b6ab, 0x70e03f147259, 0x1dc4884b1e26f9a),
  (0x58bac74e5aea0dc4, 0x67eae9c2e0087f9c, 0x2bb32489, 0x220315494),
  (0xcbe9c76e, 0x24f52f477, 21673, 361042),
  (310672, 326623, 57, 1918),
  (2853, 6163, 33, 218)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 449537931653876513386220300493629652637368172789591495458418391907812451252766061151744940558688457383885474570527193203330508071 := by
      have b1 : Nat.Prime 0x629d412c7f := Ecpp.chain_prime
        [(0x3b7c3315d2, 0x37d7ac14dd, 110656, 0x1ba2c1),
  (0x168df8, 603374, 256, 5507),
  (13461, 4528, 42, 125)] _ (by decide +kernel)
      have b0 : Nat.Prime 0xa605e0ff43f293ae8c2aa034e375f8b83ad21d8af5eda4b087f6f7c717dbd892dde4f1194a7a0f9ed82a1ab25465b958556b26be527 := Ecpp.seg_prime b1
        [(0xefda5b161b7bf631596aa8043b2b77353f19503cf868ae239a68ee9aeed2e86fa0935996ea4d05a0d3092f88a637bb42371832e9df, 0x9238907620630e7507ffa6b7e5da943d8dc5641efe29329cd7f7d885481eac8f580321bffa21c46fab272a7a0043e16bb2e3b35c3c3, 0x7137a61, 0x8d4c3b9e5b247c23a4901bc92797e784338c2ddefc5531bda18a74),
  (0x16bcf2d6b047df9f3f76a853011c0ab33e9644c2ed921bbd71b6637b61958fcea52b829f3727f1f0598169bfe384a713058be, 0x2ee889e061c8cdcffe28f7824a6ceba5a747881f0e02c3b4d982e05979deb56c3f73df36cc649a70e6ae4ef7d855cd82920b, 0x5748e04246, 0x1954ea09d14756993cfdf659c2931dffc125349be3cf1977c6b),
  (0, 0x3cf2967f12b1c51d283164361b7f8cf781011092cb179f5f515247644e1fd8e9e08db797e3a4a3f69df624b4596, 108667, 0x56241c70059cf9e150ae9b718faad3e44c44e5ddbcaf9c),
  (0, 0x4d6237cde74d4d27bf6d60802922b4343adeb20b71e920126b7d8a804b21cf5399721ec84187a039e2ebd2, 0x3171f6df0aa7, 0x6d2671239b3aa280ed94e0a0f082161e8e73cd089d58),
  (0, 0x83b6033c5c821ac82895b2a4f90dea9fd1edc7c08927299da054f49e146bf0cb5901a79c749, 0xc105076f14, 0xf40feda498debc564b8dc755fef450a1ba533b),
  (0, 0xf5889fa5d1aaea0072ce69ad21b5b87a7b7dcf8a4bc539d6f4167660896ed230f, 513856, 0x17504ab568c6f2f3f6c5c7a308672e7377),
  (0, 0xcafed4952989ce3c8a455c40ee29548282123d5343203c9ce6aba396d684, 3, 0x4ca0b64213aa213c94914858c1683aa),
  (0, 0x91086ce0cec00ddb42135bdcc4c97872bd5d5b0f4c72334f21b0ea8027e2, 18372, 0x33c03f517755e17703c9d63ccd38379),
  (0, 0x136eb6156cf0c32ccc1ab37640ef9eb67f2f8eca2e93ce1ee7a863467, 520657, 0x48da0ed7e33a6fee0439b4754eda6),
  (0x43293ac27163feef04e8a3289aef4f157f5bb67049c5e28cfaef, 0x385d28b2795509f0579248159a3ae01e87c5c2dcf731bf859dfb, 0x3fe2fe983, 0xf8bd64868fb0e2c2b3f1f381e0),
  (0x4a9fb35773e297f04a8bc55c625a4f9eb8148602430, 0x1e261f534265c054153a201b85da627d8713d13c462, 0xd503c9b2, 0xc762e553e4840cf2f3961d),
  (0xff4384691be3d8919db10cb7aaf356a4e73, 0x41225113394a059a296dda19e6f96fe5b75, 0x1d60014, 0x19fb8863bce98320b2b),
  (0, 0xb049379ab506008e641d1c7d46721, 0x4e0fd959ace3, 0x32f1c9c25cf9936),
  (0x25609b4ae872c5f6d2, 0x261ea50b98a2f2cb3c, 0x79797bb4, 0xc064e9073)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r419 : ∀ q ∈ F419, Nat.Prime q := by
    have c0 : Nat.Prime 1986323 := by
      have b0 : Nat.Prime 0x1e4f13 := Ecpp.chain_prime
        [(405739, 141389, 297, 4406),
  (528, 990, 17, 316)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 7107593640109421533 := by
      have b0 : Nat.Prime 0x62a33ec20e8c33dd := Ecpp.chain_prime
        [(0xff0fe5ecd402ba6, 0x1e4974f1ca4c6121, 0x2a8db854, 0x23960453f),
  (0x19e267df1, 0x1afddcdd8, 41266, 231119),
  (130323, 99893, 222, 1085),
  (563, 783, 11, 152)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 6674582810019315719043672155983 := by
      have b0 : Nat.Prime 0x543ebd7f50de0424484f93a74f := Ecpp.chain_prime
        [(0, 0xeb20b21549f0af7110c27f13c, 0x77bd4813b89c, 0x122526db00457d),
  (0x7480932958f002, 0xaf7bc96b26633e, 0x494b1e6, 0x280deeb9),
  (0x1787d009, 0x11d14095, 6311, 72140),
  (1850, 78427, 140, 517)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 74174821983669077907159555535703215990801470918001592876440267376741333104604803254418683704065562174471064289837 := by
      have b0 : Nat.Prime 0x7b5f57606521b263a9e5043e9ce0f4559f02b7ebb460f61f6a4adede6f1b3085af6093a8bad8bd85d9646e84f8822d := Ecpp.chain_prime
        [(0x4be50a886735ec7822ccd891f42da13ea3a86f445c387445fc4a90c188ce403a8a4ca32bcb13ae4803592136b11c1a, 0x4467c738537dc96daea445fa6e25b642741575c7a7a036abbeda61eae93f7552c08c8cb3ef34837902e7d1eff84451, 0x91e89090, 0xcb966b321c6aa14a07de405079f7f3493cecc16f3621b83),
  (0x1fb5fc8da90f83deab27c07c3fb6e08fa7922053530e1327441dfcd48a11a668920f6a63478faa829cc348, 0x5ace1fe35577fe8a5c70da07ff363ce40f63cbab06c23a73590681da002072d62f58d2db7eef1df0ddcceb, 0x4a94d07, 0x105b7f80dee3c55f3b0e028619e87509d28ed79fbeba),
  (0x155deb2ed726bcaab5226f51e91ebb764f396ab71a364f15a6baf2e39753aa4ad8bb381c39ec92e0, 0x229ee8b58ede3c5af57b6ba99b1195967f5754ef0f888c937b55cd81dd26f977e1bcf4f18699938f, 0x15b26925, 0xdfd1556bff15c67aa89a6100295e4aa99eae0dae),
  (0x1d6b2bf882cb4710f13d9e3070e1de21566748cc606104e7a5882932b33b063e538f84093, 0x19086ab667703d18f39629a98c751076c905ddd49d53c4509a89aed6493b0867205e334d7, 0x14f98fea5e2, 0x623d059da3e5ab940580c8868e58c4362f7bd),
  (0x7f31c4f35b5747675e4184de8dfe615c4b1f292c08c9fd54ce9d623c3f236b, 0x144ec55f8d518206399a05d53f25e62338e697c61c965682f45d99596c3e68c, 74, 0x657189bd02076673cc48537573ee39f1),
  (0x2d36827722f00d18721fcede8ac6bc3dc714156204bffedee34c9a12e74e0, 0x2d85fe7e15959fbfda61eb9db771f77c2c16db2b014f3af12e8badc6cccd7, 0x1c90c9ba3a80, 0xca6dcd2296f59021bd7851b5bd264af),
  (0x122cc052cf0d4637d378e35d305be8c1faa31123ba8b5acc97, 0x18f2499f59eea291ab285b1f78507e27730bca7446a908c08b, 0x12124a, 0x1e36586a21f53ad47b51eacbd9),
  (0, 0x2af68246b81c55195af9ae79e5205d20a54b2a94d6409, 0x61840f3, 0x20221c4ba48e6dde669c88a),
  (0, 0x5598f3e308540dd73e0c4e4a9568ffc35c3f27, 38101, 0x358ca069ca5dfa2e6e0a),
  (0, 0x16db57229a7831e87eca1bf44b55bbd5d, 9079, 0x69978546cb1fa5806),
  (0, 0x18906a6d143204941620032f5aaee68, 292, 0x5777c3846e7f3a11),
  (0, 0x36495b45ee63b617faf50008f29ec, 0x2ccbf9c, 0x58309a406fff131),
  (0, 0xd7e55472918eef8772b6fe, 252, 0x153b323847c7),
  (0, 0xb3be16d29ccf4d8aff3f, 0x4ce0de24, 0x6022e84e9eb),
  (0x447d331d9101f, 0x323a1ee3211ca, 0x2f12b6, 0x56f3f49),
  (0x1fee067d, 0x1798ac7e, 4913, 89526),
  (97417, 91553, 116, 943)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r421 : ∀ q ∈ F421, Nat.Prime q := by
    have c0 : Nat.Prime 761 := by
      have b0 : Nat.Prime 0x2f9 := Ecpp.chain_prime
        [] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 192699873029 := by
      have b0 : Nat.Prime 0x2cddceb705 := Ecpp.chain_prime
        [(0x23fb4994a4, 0xdc33995a7, 176760, 0x17f153),
  (354034, 433826, 363, 3278),
  (885, 1796, 18, 133)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 8881908402042853 := by
      have b0 : Nat.Prime 0x1f8e0c733b37e5 := Ecpp.chain_prime
        [(0x113b0ff7bc5159, 0x19fa5c9a2014dc, 0x163ef9e, 0x17af9751),
  (0xdc3bdff, 0x13d5601a, 2991, 60086),
  (14830, 104556, 168, 1571)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 2259242349721344148818617490542776302539397164343678508317491143121396974812346932740111478197969006172153932052372396145537655801328537745277 := by
      have b1 : Nat.Prime 0x219913471404b82370cb45167dc03dca559363af075df1974006fb := Ecpp.chain_prime
        [(0x1ce9d1eca4fd0f14fc336d869b1a40ff414caa9bf32a3c8cda7fad, 0x1c351c554100added8283944c58828fe6d8d52d5f7683964ca49bd, 0x1d900d32f71288e64af43, 0x1b6bb7a98c311524b67d64759efe),
  (0x41f990b17bbbdf6eb0d0892f2ceadda40, 0x9a9bd18986620c7914c443c47d0905740, 261832, 0x7ec149955cb9a9465),
  (0, 0x206ca1b6051739b5a2a793c1ebfa5, 0xbfc995, 0xbd2be134430388a),
  (0, 0x19f988d4c8e5eeab6387bef, 45909, 0x5a6c613ee002),
  (0, 0x238fda95bac7670436e, 0x34a5863, 0x24eaefef90),
  (0x1a339d84a4538, 0x117b19e86309c, 419098, 0x6e65ead),
  (0x3a7724fe, 0x1a841e77, 1560, 60405),
  (942442, 902834, 405, 3804),
  (1591, 431, 12, 219)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x2f6dd92123b0ef59e2e31ed28544bf071345e557532ce4aa5a3a9ae2d2157ba90e5405cbcc3e3c220e5a2a3ea6fdb89f544aff6eabce65d41cb77d := Ecpp.seg_prime b1
        [(0x1ef1cd4b97dff6dba828f32952b0feb06783dc3f4ea5eaecef0d7303f659f303f106510c09549a666a6400aff434dfb124d87397636dae25f94cd3, 0x2e45b44a5e298dfa55c7f3bc401199b8a1eae7d381a7fdf42ac69061d5e97d8a57f259fd7c4e68169fc72cd8840ed82c184d128ce0cd5fc1c80b99, 0x2fc9aab2b1a2, 0x18574e6b967b419d56fb4713c5433dc66351b3825352f034bcff95e7fd65),
  (0x1aba7ea59a33a41e5213b0b088335e6000e251f037c06cc55d49bb589246964bd018f6567a718dbec90e7bbeda013f0583b7d9cc63, 0x1e126866bc3067acc062fdb44034dc02fc74fbcab9a39d8f7f10ed62b510671e44e8e232d7cce7618fe9c6708810257e121b693ce4, 0x4462c08, 0x2e19606b39a359eaa3a8d71aeb814e416cd9acb641e6a47e017537),
  (0x2f373965da5f43500cc9ca05134e11e74e08c0993f22f959023c254b5b77f45a0818e60c6cb3a27272571df663f33979ba71, 0x17eb8687758cc34d1e8116039e6a781d6ae4bd50bc54d445b75e4792f323c2c00aa1abff3e81aba6de256cf458278cd47a12, 0x111b1b2ea2, 0x1344869c7e7e008e576019fa5cc9bc4f878b71166e223e5dc9b),
  (0x30a1d2560108e823fc97abb2c7c24cd80922697d568075b54229bd2bfe4c803202924ee56b335b5686ba067581e, 0x2c87bd597ec1d517b7e8b748fcf33a48a644dec28ef75146ad42aa354caf09e6e7786d6baeee8027a54a9cd91b0, 0x158cf2fe4, 0x2d316ae9ac3646d235d32d331c1dbbfe1cd14cd1509c91),
  (0x2638c15084f5a3d5bb75addcce75638b8cf00a689252727bd15d083d09d9f99490b16daa24b6a0d0ffa, 0x177920a6fcbd8d226a13d9e3882b2554f95a04001b66bf8e37e77cd4eb1f7696f176b94db8cb2870ef0, 0xf7f7978393, 0x42a7cccd4f50d3a9b7ebcafd3615649bc023fee8c0),
  (0x21a010972d212b4856da223fc6c190b86e64c447444c2df9b22532136697c9e09eb572ca3, 0x207c3928d178396d313c87533d40814fd7110fbe4bf0441d9d25f29df03bd7114d4b6f8cd, 86812, 0xbc7e3515da7c587ec8de0963097963a2aff7),
  (0x8f3cd817fa700276ba47580a727577fbabfa6078c222f461d60c97a4a2244998d9ea, 0x602c36da6290a4d627182ed7bb1a3409afbb68579e8f0b17f5f8da5ff5e7b1e2b233, 49, 0x28898f6e28bf41258fd1801af31ed6b3eb0),
  (0x5cf7626016c9b1da4760d77135e0d5448f4c1b140b606a530c0fdd4c25c6a6feedf, 0x73d56662bf907d56bfb6fa2d031c7a248511b0e6ef00648e45935b89e250122fc60, 17, 0x4a5efeb2a6477055db036df474d8c62d88),
  (0x8d8afb7cc9ec857ae6cdb70946927f4a6a3b7d5265a3331d75d5ba274678848499, 0x9942668b8802cd0e8adb029df36088a64fa78b00791a40a9a8d763a3dad9bd3ce5, 0xd5f3d207, 0x375023526b5232117f416c5bf622805834),
  (0x8bafaf20b42a3b5d55c77ae33aff3631b82b301a70c884c665063c95a1, 0xa0856a6b850683f9a13c83555d86d4712dbd25f831634c10c343f2729a, 170, 0x20cee1b3212ec8c1ad47f89502e46d),
  (0, 0xc8d98199d31c5b9fe1b5f2ead52e94f8698d2feaa178ed3be1e86997, 2172, 0x59baff15a07ba1185c7493f56fd93)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r431 : ∀ q ∈ F431, Nat.Prime q := by
    have c0 : Nat.Prime 234277373353 := by
      have b0 : Nat.Prime 0x368c0505a9 := Ecpp.chain_prime
        [(0xcd1524062, 0x23fdb978a2, 159266, 298105),
  (0x148194, 558307, 359, 4660),
  (1220, 3570, 27, 234)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 178545722262071151482152751 := by
      have b0 : Nat.Prime 0x93b086ff8bc679dea0a72f := Ecpp.chain_prime
        [(0x91dcd608508841780e7f36, 0x37ad4a948ccb16889129f5, 1875, 0x7fe7f599c12),
  (0, 0xa872ef272c533ef5b1e, 0x1d29f048c, 0x818cdcdcc9),
  (0x47dfd1af96b, 0x9edbf602fdd, 0xf7794, 0xc51af9),
  (0x88bff8, 0x806646, 1524, 6813),
  (4616, 5709, 42, 405)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 30320242477182881160219656310285535731534381181867287878774554146791285225224264504676036310867177626461684528569153704333003862145376263 := by
      have b1 : Nat.Prime 0x19c3d632474bcd660fe99ef3536f6c5f4919e0642626762e4095b := Ecpp.chain_prime
        [(0, 0x15a4717e72872d8b71c750dffefc79da9291a4561249c684fe55d, 0x101149c, 0x4e75c0f63f14ce9a4e5d0acaa59),
  (0, 0x112c6a4904f6c1b2100d681bfb2d3d13f323bb0786ec87c, 3, 0x192657d16a7aa72b464f9af4),
  (0x6e9a35c9f57d927c59f0f6f3b827c620470d86d7996fdf, 0x851a69292012e92fac686284fb2ff4e33c33a68957c7d6, 0x71bf00592, 0x2a76e11c209c1efa705f23c5),
  (0, 0x12fde50e06780c3bf5ee609401b73eb6ba4226, 156, 0x13f8f0b419fe2f4a07f7),
  (0xdbd6c860c2f0bb8b7a5b6f071dfd19cf371, 0x1d67402888980e1d025db44c5af751c4bc3f, 10, 0x14d7e2a2351ca7c0399),
  (0, 0x32658823735eb3dfc2d6baca3f7bf72b65d, 0x833a95e8d0, 0x177c586521677dbc9b),
  (0, 0x1e564114db8e84767dbd338d8, 80281, 0xcf5416bd4088e),
  (0, 0x39b3e05dc3b6a9d40595f, 0xd4519b4c35, 0xb7b848dfefa),
  (0x1c9177275b6, 0x5097f91933d, 742268, 0x6f84b9),
  (0x3f7845, 0x35768c, 576, 13887),
  (13384, 15568, 24, 321)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x29b7192031dc811af13bfa1ac336a3e3a0f143301ebd9730a9e4149f76c0c9019da23959a9fa25393e44a504b9104f739a7c05a2dc49a22007 := Ecpp.seg_prime b1
        [(0x29b00e0cc03cfc366914e671a1e1a7149c763b9ae884061c55f33fd1b55fae4b53ee131965bf1a03a35732471d9ce1684e5b28c8e1ab98ea02, 0x275b572c15bc9de002e3066965a3e57d28e2e53a2e966e8e893799ab588eb7041d154c93f4cb842b746b5139af6178fc79aa7dabe767d23eef, 449819, 0x11029afbd79431a0f618c874e4a6c21cf2b3dc33f902aafff5c1d22dd4),
  (0x189d91b1ccce1d028f4cdd2e60b94161adb57c51ab705a7d56e1e49ae53e8a43a43b27434e195e5fc4c6f1d8235f0114abb9ac8947bb7, 0x1ed371d93f4a62973f2afb03215394cfd3e6a2d610b5615d50ad9711a80d050076bef2a4c67532dea39f867da05110669bf9817944128, 3619, 0xb889c7e5c0c48a67757cd7d36b7752fb94969e5f9353227455e2dd6),
  (0x495428affeac08afc402f133b0e9532bc834b56e71fdf2736648f3cab84daff38593902f87cc220706acb49895a99ffa19ff91ae16, 0x64adc7d5908bf8cb7dc6fe981572f49e91e45e9607e4057d44e8b7e29e4d8f09c24e824a7db1a808d73cec32def695391e07dd82b9, 0x50dd898ea, 0xcb1cf718f520d767e243eb129183309bdd8d159d438be4ce6779d),
  (0xb71b67c0579dceb0e1b31676e2e32c278aba8ed2fecdf326b6a5ccbd6b42c6a41b5759d1274aa1560a1b259d024c3eb02, 0x1222bfeb8e7852e0777a8f6401ca878d257a7499a515381cc87d207e90d8e088661d149e7000dce2dc781d75320c174c19, 15075, 0x128660aab2ced0f0d6a3bc634e49166328b6b55d2a6c37dbf2),
  (0, 0x2f3148c539d9bc128933a2a727b744fae88ebfed6c47c8c88d8b85d054cdf7298f01a7d7979a952bbc3eca237edcf1, 64, 0x1d26e6fa862fc6273f249435883d037e9e0c42654db072a7),
  (0x11c97da34af65819c449fc31b6487f86dd09f111976e8f696d03b37a9c2d341aa2a63e55360a9ac05036428c25d43, 0xa66e87416975d3f7e2410d84b971e5c4d8cc57ae7fbb7a231479e0db62be3fffe1c8f99ea9074de052057c29b57b, 0x140558349a, 0x2cc965707a384e7865d5962ff67af38a2b766db59b05909),
  (0x1413b1a7cdc9d96fef6583ab62d503baf0ee24d4abab069a8266069341d887d98010c30401322df124e, 0x10428a0018bfd388218bbe6b8931232eb38a4e5abe5532129e4c0b515b183847e95a31bad2464a2b4120, 10914, 0x186b189a51208db173f6ceeef4c96ab344c1141536b),
  (0, 0x5607b013458e8290fd9e212164be16297e947342a8f5b4e773cd37aa0a10559f17597b2cccc2edcb, 868, 0xf96e10cc2af342cdc14c45304999d8594f836029),
  (0, 0xbc0efdaa7d4bc6ba4665cca3de08a9a8e2f96bd89e15a4e5bd590d487f51aba54dc6ee8646d6f, 0x1f99aac, 0x1714644d22c41db604cd44d8ee027cdc8362f697),
  (0xf2948b23ed888bc8e730db83517b2cbf43b404a721ec18cd9c46a969a93bf5365157382, 0xda695df06744520616ffc850e37c592f0a0927aea5936c2f516c2c221317b6016c33943, 0xa8840864034445c4763, 0x8067b7e73e3b8f67de46cb394ac925034c8c)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r433 : ∀ q ∈ F433, Nat.Prime q := by
    have c0 : Nat.Prime 1447641166619113176017 := by
      have b0 : Nat.Prime 0x4e7a0e931bc4503bd1 := Ecpp.chain_prime
        [(0x32c8d4d6cb1780ce21, 0x2f88b7f2735c2fda87, 0x1df45d4a, 0x3158bb36d9),
  (0x27ee441f0e4, 0x1e9ccd55ebe, 595652, 0x1d5723),
  (0x2a327b, 0x346e29, 482, 10037),
  (7693, 2220, 36, 191)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 129264659095401435055266029834790541947246421 := by
      have b0 : Nat.Prime 0x5cbe2b0fa48bdf82144b2f431f8e68a331755 := Ecpp.chain_prime
        [(0, 0x4e68c6ba3922db304ed8d3b18d3d3887f46d, 513324, 0xcc8abd9aaa8b3f90c87),
  (0, 0x242f9bce16280ff9844a3b13f0671c9c, 0x1192e361d069bb3c, 0x35772475987019017),
  (0, 0x4227667768e641fd6, 0x3d86fad1, 0x17aae97f0),
  (0x2de8baa5d, 0xcf15ecff1, 6457, 0x19416a),
  (562447, 0x146a083, 2464, 13013),
  (1086, 8779, 20, 129)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 45898718716440636206866279639797919472732283044407787227 := by
      have b0 : Nat.Prime 0x1df3479c27a666b827b2965c08348777a94e2f076b7bedb := Ecpp.chain_prime
        [(0, 0x51b837d6b0b0e492ed0f2daf44af65ebfd34a96d584e7d, 38349, 0x2fd2dddbaefa164cf77c9ffc),
  (0, 0x17a0aa1532946efb90e4370bd2e27bb1054777c88a2, 0x67a83ec0e4, 0x69261cbee56a03c48f1959),
  (0x54aff464e97a89e785894f8d6715f7fc1, 0x3336562551fe09588f4f4c5325f611360, 0x127974bc08, 0xd9ee779b977446e4d),
  (0, 0x6935c1ae6c43f87a6086f862, 47341, 0x2a5c482349dce),
  (0, 0x112cb751b9333a3b2e41, 0x412ec58c, 0x1ec937cb641),
  (0x7f90be5b7011, 0x114c44367e1f1, 370035, 0x5d19eb4),
  (0x1fa35680, 0x1843d390, 18844, 83825),
  (36756, 83387, 60, 1193),
  (404, 868, 8, 137)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 63938003365896934592276553936189944723957123752924390471 := by
      have b0 : Nat.Prime 0x29b8b3d31140b22de9464bb310e942998d3f5ee7d91a447 := Ecpp.chain_prime
        [(0x21a254f4bad66cce5c4ec759a8a0f3529d007b102823d0b, 0x25a4bb6541dc206dabbf6a18df57701968c13151ed90ef5, 9, 0x6109eec44c3f49e73fcc535c),
  (0, 0x10be564ac46aa3b3f6fd82d8d2dadb4e25d2fecacca230, 3, 0x2dd91cd20d7073359feb3de8),
  (0x189f971c50fb966066d597025476cef0258afd40fef8c1, 0x12d4d5ae45aa08b5210f2e2055cf09e272b502cd04b16e, 18, 0x9134549c3a2a90d8b02c071),
  (0x13cd011f123de0433c4ddf03842a4149195c520bb3dde, 0xc7155995befbfc4d9c8d01c017b473af84edfda81e3b, 307517, 0x433e96fc9d860d387d64cf8),
  (0, 0x456a84c2c1abf82820b3b51d01f0548620aa12ae, 0x23adcf4d0, 0x2e2f02bc08a22ff2f09ab),
  (0, 0x31333cf742d1ed7b2f73f91a4c1900, 0x169a43351, 0x691341d582846704),
  (0, 0x15118de63e92d2c5a4fac52c, 0x17d9ba4e8764, 0x826194c45565),
  (0x54461f9345a5, 0x96c439085a11, 0x7d7d25, 0x1fefa86),
  (0xe29e1e, 0x17be877, 973, 13508),
  (20599, 9844, 92, 299)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r439 : ∀ q ∈ F439, Nat.Prime q := by
    have c0 : Nat.Prime 33073 := by
      have b0 : Nat.Prime 0x8131 := Ecpp.chain_prime
        [(21243, 7452, 58, 557)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 7289391760269168888460515204115812418349564840835587191438049948801412287143180743907694350015536573870027747114188218549264475403377023671539868666179731862103524028415022573 := by
      have b2 : Nat.Prime 0x224754598ef7b2e65da059d1488dd4956ca8ca8805a14dd18d := Ecpp.chain_prime
        [(0x1e21a85745de775f6be17cac590d28104bbb16102cc95c335d, 0x204b454b50d68485e02f8eeaeb3aac1cfce1982e35793baf18, 8294, 0xb7e14bff92c14da35af7e3679),
  (0x6741325385b3f4da7eb3eac5013e53a905349527a78194, 0x20762492838a9bfbb8bf6721923f8564a36186ef8b610f, 0x1f04ea6ebd7a, 0x5529725772446adb77f3b821),
  (0x7a81553282d156626be6f8a99294cdd679f, 0x14c28f4ee0ab3905d4acb686b2f4cca346c, 0x3f97448, 0xd7b3edfb95cac6e58b),
  (0, 0xdc5e6373932857fce1fee8902459, 0x144219ff, 0x1e24787b15d2354),
  (0, 0x185b71a1f521954f0b843b, 0x6139d5b, 0x18ea0270f096),
  (0x1191033db0a63a, 0x47fd9c1b3e9369, 0x1e0c9bd, 0x7a275006),
  (0x23f53cf8a, 0x17654fac8, 8427, 270618),
  (782225, 0x11f0b8, 528, 3419),
  (843, 283, 23, 150)] _ (by decide +kernel)
      have b1 : Nat.Prime 0x167217371351fbcc445ec679ea176b0a4ad9e9682d9e10b0fac39500630c42fe029b2dab3a98e79ce7c7f8dd6c96f68b026fba8d866339f := Ecpp.seg_prime b2
        [(0x34e4dd481f1c4fba1373e99df135dea88e6fcbdc8f7bfc95c0bbf2c7a30c011354cdf84ef9e95e3ecb54a6af6eadde0f1eec35c9511dfc, 0xb4c3989e5ad1f4f81703cedae0f39ed0a49ab56d0ef8765846708a9a47696cb2c822e53d9e462b46f0e645144b65afb3c7d7d166bf6de, 0x8ae1cb11e, 0x4ab92f171eb8dcd360aad05add78aa946c0d1f4a8fcb208d5211ef5b),
  (0x16942b7a6a072b4afac0fc4f42f862fecfd1afc8b17f2b80554f58505c3514011adc8a1e2a4a3493f1d86dfb1331164cd4724, 0x1bbe70728be239c3a7b7852bba0af31fa7de7fc4e6412a6239c042752abb343b4fcadf244822d5d61101f7f162881f49efea91, 108, 0x57ed1a302d150e02473337c3e4c78bd9ea400035e5be63c5839),
  (0x373ccfbc20bd41bb663a22a60fc618d872973540d09765a196a98f13a501c6424733f1cbd04817154edfb5e332e815e738e9, 0x4b5e829d7a1e5478b1b57e43279e7680ef1db379fadb393e262e4eab5b7e779ab4459c632492ef432b81c997ba90f58dcf26, 53552, 0xd3262fd0b00a96036d227599f9c98e7e1906b24243e9dfd36f),
  (0x73e68f15ef2a5e3ddee172203b12949e074f856278a59be1083ca7de08a4b79aca886a29ec48882cda2007f3c404a9a8, 0x104b978632f34393941c14783eaa7660ade5263a4a37f3019b6da862b8229e01a700fea697ebf0b742488eb760e17157, 0x1a1a07e5, 0x1753a4009a59a1ecb75a6fc644b41857aa5cb408f7851e880),
  (0, 0xee179373563f269da8de10aec8025068bd1661df46e1abe0c2514ef5c58234398ea381b02a71b0190cd34680, 0xa436178c, 0xc39f3156f23cbddc837d71d5842de791db9a9186d9157),
  (0x1b9218f719af23e08fff931646eac1049f6d33e1d646c847a4c0e7812ab1091935f9c8f02463d6cf1, 0x6bb791a68c1e7c8a19efd8d2cda251579b52d12f7650c4df64191cdb761a5eac21c3356b06d020f81, 0xb52642, 0x81a36ea50042b13c367038f8d5e5294ba7b9ce1e5),
  (0x81ce9842a713ec01291b2d7f54f76a9e2048f5beb78c39ab7e3db00fe2679ecf65af06ed5c9, 0x6c51145f9533f1c9b4f104c129f7359994c8f0899025e638709547ba4522d731c0ffd756484, 4496, 0x1a6750b36dc4c87c96e831fa94b8705410eda7),
  (0x41a0158edc5ba9653764c7e09b8e4730a9b7920300b3aad1c81f65aa9a9527c403c66d57, 0x80364d053949aa909407ce3cddfff6536400483dce32f6c5df2c24483dcdab7214ef4ca0, 0x4bdcba, 0x95f11d7941c0b87d707b51bea36dd69cd309),
  (0x1423a39eaee8fe7f3b15b264654c64d55f70794bd4f5517632e6a108e6a43810fc6, 0x118a0d747d72ab553403bf8b90949df1b990d6e9dd09377440014efb3249bdc2e39, 0x8d4319b1500, 0x26f5d24818060f8273d52b350814d18d1f),
  (0, 0x18a050e663a2e636273f742e1e4e53f26d208b75aabfa0539e6478fe, 525, 0x1352d30bbf00dd09a10242ec81a02),
  (0x2164d69ac9a0835c13342045915829080e4dac0418a4dcc24f30, 0x1a4bb72458fd20762363fedcc98566b4e1b7f4b4e1f1e547e645cf, 52616, 0x17467df8bff40e87d1f42b0bcccd)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x1d78e795ad35737ba42f78ce8e45de2247be83bc5daebd91a7f7535306d93d3fd8f8c909fc3530310896072d1447175762ed39b5d09f439022a69e4080251dfd536160c8d8a3fd15ed := Ecpp.seg_prime b1
        [(0x3c2c83bb977ad6aea7a53428ac6ebc150ca34fb99c44b776d871b2db3ce2f221ffdd4644fd630a8829dedb0f50e38011c3152092e3eb430ff68ec84e4103318252561bc73603abbc1, 0xb7970bf52b462680df7b05f2ecdf6525ed24e72bfd9f1ad930af6cca9a7e3e74eae41089b09195c84f565fce5bc60affa488af439114961b8a8b32feaf84dd85f851a78894ee43206, 529, 0xf1bbd731afdfb425f579888f2ba08fa3280174e509b729b901688784a154a352adb5c914e),
  (0, 0x94170370ee65f03f1ef7f0e750e7a087f5eeabd483e807f76f7d120e75a3d5baaf60a6d4f00ff99fd37977fb38c32673566182768c51bf19e523f522aede2d470ba9ddd6db51595, 9, 0xf576afc24ed8306face5588a5d22c0d0abcd52388574aa25c465b2d74f81c3333058991a),
  (0, 0xff48361474c663501a298fbb7c3872ed6aa4222ea1b1f2e23b868f4b6453c22432af522dc95ac62231419f80e64b2e3314946c249ccb492ce781ea4481b5d21cfa730c32d316e2, 0x257cdff, 0x67278feb6f9d657a8ef71d837460eaf0394470bd81d18e0c96cc90f26fd5ebbbbac8330a),
  (0x5445d4b6b683e4a6ec1b6bcbb27dc1fcbf8733c1c66ea6923ab436cd364c952452166ceaef62937f4d707e0a77a039c55ea45ae36420a5b812639d5c53535f8519dd985c, 0x45c5258fe338e4c25a79523682658d8a8014b8e973ce3b7dce30cff19dffa65f98e3d85ff6170fdd41adee16979761a26a42c431b1331992ebffa3f1a5b2b1156e56c51f, 0x67a26157b58, 0x1694c53512ca2a501cace99cf326da9fcdfba3c147093f0adb16562c5266aecc2a1cf),
  (0xe7bf8acfe9d594e6005fde6b8a4f703af428c0101eb2ab2259b8a05f8cd612d19b8d5dec133064f313012e0fa79361e2cf4b7187a3250b85c86fc8dcc8611, 0x5642bb9cc09cd2c7217408190c920dfdddc36429a2321313362547373eda327813ed3cc07a97bf696769e3acc5d47689cdb207dbe8f236777f6b2171b1254, 365, 0x186aa19afbcb426be1c89483150c4f63bde14d1a985be5fcad242d15a6cec380),
  (0x34e481af30f5e1ddc4e8671bf5458feb83e796a0d00323651e156c9e5605261f03e1d4ba579b48da6a9dea4084c5fc66fa15d5fd3c7569185a836cd5b4c, 0x5efbc437e7bdcc700c53c6c03aa87c3d3b1553feb64bc6f8b9b20a63a6745c743245f929a0d16a7b22bde758ed50c5c2bda421447321179a0fe9b17744a, 0x879afc, 0x7cbdd6f6882a1597d74c22392f2c27d9a1364ac1a2bf8263f479b1ba6f49cd),
  (0x22dfd0111c96a50d091c7d9bf43093fb13652a854698f917b118637dbcfa74a1b26d78cb0e5aa82f1523a27531cb71d09536a1b947cb605ef2017d, 0xa0ec8f8cfe22148acd23881a9a959a67b3ae518510ef7cf847edab762ea3ba4b7460f7a4c4eb2db0575f77f66a8cc539718e7c2b497e903d2a34b, 0x193b369c, 0x19b65799cd031b3d724baaa8f15373e8436f9069b33ea802ea9a130a1b0b)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_nil _⟩⟩
  have r443 : ∀ q ∈ F443, Nat.Prime q := by
    have c0 : Nat.Prime 16054891 := by
      have b0 : Nat.Prime 0xf4fa6b := Ecpp.chain_prime
        [(0x349332, 0xcc7646, 1398, 6535),
  (8555, 8387, 48, 341)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 655434840668053073728154994129346913485884418128724135229 := by
      have b0 : Nat.Prime 0x1abb0f1ca5a3f73e974b97ee4eb24759eeeace1246988d3d := Ecpp.chain_prime
        [(0x1103406ef4d53923e51438e58baf198fbea5d55077e3fd06, 0x830266b9320e9eee12aa389df1a7542cb0dfb92c84670ae, 0x6ead252, 0xb4fc56608477773b2e28b35d),
  (0, 0x55a5151df6a06e3df301204da602a1a8fc8fc77b, 0xa26c0f446971, 0x76cc08d643a331b853258),
  (0, 0x169ebfe7184cf3ca95b9d01e5c4cc, 18093, 0xa933e5807022a24),
  (0, 0x12556aa5c7842b208d9a094154, 742663, 0xd91ec8f9bda96),
  (0, 0x977c48ac1e3eaf712557, 0x694758e47, 0x6c9c883428a),
  (0x3a9072d37068, 0x239d8361f039, 95844, 0x177e8c3),
  (0x2ac644af, 0x2756b25b, 129, 65222),
  (0x2053e8, 0x1518fd, 870, 7015),
  (4766, 2279, 16, 371)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 10149197970859936619947614444175165532163068418397976021150814462475811442188105273986989821240845475338675041283963351 := by
      have b1 : Nat.Prime 0x2dc6634bf759761958f2ecaafb287df7c38fe2bc0a312a1769ad := Ecpp.chain_prime
        [(0x1d161f5628f883aabf7164be2f939d76068257809d0719e89db0, 0x218480d014e0cb94ce5baed8c17fc8e81d23f41bf20a6a8f4cc4, 66116, 0x1d6b6571edb53cb13d82ed0b287),
  (0x279896ec2794ed1f32f7d6c4d3469ad1e898c685ba06fae0, 0xe331bf2ee53705f30dc97fd6599afd5afb47a78e4342f82, 0x36313108, 0x13c957a77b980a052283c3f2b),
  (0, 0xbf46199b52bc318379f7b18f6daca20cf5e8c965, 0x14df637f0, 0x2392acd76d589f80517b3),
  (0, 0x183d4c33c4d1ea487983f375a152540c, 0xcb368c, 0x99d03ee42a5bdf8d),
  (0, 0xb6d2808ec82623bc7dcd2ffc7c, 0xa5e0b5059a9, 0x1d19858c7cb5b6),
  (0xfa115eb4cf78e67, 0xd03b3f69cc94068, 0x12b0b17, 0x8760dee4),
  (0x2025fb2a7, 0x4c2604563, 120232, 0x12b771),
  (550208, 137959, 324, 3543),
  (222, 470, 12, 195)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x10194ab78d2461d609f05a65b5f2f4c4cc9a94253499b4a8502b53b125c98eafadee60196f709fb3416793bbfc77eb179d7 := Ecpp.seg_prime b1
        [(0, 0x94698313d8dcdc79b24e7c405b7e3b5c1f268e31a845b60a988b4b2256577b2355409af176250727b9ae710fc5deaf104c, 0xd2d3fb43, 0x4d2bc360d0be95c66ae2c0825c36711c4af7ac5e0bf56c0be6),
  (0, 0xe1fd6c60dc198ccdbf1daf1ff24cf25fa379dcdbd249a256dbc78a5283ad92dccf4da75f49bf3223ba8ef8262c, 0x440ad5, 0x27ee1862969af5f57d07b68a7c2b44db255a7dad4030ac),
  (0, 0x32fa5b2767cf9586d0e31b610a855b7d1c21191a96c0ed39fea69f6192a6cf609a92ccaa40b0e5838887f, 37, 0x3c1606603431fac66cc2b3cbc6353f1598c35ebbc22),
  (0x5428359974c6c26a7c96e311cbd988f3b487cc699bfe7f1735753e615db78855745cdc1ace223cbe449, 0x1173b01582f10061f55b07c4b813786981d0367860b3be8f1ca01edc546dbd2cb325ffa1690acf69067a, 10, 0x1496b3ba0de48b218cae861555000ddf978c883fc35),
  (0x19f61b04fbefa0e5406baa845834dbaac79ccdda323a9fed06461cc51a2ff433165cf289d0c2a9d447, 0x250b2b5f3ad3f480dfe82600dd58a3f2b50eabd5581eab0a7a972c1c84f2392f9a74b3e78c9b02f3f43, 0x23d7fd507ed, 0x642974e0e34165c89941938cea1535a70e8f37dfa2),
  (0x962f622196afc15f07c489ee68805112ca675cf6d61af1d838a3296796203c8af3f65dbd, 0x13c791b733cc3c847be5b5e921d54e6a0c133236e5ae947cebda45643887c49a96a699781, 5, 0x55f04e6af4b0b0b92ae648cad7f9898934ae0),
  (0x37ecd86823bff4bad35fb882f7f9768e242caf8135a0409cbab7beba363d32857cece734, 0x31458977a5a61e9e86e942434c2d8295adaa0afe5d7ba15b5225d0e21ea6ed465f7707c1, 31844, 0x2af64edc0d624b2275a8fde74ec7645dd8f4d),
  (0x4dc11e9204cb3c3f35b9069cb734ca7def137fda9e997939cd44f3593fac37bab8e, 0x8b347193815d6ffdda2bcc60f061ab330a68074441ede17df44245fdb7be112883e, 0x1fd7eb1de, 0x824537078343f6a3828396630b49eb8dbf),
  (0x2f8e821e6b10c0fe46428222d95060f389c9e6ca31e8f27bd51f1c79b7c5, 0x457cafd35e1d870f4c752c5d6cfc45573efa7c1a28a9155c5dc7255202e6, 8, 0x257ce567878516359726737841b2e3b),
  (0x42f1de1a84f56fa11809ea5f20c91bfc2e4172c09841eb097e6541673ae, 0x840f0525b6b4775f31e0aa3a20bc1d446ab6f85cfc06cc41ee3b4c4f359, 298, 0x284181745a72067ce3e2cb1f252269),
  (0x5ef868d3b4c3c07f8dd3b4443bb1bc90ae5280056508b39d225d636c2, 0xacb46d76d989fd7b75bedb37cefd0fb290093ae495b319f1e3953d21, 52, 0x28d98962909c7ced875f801777617),
  (0x23ba2f6cf392acb26c6f6328fd98da7bbe6818be5115b44f1f21e3d7, 0x1978c407811f51c19501e396c4bdef0708429b8f5ad0d1834696da84, 56890, 0x1c0bf9c82ab7b0a9ba3f5ec4c3939)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r449 : ∀ q ∈ F449, Nat.Prime q := by
    have c0 : Nat.Prime 1594387 := by
      have b0 : Nat.Prime 0x185413 := Ecpp.chain_prime
        [(0x12b14f, 0x11e2b4, 429, 5160),
  (2991, 2774, 24, 33)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 6566983041745360901 := by
      have b0 : Nat.Prime 0x5b229c48793f1805 := Ecpp.chain_prime
        [(0x410b7c1df2c53042, 0x4c9be818a257c5a, 180, 0x1a70b20d7),
  (0x4ca62282fcb062, 0xce2c873a0199e, 0x1d16092, 0x27f3d4af),
  (0x12c6345c, 0x343d890a, 13378, 85697),
  (83062, 80318, 80, 1451),
  (980, 716, 12, 169)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 3849821945755297700069276502505219 := by
      have b0 : Nat.Prime 0xbdcf959b4f5947516dc89dfcb703 := Ecpp.chain_prime
        [(0, 0xb310bef5a0a56d88eabe7b0394b8, 0x151419, 0x2ceba64310cbd88),
  (0, 0x5cbdea6dcce5959297a4cdd, 0x1339081c5, 0xe006b46d02fe),
  (0x491ff9a232730fb, 0xc0af019207f776, 0x516a32d, 0x408a4e2e),
  (0x11e87f792, 0x1527c55f6, 28880, 217897),
  (83849, 169907, 150, 815),
  (1406, 220, 18, 91)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 1189637556684698747565091073363640408460918656192308353018449063606469878820247822075107345051121071049123570173392064935350653 := by
      have b0 : Nat.Prime 0x7079a140f8548c13706c9a0b60434f53bf5197aac47035013e300bd8cdbc5414e68679f69eaa553e509464b1fc076be6529dfd17d := Ecpp.chain_prime
        [(0x10cbe710cdc25f84b3dbb882e20357d5f060dabecaf677855de751a3e733f80b8c63d7898631447cc460fcda5796c198e8bdcdf50, 0x36bf85a61367651047ca2f3766dd8aa57168cc47fdd13a236834edd7685c5debfbe468c15212918e71205167785d8ff3c786ff503, 0x175af7170583e, 0xd14b76a36c399050c6e5f6052f74d7bf8a6e7b17605e9be582589),
  (0x2d0f4844d39a1d2c73a903b00bad1bcfabb20d9e6a242f597e0a38c781e508a0f42b785f32980ee7df7241a71235, 0x2dad8712081f49dbc725049152e37192d740ed6ecfdde70c606850b65c69cad2e1e71b110f9f53a30e48194531780, 90, 0x88ec29b73688850b227883ce31a80018613b2b01f413bcd),
  (0x7669a0d94bf1e86c2c212a9033ab8c4fdb3f8503123d0945209fb69b56450ebb9236737864b0909c65b19609a31, 0x90cbbc0eede4364f7ea25e07b6c7553ca02d4e1cb5d57838ffabdfe3bb179a8ae0a4ca1c364746e8a6a258dbc2, 0x9050a1caeed0576f25fba07a8, 0xa3d31c7e6cb6b84ac9dd8e9189939aa9b59b580098ec7f),
  (0x143e6328ba3ba5d2f63024f7a4e9da172c5572ceb93a9c5f701d75e4c251309aee6, 0xc7aff95552ca98c2339967face19c8227b7efd04fc90a9facef9444f990cb7cf63, 0x7d6fb77f3, 0x598a128b56cc23bd21249eb78f95339fa4),
  (0x10b4deef0cd7c237d65c1bfd105cecd7208a23f225389a75fa98d1fee6, 0x2006d1322a90778742e43b873e989d723a785df89a944c4851b1f50f13, 694, 0x264a6d9fa95a012dfa848db9dd267),
  (0xdd84d3049607db99d918b3548707b664b8f7616010118e15acb4f5d, 0xcd2424c9d1dc2a10a73c0e97fac7157e333d9dbbd751c98defa0156, 0x2fbbb2a266a, 0xef1eff3ed6678956c7dbb489fab9),
  (0x3105227b666735a985f7c1e4a90798aec9ccb01532c0e, 0x1ca88fc1ffcc11713f5c836c46b3b5f5bfe5c25073cc0, 0x30db62667adb489bcc, 0xa579755413114d6b5b9ae03),
  (0, 0x1851643eba51963cc9cbe3280cfc, 4900, 0xe3e58e88c4fae1),
  (0, 0x1102ad88d552a363484e5ab7, 0x85a9380eed, 0x1fbd857bcf27a),
  (0x2bcabe392649960, 0x1e7579ef41b242e, 0xc28ef8b, 0x67d98cf6),
  (0x28c42b3e, 0x2d65cac1, 9488, 148391),
  (62889, 42584, 36, 821),
  (2579, 502, 24, 145)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r457 : ∀ q ∈ F457, Nat.Prime q := by
    have c0 : Nat.Prime 4012079 := by
      have b0 : Nat.Prime 0x3d382f := Ecpp.chain_prime
        [(0x1c97f3, 0x3cfcb9, 789, 5660),
  (3862, 4834, 24, 233)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 90710124413 := by
      have b0 : Nat.Prime 0x151ebea77d := Ecpp.chain_prime
        [(0x13ad2d7e57, 0x80c1e16f2, 108322, 741861),
  (619889, 760846, 356, 1595),
  (424, 1197, 21, 150)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 563246585673404032021 := by
      have b0 : Nat.Prime 0x1e889dd9762edea415 := Ecpp.chain_prime
        [(0, 0xf49d598a9c0c00cac, 14611, 0x1786959256),
  (0x54313daa21d9f5, 0x47f89ba7b4109f, 0x1a92333, 0x11698c94),
  (0x3c711ce8, 0xea9a5e0, 18318, 148615),
  (28890, 10582, 129, 1214)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 106907295583372353557714965939488243579729276818777894363301507774932356298989831741469899437791985726558264539939244051152111553307701118142629210007 := by
      have b1 : Nat.Prime 0xdf49ae66fc8fb44ab61420a70efe2586e8d54b3353ade09c736b2e49f4d := Ecpp.chain_prime
        [(0x6fd605649a47c3b3f33b6c1362d2c0d45cfc9da4eac41ddfcb9a420adac, 0x9c2b36828e87f1d719862b7fd9e0fd7e2b71af85b717678a91acc1f5d5e, 54384, 0xe42959bc9e33ffc186e5e620fb89a3),
  (0xc7adc044ced41067a013522b5c7309fe1c31b644b20e1d449c928a7, 0x9c33e34d5db7604916c9dda4913f35cf428d813dd92dcf3ec0968bc, 0xf7e4e3d5a, 0x10e3c9e7bcf0105bde5b829229841),
  (0x46354222eb606612d4726b657c993d66ead7b5447fd696, 0xf224aa9bf843ff1e54d3137979465ac0098f6f2096f786, 5380, 0x575b3020b8585e312d7306e3),
  (0x161a9e8594bdadfaed313f3e151a623320f2b31186, 0x9a1a0703a4f2acdddde8fb81e09154a9a85964393b5, 0x132e94d0, 0x5038bb1fa3e7fd4b74ef9b),
  (0x85dd432a9c5f5c952bda0e55fdb7d71d5900, 0x486bcb394d5011e37e58acbbefe15c3a455a, 0x1bc3cd, 0x2e1850dff9d4be7e1c6),
  (0x47f5018056d8a4b74ad94dd9b319949, 0x37d8e4af3b96eb284d3477be4b2c5d4, 0x4f100182472, 0xcf99e3e5886c9871),
  (0, 0x9992327f430ef54b1bdb, 0x548503c, 0x24802e96ae7),
  (0x2504c9712ef1db, 0x39627432ba2c5b, 0x659f94, 0xceab883),
  (0x26070cfa, 0x65198e55, 5033, 57610),
  (351389, 270569, 360, 1005),
  (473, 60, 18, 171)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x85c5f75e0351db04be6ebc01ecf6c6410be7e4c396e35360d9a35343d7c4b7cefd8b31a9a7efdf0bde496ef4af9d1eca159e579d62fec392f2b1608ae797 := Ecpp.seg_prime b1
        [(0x32031ace2e5aa24f82bd076a3a940fc87de5fea28d616038c53361c8498e96c769c3a48b1d8bb01f4363c54e7bf31b277f9195e11e011a298e91c1ea2a51, 0x2e147e87acdfa82231ebf0c991133f83cec81db2b9445835f79f0ae9d40eb8d194e05c869f6890042529c49f12538e1c9250b0796eb384d470aaacf56d4d, 157677, 0x34dd3f7dd9b742b7e8bb5eb48cad024cb21c4e2d97e19b3bf2809ea0d06a556),
  (0x5a02b75260b221c728971d2370e10d551cfdf0089466e933532966cf71d2f4aaef3499d35cd002451145e1997465149a02b3d987b5f45da647dafc2, 0x36ab201fb56f64bf6009d036a63953f3bb2f92b4662d28a5ea55427b41d940b84105455a84a9b156cdb7dade8992bab8986496f030b121b72fd728b4, 0x2ffc092, 0x20421d68662bbf79375b1c3cf935537aefcb497d7567fd21b5926f454ba1),
  (0x36f8d7c5177c2472926f57621ba0eefa0d61f4e604182aed4a74253f11610898508187ca8b3ca31a898e3023e9cc1c4d0fcc45ea28d3e5320, 0xe375c7501fbf84e8f6522a7d75896b6602292c91bf25bdc3d3c2d1f32d600ce5d1b49cf91da93bc955200874670cff606836912684b9f4fc, 0x29146aeb15fc8dd, 0x15d29bd48eb234cdf2ef2d71690512ee3bee348f92ddee0550fa9f9776),
  (0x41fb9da957d53a2608442f8a3b438ed170393d0a39c0d78ca60b6feb3ad21dce1c60e83163e35814d7d6fb003b60c019cba, 0x50e88153240a481ba183639985e99087609670448475c76dd69cf9d820fbb9e8589d99735c2b18b37e2ac28a7691764261e, 0x1c9521f, 0x5ba4888730b96a25108527f9e24c9e232ec480def88b2db7fa),
  (0, 0x3152cc34c00fd5d018118efe198665937cdfc62260531b0b1592579a2b40f037698474184980629cc9ce3126089a6, 0x2c8e07, 0xb1175388c83797eabcdb3afd057c55adb24924d708d811e),
  (0x4c870259fd4652894f4ea70601ef80f2d3cc69c60f769e76c50ade5ed165c5f91a52b068955302ee1436f8f, 0x1040051a0beb5856ef9b713bfbedbbaf88fbf11702b6d3a3bd4e79a45a76544186fc630e45ec741002da1363, 0x1c3123544, 0x16f06e4bc41f433a65622de474e72489c5ac3d449a295),
  (0x89ae3709abb4a1f9a6d23e58798a1e5e3a0c21af5b3a7580a7b0d5091a10d678b5348f16cc0ef3b, 0x777d15b210f8b12c351442fcfc2cfa878571d7219eb4b6f412436115345175daf4c3b1e6f1561da, 0x1363782, 0xf0f75383265bca0c322a65af3c38039193997bf5),
  (0x4221f59eaf718d324386564ca308228a20496fe5691e4e89565464b3f7aff2235df3ec9f, 0x3e7350d15f34e4dbc57940d624a84eeed2eac65d208901be3543d305f925512c89d7d99b0, 875, 0xdec74516bb3d1ee51f59a1d42d74ae091132e),
  (0x12e7f151f339532b720259bb196c680880e0218ccfd5c7b56434e8db6fd6bbaca0491ce, 0x2142ae12c5f4e6bef8f89983dc912cf18688bf728e018a36330e70611c8b5506893e09, 0xde0fafe, 0x8a22a62aa400cce1a7febd4a21c62d1cec5),
  (0x1edd6feb3c7ffeb3baff9795a615f90890c4b3303f1894c1d068abbbc5af2c32, 0x227f71f615eb859e7167eda2a065b73ada7fdc04b447775159801ae3b7123541, 275664, 0xdad165dc2af7ad9f54dca6e71d43264b)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r461 : ∀ q ∈ F461, Nat.Prime q := by
    have c0 : Nat.Prime 23107891172756940484396791068944577893302431569651 := by
      have b0 : Nat.Prime 0xfcfa1ad607adf442e6b1a46272cdae33a4bc2d6f3 := Ecpp.chain_prime
        [(0, 0xb307ec53e6d7676d4ecbe30bc2dab2ddc93ce29c5, 0x46777b0c, 0xfdb0e82bd43219a3b1299),
  (0x1542c108dc7b3d4ce5ca6a6204e657c44b, 0x16bc4fe36060cf9bddc212a140ff36ee35, 0x2a6828fb4, 0x278499ac08187d6a3),
  (0, 0x10d8d8773adc261502f48a515d, 14052, 0x104ecd2a97f957),
  (0, 0x4e30f49100b81998a490dd, 0x4e55d62c, 0x328e97975bc5),
  (0x11b423e94086491, 0x2c810d97ace54, 0x2015c3, 0x55693756),
  (0x9765df8e8, 0x84eab6057, 95067, 531594),
  (37791, 277726, 268, 1385),
  (1672, 1592, 12, 207)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 77098682931426841505300786722746403361806923380574191 := by
      have b0 : Nat.Prime 0xce110f3fc8e76f077c0355f5d661d8b463e37c0c47ef := Ecpp.chain_prime
        [(0x6d00404dd5e2b0b6385ee29749c5411cb54af36b11eb, 0x4857a1efba2af17ef2837074e2917006f63da046f869, 0x33a32d, 0x3f6d5c400df95303a01790),
  (0, 0x36dd13e54fe67abe37a2a10ac5db2d37720198d, 0x5ee12665152743b7, 0x11e30aca8a619a51b9e),
  (0, 0x6291268f64fb1d6d9e9a61a, 0x477f01, 0x1f36247e40e4),
  (0, 0x144e8ba1abfce6e53c, 0x197b6e1d4, 0x8e9a25f69),
  (0x16cd82d441, 0x7d0584623, 144788, 0x13bad9),
  (420576, 444169, 153, 3514),
  (3920, 118, 11, 162)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 5670545015493947409048128570590300568420987574419794543227855765612508971630047212798309 := by
      have b0 : Nat.Prime 0xb66f219990e6e31523aab5282ecf48fd46cdbd888bb8667dfb9ec59666087a77b5f270165 := Ecpp.chain_prime
        [(0xad1c4a53f4a9b4fee6e2143e7f91aef6b86b3b6e34a01784a3789766e0a7953fbf00f69c9, 0x5f2d7b932b248ceb43be6a3cd4f9ce2bed9867b6cfde1ac2f88a3de4daeff8b6eb5809321, 0x79bb1e, 0x5fd405718c35ec54bcb43f4ffd1fbc922df19),
  (0, 0x13e34340fee35dfb02b6bacda87f074f7fc8b00580c930c2952668c12b9c096bf25f, 1297, 0x18ef8258ed23589813b4a86819633829344),
  (0x98f4de9b4d94c85cc390ab18fce445865ec51f91950bc29d68f1dcfc098b72ef, 0x74087378c65d34965edc31e16b3e8a60a7bf93397a480650d9ad74f172c1b461, 8100, 0xb10363843e0792dd0b54c8c640ddb627f),
  (0, 0x113e4f95efa52f23539416f6637e28064165fed4ebc3ebb19cb8d1196c66ff, 0x13d5ce116b1c670af0, 0x1bb66b0e3284c7caa2b1932baa3f9c87),
  (0, 0x13b3b1269c3ee5d1b757e52022894c3c6ebf9c96f9b6e, 607828, 0x22f1adc597c002e5f0480bd),
  (0, 0x2eaed32998eec6e4efa6a4363090bd2ab0452adf, 29763, 0xe4808310268e48d7ce30),
  (0, 0x38ed6d8cb594db7fc3c65492c8c02bc14d21, 27, 0xbf7925d573ee14e858),
  (0x3500b44badf4d2d58a482287b373fec066, 0x25cb1d16339798c7c3bfdf790279ae77856, 0x12063f64258, 0x8cc3781ea80d317ea1),
  (0x145e2c52f9aa31f4cb8517317, 0x2db216776cdd8cff85e6dd134, 0x4914214, 0x376fac239920f),
  (0, 0x5035b2f6a200f8c4d1, 260464, 0x2573a17cf3),
  (0x2e246f05c91809, 0x30221ea63ed98a, 0x18fbce9, 0x15cea2e0),
  (0x17315ca9, 0x16703d2a, 7568, 63661),
  (31960, 27568, 123, 1400)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r463 : ∀ q ∈ F463, Nat.Prime q := by
    have c0 : Nat.Prime 631 := by
      have b0 : Nat.Prime 0x277 := Ecpp.chain_prime
        [] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 647 := by
      have b0 : Nat.Prime 0x287 := Ecpp.chain_prime
        [] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 31536908305027 := by
      have b0 : Nat.Prime 0x1caec2378283 := Ecpp.chain_prime
        [(0x162c1f145cbd, 0x4c67464a957, 219360, 0x12f599d),
  (0x307db5a, 0xa7aa0f, 4252, 29309),
  (31907, 33359, 46, 419)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 434131516805761 := by
      have b0 : Nat.Prime 0x18ad71ed85281 := Ecpp.chain_prime
        [(0x14909406ca8d9, 0x41b2206fa292, 0x4d3adc, 0x20300cb),
  (0x356ecda, 0xb3c242, 3872, 35163),
  (223, 6762, 60, 379)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 836833379978598607191078065553725373215476261967318937986824603048517520582512366101016656262451881111159953821401750956184607379769161227219220941535393161871 := by
      have b1 : Nat.Prime 0x15092540f37f53ce3fef90163fe257527ea2829e40cd281976535f539aad5f9125ba9ea81d89de7764f1c7d89 := Ecpp.chain_prime
        [(0x9e7e517873713acdde0ae073e1c651a5746e12f4d592fc52a9e21a2e8d2907ab91b7a47dbe282e2bce0bbecd, 0xb1c6ae1d0eacac178d8f1437bf0c1e92da4915fffec1a6d8c694ff073f263a15510d57addcb005177f9403fa, 0x3afba83d51, 0x5a499cde23151c10c3208034fa817641e5b68cf26237c),
  (0, 0x1a238f1efa3986f3cfa97c9360260edcaecdb4a507fef5282f4039a258254ffe972ca9862320252, 0x2c8e1c63, 0x34b39dc01b3476e2ec7cc9be257832be659a8f30),
  (0, 0x161740ca8bd3530af0f5d585e553af22934e4ccc607d09a0109d010743190a6dcb99202, 0x3e31e4, 0x196b15dc226deff78451c233561b2604c37fd),
  (0, 0x12f738c6649f37c4853d32e8895fa8d5dc1bb8d3a2425ee11ba22e89d4c0ed9aa8, 0x214510, 0x9240311b24cb4b8455ab3afaa9fe5d3b3),
  (0, 0x2328220569bafdb6b0fc151c933e814715fb8d3dca08b47863ecb9a013932, 0x13684f87281, 0xc0555627a311061db81539e47789fcc),
  (0, 0xe88ea4fe01d9e3c4bce4c5f152e8ec916da49ab37fbaa417ec, 29419, 0x78d19ce96e8435a3b2523bdf9e),
  (0xb4f03886761076a6405c0595b3a398813a97e4c72890a2, 0x6afebe6f5de7ed0f4ef2a935083e8142a41376d85c10d29, 68, 0xd64961723896132aca153719),
  (0, 0x1505aa4efb5bb1499b8e892f578e4308ece1f2e0a7489e, 0x1ea4fbb, 0x152f462bb5c2cf1ff36dfada),
  (0, 0x2365c683ca083302e4e966ced88a7a63ac79df8, 0x2522473c, 0xa3eac52c9cff2be36e4f),
  (0, 0x3b3b3135cc326abc5e843b0b59ab489, 0x22363ea3170, 0xc3d9d97c695ab24b),
  (0, 0x1438db180a505494d7df69, 0xfe01f1d7, 0x6854eb3115e),
  (0xed221acb2b276, 0x24ce06d3239a22, 0x2b8c53f, 0x142b8bdc),
  (0x4fabe3b, 0x11d96fb, 650, 81497),
  (52695, 94178, 164, 2291),
  (449, 322, 9, 174)] _ (by decide +kernel)
      have b0 : Nat.Prime 0xf3cde2844c8e3119713334289f90bdc2481f0a221b71ed9d91399b10f5ec1f4b50322bf4fa6a89df8a4a88cff760e44ca8e45299abb65c2d6257be5273b668a9228f := Ecpp.seg_prime b1
        [(0xdc9a5c3691740d7eaddf154963fdf4cf975e1151c27743f4d6d9169c1d01475d2e64fb479b6d15d87b296cf3f013626e4b6ee7c5600d071e63b1d1d455585d8a09fb, 0xe5b6cfbea8e2c8fe885ea4152ccf05b1af3dc47a9e0820ce194d73b6c6706205c080a82b85d8f0208cb068b92f07ea7ab15d2aff42a4a408647f8678fb443a7019b9, 11040, 0x382ab09e80d5fff04c8d12b4c380294497de4fd4e93b72ac5b772258399f92c1011),
  (0, 0x1b8b21487ff34c1d8adf2733bad2dcf84294c3a66e02fa69d53cce6c23357dabd3a26932558d33635b26b295c5e0cc894867aff9c73905932a031e0742086cc2, 0x1ff561f, 0x6a7437e7fb6129172650394945e0bdda137cbb7a782b4c47bd87fcdbb14399506),
  (0, 0x111ae20ae47a2567094a1503f91bba9773a691c9489f865aad692ee2c5a3cf48ef499571b512bf5f995281b61ea60d05d5f3e0dd7bb593654e9a9ea3150, 0x1e5aa2bec, 0x6fb9600a929de38d94ffda0eda1356404139c2405f40ff498402d8536081ef),
  (0x12a0e5e01691dc1318b63010edc27b51549a3cfd003aedcab63ac2170645eb3da34876b46dd5fd0009f00006b5bb5cba0d6dccd9906ba228480, 0x3a59b5fc68c1d617aafa726a89784fdbbbe22f3134cc6f5f758888bea67577b3ff80b973a00f13d2b0c99aa7d02caac594811f92b4f06815e3, 3712, 0x4d6589266f46f1d9b19146f5e30e0894ba3a8778c0cad0ffea6a7e9d7f),
  (0xf49a6b7538430b60d4c9b42ca8bed1958cb29ab65d5f98ec3a65803b639d8424e397401b94a25654a30db80abea5b414e0e52ff5af7e290, 0x19ce1ea0a2318f827377831ff198515306bd1f4f7e1ac9f29946628ae9c2db683d2c68374c0596f42f53bca00eebd43499e69a0c8a0aa9c7, 18609, 0x9b3b9c4e0fc0defb6eb29a3a61ca9c77ede75928cda7745748576940),
  (0, 0x1e8c1b30c38ee06102b9ca4abe759608795f212b2771f6686e5202771bfa6f6f29e7477b45197d7be26299360093d53e37e1a23a8026, 0x4413247, 0x292fc7b8c1a2fb0eff3586bb79870619e755f465b5f6c61b9d16250),
  (0, 0x125dd23977049c9cff98f4320893b02e559b32fddbe31844bcb7b8f6cfe6283b6ebfb0c5d0bdd015df51bf1334c9100bcd5a57, 0x17bdc850, 0x1843a603b5f4b4c1fd4ac9d417427feab597fe232919fcf8eca3),
  (0x4437a0319f1d46a5af6ab112db93585d8cce22a2d60b69adccb236b9e56ae1cce6da1348458b740486cfb328384567, 0xe35af021d0f5d142ab17c98d794f1f31c9bd22e924984a1e4b715abf3ad3017255f53e89bf4b936883f8e24c108577, 0xb2d124, 0x155940cec3197c34b51852279034cbb357389dc4e91aca1)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r467 : ∀ q ∈ F467, Nat.Prime q := by
    have c0 : Nat.Prime 11379319098532079 := by
      have b0 : Nat.Prime 0x286d6e30a760ef := Ecpp.chain_prime
        [(0x1f2dc9ac254a5, 0x17684c3344a79a, 0x2d7ccd6, 0xf0b5443),
  (0x479f223, 0x5af6c4b, 7621, 48812),
  (8295, 11444, 30, 195),
  (585, 146, 15, 100)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 5609579787465154595799805307759566490414969773 := by
      have b0 : Nat.Prime 0xfb8ad1606ada4dde8fcd0c7c7f5756dd8573ad := Ecpp.chain_prime
        [(0, 0x604cecee9dedd6fc3be0c9b1c25ba0c58372eb, 0x14d0b1330, 0x3e52789946493b653403),
  (0, 0x76fb77cd840f49c0efadcf90b85dd4, 0x173e92c09, 0x21b04372546a9756),
  (0, 0x2404aa9e020ebaf9e67273, 0x54ef70c, 0x361087d4aecd),
  (0x111b736e99f2e824, 0xff4123bbb3c9dae, 0x6ab570, 0x86a0ab45),
  (0x8c79892f6, 0x2dfcc4cd26, 81751, 0x110806),
  (92738, 0x199174, 594, 5937),
  (4706, 2996, 34, 271)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 1756183307980802269727138578347679764898569146415808901453 := by
      have b0 : Nat.Prime 0x479f68c5204c03eef7d79c2b98a76c0516957e68e4c1f14d := Ecpp.chain_prime
        [(0x15e7fe478d1331bf04cb051ca73ad9f80b2403aa8dbe189a, 0x3c5e684827ec3b8522496f5d9385a21cd008de7506a60ac1, 0x7ee3144b818a, 0x10b142b938ee3a7c8de743055),
  (0, 0x590f24d6a74a60d764f18d00074846500fd5, 0x517a8a16424, 0x178836743cc88ea5f0f),
  (0, 0x18917924c52ca0fbb53a7adae2, 0x12f283ca8046b, 0x74bec7dd43c6c),
  (0x30e312683cf65, 0x9abdec4a5b8b9, 646297, 0x18795b62),
  (0x8f265ae5, 0x2531fb953, 34891, 242162),
  (243287, 75809, 36, 2793),
  (5445, 4946, 24, 303)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 19485587120325755278768508387246943402198432910615208963924812568401368267119 := by
      have b0 : Nat.Prime 0x2b147393f6f532684a53edca1617de1a914f4ef1d5992f58980354c03013396f := Ecpp.chain_prime
        [(0x35b757b4f08cfcc8ae94bd4879bc6f1857ad76aa59c2f8f8dd61907fc415190, 0x1536e600ef8c92ba2b56f8cb571782834115f0bf1af5f23f0813bee4164ab96, 37666, 0x9f9cb41c4fc01d64c1455ccab466671b),
  (0xb15bec150a48668f7326f4cb3b2e0e21ec3ee1596b90c7b1afc3b57ab78, 0x147f18b48ec6af3448ce3d3effcee8b06fe6ddcc7097f048d0345d8302cd, 0x11c33d692, 0x2e11c27efbbe044f0c92dc1380be44d),
  (0, 0x66fe8df3bdad0b07ff731a1a65fa7267b37342c66bb45f690f, 117, 0x25f893b37a2853e491dc8d16048),
  (0x152bb8962b464eafde0ee99b002d87d7113bca91df7a62dd2a, 0x4c6e8596c1f679bcfe179ae3cdab6a62a41ae71af0faa3bfec, 0x7562b88, 0x346ceb335e3aa9b1327bc9c7eb),
  (0, 0x1b5709768c98e22a1bb904f61c0c312cd93d39fa76a, 48, 0x18ee785948b6c08ff86bf73),
  (0, 0x4b3a9ca4be37fecc339f556d420bf67e10d9e349d9, 0x129bf7d9, 0x32e0be19db68719c8a5a76),
  (0, 0x427cb2cad41154359819782ac84ce97e0b9, 0x3c5038e8d, 0xc8790d2753d453c522),
  (0, 0x21aaa4b260e9d7933ac58a958b, 0xdb719ecc, 0x54dab3388351c5),
  (0x110eb5efb16d9941891, 0x24e0e658cb027dac68, 0x7122784a0, 0x24ceb40df7),
  (0x2f78d48b75, 0x6747dadcc, 232188, 0x17650b),
  (980102, 447246, 142, 3535),
  (7357, 4732, 32, 253)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r479 : ∀ q ∈ F479, Nat.Prime q := by
    have c0 : Nat.Prime 2609 := by
      have b0 : Nat.Prime 0xa31 := Ecpp.chain_prime
        [(866, 254, 6, 105)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 4481 := by
      have b0 : Nat.Prime 0x1181 := Ecpp.chain_prime
        [(1959, 3710, 22, 153)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 10627 := by
      have b0 : Nat.Prime 0x2983 := Ecpp.chain_prime
        [(10205, 1734, 50, 179)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 4073334782976241614987382168853459236198534017674709773325179 := by
      have b0 : Nat.Prime 0x288eb6f745477acb18b20ac3aa5b3eb3e6ec7b0f2930be4137b := Ecpp.chain_prime
        [(0x19e233d7b3d149dbd08921903e9fc600ed598838f9a2e7dfddb, 0x1c3c94b3832b698d58b85bab88871621bd9232a642b44b91368, 0x1973e54b8, 0x3c8720ab3d6336f913ada3eddd),
  (0x85557ef93b51c82bb0a28d6c5d4ed1aedbb5dbfca4, 0x98a2801c361c34ad4cd2df5ca177f28a07578a7621, 8, 0x649774ca0c357826f8de5b),
  (0x35562c20c10c87acc3765d19dd398df341c7ca2c2, 0x832de17dc0144a75e3d2b4af7ccb37fedeaee6e56, 0x16bb47, 0x1e475e854af06a0554e6ca),
  (0, 0x8d54b201b4e66bfc181bb20a1db91c0c2b2d, 0x4d96ef3aa7, 0x6f69d325968f8797578),
  (0, 0x49ddd34cc31dbd029db12a42769, 0x6d8faae35, 0x35dad6a6b19f82),
  (0, 0x48e0e108a54af61270, 0x17c664bb0, 0x24e15860f3),
  (0x7cf46cbfb6, 0xfb9aa768f, 341658, 821617),
  (0x1e94e1, 0x2207e3, 612, 2969),
  (904, 810, 24, 73)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 2067548237405961059308379301252876906102702474472627612568041822965676959846915169561532706001176051139776282390032553116068597 := by
      have b0 : Nat.Prime 0xc37a50f0bcee42d5f4c28c2a2548ff786f3dd2c985987907e723978ca1dea94f53b265d893d4df86f865c6ea0e2811b9a3f7a6af5 := Ecpp.chain_prime
        [(0x8bf6cae6250ac8c6f09667c7725a9a1e2e91b32af4eba9248de0e38313c7e4f9457b04a49c4361ba7a0bae79e5b928681b8ef8d17, 0x54466ca2e53023005cc09b84ba94edd899f20f255066a321a3085e16453200a7f264c5fb9b7b1d999bba36b38f47888a9be799fc4, 9, 0x451f45fccaf032b3e8a6b85fa84da4059e52dc59b93f2c0ac75c0),
  (0x12c39279512c0c59d77f1ae8a235f39bf43ea24a2c350e60428e7df2d16a75c29c28b60ea810ab93a922faf9a7f1c2f5c5849745b, 0x4a08769cf8c5f225fd0be3981a722e85eb56aa4e2383b5d8ab2fb563b18355318bdad7b9dd60a788d2ce3501482378389e8aec8f, 0x1b99faa1848bb9, 0x4a46ed1d275cdcf13702c79f5667c915d940337a580e9c42bee0a),
  (0xc4b870123a180b24c6a8b6c65872f0d7b6f1c3155a5485aa33a047c40cf4ddecff660afac12ca0fbda80c81bd1c, 0xa71f46d444e5bca6667a5b48e8717f70910bb02ae212c88fcc79216310d0747435aa8702c0978cf6ddc82d9bf5, 0x1d4074a3be0, 0x1f8900d36fc865c58e93162814bb7623042716abb5ef91),
  (0x149996246d483e4fafe75055e4cde085459480a420ef8419cd2415e4c9b89f147a7a3a433fc7700e9, 0x6db89a311ce64ddaf880d8f0cb2e4e1b37274d275b615fe322871fe0f6aaaa83cac2234aa3a857c11, 0x117cc6e, 0x4d9b21c2c5ebb03c405878e223a5fcd72f6ad5287),
  (0x4fc26fa60d9307b2e95a0927853cafd640edf23502127ac60572336d403643227aaf714ce7, 0x58d340bbf7ec85544cb21063ebb89c01f60d66908f6a76c0bcec594dc40d592ce9b7aaf767b, 5, 0x56b0d200999c4ec2723a740c4b9523c9024354),
  (0x544ee13a53f71e0d2123033da59c30e63fb9c746cee06f9ed8f9a4912d2931b984ce21e3c2, 0xf653bdb68a9ea1ba0c438941536aef368e2a39ca0401a759a4118a00200d1c17bc112fa850, 0xd663c4, 0x63e4b25bdac9ca1a9b090ada3eb41fe909289f),
  (0x58034a10ecd23671d5394f007716786c9e0fd7ce1d153a17855ad60fa95ddca56ca5, 0x146e17efc78920695738ac51ac0d6a08ae6f49887d6586568cbadfae7978a00bef88c, 0x45715db6ed674, 0x2f347b9ecf8613479ce2f56c181558c622b),
  (0x31d0889fea6153abf07604906b93e42a86c7704a3aaa280d1d2cb51f, 0x338ef6b3a19d75921f35cd3136c13233498476e7453acfe1534a26be, 144976, 0x16a2a07603964de8a68dd1146f033),
  (0x1686902d91bcdf7206bdc64af0bc4dee69f7f89a63956cdb6b14, 0x1d540d6e46d221428ff3f4fcfedec052752cc6818727715febe4, 0x40008a6e1cc0, 0x1964da9cc6260eba78254d4afa7),
  (0, 0x597e43ac981f4e7466668d215bffaa45587102af, 0xe52e0b, 0xe46f54580c5c17b31dfe),
  (0, 0x5ca7ae0f1c21281f4803a9fdb7332721d0, 0x29e757a331e5eb3, 0x3a985bb8e4e5049414),
  (0x2293c5dc161c9de6a355, 0x7af53b7bc1717c948cd, 0x48af81356, 0x1b6133ea843),
  (0xd88be1cfa76, 0x7bbc0133b94, 437672, 0x7b5dd7),
  (0x22ffc61, 0x13f039, 2688, 14279),
  (12594, 13955, 32, 351)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r487 : ∀ q ∈ F487, Nat.Prime q := by
    have c0 : Nat.Prime 494441 := by
      have b0 : Nat.Prime 0x78b69 := Ecpp.chain_prime
        [(115712, 103106, 241, 2380),
  (377, 774, 10, 185)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 18299730308381 := by
      have b0 : Nat.Prime 0x10a4bcecad1d := Ecpp.chain_prime
        [(0x1ceafcc5c19, 0xa36710cffde, 771210, 0x10f03b5),
  (0xf90968, 0x1366482, 2380, 23527),
  (2227, 7466, 38, 277)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 389582295794232168674263739917 := by
      have b0 : Nat.Prime 0x4eaceec0d198f7d2f21feae0d := Ecpp.chain_prime
        [(0, 0x4e627f3a191e96ee4c0146e37, 0x7e53d73c5cf3, 0xaa36438bca7c4),
  (0x7f2381901d922, 0x953bff7d6f68f, 0xfc0e30, 0x82f21c5),
  (0xde9702, 0xa04ea1d, 4042, 54077),
  (3353, 22421, 57, 850)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 243810604583099404695859309054374271993455289 := by
      have b0 : Nat.Prime 0xaeecef88c931f74b2bd8ed4a14042c4ab22b9 := Ecpp.chain_prime
        [(0, 0xb90054c9322b9ed73d4b9113ef51a2c5b6d5, 0x428c9d0, 0xe4d1a879af960a2bed7),
  (0, 0x25a58e0db40e3ef12a24d0b68332e3d, 0xd46e402410, 0x185ed04de404b2c3),
  (0, 0x107c97d175f90b0f7ea36, 1281, 0x6f668262e58),
  (0, 0x6ffd9db15e12cd6589, 60381, 0x11ed481400),
  (0x1a4c20c5a7010e, 0x26c3dc807e05bd, 0x43ce340, 0x30b7f225),
  (0x1ac92408, 0x13689f94, 4188, 81959),
  (88757, 133766, 194, 1009)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 592902732487179117200767901393074072096217907381402920110153085391261272071452441934015310882547695228770433 := by
      have b0 : Nat.Prime 0x40a0ee2bfbc314cbd6b9a04dd3eee69a9a5ea0909e8eb0e5157d6ee358d4e2b882ebe05c6c306c4f5cbbeb5881 := Ecpp.chain_prime
        [(0x36fb9fcf7f75b13a02ac4f9081eee1e6f87ac3f275374d23fb730bbcffd329da3d6cbfe4a230ef6a4631eb27ba, 0xd212de1b0d8227495e244ba3c821586629448142b0230ac7e4a173efb17da129f59fdc426a4fe1f1748c5892b, 0x67fa2a, 0x2debaaa8372e2b717a3e107ff6d28fadc9c9e9db7ecea9),
  (0x1a084c84c7f23039a9b841114573d972515123795e3ea09d7d74a66c32e131cfc53dba95c8b16a054521, 0x3cba95d32ccb3f469b9c661884bb6ba32a387400cbf3b5e221473891693d4bdafc3e86a19903c5f6e5c6, 7952, 0xfbb6708d347943022462aabe01a937e72550aa2f2f),
  (0, 0x4c97aeab921c9051573dd2190ab42acf250f0231852b5fb2033d769488224ff1a4e3947d811058f, 3, 0x38404a6d430ed35d1bde73872c3d7aeb78e9b21b2),
  (0x143cea0597afcc2eab1a0ccb167f44e2b9636a34f3086377432a4dff25685b9c2322f1ed8fdc488ed, 0x17ed1487440a7f0844d4767edf156f02132b52be980300e4fdbf5f3d7ebb2478360332d41d5f02e11, 7307, 0x67883ea30ed814848dec6f4d102f2a0441edf47ce),
  (0xf3c470414c14635150f7708490cbf0a9f5e122b377ac25bc15d4634f152670c3004cf05451cbf, 0x1965d7de68277471577b5cdd3e26d09c5342d3ce5f9242b150106e6d4dc4847f7f7b62ff3ea1a, 0x35043032039be00, 0xf7df67d2f0f8cd56baadd78b230342d62b83ed9),
  (0x1edc3fae4deec2b7ccb342fc989faa8cd63f51c9ce29aa4f966b6a102635d97, 0x3468cdf617556515c9f7a8b7647be12cca7a42459e804b1af49f60ddf89941e, 0xcd7b5861c, 0x8d4a14171045debbd36f79f7dae5e71f),
  (0x3858087088e52e10fdf211ea3a4cf3c23b7c88d63f01d13aeebf6, 0x44912f5af1f474685924afcff794eb7b63916f5537cea6ed6f55a, 11848, 0xcdf8a77bb652d951dcffbe89e13),
  (0, 0x3e8005ae43c5056b549c8277baa87c8167eaa1296c88bed73e, 7, 0x33643d48f72f80fbf2803f314a),
  (0, 0xf84a05727bae0e6980768e5ed62c4d21edd8e8020035e3e6d, 514423, 0x271feae0bb0a93c2c01726d278),
  (0, 0x20f098db860f7758a562ebbd4c921417cd240cd6c6197, 0x27dc1a4b, 0xb7a9664f30366c1e291497c),
  (0, 0x279455b38a2ca29820aeec3305e09d20b2fe55, 6484, 0x194481e13c32a353df67),
  (0, 0x169637c539d2422ea449165a75760a34eb6, 0x1b208234b, 0x554f1021af95b88960),
  (0, 0x155ef8cc65b4632dfa3c63edb40, 0x3b87b0b, 0x1a64842fe929cc),
  (0, 0x574ba536bbfb033eb219, 0x1abfb3c, 0x185647844c5),
  (0xe75575651092a, 0x22800a0b71126b, 0x1eea7e4, 0xb64c6af),
  (0x696517d, 0x8699c7e, 1396, 75175),
  (335767, 93305, 219, 1516),
  (1322, 1428, 18, 111)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r491 : ∀ q ∈ F491, Nat.Prime q := by
    have c0 : Nat.Prime 17929 := by
      have b0 : Nat.Prime 0x4609 := Ecpp.chain_prime
        [(7635, 11218, 59, 696)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 40163137549 := by
      have b0 : Nat.Prime 0x959e8d80d := Ecpp.chain_prime
        [(0x5f8686695, 0x3bbe2cfcb, 35340, 483919),
  (440815, 441430, 354, 3605),
  (2471, 2784, 24, 63)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 205335958836311 := by
      have b0 : Nat.Prime 0xbac080e2d457 := Ecpp.chain_prime
        [(0x8586b8abdde5, 0x62f9b640c2af, 406852, 0x1b7c0fd),
  (0x1cf34f4f, 0xb355110, 9253, 38940),
  (41921, 13908, 80, 131)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 779980872607823 := by
      have b0 : Nat.Prime 0x2c56372d7e84f := Ecpp.chain_prime
        [(0x275db2674b611, 0x3d55afa711f, 0x21a830, 0x473f501),
  (0xa8c1c2a, 0xcd544be, 3653, 58772),
  (82065, 64045, 143, 1036)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 2169418055785582725191433774133500368241228839278840877208531847075069635478996425592856079132176325462248447475801377356646976706137663533881095098448301385393 := by
      have b1 : Nat.Prime 0x85f0b4ee5d37bfbc7bfcc58550f602d686f0a675c7b2d9b30449600d34e20f8d6eb11 := Ecpp.chain_prime
        [(0, 0x5f163a83803712504a41c00d1420701afa546b3393c76d40d846abe4880a7e84182cc, 96816, 0x9dbf8fcbe29ed2797a3cfcfc3a00896399f),
  (0x30ae660750d0775d729fa855d3ca47bb14c399cff4a4f40b503115d96c6f1895c, 0xa06d25bf95794b1e5e416252f22d52fd94b7453ac66f278c100380548ddc4af1, 3114, 0x3a76d4e805e414bdfaa0131273f52d139),
  (0, 0x6f36c6aae4058045530e5a5b1884fdc6ac3b0c56617c5e678c1e7b10dfe167, 0x230c327aa3, 0xf2ddad385a3c3391e344dcc7e98ade0),
  (0, 0xf6e9a8a66a6480d5dd6f8808a0f468f7a50115b255f98ff29e8f, 81228, 0x4c715f1da54308fe8889df59255),
  (0x1aad3c4abf8ab0addaedb618dd5c65fc5ac1ffa7fb9223fd8, 0x24871432aa34fe56eae7e38107e2089330781569d91f30324, 621, 0x6d45389893a9ceba8c158a938),
  (0x76d546cbfc5d0e14ea2453aa694295e552a2d18fcf8894, 0x52af7ef02a40cf93cf1e99d56eee9e6cdd14833282ed58, 7, 0x57ff1d404abccd7e3be85b8c),
  (0x5335085209dbbe50c7c0adf455102acef09355db379e5, 0xed13f8ee19200f9924fadb1ccdfc9626138a504145932, 0x2fe8691, 0x177e8932be411ec6711ff048),
  (0, 0x4c7c36b2a602018f79f9efd09d330e96afddd90, 0x50d49484363d, 0x9278b05084a09c5be72c),
  (0, 0x1ef35a9d9ac4f3af0143aa07a662, 247177, 0x2c72962f2f846a),
  (0, 0x4746dd9a7821a9320130eeb, 179725, 0xdf8106d85a3a),
  (0, 0x252d2f5be549040c8ce, 0x9ccee3, 0x936fb1828e),
  (0x5aa4a8e168a82, 0x2f4ebf750fbe1, 0xe3097c, 0x56e0249),
  (0x6c7ddba, 0xc6b741, 268, 37055),
  (402837, 339330, 228, 2413),
  (671, 155, 8, 155)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x2780a972a00d0bb3342f7b01f0af5926c82f8f2510d55513d62143a6a784078833f69ee1dabdf9394da38d3579ab713cc53a494bdce4d1517b42020040b4d1ef5e6b1 := Ecpp.seg_prime b1
        [(0x6094f01024075079630c582c6506ef148d8ca9fb3a7556dbf7f613dcbe6ffc472ee769e1768bb7636b7d035ab58530e4f8de301fb3540695c0e39625873ab08468bb, 0x226144760d2c857c7d78ceab9accb15f0dc488014e0178d8d0083fef39c6fb6f6d3948b5534784ee97cbff23c646bc3839fe5dbe4b2db24443069fd289e0224d607ad, 0x63f8c3bf45c, 0x61e3083378b95c16b55b0d0cf2075eaeee11f33d998cdc898ac37316e9fd42c15b3),
  (0x5031e07089af701efd86e30da63227d1fba1da881ab0afd644944fa4dd06c8226c4bbaa5499985b77bb39fd17c794227ae6575dcbe3db1071cd81c485a, 0x564bec2901a90be1baf93888155f727a60efd184b5762379305a2dd22e5db21b9a9911e49617cdc32b62cf6751e37bc2b083da60536466d1b88c62d355, 14108, 0xee3d4290a3df1e78036a3371bc1b1cb40f973a5b6c74d5e6cee6c49da764d),
  (0, 0x1a3b17d28526fd5d3f3be1447f16e0ab2eddd48612a72fffe31c4b4592b8b763114cc28b88ca1d57b6108cc031a14880cadb8a0678beb4661f2a33d, 0x9571236ff7993430155, 0x55b7e9f98f43f07c5f4fe40ee0d27df12c721a1301a430240189197b088a),
  (0x250b0a597416b464b9b28fdc3d43175487efecc5334c77391a3a8d38cdd87723c0ec6f9555787ff40be722fa38f2c6bcd826, 0xf5efbef5f946e4569e0af5c7479dc77a6161faf96563f320dda207de2de6efed399b93114f9aceac05d5620c15c84f78521, 720, 0x62e64dcad4365db9c583073d601581aa75ec7a86bf9895ebf1),
  (0x4b20a94d313f7dacb696785335ffdbb8561df44d0f499e7fd3d06dc50fab64ba4cc98be7220d3f945181e99bc705f9b09, 0x2cac782956fa4a54f0697450dd642c77a54a60dc4c4a368187065122cc78cc9b7e41ac7740866ae63027e9724327dc815, 0x2548a2b34, 0x1866e8032e2eefdd518f6d528f021f99a5e538daf05bfd7b95),
  (0x1b5b40f00ccbbc51f567a51ddc02cbe6e79c0d3b0ef374869b052b1b15a6e7b122dd03929b2d19cb204ac9e8d, 0x2fd828597a94e739a5dc7349c7ec886ac4ec460e553492b4b4c1e0c88e1d77f3ff7b03d06cc847adea60b7f29, 0x6ccfb4a, 0xabf9497c1c98e0ad29ffc7508499c0321432a371938c1),
  (0xcbf05a3ebe8ccbb8369cd253342799c793b090e1371de99c002b61822e76487c0835bf2247cb24d455, 0x1054c60c4bea6cd45dc182e03c48744b0380928911d3c8c9e9eccaf0522087294c77df7a7ed5be1e7f6, 0xaa203b2, 0x5208cae102b7e6013233c9b1a20aa4ad504e20be85),
  (0, 0x72708eae8f37eb9845386890c5c4c809082e2158952dc81afc0de5e9d22f52cc3839e9c8b61, 0x76b9c0, 0x109a4ab43f5f2aa0629093d7b2d6ca24d9a30a7),
  (0, 0x2f592673ecc1dfbdf1c4c4cab6bbd7cc5e1de590ede295a78cf62bf38c1276663a0de4, 7, 0xd55bda0b6ce78aeb616efcaaeb60403984)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r499 : ∀ q ∈ F499, Nat.Prime q := by
    have c0 : Nat.Prime 569 := by
      have b0 : Nat.Prime 0x239 := Ecpp.chain_prime
        [] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 9806549 := by
      have b0 : Nat.Prime 0x95a2d5 := Ecpp.chain_prime
        [(385869, 118040, 506, 7417),
  (16750, 11871, 44, 449)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 812046160972930842046175176626574726520219 := by
      have b0 : Nat.Prime 0x95263a1c3a5a8b9a606fcc2b0addc93dd9b := Ecpp.chain_prime
        [(0x3407cb611b88491754f4b1bc98a8470e4f3, 0x51111548066ec32f07f2330bd957fbb7978, 0x27d1c2536, 0xaeba848b897dfce24b),
  (0x26380261773167d89cb57ebc500, 0x10160283ed3e8154efa31581ba4, 0xb18a2881c737, 0x30e9185654e498),
  (0x6f84fa3c9a8e68, 0x38ffa3bd7a4adb9, 0x21676d9, 0x50391506),
  (0x27973adef, 0x1ff72178c, 44060, 371351),
  (50298, 163454, 176, 347),
  (109, 558, 14, 141)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 27552897236506535682235340974034201304544588474699516965961962581059843824906847058830504380802812293344380526319670501955923640566179503768526468635868551 := by
      have b1 : Nat.Prime 0x6e9c0db04fcca3376438bfc9a307592867eeed34cb753c5628bb0d04df76fb79300cb9990f7565120795 := Ecpp.chain_prime
        [(0x4aae43d76e0733b17f4e8fa2dfa7025599d77dc0056084c24337551bc405340473bcf5b710c702494604, 0x2b44d39dfb65d46a1d3a87b3635b5b8f4def29777dc93c6a11f9a05b2885abc491bcd01ec106bfa80550, 0x4a3288, 0x1aa5f05e1a1b89172c946e1d6e38960c033ce4043d3),
  (0x172c2c12fb0a5df937e9af2be7aeb52c7db4a5b940db0b6a4e1aba9080a2adc0e554db2779d63d6, 0x17bde8feae237513932428394ffbcccce1376b8c70a7f1466651cab350995842881ebc9e4156a68, 15, 0x547f7f8e664fbb3391de8b636df384812afe512e),
  (0x2ae1c262fc0c2bd83504092fe0e79e13dfe4c39f1f82c7d8b5066c6e1dfbbdf4c2a9785b9f16c, 0x7bfbbf406d2ee31319721937b908a4458c91957217690483d7cf34364a8391d57caaf079a3280, 0x3a9bd56ef5, 0x17bb0a0d4f5994fa45f0935ff0f3490dd55a0f6e),
  (0x6334ec9878c9080dc2c7eec3cdd160f968d0fa0b5c047af5404ef3aa280067cbf89c, 0x49e96b0899e1bbf7da2545d932a1e373fe24b38a6c6497a687931d83b51c01c852e4, 0x2051715342cdd, 0x228dd2321afe166e13c6a19bc276c11e3ee),
  (0, 0x729971f0e3c4429251348ec6c2e8d6d3d4d82ce3852b585460029dd, 0x1ddb4d831, 0xc3943347684204c34848114a2c28),
  (0, 0x42c240e17f579304c24b9114f2367a25c4c6dd4fef8abf0, 0x21d3e51, 0x1a4213fa5ccb4153ec1eafdec),
  (0, 0xacc2e6cc3bf3271ce29d9e0be58dac4c478554e52, 67627, 0x47364c9ad4d18da4d843c),
  (0, 0x3c0c2be866898c09c33a419f66d83a6738f60, 0x21c71839, 0x460a38878885a4c8acc),
  (0, 0x2a79c0696fcfc42b8f1001ef426761, 0x812d34, 0x2b43994efb883efd),
  (0, 0x3075bc926a2a4e48912dc4b1, 9, 0x361875c1d1b14),
  (0, 0x100a8b9f832dff620130aca0, 0x14304e232c, 0xe7d1e7cdfa1d),
  (0x6bdc56b2aa62df, 0x36379ebaae17b7, 0x45fca0f, 0x3af461bc),
  (0x3de69b7f, 0x1df5189a, 8940, 101565),
  (946, 1482, 129, 1268)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x20e13c19ce261e1d95090c66ebecccb72afb370e9c6c4252e4dd4e5b10618a68785d4462b4e19891f5779c90111743b0c7dd20fedb905c68edbee77f1a0e2bd87 := Ecpp.seg_prime b1
        [(0x1950d1760a20c382a50f294bb5fc2d2b710038679185bca0e312487823e2db1ae05bd904f227c97ebb3431d2cf8d375838cc214bf868edfbfa2526f72373ac9ca, 0x1e83123f5bb54cf8d889687874b1dcd37e666c5e03027fee4dc2066aa1655d273edfd46071db70b36c3ef10b66a411a0070eba2c6608562762ba7ca3a3650edf4, 8136, 0x5ec790af6720fb586ececaf6356f782da2fb2e9134e7ee700b3400864c3146521),
  (0x9bbd85e58fe4d9241937f096a3c119eb1eb67ccf1d9022393fe66c6fc8d5e116dd45ebf20098d461ccb9aeffd50f2f814bf5ff6fb1b32be545f0ad5b55734, 0x5cb00ae52865d444f94954c5ff4d2d4d592a81cf91ad98101d7d4635348b4a03e1a08bca03650e5d1d59edaacd2648d515430c86f29c5f423a003a19bd7b2, 0x3e27df, 0xbd9ca9af9c0daba84a39306f6851696eff0001dd6ad948a5d69998fd53c6924),
  (0, 0x1794038def3a792cffd10bad71d6fcf2096060ef295878770fc8d73d86239541e352e18b8f8be07c30606b2cb784abbca13b55406ace6ecce43572db, 36, 0x1c9dc6675943a19173c7adbf65c260903bb969daab1605c108478029f69ed),
  (0xb18573f6bbed95688ed9fdd5d14ea4e14adcba90120fad967ff600dbef328a49fd8929dd9d8857e86d636be9d989293d8e648c38fe58a6f11b085d, 0x9d481e0ccb82118c9bec18a80b98a9a25a65ed75319ea0c930e8195942d2e93528e544eb006e57ed91158d8d0dd84bb67257938be52a36dbd2fb9a, 5207, 0x15e7b30788eb8e7a736278266ea71b4895e021034129a1845150fe117472),
  (0, 0x12dc4498c1878cf296378fbe0ce43085df8f866d6ea346b2d29763b84fba8cb70927ea5e308dcd033e2c53dbd4072cedb357802545dad80815ab, 5997, 0x681c54aab47920ff861714bd28d17e47406f2bd52766d8f4af592e8b60),
  (0xe2e1193b57a8640ddffe67030bc5e49f8bebbd7d6329feb12a67767b8a42c9976cf40665832b6bfa45cea968642b8203ff55584f195110b6, 0xcf2c1eff80c8c356e84d4309805b01ead4b1bf754ed42352418254d65cb62ff0772e088ac56cc3d3bdd9b2d6b146a47290555b581942440d, 2792, 0x39936f8f5ff4bbfe54d93f93516f5ec298cc40db07c1baf68da0644e9),
  (0x158c637336785aa166cc6ae10a9e299cd6f3b49ded7e398e7f7c845b7325925d2db18eae7a5aed1e64886b0867907a2a918238df8f9b3c, 0x6efdf9df6fee86e1cb98e29013b5967d31edfcd8bd2f3f1deff2722662ad39a0e1e484346ef754cba901a21dd8fee245c9cd08ea6072e, 0x86c4238e334fd8c, 0x9224a640d0f23ba90d3531f33e9c38bc68122c5f7f7278223442b71),
  (0x1daa5981eed83127625827eeb9ead2248698d4873e097ae69413cbf977901a490ac6038b37e3a0e5a828cf99747a9b2, 0x163d9e6d388197d520125ac5a1ef59ca9c5011c3337197771a021feb600e16d4bcba162a4d18430b7f7fd9afe4defee, 0x6900e4d69d0, 0x74ac0fd6bcf45b21204a045e40c7b3795e4ebf98563147bf)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r503 : ∀ q ∈ F503, Nat.Prime q := by
    have c0 : Nat.Prime 3300480581931696902302732092200380863444990184404360359 := by
      have b0 : Nat.Prime 0x227568745fd51e5e5396aad1233f1b74758f12f5911ca7 := Ecpp.chain_prime
        [(0xb537415fde3f3937c2e91029072b0b5377d861d9cd031, 0x1cc0fd99340bb28c97ce96899b387d9cdaf7de14012656, 4, 0x151178b410795ae167ace2c5),
  (0x38f048c331378ee0624ccc286b1d9762e7a73e2ff5050, 0xd0ebb427572c9823f2535a5a27a169538520bdd800f2, 0x558a4b813f3fe88, 0x887da1d04d97b38d601662d),
  (0x12a58ec2b088afc9d47d6a64a5aef46, 0x101d820ba6fd8edfe4c122160c3d168, 0x28a8c4, 0x5b17b648007a3fe3),
  (0x26e96ee834040e4705bd99f44, 0x67c10141902ab38ec39401335, 0x343d4863ad3a, 0xdd6efff792ec5),
  (0x5aa2a8e2dd49d, 0x1742767316756, 490684, 0x8997ef3),
  (0x2542c1602, 0x41ab85922, 53168, 305255),
  (113794, 218904, 230, 2231),
  (1526, 942, 24, 219)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 19026866111477801070916699735878783031987115660097298467813199122738944442964340921038484767966415276456551110453671303411052152334068176767503629903425091 := by
      have b1 : Nat.Prime 0x6d167f346490f07525693847c90bdb0e80c153fc493640dd0827c1843ff7a1005c9035ebc575c4261091 := Ecpp.chain_prime
        [(0x411128f2020b561075b4131d154ef8948a0903378caa72be8e793374491a03e4f2aea1d2f352dc5ccadd, 0xe393d6fb8b4e044461280615e7dfbdcdadb4380e7e1384434340cb50f8298ee3249f99b8de504365fbb, 0x15e668b451a, 0x23513c5ed14cc1cddf857520a5c272f04155cbf29a9),
  (0x12e288152b45aa1287e22d99e46483002ed182c1a4f13c47ff95c1e641f09f881a516fdf1b, 0x20dfe9c652019d91a52d840378dac539826b238d0a8e99d3aafdd85af084c9d30b6f30fd2c, 0xb39a1a460, 0x156dfbc926c065348d5948222333b8cda06f8f),
  (0, 0x3155a9affb578c08b9fb71107188fd969a35e4578dc9e08e835e2209d38a953b5, 237, 0xb2ff8bc2c110a472475c7beb0e4f45618),
  (0x679724b8d305d7f34525deea0b94551f897bb3f72b1b5fca2bbacdd60e9d20, 0x3dee0e59ac2eb2b19f7f364edb194ea78215f16f9767aa37b7bb32a0dee5ce0, 0xad1717f88, 0x7e27cabfc8e76d5b468b9b26a326972b),
  (0x71984c8eceee84b71681e97c47aaf9244db29aa28c97f53bfead95, 0x3f9800a2ed838154ae770f92fc7105f6dc700b35f538bd365ba5bc, 0xc108db5b3308e222, 0x1420f03eacb44681eb28676478f5),
  (0, 0x47806baebf8b962fd76c9d35a44b1fb1e90815, 57051, 0x1e7f316a12da41abad6a),
  (0x33c29ebae0109835836cb96fd6a541c3c4, 0x261dd6405614d0b8d3cf3d852555740675, 448, 0x1f852afe2591da34df),
  (0, 0x22a808f18fa761536b1bb56aba58f078, 0x5497bf55, 0x6dfb750033261362),
  (0x1c86ebdc916e9b5eaa6dc6ead, 0x133c86308bd157b09590eecc, 594, 0x15386f126a6db),
  (0, 0xafa2b6411b9abc74ab828c, 0x2f81934c, 0x2c9930e174b1),
  (0x1b2ec5abec3b9aa, 0x372b562cf6b3106, 0x76f5c5, 0x87a23f84),
  (0x587767cee, 0x87154f8b8, 35986, 399465),
  (725874, 0x1077e4, 519, 2282),
  (899, 825, 22, 119)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x16b49625f6055c005e9344494e1ec6abcd0ef3a8baed664860385c36996045c2918bcc3f9e23b616112aa14248c4eb97237d7aaa60aac0b89e036acd32d776e43 := Ecpp.seg_prime b1
        [(0, 0xcf75e2e9e3640bbf5b8b906583696057b44c3e40008ccff49466abfa687544b7da0bd8e9d115169f859d1629e02ab42855f13f0646ff4f2fee31f8b6eaeb53fe, 0x4f5e14, 0x1a4af56fb7da1d5d1ec7b65a0efadac7eb4bacf8414ed70e5511f8fbf6661e949),
  (0x47aedf63c401fe85947e845b66256b8f8c99d94b4f26dc6763e60b1f00575b32d489b6c7814fdf4159bec4944ec3133c89003ff45031f8b07a9db674654, 0x1debe4349f9fdec21955448cb88038bbb31d5cfa9c3d26a9ff11ac13fda1d1536a57e0a9826040c48da951f81950e402ad815df37bbcd2b707d8d9f6bd6, 2124, 0x63791329c8e09c6166fb33ddecc6dd78946e379888c304ea2ccb13470c7535),
  (0x28ca23b816cd76a6654e5866e542c295d6f984a5043677b11721d438f454be3c6f0d8fc8f8569fb28e80412c67977c1830be3a9783698893f52d0cd7, 0x737da9f123653d0dd09b5d1c02d90d26196f867e42bfe6ea82fbf789cc2a540e3477325b0913f87e1b7fa62f74528659f46fba8be01665fcf25b7d31, 0x40a6470, 0x8bb6df7d64b6aa8019d353daee84fd57c1e725a04ff3072b707d96d408ab),
  (0xd4ce25b4668896df0b83e36c359105e0442fc6b5ce388418d3f8138850a2fd2d22df59376f13c335ab4db8ce2a4b47c97f52e4ff0b9617087, 0x1182b716924fd28e7fb66d1749e33e6b497d507cba7aa95d3a27433552110aaf6691e795c8b6ed7c14cf774b45448198e4d8cb8751145a455d, 775, 0x133958cfc9e425d1b9c2426e7e581f85193ae4ca5baf9e8da97458e77c),
  (0x795bb28a4aa1344d87c287b73271bb80bd59ddb9a8527cc46cd804e404d514aaf66476ec2393f1a2fa33ae4e51e2182c7abec2ff148cb4e, 0x9496fecb4cf4916e304c277b4da44c80412c7905b1a6d79eb25f9ec37514b2fba5042d601e858d0f75f4f9759df1cc10250fdc60966550, 0x949245fd, 0xc3e4382be3d70a259ecdca7bc7c134d3996b83607b181e653f00e07c),
  (0x90dcd1d84dcc116e755bfdf5cb1a57ef6b66dc9fcb3487e3fb689e2b9e9ac5e76ad07e036395348e709ee6921933dcdd97468d2, 0x430938c6b61baeffb589353bc960832fce68518dbe1a53228e525bb32e4b2d4cdaeb4cd599556d54c165177add94360fd5f9e00, 0x10e2b6dcc, 0x886099097a9c4718d544e235142062ad2de2f2596fcab2ec795d),
  (0xe8c76075f6e0d6fa416f5ad13071434eb203f63bcb73804900ce9b11b45110255273a37b184b8e70ca7b655adee99db, 0xc99581537c243b738b7194085243db295a492bf38bb54407360714bd350831aa1cf8ec3dedd79be8743aa9d293d844d, 0x87c7df2e, 0x125f87a99218cf4fa75ac4fdb4551c018257330c5785dd463),
  (0x1b39d85d6916bbb403445c1dcf5bf263ba306cfd04740c060f2f065415aa9aad03c15c3bb676d527d1cf33ac, 0xc0f89f6c8b38f76f3a03e037136fdce35c48fdfab7965c13f2aa8782144d677da4c37b7da7f27a96260a978, 21352, 0x1798279c5443dcd0b29b7e8278de41c8849762946361b)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_nil _⟩⟩
  have r509 : ∀ q ∈ F509, Nat.Prime q := by
    have c0 : Nat.Prime 593759939 := by
      have b0 : Nat.Prime 0x23640ec3 := Ecpp.chain_prime
        [(0x1a8eb458, 0x1a55bb72, 1402, 56803),
  (180453, 33815, 277, 2632),
  (1114, 1016, 17, 110)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 4893826436623 := by
      have b0 : Nat.Prime 0x4736ec94e0f := Ecpp.chain_prime
        [(0x28a0ff27a68, 0x132f575b8a6, 235960, 0x6e2139),
  (0x2aa7b3, 168809, 1683, 15930),
  (5415, 2733, 25, 208)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 11000255470631186647845472924605460623263720963121227259268263872191097090171102571132566853405212249640916455517577389583885724177534202876635164756225873715796610337376047991577000409892657 := by
      have b1 : Nat.Prime 0x12cc1bc8643da7323bd7b5a591f353e011c4994fe43838fe17f896bbccbfb97e613ff40c1139bc6f0689232cb1c323ac48dabd61 := Ecpp.chain_prime
        [(0x167f50fe9896f57af0b0e7ad87b03f4204b6c3a7bdd75c7226a62b2f366013a300228f0d36dfcca9ec036f8db62027a20aff59, 0x1239f5bf0dd481e4794d03d4ded9085760ab978845d77360472c8d92f1670ecc0e1cabc307b7160941d46debec32cc6409642e80, 0xaa6db6f24, 0xdec6d99c840998755750aec38d5d27d97be85e323f0031deac23),
  (0, 0x22313c4415c0567989995b9267360b95a55d614f74a8e95c950c48dba72b70d40513bf443dedb02a6d2c5ee521008a, 0x67322614c0, 0x1a4ac122e4baea6abcfa23d2c8089aa43dde0c26470415e7),
  (0x3876b35c247c41816c0c4132903c896d9520229ac302fde5f4da77b202a8adfc1ec56501d76ea1210da77, 0x1aaa9fc21c3af179a506dfe45ac90fdd92693063ed067e36d68847531328e97c72028ebf133654b9fb725, 0x413c57ea, 0x8c1bf496e4bb0fb0947351cf28ba56f3007802d843d),
  (0, 0x1d63daae0536106fa672c6ab9530340480334759b0e06afb7328faca0ecc9f8e1de89e1fa2378, 0x1361e4d4, 0x11bad67ec0d449aab1e0ab08fd75cabf8f241147),
  (0x4620f83593f0407e9c206640748c4b31d1a5e63f2f0349450174c8bb7505a60bb674ce, 0x12dcfb9e7681a2e8caae42ce2723203098f2cceac4b10406a07d3755e33be0c295bbb9, 336723, 0x1ed70d47b435f6562444798271e7a8e63fe),
  (0, 0x1cbc6034fcfc3ff6fa57c20d5244b09b601b2c2fd53458482a3f19783a36c06782, 831, 0x34a7461a82ac3fd0e37ed97adb96e7610),
  (0x6cf4044c5ea269364bd45559b37a016e473db43407dcc775ae19a95b7612724, 0x5a51ee9ffc9adbc85eb043b30a9f2ed3c715ae8cd288b628e0a5b8d10df860b, 5716, 0xeecf394069ce04d25cf869aecf59097f),
  (0x90dea39f5a89ad338f3ce07169422cbeadb951d09de814bca7c4a28320db, 0x5e54e0ebaf894b1c92785686d3f2a4bc43587256e097d4695bfadd51d8c0, 3541, 0x11ba69ad04b1ec131f648039a6b6dd8),
  (0, 0xac4247dba3ef00ffeacbc19b7fc42276e9fe3f36de212d1ec5f730d50, 95769, 0x63c81cc717411b56078ab83af0e0a),
  (0, 0x9195335e1015de816ac35084d3fe40841a5fd21d8a45e66e34fd, 0xba35fecb00, 0xd6b5e643f2d9b50f656fabec9cf),
  (0, 0x15f2e2281119abc1b37fd3c53f6f1886a8dbfdface6, 0x205e390a69, 0x18fc38d1bece65bea926e8),
  (0x18713a593df301a52eba8750e26286724c, 0x48424b9c5ea690442513a9982b2497d0cd, 0x31b2a89cf00472, 0x1dfa304c0484cc954b),
  (0, 0x4602cf1d7ed3a99eea0e, 0x61a08cb3, 0x68539d117a6),
  (0x243e02c37c2d9, 0x1502dabf599d0, 0xa2be78, 0xab4d12d),
  (0x7d4e66, 0x3fd7c60, 3654, 23919),
  (16983, 3966, 45, 444)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x9e02a4e9fcf2a13aea8c49d1cd5451384af44fd22918a06d3b87f151de4cb13bad805ae87ee74ea4cf508640d24e9edc46fa3d3ef0dfcb590bdae114e96aa8f9aef790f1efa5f2511732f0b43d0731 := Ecpp.seg_prime b1
        [(0x705b92707f0021f17724659ddbb9ebdbfec64738cf73430c1bcf141b3d67be612242f1398253a53c6c0cf9d74bc88cb1bf5ecb4f2966741e7fcf50ba8da211f1c961ea6bfd342495109f4a5db26c6a, 0x675222a5282ff45d8c9eab6dbac39ba01fa287174e33e79e3ada7484f08fd496b57f78be4d76819174665783c1c27b157bd11244ca4872f67bb815bc9d14f367ba263b63f18b2501ce04846266a94c, 0x204da45d0f, 0x7060266f2613ba83c94228722a9a05bc2f7417e5aa2e0a5fd586c1959f5c22d5a0e6a285b713654),
  (0, 0x570877ed6f90e30cf1a46169220f5cd119387fdba9c8025f21d313db3d9cc2cbd4fe185d28762b7cd080bba042dbd9724afb32fe4cf120033d5da19afa37def1bec813fd9b0731f3371f, 0x675f7b56dd14, 0x393a0daeada43bca2a59dce92c12ca65e867b0536d4cd0f94a958d3428de1d0c68fea81e6b1),
  (0x982b3f1f49dfbc0cf36688c7b3bd29a44bd1e826cf0274922a038f02f3fbdffe12efa525e99334a1c831dbcc353f1e2b1936e44a661d45b80f85d2662ca7cafea9c4eff80, 0x7e33e7aefc9e0c6a219b807453ef14e2e8a77bcf7c183f7557b018f46af8b4eeab920040b114d9899001610822053b32a57add1c987ed9b68c5186f009f504aecb9a81f04, 0x85f496, 0x8f7226c39c2be4ae1f751d1daee1508dcbd8beb4a410445ad326a84121843892015f3),
  (0x9fe35bb94a49cfc8ff2decadd4a779e37c9753d9202030a5d1578b4fc9c4f49cf971cfb0692d96d4833555935dfcb16442e8983a37f6971c54ec8d9b96cc06b95ef, 0x11f1b75776dcc9806cd5c3418046e0b58e39461295ce6873f782b1d521e8196c044675ee64ba12bac100cfe20bd4da854f5dcb356f8541dba80524edf9e63f831650, 0x155d3440, 0x162ff9af3e1bb54cbba5fd245db2297340edfff28f0826cc559bdebe0ab2e7e9803),
  (0x787a8412a7d5c46eb3874782ae14d517ea60bb31d2cd5f0abeb52ad37c49a911feaeab5c9c3d4e7de1ca1e3daea5ca2d08c5a28359bfdba8e338128b1b53, 0xaa93c9b5e3645f324e135893f204362e3b8031dacd7cff77f786bcce7e0e8d2832bf41f4e637669c6709a85b486fb0c0ae8efcbbc4afea6fae94d60e7dad, 0x1c09d5, 0x515c403a7e1fa55119eb085667809fb66a32deb90de0546ccf6efbd0b332a7a),
  (0, 0x3b07eaafcfdfe089b3e63ea409b444b7600186daee5de7c5d1fa23260373eba12b1028e34886b41e60e40186cb99477e6c6769cd7ee7c0f7c864486, 0x1b699f, 0x67c366b9f0be47f66e381d38b86abd08f43534dc8cc7e711a2244687b624),
  (0x5a6318268edf81c2b9d290f75409683656a6660f4a0fa770bc11e4cd20934feddda56b951df6c7d7901232885a7add6cd97244e538bc4a31f4, 0x47ed64687d64d11751d93b595bb0690b947a8a06238436e7eb0f7cee34de4889506f6caef75e0220bae498d8275c95640731580e77fb7af6cd, 0x4ea4fe70954, 0x2140d0095a883327b81ba790e1b8317fb9aa04b0926745ab0d2e7d6433)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r521 : ∀ q ∈ F521, Nat.Prime q := by
    have c0 : Nat.Prime 3666321961 := by
      have b0 : Nat.Prime 0xda87a229 := Ecpp.chain_prime
        [(0x366944d, 0x5ea18c25, 29024, 207863),
  (119302, 92463, 156, 1217)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 35806575047 := by
      have b0 : Nat.Prime 0x8563cf9c7 := Ecpp.chain_prime
        [(0x753ec7ea0, 0x58ce5527c, 20946, 570699),
  (0x15bbd9, 0x191854, 529, 2764),
  (2642, 2706, 17, 146)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 126854701421415423005722221258913923293159222203492610698334841539835196684373491147518873602321681864863267650007849966793767819786891771387858321107220130411597303756242483224394480318610098387 := by
      have b2 : Nat.Prime 0x14bf5fbddc04d6e1ce34c866ac3065edaf6b71221e15d5c63a55ed1 := Ecpp.chain_prime
        [(0x2788650950aa6ed16775bdebf1a12a156a9e172d9e747688742232, 0xfa666420108d9f99645ec54175508f0c6090faec4bd37b33b18a8a, 4044, 0x5c8217fc0054c1952e756e73cdbb),
  (0xa8dd2d50abaa496fd64a3ba619f959eadaff846b060aac70fc8, 0xd0ccb44d9887b107ff29582e7e28534a593fd6bcde980614e99, 0x69084710, 0x18786c2fe6872cc80fc253bd9ff),
  (0xb10a4b1db2be0ddd550af9ad09134c3115c7e2e08ef, 0x210c3c0b0a4bfdde2b3818119aee6bd4056ac31d1903, 962, 0xd27b237806ffbaade63681),
  (0x7f4686acb036a9fd6b080aedcf70d1a4ff085d4bb, 0xed36b8e6ba44048f4bb66b96db0d078622207588, 544330, 0xe3edeccd832ec9bfa52c1),
  (0, 0x98b97b238f29ee771d63f308786e60996fc7, 0x262e40, 0x2a48211e463e32af0c7),
  (0, 0x60fdc9e37331212644884001f520716, 0xb7bbfb, 0xb64d6b594165eaa6),
  (0, 0x375f4697d69e6620b9fe0fffe, 0x38304f664, 0x1de3790202e09),
  (0, 0x4379d0e1d1c77d5d5, 0x3782aa3, 0x8895ff18e),
  (0x1623db0d7a, 0x1098d4f552c, 513982, 0x3b66b1),
  (648175, 0x228c29, 159, 5360),
  (16150, 10948, 54, 693)] _ (by decide +kernel)
      have b1 : Nat.Prime 0x3273284364d6611b37f8c259a003a0609d007501fe511119a48d62a2a369e86e1e7eebaba4260f0f7935c2a0b1edbb746e36e831e5aa453054b := Ecpp.seg_prime b2
        [(0x222d220586d54773114782515872fe79c6af3b944ac42bdd6c8bdf200666c27a07ecc9ca145a816d3fa26e49ad2d53ccc4cd2384a79bcb9b703, 0x2a3627c11938cffebe6a1d69d3aa7766fc7f751444a9b3d731b95908d18747f2f53b04aa4495734fe3f49573200f029405c6325a81b45618e84, 436194, 0x7207cc9636c416d357828ecc4f44694249a1dfb76a7e10196e23bdf7b7),
  (0x1a1b1e3b6cd2223c6c0b5d1ac57eae8c0af78cc48697a3eb1550eb09b5e4b0d123e33b58cccda541393d90ff4cb108b9c0bebc8fa0efde, 0x929f67836d7d9519b71a7f827c905f74e3e65588cc049ae3a7bf8abb2494d6a34b5ce223e58bc8f84469e6c867b7692a7ceee89abeb48, 509744, 0xa6e778e064e1f7ad9b83301cb19fa921429a39384aef30c0acbc7df),
  (0x127188925ee646349e3a296ff85e110d6c42a0ac0066a532cc72d09284f5fcb349fed11d5c1f946cd0895dc54774ac3df4cc4d3c3, 0xb820316488032b07ef744f9592af8823bcb77fc7bd1f5932521e6993a510e1e57260cfeb04127d3d720d008d93a65a84ec0fe9450, 936020, 0xf0c3e4173fc34bf8d7f8e624c82bc22ae18e61841b1041a9c7147),
  (0x9a26adb592a690d04cc689c9620e24e6274cb9c37beccb7bd165b2ef70a628c0fe86a3adf347a09912a77dacb12dc8d32e58, 0x14cffefc2049e444a23852be25b358491bbefbaab9c9b61907fbae79f1e14da730c03d1b3668a477d4b015a5547e5f459a22, 1432, 0x497977d31ffd0762f45cf08b3485af78d82887a59713985d41f),
  (0x1ec8b811382b82c0541755abd5623af015674c1dc0949d724357dab9ff6ab8dd024ff8c2dc32618483de717794c12bab55, 0x2551c7f50748954f160f165d2190ee90049bccb2cead4ffefcb4982816ea2f94148f88a0af58bb7d0c1687548f3deaa916, 0x2cf38e, 0x1cfd3fd61c0fe0559d2f5aaa0e312dbe22e7073ae8151efdff),
  (0, 0x924e184c8548166a6ecaae57894f4f5a2e9a09ec0270e545f55ab13334fba8f6337869ad5b7bcfa115002bfc6c1c, 0x70b75491d1fb, 0x613f1f14335bb89819ad4c0dd0345a06bbe90641b62491a),
  (0, 0xba5f0f8673c850c4732b41b0a3ba3b6d9c8eca9c6573343805413b6763baaca0c60bb4071473623c, 0x69845d67, 0x32a2e9587879227be1cf021697be031bc9352d566),
  (0, 0x4b4800b80783a8c5937c03a75a752c2a02fe695c314dc833a0026ce140e02a9ecc99faaa5, 0x10316135bd5, 0x72e094f4066e625e231b8888a4f03a0833d7c),
  (0, 0x2d9072f260ebc5876ffe5bebcbe935b0dcf462f1e5966f8d9ae1be68f5111ff, 7, 0xab7185d9890fd96d2a7c3dfee9e2303e),
  (0x441ed05dd2ef75ef1fc754fb29790af54120fa47ab9f247f260106c89290d1, 0x155f4ae1e36ce0d9700e2e9a43105ae175145c4db80aa1cf7a0d2d7ed85077, 0xaaab9fc8, 0x3afc823296fc5c8cd97c6f382dc5ea73)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x1bcddb992a1468eafc2dbaea1dd8156f4b5267d728cbf887a7e6feec5841a85400d21a125063e9abddfac00134e7db048980bf4fac1a96ce06492eb69c4b393aa33edf39a0043f4157058ba20b0f0348d3 := Ecpp.seg_prime b1
        [(0, 0x2df212093a65b48319994e1fa6053549ff043a66e7a4aa0bcd81035d78b84001f5bfa579572b3f545d40337b0503f5274487056abc85ff28b4f6491b32838eb72ac140ed03abe8ba0e1f94f1e721d9803, 0xe552348d, 0x6986d2121d16eb9882e62cede8de9ffe51d10fffe62467709c77398465eb324068726dd3037c57b50),
  (0, 0x117e1a91648842acc4c01fee5b231af7f44032cbf6f8742b6a862b05c98f6550a6a7aa888434fd453f749f2ca98f0cd96528867176dd362b2b1878397e4127e53a48b2a8d38095224ee19a9678, 0x37fdd4225237, 0x4e5bb8640e69e31e1db62b19f7dff3b0873b9246786090c97eb7e0d0cb337b14d3fc51ca56c04),
  (0x4253240a8f51ea61d9a26236831aa7f74f5fb153be10343a49292523aae910bbc87e50e27d5f0c9d5e02ef02ea50bd865e329ea26b19034aa6f4abd00c4d6da5e0c1c991d026a4, 0x4efe66897063c51e0810c2006a214afa979330ab7fc725a895c4cfa8cbd127dc274fe817d5201ad67c6398f08171867f1f84e0897b64e437b49b216eab0c30d496947446e0b76e, 458, 0x2d816bd2075e39a85ee2dfcbe6bed7a9292a1adf822940f560af037ccb6e96c17a07b89d),
  (0x40606f7b441fe09a8105ba067c65a869dd933ebb79036e655aaf60ea518df688e893d258d863a892d5c8fd12d541ec5047344a0d9c76f81cfab105d3e68a17c4cea1e1ae845b, 0x2a790b2d7de1a477eba17ab00006b4b1fa59f8f3dd38451006a58bb417e0a3a2260365d56ee3f7d686a452fad6d3382b9256f3f741fd697c93d5e55a36f492192fdda193cf22, 0x582be2cb, 0x31c933f649232c8cd20f0b02d899b62975b99ad1d7dc6fd10745e1f11cb1d139c6d84a8),
  (0, 0x3c4fcdc2eea63cfc4962b38c7c8228f1a211a70338075615e2248ae162e53f9418955000ec7df16689846bc3bb2929f02b18010995737d12acb2306fa88b98f99d57, 87204, 0x2f4891c69558f5a131cff5b3b81fdfda46751765481c601b9e4735b5ba993073bd),
  (0x3de2d6dc9c360714da7365e9d0fff1d92c4f98880ff7cd662b121462416fe8c6555dbf3c0ccf3ed7069b5c6977e43601f5c37210a4b8f294bfc0cf9a7d2abef7, 0x5bf939b6068fca1a8cabe28673afdf7550731f0d1b057796e26b98b929bd71c298df261cfcbf605312f250cec04376df96178e92ef93661c088d77947ac857bf, 182709, 0x3331af18a975db88d554bd4cc629497d01c406a67045d05a26edd5f8675efacd2),
  (0x3d5c9d407026b1df4f404b7f0ecaab9ac7fe6689fa798c00320e0bd4c1d1afa6ba3a02dcf248adaa0f5209aac8283d4c04969bf72fb3e583c7003431c3b8, 0x1aeb5cd34a9c77401add19122e82963ddcc4943843e7eb6c8d1f86f3481ae5f7a4459ff00b12f4760b5e23dd89163740fe284bf1b02909227d4b19f1022e, 0x13b07f02dd, 0xaf4ceb867cd21d02d56fd91938d1e5e8b396ee8998fcdf47be60dcadf04fa)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_nil _⟩⟩⟩
  have r523 : ∀ q ∈ F523, Nat.Prime q := by
    have c0 : Nat.Prime 563 := by
      have b0 : Nat.Prime 0x233 := Ecpp.chain_prime
        [] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 225889 := by
      have b0 : Nat.Prime 0x37261 := Ecpp.chain_prime
        [(107849, 6635, 204, 147),
  (16, 518, 12, 93)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 306587 := by
      have b0 : Nat.Prime 0x4ad9b := Ecpp.chain_prime
        [(193657, 234025, 114, 1323),
  (1548, 1840, 16, 53)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 715834581677 := by
      have b0 : Nat.Prime 0xa6ab10e2ad := Ecpp.chain_prime
        [(0xe2fb402a0, 0x3f79ba3a69, 187137, 0x22d87a),
  (0x27e9a1, 0x282e9d, 756, 3509),
  (1895, 4171, 33, 180)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 10418196554442817047806293540750981 := by
      have b0 : Nat.Prime 0x201a8209f9a12f4aaa24e38ea4685 := Ecpp.chain_prime
        [(0, 0x161cc06cd414b9069abfbe3caa531, 0x106b0270, 0x370890b84c159eb),
  (0, 0x5f641ebcb55abec821526, 0x1e80feef, 0x54bf3c3ec44),
  (0xcc9410af05a30e, 0x819c31c89c153e, 448785, 0x3b1b1c66),
  (0x15ab3ac756, 0x16a31e340d, 104777, 997366),
  (770953, 475444, 468, 4397),
  (2973, 1814, 14, 143)] _ (by decide +kernel)
      exact b0
    have c5 : Nat.Prime 92652652358338027441793024490911721607621 := by
      have b0 : Nat.Prime 0x110481bc2a86b85bf1f96ef02008ec851c5 := Ecpp.chain_prime
        [(0, 0x10ac42a8a7bc77d272d1deace1168ab7899, 0x131221, 0x1f1fcb44ff8ddb1afe),
  (0, 0xdef99f8bdbe91602b8c030aef288d, 24492, 0x19f4e485c9a2f79),
  (0, 0x139caa701bfc19d00f92ec0670, 40197, 0x131caaff334a1e),
  (0, 0x284e726ca7787b154f11a3, 70828, 0x1c49a4ee8585),
  (0, 0x3913a7a580e0a19a56, 0x2055e1430, 0x9a53167ef),
  (0x191c837dca, 0x7dc5be8c2, 115334, 586805),
  (607524, 0xf4c2e, 399, 3078),
  (1762, 2088, 13, 212)] _ (by decide +kernel)
      exact b0
    have c6 : Nat.Prime 323281867970993977783809081897877479544850652894137062773178465898647806746635511493120926634064979187016427070659173 := by
      have b0 : Nat.Prime 0x83467991513a456339ebba6cc691d73407563d4c82510536923dc6d4da40ba7b60583da640cf3f6ceb87efe43cc219a65 := Ecpp.chain_prime
        [(0, 0x9dacf6e68f181c51d531a954af96c1b11faa549f6b1d92e2edf48f2770bca04b50ea7850fd4f88c2338f383de333996a, 0xb6a086ae11, 0x2a4cdeb6ee32841f8cf202f40560d25d925a745b3bb4d578c),
  (0, 0x6c72edc47f655192d1c5b7d69af902e5a51760d1b188b3a95631fefdf65d0c589ed99bf8fc88b1c877c5bd6, 0x1d2d700, 0x83fea4a9c3bfacd4de7d6aebf3280217d63a844f4b1f),
  (0x1d7759b58d88c3ffc8790780f3e4b3cf54072e9b9807faaaea6e1ef3ac210abc80843ee04974d9722, 0x43afc7f21130596ec7d3b09087755015f951d42d7cba71da9b3ed8eecdbf1de0eb6a2ca105c563f93, 0x7d5f51e8fc, 0xcfa3aea00eaaef4e12e950ccfbb31e663e52e905d),
  (0xb1037f766cac774c811bafa436608815a6044794851ae854bfa8b8ff3a689e0c876166a, 0xc45b157357aa49c44eb7b5f9f9e3ac06fd22821d3fa65668de3a413c458e670e5cacbaa, 0x556fa94, 0xed33c6db32ce2451cdc919033b7950943211),
  (0, 0xcc089531b972e6f6dc7ab573442a33a41b1e14c0e4e4a99bba3f8d3ee7bcf5b0, 243187, 0x6a1818c8d9ca7f365a4813bf8f8b4146a),
  (0, 0x5a552e86af2056cf404a394168fb9b1352f41a7b399b5a4042fef6c6078e, 4107, 0x702cfcc24a2f6916bf8e1e6af7506e),
  (0, 0x7316b1b03da8d807b793a1689f7f3dc7346aacc320f5b41bbb23797c3, 0x88350758d, 0x198c00e6d4ecda5cf96bdcc66488a),
  (0, 0xf417ca84de76cefbaafa4416bd6c8a698ee9f09946a31333, 0x125b8370, 0x1d13b4f59eee90d57b72f8393),
  (0, 0x10c785782498aa5de0bbe5d42f763062cb7fd9acc1, 630691, 0x1016934d8730f87ab21444),
  (0, 0x123b6007893f9537cd43a635ad151a5e46e02, 0x3cb253ad7ab, 0x62b2baf77015b13f3fa),
  (0, 0x31f0620eb0f78d5959e3436199, 0x45a4d7213, 0x35cf70fdfb3c4a),
  (0, 0xf926015498553f8da, 0x9d2768b7, 0x5daa24988),
  (0x1c3f4c0416, 0x3ef3088f0, 139259, 0x165bf8),
  (0x1226cd, 793008, 168, 3125),
  (2645, 7592, 35, 232)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_cons.mpr ⟨c5, List.forall_mem_cons.mpr ⟨c6, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  have r547 : ∀ q ∈ F547, Nat.Prime q := by
    have c0 : Nat.Prime 1777 := by
      have b0 : Nat.Prime 0x6f1 := Ecpp.chain_prime
        [(1710, 1405, 10, 161)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 748371367 := by
      have b0 : Nat.Prime 0x2c9b3da7 := Ecpp.chain_prime
        [(0x17898f4f, 0x1fe02a4c, 6824, 20833),
  (20958, 31865, 78, 1265),
  (847, 585, 9, 186)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 104001413863 := by
      have b0 : Nat.Prime 0x1836f7a2e7 := Ecpp.chain_prime
        [(0xd9af243dc, 0x538930e11, 93367, 0xfe8d6),
  (493557, 509754, 150, 5147),
  (4750, 207, 10, 213)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 545012941449887 := by
      have b0 : Nat.Prime 0x1efafb6c5ea9f := Ecpp.chain_prime
        [(0xc31406dd5e0, 0x16eeffd1a6a06, 145272, 0x4276349),
  (0xd8c0a4f9, 0x17f6cdfb, 14513, 54720),
  (91996, 218169, 200, 725),
  (800, 928, 4, 105)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 18969792870295254937433709703595027 := by
      have b0 : Nat.Prime 0x3a74872967473696912a0c8f40413 := Ecpp.chain_prime
        [(0x3882809618933f125118026bfdd74, 0x36fe1dfa95d85c69ddc06174b129d, 4, 0x578991e9f7b31f9),
  (0, 0x146270bb8df86572a1bc899859d2, 0x150f20761, 0x351cb884b5eda1a),
  (0, 0x78139defb6d65c669fcf, 0x1df2f0, 0x285dcea4b73),
  (0x1220b7fd408b2c7, 0x1024a816a29d191, 0x4a12c74, 0x402a376f),
  (0xc189a26c, 0x1ef69aa7, 15608, 317465),
  (94749, 63658, 252, 2017),
  (988, 571, 16, 153)] _ (by decide +kernel)
      exact b0
    have c5 : Nat.Prime 23776763267381090759847375174634572660954764428121358779851278617939 := by
      have b0 : Nat.Prime 0xe1c61c1b6ae80b8e8a0be5d4e965ade5e77ef21ac371dd2411cb8d53 := Ecpp.chain_prime
        [(0x2a89be4a9cb5ac0bc178f337ac0d3aba82ffde922aa54f12f5b4347a, 0x62a8e3d3d9100e9294ce55ab485e6b2a988dd531f2968eda28c2aa21, 0x4243670553bd, 0x10136c4f3e73da63069026712a88e),
  (0x2e36476a957d031f2ebd93de06602587b5d69fa8baa22, 0x307fdde437bf782776e2200eb3ae357d637dabed49bd3, 30010, 0x792ff30f46e374ccc84af55),
  (0x34de89374315a0be3f13bfba19001d1d5cdf8b768, 0x35e00ac900a8acdc7898498ee4186c5c6e5f701ed, 0x70b4ee1059, 0x45c5b808c618510dd9ab4),
  (0, 0x988c5f0320230394b090f45caf98837, 0x1ec510c16f4d7, 0x811912a2558a4028),
  (0, 0x65bd9b66213ebe71465, 621271, 0xb8dc5f604c),
  (0x49f2ebbc138e6f, 0x855a96c44c66da, 0xc8283c, 0x30d54873),
  (0xf433c53e, 0xf2ff49ff, 6183, 250580),
  (429795, 348356, 238, 2621),
  (977, 281, 2, 63),
  (1380, 912, 15, 64)] _ (by decide +kernel)
      exact b0
    have c6 : Nat.Prime 75808911083961690360417750388585160628633728600773891903116678001847077588713433267 := by
      have b0 : Nat.Prime 0x9fd6a88babaa9597dafdcd47cfaaf20be3aabb477418b0d9b96648da590d5839968b3 := Ecpp.chain_prime
        [(0, 0x3cb3a861005c8b19dd9bf12dabb23db1f9ded47df10ae8b6bd3cc0929564ef82b5cb8, 0x54f63b04, 0xe0af68d5cee90d80db74fe6be10f5234959),
  (0x19e73c17810b11a6d0f8db769858fe22b8ebb4810126d8c2e2bc39d6532e80, 0x1a50baa6ee27212aa15aaeb8bada48ab0ba7c729871e7205dd8e74e7dab577, 342, 0xcfe04aabcba2d57239bcf5a646d6f5f),
  (0, 0x131ffbe1d0dbb129ee844599f4b412e6ac693c81505b4fcf628b0cead957, 0x97c63494, 0x119cbbe1deb08753f2792dc1e6cf101),
  (0, 0x149dde27467312952b0e11a212a8daa5459cf2463905f46926f7, 0xb56f65c1423ff0, 0x157786143fff5fa39d8349d8fb7),
  (0, 0x6ee6729e3570fe1613541637df29640bfb68d, 0x431f5d104, 0x1b79f0b617013cec7cd9),
  (0, 0x9b06513cdc03bd70c0d63956cc990, 868, 0x667d57bf4948ee5),
  (0, 0x3704e03d6b5a981148551045e43, 0xfc7fc2d, 0x50427712ad5194),
  (0, 0x20ecad9a63e7109f9061, 0x802df1, 0x92ff17d7ba),
  (0xb0bcc1954e921, 0x2d234a1829207b, 0x8d0333, 0x1402906c),
  (0x6c3cef07, 0x684e5271, 14285, 89336),
  (34970, 116274, 244, 1447),
  (338, 204, 4, 143)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_cons.mpr ⟨c5, List.forall_mem_cons.mpr ⟨c6, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  have r557 : ∀ q ∈ F557, Nat.Prime q := by
    have c0 : Nat.Prime 53563779143263213754862638009468737 := by
      have b0 : Nat.Prime 0xa50e5f0da612a63cd1ea38458c741 := Ecpp.chain_prime
        [(0, 0x93140afb9416ec84965df5f4e1395, 0x1503b5f5d04965, 0x19f8bf7594978b0),
  (0x513c377a2804a1a2, 0x2e8855e66c623f0a, 0x3f5c8c0, 0x14afc7923),
  (0x12309d7f74, 0x13d3b3d72c, 182486, 974073),
  (508371, 193308, 412, 1289),
  (1611, 1208, 12, 105)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 7516041202205203365829856242410078083 := by
      have b0 : Nat.Prime 0x5a78971102de508707bc65d7ef23f83 := Ecpp.chain_prime
        [(0x47ac2f26edef969f667e067276023aa, 0x354ea2380eb1a4a831ab6639f30ee37, 8, 0x9037394c178957c5),
  (0, 0x2d75fd7e01be1e0b3665807e7a3990, 0xc6bcdbf67, 0x328adb60d9b605d2),
  (0, 0x5a98ef438768078c0b00e, 804, 0x5ceb4fe12df),
  (0x37c3390822c8d3888f8, 0x2aab1424a7847bcd391, 0xbb20700f9, 0xa44e2285ec),
  (0x5d3ae4e2f7, 0x3b4bdccd20, 269757, 0x25c506),
  (721103, 199004, 232, 2551),
  (1269, 3262, 40, 215)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 82602029648398188445386287742234111403 := by
      have b0 : Nat.Prime 0x3e24927e1abd5de24884c209ed47adab := Ecpp.chain_prime
        [(0, 0x9d79d0c41a6a30e0ef9faf712d412f4, 0x4b50e9594, 0x26eb374de9ba4f01),
  (0x87d2879b93d67ef457bb7fe, 0xbc68e603959709de04aff5e, 0x37340b104e, 0xc5a37301f2bf),
  (0x3545e5c12af5d1, 0x342d68f5eb7837, 0x3aa0f1e, 0x5268de1),
  (0xbc37f4c, 0x848a540, 5480, 69673),
  (5461, 9274, 52, 893)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 43170824554563778543954012893292726573573914583070159291706566047481518155928638841550438499893617689248620663398493 := by
      have b0 : Nat.Prime 0x1187c8bb8a98b369545e1cd7b1548713245fade866c881da03158c23aa552f03ccca27d9011b7b08930f2109543b5e05d := Ecpp.chain_prime
        [(0, 0x5ae0ed05e16d019c048d655fc2e47c3f5ab6c3eb8fa275a2fb87afe966b0be5b8af9111d101a9bdaa71e29fb9715e1f0, 0x7e12e5, 0x55dc366a506be9570d3399b425ced27db98bc94350fabd414),
  (0x123fd8cd81cd98d5953a8992456057a32333814debe7a7f4b174f865e2580c46e7db792d0f5176432f17c8d33de, 0x1d514229abb0d951ac07c832658006446fc08b41b0f8783c7cdeff22ce534e81581ff783566a02b2e3b00786c09, 0x4cc1841, 0x11eed27021e62f2363a1270524ec2e6a6b83e55eaf9d82),
  (0x3114d4306818058101e34790ae03f03e4b80af5ee7ce62b5376b5a96fcb89b059cac0bfe33675daf43b6, 0x6d2eb613bd0bb9acfda497c1f56d62e58240705c8b2043868fe2508071aca611402d410211b27f040126, 0x485752cfe20, 0x359390a4b4023b2067de81c96ffc9cbe3161c9aa0c1),
  (0x4f1a8641aa8718144f19903a18312aa5b975a577c622c31a8fcf93178b80534fe17525d75, 0x169b0e664fd06ee8b20050b88907b4af73446727542663aa5caa800cfef751d2a3432d106f, 3, 0xb222e97b5b517f24d4b80b24176462f1b6814),
  (0, 0x88f63ec7458d3ca4ecedf405f9dbfbe4f350d4a6d38db755a6eb300a7615c9e1e8eb38687, 0x9a8806fb66b3, 0x335ed03fb0d4a2725d6886546d932fc72018c),
  (0, 0x1515b03fb03ca2c5c8ab20df345c2fc78c873277d84622033f1337dfb0b04, 4617, 0xc4bd83ba804046faf7b79ab146e9a8),
  (0x3a1fb47d90aabe2988e34613b86dc222b695b6768e6a8dc45c6b371908, 0x4ddaa721e46f6bb395ff6516b2416e1b31c87f55da12c0f0b5201e39b6, 963090, 0x2b914810e80689b0d2fa0f50fcbd29),
  (0, 0x84e5d20d0c1bf269d8eac9799119d7b8adbdea733d9c2de4b4dcb, 0x762106ab, 0x80e1c77a855cc9c46e76cc9cfc8),
  (0, 0x9eff3ba78e7bd34fd85e113aad7f29b6731f359542980, 892, 0x1873af3adcc7a90a5d274f11),
  (0, 0x19881ba10ed9eb5d85293425925dd33251bec02991, 33123, 0x38220a2d554d7da208dd12),
  (0, 0x283780d00e6cd6527289c0d9166e3c755a2c4b4, 0x2c63e94c83d24b, 0x1407f2a14a22b8b2579d0),
  (0, 0x1bbe48c69f0399e00b810de0b6, 996247, 0x33706333506dac),
  (0, 0x19233a07c67555facfbea, 0x10dd6277, 0x393bb5bc252),
  (0x1eeadf9b14d72e, 0xe41fabc5db994, 0x33a777e, 0x15bd4ce7),
  (0x6a9a051, 0x92254ef, 4288, 92249),
  (101650, 111104, 92, 423),
  (25, 368, 6, 93)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r569 : ∀ q ∈ F569, Nat.Prime q := by
    have c0 : Nat.Prime 12101 := by
      have b0 : Nat.Prime 0x2f45 := Ecpp.chain_prime
        [(11347, 7216, 36, 71)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 83295975985520577647 := by
      have b0 : Nat.Prime 0x483f6c0d67c6c0c6f := Ecpp.chain_prime
        [(0x475c444753eccba58, 0x188d47f3d25c6aa96, 53096, 0x64148df89),
  (0x4e83a764ae8e5, 0x49ff5ed019889, 0xdfe60c, 0x856c159),
  (0xc3c33f, 0x25a8f5, 924, 51429),
  (8755, 24292, 57, 836),
  (2001, 795, 12, 177)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 35593901058734517633723601126029371 := by
      have b0 : Nat.Prime 0x6daea3130ea7704d4f8969099f83b := Ecpp.chain_prime
        [(0x29ac38b8fa422e0f0c8a897fbd306, 0xef5268431fd8943f84dba4147c55, 162800, 0x317767ff0f627b5),
  (0, 0x166915167fa6c74c8eb476f66, 0x1818d86d044, 0x32b65f3604ec3),
  (0x1bf9002fc0e62fe, 0xd280b4bb826c6e, 108, 0x27cdce4b),
  (0x207e72c7d17ea, 0x4418562430e4a, 774540, 0x4cb1a97),
  (0x34304d77, 0x37f62ff4, 6264, 179031),
  (64888, 144318, 194, 1823),
  (400, 636, 8, 161)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 280367566115438935876634762771125711453422668815131062486514382615454438561682383 := by
      have b0 : Nat.Prime 0x9754d32eda67bd4e356f596164f0fca2cf7b57dc9f02ae7b778e458363e6c6013cf := Ecpp.chain_prime
        [(0x4f29f4fc968ad865ca6e13eaeda2fea5f0bbc2a7b8ea4a164fc4c0400823efc1262, 0x9c3b3c4ddfbedac07fbd5e153261e2f10bc9e1652980cdf9a675844947b2de8f8a, 0x79d1cfe98f5, 0x3682a98ca8e964d36133acf605ded320de),
  (0, 0x10caa0e92c6505b0111ebe87d2aa72ad96fa87932a0da7068a21b7ab9, 0x15242f961b5, 0x22cc69a2036d116e47ae0612878c6),
  (0, 0xa2f0861a4da5f76e606dce1e35bdf9a6f8c43c57d1c6b9, 0x109c54, 0x3c6a8e07e379db787af4d8b9),
  (0, 0x1d63be1e5ef97e906a2c1f0050095a888e6a5f9cc, 0x17ed10a467, 0x17af2a6e34367ca5f78a2),
  (0, 0x1cf4c92eb0d1c01e99096c7e6a81357a, 0x30cd653af, 0x37a642448f94805fc),
  (0, 0x2fa2375ae5bcea9f33c0368d, 0x388dba7df00, 0x1a1d25470cb4f),
  (0x1644b4ffdf7e3, 0xd89e3ee884797, 240552, 0x642fbb9),
  (0x3e2dbcc4, 0x1c31ec87f, 45591, 176972),
  (135186, 83893, 288, 1329),
  (298, 247, 16, 113)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 45720760315161497694605363106351154772085652231386002972936301599342973621259859343528062639 := by
      have b0 : Nat.Prime 0x1671db0acf7c7b23b4a5acdd8679a7f7bf5acd9c15329d47ecab07f8075c60819124398426eaf := Ecpp.chain_prime
        [(0xba4d6def0b45de94b28b7bf362fcb20216258d348457da3354f719b4fe14e4de2d63ee5c400e, 0x65ad409418ae335ec347e9571c699c1e481f65d6dcd62bae84cc5861c9d1296cd9bf817e74f4, 64, 0x644a65c07de2eaa4fcf9bddd9fc6f6b4a026e91),
  (0, 0x2e31e418ec3f64a1bc97a3943e635d0bd5f523ddaad9870bf8239499b16ca5069c1563fca18, 0x4b7239, 0xca3b2f746c18127a1b88ed1963120f0b9155ca),
  (0, 0x10cd6e6b8e1ee42b7308ca0c82eaf8e32d72c25efa2e09508fbc79207f7edf407c6cbb, 549, 0xd94b8ad7443e51deeb2b42b423c12ea39a0),
  (0, 0x6e553a3ebb9c5eeca95b60bab2dcf9c3b970278e94c94c680b8095d5b391a121d18, 43621, 0xc052337493c9de695b5aeabb095930c6b2),
  (0x41223466a136d04c4a005a8411df8194a0361d0ac29d8f8fba372929678d537, 0x80c28852509c1b2d9581e14dc2007791c9859ba094144d743f8009f93bc3363, 4, 0x80fc49befef124264adc75ebf7d8272b),
  (0x35578da84984b0384cd8857f8ba8203f0f772510081070feff85aa5fba60d7d, 0x1d5726c497474821532737f6c3e3194b1a803f6528c8507534ae0c1425ba6a3, 0x9960b7aa44, 0x47ca879f23d5a7eaf9b52eb6387a8f2b),
  (0x3b29f31d66dca6249f1c356739d1b4d50ce53511e89c0de427d6d, 0x4322a9c5a9edbe5fcdb74b3066352f75a2f1ad068ec6bb04873ec, 0x7c9fd24, 0x65d7c408c681777187dafee2a4b),
  (0x9c658b844f33acd712a0f0095544a3f8a858bbeb631105, 0x708ce4477937ea4ebf2da51d137bbdff493305ad118fe2, 0xf95a960, 0x34821f2a9a7013b9a960bab7),
  (0, 0x8768719e304531eee66bd960237714414235daf, 0x303e23665529dacb4, 0xd8fe506b8e6d3d8ef42f),
  (0, 0x27373ffca88ae74af5510dd, 0x1ce2fd, 0x1806dd7239f4),
  (0, 0xf9471629b53218ca2, 671167, 0x15e44c7b7e),
  (0xa5b7e021259d, 0x2a93f9ca86202, 0xb6bc04, 0x3095b79),
  (0x420f3f6, 0x3a477cd, 4237, 48026),
  (14783, 17721, 54, 667)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r571 : ∀ q ∈ F571, Nat.Prime q := by
    have c0 : Nat.Prime 10753 := by
      have b0 : Nat.Prime 0x2a01 := Ecpp.chain_prime
        [(3440, 4596, 30, 273)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 579079 := by
      have b0 : Nat.Prime 0x8d607 := Ecpp.chain_prime
        [(265179, 90114, 242, 3527),
  (2186, 4, 19, 218)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 1164394344083 := by
      have b0 : Nat.Prime 0x10f1b4fae93 := Ecpp.chain_prime
        [(0xa424988c73, 0x7bcce50d75, 163416, 0x3bd605),
  (0x5db228, 0x4cbcf1, 892, 12611),
  (1328, 2507, 40, 143)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 51826588622905609 := by
      have b0 : Nat.Prime 0xb82001fcc9e109 := Ecpp.chain_prime
        [(0x72263fa8d2d4f4, 0x12267373492bba, 0x1e93355, 0x1e0d67c0),
  (0x1654e79a, 0x7714f6b, 14477, 196722),
  (66448, 102057, 116, 1529)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 69179370134379301 := by
      have b0 : Nat.Prime 0xf5c64546a51b25 := Ecpp.chain_prime
        [(0x7f075be1f72849, 0x9431878d136107, 160056, 0x571a923),
  (0x25841ef428, 0x2ea104130c, 95128, 0x1e6d59),
  (0x444d28, 0x405443, 651, 10566),
  (6640, 675, 31, 186)] _ (by decide +kernel)
      exact b0
    have c5 : Nat.Prime 10101861715292380339637150275992956979308656117687563506333378314076947837382756551232525982268999596309993900720987704443175571089989466953873809371034725018314923525608599451821 := by
      have b2 : Nat.Prime 0x1e5dadc5f44fc0bb2110d5c53a56a7ab6f41bf001ffe6fee6a8a40c28b16a15f0ed1d := Ecpp.chain_prime
        [(0xba8bfbfd5c0175010e1473c2260bdbad09c758e47e3f442121489b666d7c091344c1, 0x8e3d67758e437a197d8cc6b32056b92572c21433c52ed9a6163019886a2fc9291e30, 0x141a89f471a, 0x6450587e53b96e81164caa1af1fcd683f1d),
  (0x8b1fe6184de8780a235a7c796c3d54dd707de3c50859859903ec2ff321, 0x117cd809def8312ad4b24310198e3a561b5d4dfc963077a39bebed5c23, 0xa371f44, 0x62269e1db59ccf3b96f74bf4ab7653),
  (0, 0xc24a7f904f5f6a33fd73445544585895042a68b26da0fae4b09, 0x1c506137d, 0x1a3830cd85b2e1c70e01d810e10),
  (0, 0x87ba4253350725213713175bb399d0631232013b0f2, 0x151e07c, 0x89b42ae8a8b6f64bc6320f),
  (0xcd954396b0f6418fa10d2a33283ad02c7cf19, 0x3b56e9ec692b3ced6053a684165976f3e77a4, 2699, 0xcc25accd47c2408a6d2),
  (0, 0x718340577b2a73aed4ded49f2e00d41698, 0x32f3c5a97, 0x18d44d6649caeff7fc),
  (0, 0x60c393c2338e37f12062b0f56a, 0x129e3f4, 0xac27cb5176add),
  (0, 0x5e122181c1624d27bccb, 0x56f7dcb, 0xd91ee3b8c6),
  (0x907b37aa47897, 0x120d2674e178f5, 0x1065362, 0xe52131b),
  (0xb7f64f5, 0xc106abb, 6761, 89650),
  (30051, 16524, 87, 262)] _ (by decide +kernel)
      have b1 : Nat.Prime 0x1fdd216a617ffb9c65c8df88f9152bdd2e039de09645c83c2e07548231ec1f707881cb93d2d7824fd9875433e7e91ebe76ce13ddfb4af151b7 := Ecpp.seg_prime b2
        [(0, 0x12b5784d4829e3863cb5e7cbd8e2779d82823ca292c0a210a2eb8879eab335df49768edfcbb3e7c504c1323a8382a71f4aebd05c673132c358, 0x2c65dd525, 0x1365a15d1e60958f1523e77865d30cc1f3ada52760df7a368d5b6240d2),
  (0, 0xa9211950ffdcfce1b076c7f830182eba75c66dfa5777578840845a25b3f4a57615c980fd0d9498d430ee2e0f9a8ce3d83d3668b2d, 267249, 0xc46b852b90617b5ae6cc9285acc1ca3ba5e9615c3086839dc9b96),
  (0, 0x1ab33573714466aca75ea6d1de8be9b74c3c6ac7842f8c4ef5a3882d4b77cbd8584253c90a23afb2ef161a16e4fd4c3996611, 2709, 0x720fa43c8f264fb5397b817f451343a6f20b61d8f86c0c2af9e),
  (0x4e73f698f7ca839e01d2b9323a10fefeda5dec212bbf398e37ebf76311692542c46480b3a64766c8f7becccbe83fae355, 0x2a76285e8442f9e387f6702f07ec589ba53b825cd75f7cbd19cc8673d1bf3b99c61a5d7e3858aff61db23b1858751deba0, 900, 0x1bd718773acaab0188fdff67447201ad719f1844508c3eea6f),
  (0x9655700ed99f3d7bacfbae8c0f51e6d157b1b48471d873f9391f98438d267ccfa1d7830b231c8177744ab1b15099306, 0x10518e39639ebf632510f53bc3523ade0a76826f03329a82e3fb5b36ff348f175999177e77b7b510e33aaa1247948518, 0x22cdd3a, 0xdc80d0c639f4a22f3baaa59359223072b880cf13c0687f49),
  (0x760e8f29557c49771415cf187a7975a420acb5199fd24b947a13d10cd125eff54baac7f026e1adae1f6909840, 0x58ee9c8353f5752c99f183ad86e8eeccf1495ae2e38b6099b2b34439fe61ee69778606d99343362d05541b495, 1297, 0xb92c65c6a0e7c5acce68c5991c0bb5c5d961cd9171358),
  (0xbd8189b96b470e2e0760b346a02e9244e1a1df34e00559c4f5e7981f8e5b255fc4d153b6714ab10f7a7c08, 0x7518723182fde3f590d591ba6fd6cc98a2971755c6319c3f8c3fb6a1754cb67a9e0758db9206e2f8ced005, 48400, 0x687b4aa53d663299d696442c0809595c53823085d697),
  (0, 0xeae0e6f6811d49e16842fc4c1b3a0ead02a9624d6845e9e86b393d9e6db464b7d9205ded948ff33044, 48, 0x2d1d31515fe2fedeecea642e7e449c6c7df69776f3),
  (0x69a8df73e3a0010f5362906da0e2af2542a687da5162799f96d54cde35a982dcd42d017d1e2418c05, 0x983717b37b6317019e845e512578880febd39121e35e7884e089a4ac478379e4af723470405d20a22, 0x49e5a600, 0xb0a25d2ae4157b8a682dd25c0d2b2cf6af5d66ddf),
  (0x1751dd8dba419f08decc4dec3bc6da70aca35eb240bc01d3bbff116459cbeaedd7a177932f, 0x26799794bccb83172a038a764c21ce4782ab6fd0e02efbe26bb90df37ecf0df21b64a1dc8a, 0x172d50, 0x145767f80e64b9294fadbfb48b23b758115f87)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x9f8b974006dece4dc66970245b2ec1c7a7381cd1cae7ffdce4728bdaba8699767ea1fdf1063b1ddc2e80e10f0222b8c3e8c43d4b639fbecd6affad013f85214b9606c1ced01f5e73f8ad := Ecpp.seg_prime b1
        [(0x318db6659f9f6d51ca89b20a876eed7b85d80bd42ed389a5727e530bdb742201b8858da5b2fb24663eed3de8741afa5f78214334a09c813cadd8f9ce926833c1c1e1f66081772e592e36, 0x53ff4c65d01827efd7800bc146f0fd9b81d625c7099be5a797a19ea73e2d4f2238da31387a8de253b1e40620e600d11785dca3216a4a052320abebb462872ae40781624bcad14dcc1c6, 11952, 0x351e86a056dbe051465d6b9ec9a737e4cf0d960beb94ac24ecce10fba3045c3c839920984e3),
  (0x10370eaf22e56306e67faa4dc886fce0c0d800be50305f1fa552f75033586408136678b949414d074995789d736d702d992aafbd0c92371705002bc47c76c5ca93ff0d7c330e6f1df, 0x149ebdd91e1c5227de4ecc368b67e0e6b0221e25187fe0d545c2a2f9b24619ba5380d58a95491609c944e8c863213580901228dec4994f37afcab2c67e1c0c00598b1dc4945fbc677, 20, 0x250413f35ea663ad1aabe3b67fcb4117ef944faa4b4b06ac855ec05296119c3c007bcfe51),
  (0, 0x18ad8eef7ab10a3f6a38a655a5b1f1674ba58c102f35bbeeea57799d281aa8370a6eb01f042a3860d6af0e027a4e17864758275ceefa2ca40820ba6aa78b6f693cd7f2019595a9e7, 0x8ae3a98a850aec, 0x2e06038dd5fcb28c41f3f60d0fedf1277e0c266813e83c7caabf121a6949783c4342ddf9),
  (0, 0x3505ce0fd6261ac1b9cff7846fee7db70533e79e89b66077b274cd36bc2bb8b2282e44c03b1f966dcdc10f1289f060debfdc5ef3aebb63f1f4890cb3d81df14008, 0x2ff53e42d, 0x1905f54f22343dacf29ef22adb5644697f236597f0bcb4a63df61f8d981a6ca446),
  (0x6d5239fb73bad92be4e5f36acc443cc192b86890181c304b8d087bd1093b6145484c4004f9c40cb6acc0cb365ed40f96317f973a068448a0d40a30dda, 0xc4855c30d76f8b801efd4dce674af56af1ee37fb86b7a018857fa71d7b857e438f4a6e433ca8c1f7542df514dfbbb01f2abda4f5ef9dad5b479b028e1, 90, 0x140c602a090ca35487106b6dc3ca36eff4b0bea9497b85dc7c52dac8ec3589),
  (0x2dbb0fdd1f56a716e55257b17038bcf1e5128947ecd2e22293c43250d81937b42d3d9da36a19b463f0e02cb35d8a5405d7d06bae21d931dd2147ab01, 0x119dff341431eb7021f6c1baf133ae23f75d69dbf8ff9c7cf7c37537c2e26c3548a58eb16ad0bd5f2f83f36421bf5aa12e8947ee97567f7f18b619e, 90732, 0xeba2695ca429019c9338fa49c0ab8e16835c59c88e20931ae5792e58135b),
  (0x2257a449dca0c47a0e5a318036c87986258d717b009113c5936aa336d2b22be7b32e112a2cf215555802a49a28b8ad88b3716d05d6a5186785d3, 0x274f0231221c1db84dea4895007b8c796a20b35b480e227ee8fe27b81d4e697e215d348538cda8e4b4cac3c61fa6189945d97b475d781930af95, 444, 0x14e60e3f1fe45dfc1061764bb9ccd6592c86a504f6fecff83f80513afa1)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_cons.mpr ⟨c5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  have r577 : ∀ q ∈ F577, Nat.Prime q := by
    have c0 : Nat.Prime 1093 := by
      have b0 : Nat.Prime 0x445 := Ecpp.chain_prime
        [(62, 222, 14, 141)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 1447932044030080907 := by
      have b0 : Nat.Prime 0x14181685c751778b := Ecpp.chain_prime
        [(0xe1ca3cea392a456, 0xf7fa7922fb1b97e, 0x7e7b950, 0x1373fafe5),
  (0x682888d9, 0xd88f6d5e, 40500, 138681),
  (32770, 15113, 246, 1365),
  (979, 192, 10, 105)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 171608868874990994549 := by
      have b0 : Nat.Prime 0x94d8d2d04e06d4475 := Ecpp.chain_prime
        [(0x8d969820c3db83edd, 0x67af0bc500009cbd6, 3034, 0x258472615),
  (0x729ccfcd4708a0, 0xa7b58bc6937ea8, 0x3a63edd, 0x21f53f7e),
  (0x98a8112, 0x3613ad3a, 10720, 7549),
  (17099, 29135, 40, 493),
  (1112, 810, 6, 69)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 4679858465715580416972078704975736281349052195746339141038660414743436824846711897326781 := by
      have b0 : Nat.Prime 0x968fbedbbe7ca2c09d477ea3252794edb1c7318ae14ea514e461ad6e0d20d4ec10f7a04bd := Ecpp.chain_prime
        [(0x5c6f5b262beae8c5aaeb67467b8879682a2381ef7599dd6d0a112ba55b881037c4c853657, 0x5425ac4838a54f3ad6419829e91b133413e9eca8fc1d06f59ff75720e1537cf3b7b2fe8b4, 68, 0x93d263db5302354617941ddbcb4f278ff0837),
  (0x1e6ef6f24d39a201749186b67636b8cd79c894453d92b7a96cf429424f18a9c0e411392f, 0x163f8e430ec3de1b1a5beab1d2957f184ecfab9c9ec82a4e47e5f5c4c7711a9068718293, 0x153968c, 0x186e7659bcdf000ca2ca1d48d3093df906a5f),
  (0, 0x10d211339368e9008bc7ce6dedc00ff697ca53f5fa4fe889e1c804168ec98d3881, 0x2e2100, 0xbe78b788011a6e4b2180d33d59cda3c4f),
  (0, 0x5e518a85300047ae950391ee81637c51ce5fdc4dce927da5c25660ecb661, 0x7cde1bcc, 0x151eaaa02b0122514191b4f2d6a59cb),
  (0, 0x66cc2645c3ce8efc400f75b0f3cd9b4889ed00c3e2aa56e9f997, 0xc5dc6cb0b929153, 0x42fce1671e0597392aa4d3acc40),
  (0, 0xad88ef16cf3d28e8b2d75fcc158fee69ad292, 103, 0xfbd6afbf3be72b92248),
  (0x1df20e6040d5489a4bddadcd63691507d86a, 0x272f4d81acebc9e116f96b0eed4d720dfc0, 161676, 0x1f02f3f23b942860af5),
  (0, 0x1384869642ef7ae19c65f98cb2bbe77b, 0x100b01, 0x177abe6fc03fbf612),
  (0, 0x169b8d0af7d17a5a8e145bf2939, 0x190777cfd5, 0x48d157597737fc),
  (0, 0x8ecf9448f7e8b28a6, 0x3fcbd517, 0x24eac60f2),
  (0x2f10490af0, 0xaed547343, 132950, 635129),
  (935676, 0x19a2c0, 448, 4183),
  (723, 4107, 27, 360)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 119215635673088863728249657802783457558937874885548703477278172096543101012226513217410033304811696976359131 := by
      have b0 : Nat.Prime 0xcfeb54d7807ad3c1f6a29518da194e09a69b518ed0c0f37a42a4f8666abf43b7d10ff0f7bfbf8fc3d9acceedb := Ecpp.chain_prime
        [(0xaffaa73fb562cbb3a6c2ac20a4cbeed7a90a7cb9cdb1554d5f6d07542fec616e2bce60957d2ff4fa434d99de8, 0x8117bd60bf0e6687afafff15fef3665f391bd0c5cd7707e560d470988764e66a53403c5f0b7a39d744769256d, 114, 0xb0d606ddc22bb02660b924f325218d92239c396f884e7),
  (0xcb2c14acf7866904075b765f7fedc26a49aa9ec705afc8ab32216ac5b5c36419e531471b293d4ec366f9da8, 0xf739bbac6a0e322237d3e29972e7e3e2651313e4451515abeea059fb434378db40164e00996ecdd7c78a8aa, 0xded66100, 0x716bb26c39c923eea2cd3be61886d676396dc2bdda17),
  (0xf156622ed00e5cd5ee91b2b1a432be07df056c6eaa7bb4765e2b0ff195174831e11335782cc54c5, 0xcbacd3b5e342ea9ee6c53f5d93b84fdaa0dfdf76c34215e315577b9a321ebc985206e0ebd50b4cb, 80, 0x5563c8cfba68686b0a6a143a10e623b1de177edf),
  (0, 0x4c62f7f07fa1afec008c93cc2121aa28e5a7d2b2b053a0c2f9dc693cd4f5323585a31324fab2b4, 356764, 0x2dfa58fd64c83fc0ee0c28282c10782ad610384f),
  (0x2f22abbeb4234d7970f0870f2b5ebcc5dccb826b4dd8733041cbcc4b64290386b4976a082, 0x9eab43cc241383c68112f6d1b01d2e66d4736d96e2a5ee2900db79398b6543dd51f6f4fa, 2, 0x7c67a430f582aa8ba913333bba8cb3bd44d65),
  (0, 0x3eb83fe87e53791e93b1ac1df4eb12ea6351d1577fc6adb95347cd19b9f7e51dd3bf31c6a, 0x113f4537503bcff, 0xb1da20eaf1d028d7381a011ba2c074d9d6f1a),
  (0, 0x805b47f487d7f2818e6a3b431ac32fb534d69eb68befcf6ba0f44b46d62, 0x10f9c65, 0xdf9a9d7cbc9731886e298ca0005aa2),
  (0x2fed2aa036a4bbcd26d9a62f73d5ad9e66a3ac1599ff3346c57f8, 0x543f4c37f9ec8e51af325783c0291dbfae3fe7eb21906c9ddf8f3, 1700, 0x2716fd390f1374c4ae09930d575),
  (0, 0xcc296d6a7ac9d9e33f8aac412d133031b2d152fcb4ff7beb0e, 0xe83982d0, 0x62d6340bbb1871210e1c39955b),
  (0, 0xe8524db625aae9c2f815341a7b0f57d449bdbb5c21, 3, 0x57c95cb8d74de9f77c1d6e),
  (0, 0x31cacee203614f1be295ca9cd276248dbc1da7b0d1, 262371, 0xeb114331fcb8b3bcd3c68),
  (0, 0x7d033e69b2778040346a44c39fab6bb9f5950, 0xa2b617, 0xcac10b75cb4abbb7856),
  (0, 0x15fca1f1fe1f661f7cc322e68418645c, 0xd089f9afc, 0x1831d9dd20e463607),
  (0, 0x2ccf467864a7686d7f4817e, 0x21591ebd037, 0x3af34682eac),
  (0x1397aca2cbead, 0xb6c6fd56d186, 0x59b7be, 0x432cd17),
  (0x166a5f4, 0x26f75a7, 3522, 42903),
  (4089, 20932, 37, 672)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r587 : ∀ q ∈ F587, Nat.Prime q := by
    have c0 : Nat.Prime 2113 := by
      have b0 : Nat.Prime 0x841 := Ecpp.chain_prime
        [(149, 2009, 20, 155)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 7036640657 := by
      have b0 : Nat.Prime 0x1a36a9d91 := Ecpp.chain_prime
        [(0x18426331f, 0xd4ed7d5f, 33556, 348243),
  (91962, 121652, 134, 1301),
  (1496, 1382, 19, 138)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 13249058166170065954638883746672779 := by
      have b0 : Nat.Prime 0x28d3a9fd1a4abf21e50424f22f08b := Ecpp.chain_prime
        [(0x10ba78dacaf7d43c038fa97fe8802, 0x2e6e3d15b9a62e62326280d512e0, 25218, 0x359a0fe46a39b3b),
  (0x150d1d474235f12c951a03863, 0x614effafa64ef03196744a4b, 0x8785bd0, 0xb575c592d7ecd),
  (0, 0x39f42af2d716300472, 0xb6d9b04, 0x4d049e011),
  (0xd19cc84cf3d, 0x8bc4815f372, 0x1837c4, 0xc1e5b1),
  (0x33f54f, 0x60abdd, 1059, 6652),
  (65, 11184, 42, 167)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 451504654777480332725514621461529908680110632399071787534123806875964925120699863737099864782732659889124100266729075092169882366533558604949193789517993608378275807510054738171188398074333211 := by
      have b2 : Nat.Prime 0x13d3766a94ffdcb20e5320d69ab9d162462f6a329b5ad6363c71a89c78f := Ecpp.chain_prime
        [(0x59b9478053412af779825bbf26e8373e3bb9c09d6bf30cadd35451e142, 0x10a8a46e57f44b56ace3aafd2617fdf3f1106ee06a1dbd19ac633dcc3ee, 0x4f2417ea895, 0x4c69c695bb1a2c52a40962114a47bc),
  (0, 0x2fa3ab8adaaa6e5fb9b33ff448630f43edf1bd9c1cdc482c, 0x58057b, 0x2028fe6963b23ac2dff49c36e),
  (0, 0x32cb2f5acd0d3eb5c27e2b941a4af2ce99231abab7, 0xce1f6c3, 0x399a1ba9115e91f60156dc),
  (0, 0xca7f21110a18154ec0b8bdb4e9f94094ffa, 0x11ec5f8b, 0xadaab74d6181d8678a),
  (0, 0x202cd0c0cfcdd431e6074740e9b, 45025, 0x3ca8bd221fddc88),
  (0, 0xdb752523dc23c5a896f89bc2, 0x578dc09c123, 0x206d5b9f7fe74),
  (0x1142a82fc4ee0f, 0x168514b50de964, 0x850c65, 0xc4b0f54),
  (0x36fa7ce2, 0x6870a8f3, 13365, 119376),
  (21621, 36023, 164, 1169)] _ (by decide +kernel)
      have b1 : Nat.Prime 0x4cb1cd653226c1500782214880ac74f367aafa5611e21c22b705dea9c09ee7825aadfa38c87eba77e89b009699c25ec5545a3f1b51fd49179bd9bff273e00e09 := Ecpp.seg_prime b2
        [(0x3438c0aaf35a56a17f3cc35736cbb192dd2107c86a54b8763daa13dab7f67242569127248b0a316155e35d04076b24696c73431c17194cba30fef6cb40949b78, 0xb611d43908708f1b3e1b4d05f95c7df87949eb2709a83966d6e383ef8466650f981423aa1430213329ae1c58879204df873778dd4acf8380eba5561f96bf268, 0x1ed68f6d612, 0x20c3c556c8b3f4df0b17801a0d8524aa6ac62502e951b17b1cc4a2bde42ee50e1),
  (0x967f4621c840c536442cefa14420f1c4d87c121139dd85a35dcf0a032576904908a218a2b6dd401e76b306075f3fb85af95d0f32ef4bdea33ee00, 0x14abef58e39135c2da49e990100628c5768fe3f075736d1ccbe2c77495b923ad60461dc2c844032405fc6f4277380c805f8864ab5100c7c1690499, 114687, 0x39f4bcce2a2cfc8366617a54224618323f75bd6d4172fed020a7398a3be),
  (0x4fd6d65fb669c425c01ea705602f760a23d5e4d597b40fb459d18a3ecc92f4a741ef0da0b7fd3c5b41fe9e25027184b249d513ba196ddfcd, 0xcba237cdc6ca6bc28c3ad355c62e26243cc0c63c748ba279e57353fa481cc9e1e515658fca516723286a8465661c09a55dada4c0f957a7dd5, 287, 0x1818b31a7475ae6feea61f890b2f156f6e5f4b57145ef32062e1831b62),
  (0x10e5225985bcdceed96ce523ed8d8c487df7c742bbfd84c21964d18ae3bc572049718b08d9394cf9182fafeb78c9bac8e9ccf71c607970b4, 0x11b0cc9330db3d106f4c37f8dd1238bb2f75f74cba22bb9085804cd930ff8d56974c5cb0984ef2881ffb4728c9fe4f43f2159e32855b4605, 0x20f3d0bc4588, 0xababd2f115afe437a002b7f029411a00c769946edddc964eb2738c3f),
  (0x997739f92382f64638e0fca7bf0fd6a48e505e382cfb83bab91c9ea5fb743bba1dc31a2a5b3e5e09ff0268bf08fcd813d6b8, 0x6050f3cdd92f037cdd0fb7928a5c6d8b01921dde6f6e51b1cad5c4f22819627982eb45f8b45f02b9dc1468e8027fdeea048a, 324116, 0x23cfa82cad609da1a1b817c09f6d48f3b295a0f14c53db38acb),
  (0xf2b7f632a2412e065d62afdea9011d99e85ff4babf6d84b60e4a267423ef0f2e47ca4de22461f426033ae6754b4548a, 0x3c3b7eb1f14415a6684227fce2d8b3d761bd11288d738a9543c445d4fd89bdbf96a736f2fa1948463e48090069f1217, 0x440515ddf0cd9b, 0x5858f32d74a4ea06f3e319c606f3664589ce2d64d16ae382),
  (0x3b75629b310bc4696c54a3cd731d55bac9633906ca3dce276ff14f8cc3348f686bcd2f0afe86df6194, 0x66210276f7b546d12347680aeae637b1495b1665efae34da5a48cb48394314db270c665cbbce705164, 93060, 0x29276aa2d05f3a13505e227e2c7eca114fc1a4a9e3),
  (0, 0x533395ba51a813cf2a8d4f9080fec627d9c91884fdf5425cb31b70b4df3fc18ad4c5ea863b8658, 399, 0xe345d4d1f3eae871a184511b35b7b5bc92ed388),
  (0x178d07b88edb2307c0de1b581ede85e1fe659f54aeeb0466a9bac3e03d3e8dc96992713c5059, 0x15af65a78846065f1a6c8ad81a2a69dd7c0d4903ae447b06a1a7692ab1d71727a04cba80851, 0x2bb97a2c695e6b9e24, 0x1eb70c8113cfbb2dd80c58383b9195b03681a05)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x195585a299778b206d3ff438723ee05bece2228056b1680d14db52090703e5246d73f1bd645784d15f1948a43df4aa13d3c952c50a4ae8b612de654ba80486fd67d9a1bdf0a4e09fee8de9e342eb881b := Ecpp.seg_prime b1
        [(0x1c3d19c293edf12e0831b2a7466fd536fc34eceb3459bb05ff1ccaa1ae76dcffad849a4c1c3616fa848604871dbf88bb98779491b7a29451cd8a019823ff459440df099ff59f02c8d1b1be52d631893, 0x15164f4668b735d9ce1221db86756c7bb606df9603f79392763a44492f10dc4102ce9a323683ceba05e0a1acf1a62a9e11602d2f13454d1b5354da2b0ccef9b347e32570a167fac28ebabb7feb396713, 0x3c5d4c, 0x18fe23fa92dd4bd9079f6ff456f3bb6103314bcca90839c3c22054ea55596401197f408fde9d475e1),
  (0, 0xd038ae50376c6d224fabcd1e5d87e6e39879f7b1b1004a8114623242ac3fb7521908bc47fcd8d99e462abdd8bc29c170ae7b25af771d9fb7e6c3aa355b73c5454940449de444d553e07d13f64, 18103, 0x2ab8729e729759f6a79b967e6d6bbbd0fbfa05157427b3557fef9d2bbb56a351102019f363d60e),
  (0x179e0fca8b603ef419d0e30f9e067b49c05ed19563e45cc5ff426906aba054cf51f3f760bdb95cea2c48c979fa43f0d749a0edde142dc080201c8b5e336da13f778ecf1ab25d307325eb11e, 0x8a7c9220b7def34124a9aa3e6f88d63149feb8cae21a114cab358bfa28718a0537470c32ecef3ed02607d35178e6e3dada3c04f63fc244ff52c7bf6134aa4212c1e45e1e40a8357c4d504a, 0x21a5ba4, 0x4e0daa10449713443b299b6868ad73504fb2780b87e8ac20f60cecbc4ceb15d3ce974a668cbf),
  (0xafa7f930596213c1536558d424e58d56f99aef63349e5f82f4392b5c46636522453ef312d90cef16b037f277bb7cf1af3b1cd225c87b6dae6eab6136d8ab5df656162e53b3b23fda, 0x45a3f300388a2165e9c53690c2300e2c51a76a56a87ac122a729f1b5447cef31941dda8146fb1b6be50aba73e89891a97669fb0681470a621736e022c39c33d1f54a42daf093c026, 38156, 0x34b37aaec3133fa5e5a2edcf8d67f4709e777d89b20a958e70ddaaad9d6840b8ec7fba343),
  (0xc757f7b6f1ffb24036d4e174a18323d9becbc92b966c1df7ce3ebd2984da3433ef1aad8c7630a0b586a1fff2df0924825e3d21b514304db5670a84b40e76ad233643d815e875, 0xdde35d57c7d288e1391dbf36109dd2e32d639dc6e616c992749d8811aef4038c3490b43e1ed76627351f4ac244a9664b73ece97800e4c9a27a28c77ce3f0f0788b8a1dd2ee51, 0x3e33e94544, 0x332e33430e2d2f5e2b08ac07695a5f26272f6a1722c266f3f1245f0caa115aa83926e31),
  (0x2e386dc191c7af8183d304f84fbd8a8b0ce0135abced3bf44f080728151ea58a7bc3132f44a7c030b9ef39a804742249c535679c9c2948ba54e9b6f99f6f75ac865, 0x39fddbc3c7712a51a3908a6ae23fc444e89909a501d1721378729f0da5c6f729ebf20ea6ce310342f3377a7cb17d02824f7a285b57f8421382f965a5ce4774a537, 4364, 0xb18f372f6fc6f786a2e5f30a6b5577ea27390b45525486d7439d627593c05b68b9)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_nil _⟩⟩⟩⟩
  have r593 : ∀ q ∈ F593, Nat.Prime q := by
    have c0 : Nat.Prime 10859 := by
      have b0 : Nat.Prime 0x2a6b := Ecpp.chain_prime
        [(419, 5749, 24, 173)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 2238203923 := by
      have b0 : Nat.Prime 0x85684813 := Ecpp.chain_prime
        [(0x1a32f904, 0x2327bc25, 2072, 136773),
  (986080, 254579, 250, 5629),
  (281, 1080, 28, 325)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 31961871189065801 := by
      have b0 : Nat.Prime 0x718d270a94c049 := Ecpp.chain_prime
        [(0x70332b7d50ca42, 0x4c01a6edcef663, 0xce0574, 0x12d48563),
  (0x4bdd79d3, 0x749dc1e2, 24078, 179535),
  (16886, 63660, 47, 796),
  (800, 221, 5, 206)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 4925989017548114581010994897383 := by
      have b0 : Nat.Prime 0x3e2cba9ceb45237b4aea0b21e7 := Ecpp.chain_prime
        [(0x48042176053e668fac9911805, 0x2063037e9a7c4259639cbf580c, 821, 0x5edc8a115eb44),
  (0x59645f28a9b9aad5077b1af, 0xe91cb37b74c13e2fb2fa4e8, 0xf9ccacdd52, 0x18ce59aa7ae3b),
  (0xa483efce927da, 0xe6d72bf4572aa, 0x545f7c, 0xd5e78f7),
  (0x22342975, 0x161507cf, 8873, 107324),
  (54695, 7358, 112, 1163)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 13783251496479885430957456778805521255392464571813210905088653394232509926145755365611464896597473024611529114301443590189920995430229414644920118219866294123024966367675930542476919 := by
      have b2 : Nat.Prime 0xa5a199666f4cfc78e2f06c8644e794dc973f46f2d697fbc3fdac59ff86ce14153f981489b969af6cdc60e19 := Ecpp.chain_prime
        [(0x885f6ffb490b151293aecafc3194062dcab4c58995da53d408026e2d095ad2e9c3115572dd02d204019e38d, 0xaa5a398cfc1384ff9a8705128c5daa309256853a2f243cd900fedfbf617612813487eb4890614a7f0915b0, 0x57df07d3, 0xcbeefadf48b3eeca51679ea897c2b0f3469e48672208),
  (0x328b361d64a2e875b0531dc6bb776c1c1f7f53201ea01d32b1bee8403cbe7bd4357162462814a1f, 0xb81f27c96d168136e9f4e678b44e97f4f0ca35ee4f117912556624be822a7f755c3d50e6841ccff, 95764, 0x12a9f99f4876b4da1a685fe89cdc416d16c46a4a1),
  (0, 0xeafc9c3680acf58823167f5d8152c8a3d35af955629ce1a159fd1e305d513526dc90b2b496d, 0x30e3f87a279, 0x12ac0b3ebd8b89fb2a98deca2358592d800084a),
  (0, 0x2ba208efb6c74069b5c873788d43a6099b9975324bf23be7f939854674289e6c9, 163, 0x548969fcd8530b0bc1ebe5273e16b7edc),
  (0, 0x4fe9fc0f330ec04d357b82e12c8c8bc042ea2b5eae4a16d9ae62ccd353530a8, 19, 0xe69104425f0166ed9f6f8c7dfb5675aa),
  (0, 0x29a9afac76bff40fa48c66ca461dbbc13c91048b96c926dd6870bfb9a0ffb4, 0x256f15, 0x8b80f99d1d9274f818e0113b0cfb05a),
  (0, 0x1a43a86abaf4826f27149e7b5a64aead56a70e23dbb1cd6e901664045, 8764, 0xeeda41a207cb29c901e92aad5917),
  (0, 0x244fa32841c1e96a6325f95e0a4077749d2809ce5d1bfae53e583, 0x9f0be2f7, 0xba0b71e5b066993c74f8e52821c),
  (0x64b0e02e8a65a1a5fadb5e60288677c9bbf3d3cce9a27, 0x10f1be2f3bae9a623107e3ee0b2f3088e3859831041484, 112717, 0xf6b7be5bf5a6a09596d7802),
  (0x429a97539f4339ce1599decd85a590fc85d032168, 0x868272a9c7f36294bb0b51fa8ef1be031581b41cd, 0x5775879c7310, 0x17a74cbd58a40d20e38627),
  (0x40a93a0a9df12c80d5f5a54df2cd59, 0x1c831e7400234582f2ee2b091e38fc, 10, 0x1086162d30275d0d),
  (0x638234f462bf6ceb5629f78e1efeb, 0x595940de7adfb89d12a0e39e0517c, 0xa5caeeea80, 0xafd089f11971c77),
  (0x37b567196b7e51175c7, 0x55298affaaa99648759, 0xcbf3b5184, 0x7692a7a37d),
  (0x4c288d4eec, 0xedabf0a300, 284041, 0x2206fa),
  (0x286d70, 82939, 606, 1107),
  (3568, 4698, 36, 221)] _ (by decide +kernel)
      have b1 : Nat.Prime 0x20436d07f45138844fd9c9d47c4eafe01bf88223734fb6003ced2ca803fcd53289a15b341a2069239c983874c2ad7c431fc415669128558b5e02cbb5b := Ecpp.seg_prime b2
        [(0x19dd8e35313db6c628307568a6d00a3995bde298a165e15082768ae81e1a7fecd5874c1a5e571cbec3805a6c016c977b52f37ad5a431f8ae1c9691939, 0xc7b994aa7f9d52404d7f842a85bcdb7f2845407c6296d32f9ddeea190aa63571b1b02f7e819118c894f216e02cd45f23cf456d3c23a1509825f9ccf2, 0x13ec33, 0x297c603a8f42e8d5f4a53b05d30e96e5708df55506459f552eb276b397fd8),
  (0x35004ebcd18cbcd51f8f3f36be7ad7fcad845ed537a06fc2211c1d950abf0b3f8be56401b1bea843fb32bb975b59d71155633a43079fa1b49ff, 0x19841d8fe3616d5854480b8698a56a0ef8192e5dfd8d375ca6adb51802b127c2c664f41740b879fa38b9951b8181a303978971a7b982ac0cbab8, 367978, 0x6a263ed545b9318c348cd3944a589af25ee0d2d97738b5e56683576ca9),
  (0x25a1ef4091325382d120fc95816858819d049fa6540bca8050991e2f71221ba9144012bac0e915cfcb61ed7fed8853e11f8b435e19aabd9, 0x473e02a59a1f2b25708f27266610ac143f70637af6a92de55f837c029b431c3711300e7dca32ca0bcebe22f7242d22f7303051f30f267b7, 0x1039164, 0xc0d3735b37fd02627a7914b72ddf7e3ca85e1efe4b2cd7e21f01f90b),
  (0x2e39ba21afe5b996b806c61c465f17659566b3ca215c3daf61edfa65debe89604a37413086cd0138ac0c921c4167af41ca48a0b58, 0x7de28126633497a1710dbf49fc8823a117b5645d76a3fb3b777df529add9c34ec1a7ba59c74dd77b9c249bfc09c46ed91864687e, 48050, 0x3c8f32027e76b38498739a03655dad6e93110e0f430126c9ff097),
  (0x26d75ab4bd9d59f0ddbd0fc5b1b931807fd119fd25b76d6095db1557ee363ff962c8dc608a1b31c6ce56a039255ea41c88057, 0x2fb227e31b3320b818ff621bde5ebddf8fdbcb3607a906cbf6dc1ea291c15ba0bfe85aace689bfe9847e29a9aedd0fdfa0681, 948, 0x3f848d6074be28e2a341fb3e99b67e04028c210dabab673b037),
  (0xfdfa7b4b8df10d2a41006c3d2e423b51991350c0f73485091ee52ee2438b052425debb93eb9011e4ff1f32722278b3ca14, 0xbeb50b4077cd8da705d9b94f0761387ef6ec5d9c4144ef5dc70747b99f1f61e36a358ca460c37fdc581efe0e5822ebbc12, 582, 0x61abbe1919efca12ae975450bd726696949f83def91e0744af),
  (0x49eb03fe0225512e176bde6cd9b757a6ca5ae2b10ccc2c21b16e1758077db9ea2c375170a698ae69fd5919039c2f755d, 0x5fc970450d83211bb042bbc45aca5ed5c44d1a95f07ca6cbe4c47d76d7a557df43afd68891d0c46ad978236cfdaf67dc, 0x518919d, 0xc1fa3836113473ff74a519a2ab85a69dbb5ea4cd35a80634),
  (0x12c9a9943b032262be4b955b5dcaaa8cf66f4d90ee11aeaf892ad4c81a654c163a8f5ea9facb171bf8ddf10d9a, 0x1451cd5c4043f1e2fe27498e8c48367cf127cb015f8ec8020f3984e67180a74e4d519c3f8442e41742b8d5be5b, 458, 0x69356daf64e28e0648d6d23bebab7d87f78797c80153b),
  (0x55062c54f5b924cdb4165a017579d4054606964644395678c354ea5548dda982b4c21579652c3ee1f5eece4, 0xe68b4ea6a44f00e064a50ed671ed69207d0767ce73539c22c009305dad5a07394a1c561f9e5e07782347739, 2, 0xc5db965f6a237127b64d4698bee4834170a2820c3607)] _ (by decide +kernel)
      have b0 : Nat.Prime 0x35257dc854de0b5c37f6295af425e54a6931bf620524f74f3a515c28fe7f17a34070fa6379263f7157c39eb05dd78b56aa17be8777cedd01fc88ab63983239c58559916b378e13f5dca0e77 := Ecpp.seg_prime b1
        [(0x1daa0831a62e1e2fed0cb9b8cc9c33f0af04393aad6596067627d23d23b8e6edc89f22609fcaf7b4088792be1fd94b3f7d540a8488e1d3c1065a987a4081ba6d8d7a2a4585cba967ea38fe9, 0x24c007749f26d9ecf44bc01cf20f39508a63fada7c16b4b9d19bee040e1921ecce1959fd52f090b70ce6ce042efc0b5d7ddf3156148baa9570068a815080e36f18bbd06744020a1bea3bd45, 1914, 0x5dc9058f056a404f19ce995a735cee5b7c6c9bdf3c128af6339f4feaa2b38f43350248a75dcf),
  (0x2f6dfa62c308f9cf78df608f606abdf9eb09939eb5aaf0929fee55c33259af56533bbbda179847f339ba04ca770c632f4c79dd61646533cb765ff600edceffe922b6d25ab6ce32ac0b8c, 0x25a302946ffdb896a7884bd3dbfd3ef9eb31ff17765f2215ec3094dc09341d37d65a1e88b286d8a91052a91bb662923d75106835d84d22dc3e2fcffbfbffc63980f2c770bfc79288ada9, 487787, 0xf0ae029f3ac9e65ada44b2840f411bdd2ef7a6b40cc93ef3dcf9e97b61e706e9d36410fa82),
  (0x6978a10a2e5361ca66ff190f15b76626c30c6cc25698fe5727187736c8ac18c02f8e6e0fbbfbc3c0b00c55adfba3478a2148df6de93b0c3326812f86b212e80a817f919a1aa84f0, 0x5229ffc42a0597c235f449860868e4e0677453f87e28b89248576e4624bae3626f3d950ef14891d574de8da9825af896b292a991bf86af543dd03864c56bccea1b6f4ebca56bc3d, 68, 0x47ad3c9043e9b6bec059029db060e407e6768a5f4cf9e4822b1a7c8b35b9d19b4148a91),
  (0x1b433859786b5674955fedf8d8b73f7e17bda7389ae8ea1495dab9c199fa7f4b41de2b37406f6e6ce0abfb21b5b94e6c8e5ecddd2194cd688f1162a20f4e1d979ef08e4de4ef01, 0x1645d871729bc00c874b77b3a5cac8b340fab1244d691539b0c360522b0f310d36072df9d791b0a4909922685bdafe338c26d7fab9f5f89227d33ee8076d3155b1a4cd4b310aef, 0x19ca774, 0x10c9e74edc20c09de494c2012753efc038045c686c47388bfb8c91a8e8b0eff69a9c527),
  (0, 0x20f8f857ee19544c0336394c562161d797c20aebc7250a7cc8b8520845662589953d7038acb1c11e0b98a0f5736870945a352f4543628561959b95e661498633c2587f8, 0x105c5d1f, 0x1b7173316eb536baa77685737e38d48d4df2353fa709d5e20aaaf9a6fb8cf18d57762),
  (0x1819e4db49570f7498ec71e317e513920a246c9de553390d93ef8c7da714e6d4aa5a629ac5016b544a638c0a8808f0b609b5dec6cc1da10bf98b90e5ff6cc0d2c, 0x961e99690a5a8185f64f0182ce8da0a6cce65b3693986c685e3509fc1ba0e79bb15a6ec136c0544346c2a8482d66d7d6fbe67c966b95fc7c381896954ed9428, 0x17e0d4, 0x60fd6a2b453313182a5f438b5c741aa6c69e2249e97c692ac3fa45fc9436a4997),
  (0x9b7c56f2ed1618ff7c9b646a81ce1a7f7701207d2b09648c74e63785fa545fc3ec00b50f4c7c5488d339f8cb0e1c21e5ec9413b116cb7ac55cd12357410, 0xe6f3dfce0bc1c3c2f6a1d0d5ff3a2a0b2d4418afa4adb9303a71fb6eaf939028e186b88e7c99b6fa319ac04fedd650764c18d230bdb42a4ee65722eaaa6, 2969, 0xfa71e3893dfa232f2612866dad23c467b7d87f3ed42f30a8049e9c213392fe)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_nil _⟩⟩⟩⟩⟩
  have r599 : ∀ q ∈ F599, Nat.Prime q := by
    have c0 : Nat.Prime 4003709 := by
      have b0 : Nat.Prime 0x3d177d := Ecpp.chain_prime
        [(109570, 519093, 996, 3311),
  (2939, 2904, 18, 123)] _ (by decide +kernel)
      exact b0
    have c1 : Nat.Prime 11938207 := by
      have b0 : Nat.Prime 0xb6299f := Ecpp.chain_prime
        [(0x8d8700, 0xa2b52d, 1376, 15041),
  (8536, 347, 46, 361)] _ (by decide +kernel)
      exact b0
    have c2 : Nat.Prime 430796819021 := by
      have b0 : Nat.Prime 0x644d7dca4d := Ecpp.chain_prime
        [(0x5e07705485, 0x10bcf2c12f, 12269, 0x23053a),
  (0xeb4f8e, 0x13afaa9, 1658, 18523),
  (20495, 5847, 36, 465)] _ (by decide +kernel)
      exact b0
    have c3 : Nat.Prime 11018763384934495865972010864539786178354205492867055425983821 := by
      have b0 : Nat.Prime 0x6db63e9841be407db1c81b6fb3c70984d4aba316c43a67c954d := Ecpp.chain_prime
        [(0x37fcea1a75486d956c3059ac4c73e5472b9c1580689f0c33aa4, 0x1343ad4ed2828152e45cc22b932506f6aa24a86b11317c38141, 0x46e295, 0x932746c1c8c7b25ff1e0d145b2),
  (0x91db1f514f293eb88b7fe818fa6c0c79c211579aed445, 0x1034179d4a8cd76374bf7948a0dc06a9465946ad0389b5, 9752, 0x65465f2cf83370a7b2d7385),
  (0x8b8660eea054c651c8944623bba802784c460862c2, 0x6e2c8bc91b524c0d26c902c701dbc71d7e4d96b7e2, 16, 0x38af138b66c9144f81d49d),
  (0, 0x8ac8ec8995356e3b5974e748271c554e6e8e9f1b2, 732991, 0xc1f6fd2175c3cda899ed2),
  (0, 0x9fe074dd885663968bc944f2eb8a7d7a3bcd, 0x11d2ef, 0x2cb6b57e5c85ae9750c),
  (0, 0xabcee65e28f769fd1ea5a81717cc250, 0xee025c36b, 0x373dfcff3a20179a),
  (0, 0xce635d492e158ed2e79508, 0x3558b7e6b9, 0x1c309dd8d968),
  (0x2dcfe75586403, 0xabcb4d7b680b, 0xabb2dc, 0x6c71a2f),
  (0x376a5e, 0x148c3aa, 2779, 26588),
  (6478, 32084, 38, 527)] _ (by decide +kernel)
      exact b0
    have c4 : Nat.Prime 15349245483664962694915837573625943870210590714494426858059543881004170455787 := by
      have b0 : Nat.Prime 0x21ef5d7590703339d65ef580fa3b3f5ac81982ac24c6bf526ad78cf017f5aaeb := Ecpp.chain_prime
        [(0x1ebb4e2672815d99bf40ca12c0c7488d3a4606bd93cf71c80664ffc304834406, 0xedb734553320710a9cc5bcf9dc9c7f619a3e0d993573c0db15d8c813a810f84, 9042, 0x47133dd82205f0831b0f0a2d46f1b4fb),
  (0x54d63a6db664aab0599307fc418244d3044949869382c886b594b0a60eb0, 0x73777b5983410b8563dcb1ded317293286a3bcc5465287f3d0e513b19cfb, 0x18777f2c112, 0xc8333b0598b50a6f8cdf70f5387abb),
  (0, 0x7133f161c3a3841e0b458bc4005493242f418d7b62e31633c8, 509977, 0x35dd2cb594f18ab507c89f6820),
  (0, 0xb7345b2b05f8cdc2f92563c5de6b855bed84a99681eb2, 0x1076d4, 0x8aa7e5f52038d2524b037b9),
  (0, 0x287e71a3bc6cb3b7f99b4e75575f9fef93bf9742, 0xaf80903a3e37531, 0x40214289a60f091734f36),
  (0, 0x2db84407e96713b49c0889b20, 0x5ae8a4, 0x198feb3a8c4ffd),
  (0, 0x6d4767dac6ff7bcb3b6, 0x2e254ab, 0x321cd783138),
  (0x59dd91d3ab0f1, 0x100cc7545beb04, 0x1a63a8c, 0xa80b65f),
  (0x415d089, 0x16d6a35, 6024, 80381),
  (35785, 41880, 69, 570)] _ (by decide +kernel)
      exact b0
    have c5 : Nat.Prime 9071928917023649885514973876857816224811826610777483719931600366483700200824102829 := by
      have b0 : Nat.Prime 0x1320ab50e27e7ff7bbf6ed5f9ce356d593a4a71da583d06e23a0b3e63fa110adfdfad := Ecpp.chain_prime
        [(0x9b919a7057df4ff13278aa1ef1a4a11d27a5884b0238a011cd812e6ad36a278a9b42, 0x2513151145c365e0d59156459d7edd9427198969c30cb0605d8ba6f42022e592b717, 0x15394f35a88, 0x43d08aaf19fd1ad2dd49c8d2c74d3540b3b),
  (0, 0x6752dbf11229e95d4ff3ff9c68a950292796396a66f2bf60f479fd6de5, 0x2171ed60776cebb0, 0x2f60e57e9e76fe7934f5cd74223763),
  (0, 0x48a9a38374c462f49caaa93f8ca872850b8878b33d8, 144207, 0x791e88c4d4905d9ce55e96),
  (0, 0x1e663366c088c06b0be15f0100c23ca58676fb3, 336663, 0x2bb53425f3adb40d686c),
  (0, 0x482c7f713c29b2a32963b652562284d459, 2028, 0x328a67ebf15b3867c1),
  (0, 0xd1276f7b730428f83b3745cf92364f7, 0x2e8bbe4fc8633, 0x1187c26175ff70630),
  (0x1180bae6d58b35182ee, 0x56f798d1c37f404f4d9, 0xb2d87ae22, 0x7a78843035),
  (0x83d1b329b8, 0x834604b6d7, 153335, 0x1d98f2),
  (0x251860, 716153, 555, 11104),
  (3796, 1081, 44, 379)] _ (by decide +kernel)
      exact b0
    exact List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, List.forall_mem_cons.mpr ⟨c3, List.forall_mem_cons.mpr ⟨c4, List.forall_mem_cons.mpr ⟨c5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  exact List.forall_mem_cons.mpr ⟨r307, List.forall_mem_cons.mpr ⟨r311, List.forall_mem_cons.mpr ⟨r313, List.forall_mem_cons.mpr ⟨r317, List.forall_mem_cons.mpr ⟨r331, List.forall_mem_cons.mpr ⟨r337, List.forall_mem_cons.mpr ⟨r347, List.forall_mem_cons.mpr ⟨r349, List.forall_mem_cons.mpr ⟨r353, List.forall_mem_cons.mpr ⟨r359, List.forall_mem_cons.mpr ⟨r367, List.forall_mem_cons.mpr ⟨r373, List.forall_mem_cons.mpr ⟨r379, List.forall_mem_cons.mpr ⟨r383, List.forall_mem_cons.mpr ⟨r389, List.forall_mem_cons.mpr ⟨r397, List.forall_mem_cons.mpr ⟨r401, List.forall_mem_cons.mpr ⟨r409, List.forall_mem_cons.mpr ⟨r419, List.forall_mem_cons.mpr ⟨r421, List.forall_mem_cons.mpr ⟨r431, List.forall_mem_cons.mpr ⟨r433, List.forall_mem_cons.mpr ⟨r439, List.forall_mem_cons.mpr ⟨r443, List.forall_mem_cons.mpr ⟨r449, List.forall_mem_cons.mpr ⟨r457, List.forall_mem_cons.mpr ⟨r461, List.forall_mem_cons.mpr ⟨r463, List.forall_mem_cons.mpr ⟨r467, List.forall_mem_cons.mpr ⟨r479, List.forall_mem_cons.mpr ⟨r487, List.forall_mem_cons.mpr ⟨r491, List.forall_mem_cons.mpr ⟨r499, List.forall_mem_cons.mpr ⟨r503, List.forall_mem_cons.mpr ⟨r509, List.forall_mem_cons.mpr ⟨r521, List.forall_mem_cons.mpr ⟨r523, List.forall_mem_cons.mpr ⟨r547, List.forall_mem_cons.mpr ⟨r557, List.forall_mem_cons.mpr ⟨r569, List.forall_mem_cons.mpr ⟨r571, List.forall_mem_cons.mpr ⟨r577, List.forall_mem_cons.mpr ⟨r587, List.forall_mem_cons.mpr ⟨r593, List.forall_mem_cons.mpr ⟨r599, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem PL_prime : ∀ n ∈ PL, 2 ≤ n ∧ n < 1024 ∧ Ecpp.np n 30 = false := by decide +kernel

theorem PL_compl : ∀ n ∈ List.range 601, PL.elem n = true ∨ n < 2 ∨
    ([2, 3, 5, 7, 11, 13, 17, 19, 23].any fun d => decide (d < n) && Nat.beq (n % d) 0) = true := by
  decide +kernel

theorem PL_ok (n : Fin 601) : n.val.Prime ↔ n.val ∈ PL := by
  constructor
  · intro hp
    rcases PL_compl n.val (List.mem_range.mpr n.isLt) with h | h | h
    · exact List.elem_iff.mp h
    · exact absurd hp.two_le (by omega)
    · obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
      rw [Bool.and_eq_true, decide_eq_true_eq, Ecpp.beq_iff] at h
      have h2 : 2 ≤ d := (by decide : ∀ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23], 2 ≤ d) d hd
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega
  · intro h
    obtain ⟨h1, h2, h3⟩ := PL_prime n.val h
    exact Ecpp.prime_of_np h1 h2 h3

theorem PL_nodup : PL.Nodup := by decide +kernel

theorem primorial_eq {p : ℕ} (hp : p ≤ 600) :
    primorial p = (PL.filter fun q => decide (q ≤ p)).prod := by
  have hs : (Finset.range (p + 1)).filter Nat.Prime
      = (PL.filter fun q => decide (q ≤ p)).toFinset := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(PL_ok ⟨n, by omega⟩).mp h2, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, (PL_ok ⟨n, by omega⟩).mpr h1⟩
  have h := List.prod_toFinset (fun q : ℕ => q) (PL_nodup.filter fun q => decide (q ≤ p))
  rw [List.map_id'] at h
  rw [← h, ← hs]
  rfl

set_option maxRecDepth 100000 in
theorem T_ok : ∀ r ∈ T, r.1 ≤ 600 ∧ r.2.Nodup ∧
    r.2.prod + 1 = (PL.filter fun q => decide (q ≤ r.1)).prod := by decide +kernel

theorem cover : ∀ p ∈ PL, 300 < p → p ≠ 541 → p ≠ 563 → p ∈ T.map Prod.fst := by
  decide +kernel

theorem sqf {p : ℕ} (hp : p.Prime) (hlo : 300 < p) (hhi : p ≤ 600) (ha : p ≠ 541)
    (hb : p ≠ 563) : Squarefree (primorial p - 1) := by
  have hm := cover p ((PL_ok ⟨p, by omega⟩).mp hp) hlo ha hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨h1, h2, h3⟩ := T_ok r hr
  have hq := primes_ok r hr
  have h0 : r.2.prod ≠ 0 := by
    intro h
    exact Nat.not_prime_zero (hq 0 (List.prod_eq_zero_iff.mp h))
  rw [primorial_eq h1, ← h3, Nat.add_sub_cancel, Nat.squarefree_iff_nodup_primeFactorsList h0]
  exact (Nat.primeFactorsList_unique rfl hq).nodup_iff.mp h2

end OMA.S_oeis_a067874_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a067874_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p q hlo hhi ha hb hp hq hdvd
  exact hq.ne_one (Nat.isUnit_iff.mp (OMA.S_oeis_a067874_R1_H1_R1_H2_R1_H1_R1_H1.sqf hp hlo hhi ha hb q hdvd))
