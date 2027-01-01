import OMAReductions.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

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

namespace Band

theorem row_ok {n N : ℕ} (k L : ℕ) (hN : N.Prime)
    (h : (Nat.ble 1 k && Nat.ble (10 ^ L) (2 ^ n) && Nat.ble (2 ^ n + 1) (10 ^ (L + 1)) &&
      Nat.beq ((10 ^ k - 1) / 3 * 5 ^ (L + 1) + 2 ^ (n - (L + 1))) N) = true) :
    ∃ k : ℕ, 1 ≤ k ∧ ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
      2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  have len : (Nat.digits 10 (2 ^ n)).length = L + 1 :=
    Nat.le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr h3)
      ((Nat.lt_digits_length_iff (by decide) _).mpr h2)
  refine ⟨k, h1, ?_⟩
  rw [len, h4]
  exact hN

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All `n` in the band except [412, 419, 443, 452, 479, 485, 497, 500]. -/
theorem band_except (n : ℕ) (h1 : 400 < n) (h2 : n ≤ 500) (h3 : n ∉ ([412, 419, 443, 452, 479, 485, 497, 500] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
      2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime := by
  interval_cases n
  · have b0 : Nat.Prime 0x3ab3a26c905653666d13f33ee4216b1903c662991f9cc594ad3046cf42e7cd2767ad54ae70095dabc9 := Ecpp.chain_prime
      [(0, 0x130a9a1454ce24f21673170d7fc418b5b707fa6fd327de090b2fa1b9cb0281079667f709b557e2c153, 908887, 0x1f2c3c3be67fd5af482fb4894b2cb329317f976bdc),
  (0, 0x1529dafb1bf4e1be971724faed5d290d3ae58f3bfd712f614ac58ddd134eb8e7ccaaccb6812e7, 273, 0x4d8868a659e8fac9b7114c80e9792b0619bebf8),
  (0x2349634bac38fc8d57fddb3047bea5511b617d8ee16f451800d55bd3a62760634eb82f15849, 0x25a811238963e9306db78b0ca363dc68bdb18e83a9c299c056d0ff56b09ea59d8943ba16f12, 794002, 0x238b1d608c1730283cb655402107baa5509a97),
  (0x25dcabc203b1f038d44d1a5c5891202866ed5de8f71c325f5a3b0a9f8a098079e4d527, 0x6dc8a969fe219cf49c517165e821b90a31a82a7bbd5527de82294edc781ce636e85a2, 0x37985c967, 0x12a787fdeab3d91e4d598ab8e67647d1dc9c),
  (0x1036ccc0a388231baf287ab7549e12f01b7d741b86fa229e5f40e8e8aa4abc, 0xa591aa843956a31e5589c0f7140c380fe80382eb199ac6fa7fd80ccc2c991, 14082, 0x1389871fdd53ab082ebb6681151a960f),
  (0x6d16d4bdeec961ee14511f377747d95c6b8133070f070a46dc8a7eeedd, 0x264744ec703802490ec91350e07f9b2656e68564c601fa6199712a8429, 0x147e9d4472d4881c23374, 0x329eabdc3b71a69a63c796eb8ef67b),
  (0x493be7b1e9890700bbe207fac33c8a68b60b44, 0x18176398ae7ca5aaa6b3b7e18328ccf0449ae, 74, 0x3294d322bdd0c6821a25),
  (0xd109c14f2490fa05d10e976077592daac3f3, 0x4137ef72ddce63ab9c50597aa1bce6af5a01, 0x2e4050a, 0x215696d70c6bf10f821),
  (0x4194fa5cf84b44a1ea119480bfa110, 0x4bbcb41f6b784fb8e95cfedb731ffb, 31076, 0xbfe26138ad3b6af),
  (0, 0x58dbd38717c7c3072543e10918, 0x1664da5ac, 0xa7012e5ad4503),
  (0, 0x120cb5d4902141a0f0, 0x23f697, 0x8c5af18da),
  (0x3a3bb7e8504d8, 0x3b9c6f893c565, 0x314ce1, 0x9a352c6),
  (0x1647ee9a, 0x4e8c222, 2038, 86401),
  (93953, 15976, 132, 1415),
  (405, 501, 8, 85)] _ (by decide +kernel)
    exact row_ok 14 120 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x2838643273168f216e42dcdbe3adc41f1d7e93739b5aefb319a19e50266ac2f5af03 := Ecpp.chain_prime
      [(0, 0x263f099df07f6bf30522aa71ba7c564c9a5ee3053f9ad9211c8042789d46ba65c524, 63, 0xc62cf4f16191bc69b42bac4bcea109b4fa),
  (0, 0x9782f906311afb9aea9d7d384d95545766d9e5656d8b53e677c88277cb78fcf8b0, 0x8771331, 0xa72c75fa9eb75279fd616667f7f91e35a),
  (0, 0xfe402d6870b4259b5d8f7497825c52d4c325db903d03ee8921be6f58723, 0x5bdfc1, 0xb301cd5fe574b01c00a1818b5cfb6e),
  (0x239ab4cc86c0abe79733721b084f178e832c55cb342bc0094e41df, 0x15070e85fea2f074383c9d909338a3b0a45160891232246e3c5cef, 0x2595b23c027b2, 0xa445a94c142645dfafd47c7ac73),
  (0xc6d66c8c8e8ef3d67973e41f3d3438c0c9daaa035, 0x2b70dea871e46dfda1531654fb588191bf1443d34, 0x26a3bc8d, 0x17bc39e7a763b1a5289c18),
  (0, 0x1d93e9c85f029d41d6e9e063418594ec1f, 358923, 0xa23155db98591f9ea),
  (0xdef770022095cda70f490a36af5cf, 0xce2d190b3190b6d40bfc780a6b490, 0x644d9496, 0x97ca7c0d5c5df13),
  (0, 0x3564d6181229e300cafc2e, 0xde1ea566b5, 0x156a770f0fc8),
  (0x28c43f850e58, 0x168e338e4255, 0x1a6081, 0x17a5d72),
  (0xda6d1a, 0x1ae93b4, 2483, 23632),
  (4352, 13017, 72, 729)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x23546db28783be530b16c496ee983a26c6b73d71bc3e5fb11099e1b6376080cd47fbe85befae890c035807d90c0c89ab52e533a3a819aed := Ecpp.seg_prime b1
      [(0, 0x10088563da6a31e8ece81a73be9edecc24b9f63e56de72a922f2de4b503773637bbfe90a4744e2c3a6e717fbb06472d09a9ae0edbeeaf5f, 64432, 0x1a7e2af0b814c8472defc3bd582a5032f9abd1c9baa3f7b869c3d423),
  (0x20b49ca3a86468b4044ac620bf271652150033ac9d91ca067107719a113c0e6a5e641276fbc4afb6166cae904b2933603423d52085d, 0x1ec2973078bd5571908ce9fa3559fd5a0aa6d67c66fc5dcdb580ff1b0e291a0929376f27f2b65cfc0d4593659b5c3887cb91dbbda84, 92, 0x20b9bdcde1e90512eca3c806d83fd28ec573ed309d5a7616be3969),
  (0x38877ca6c86a11523df7d474e8605272cd16dd1783d9fbf09e550d41c73096db3a39c1a729f0e0cb50160013ab335011489fecbf8, 0x3dd713e6093fbf0d122c62d323e2e0380947e28a642cd8b31c626e9f0a611399addb49931953ac6e202c16b4979917f6f3e5f3472, 0x1a65d50, 0xc09a2e9a513cde94a5e99d7d8214f44c50d52ff7fb3e29a4bd143),
  (0x3031f7a93b89bebd6fe015c7ccf44c74ba7d2f62f725267fea36033c5214af5501e51023481858d5157dd32b266f455e03e, 0x3178e33a09ddbb22dfa56a73983a9df70dfc12348a4b2a42b3e787a33e2860aab1a26a07d8ab97e683e1015778982d6887e, 0x3b0d121, 0x4ab4cd6f8c60e65d26412038e427544f5cef0b4a126fe41b82),
  (0xa54dbb761e1070130e6009b5fffad0ed82333fff00f2c2a18ecda75adbf589371f6b4248f9281700c119bba7494, 0x9046c42f4e1749f16679d116aa2ed1bf53619bec09fb5ef536a8f2e8bda31ca9771e60fcb15b70498c1e8cd48470, 8, 0x27ee96ee95323f99be865ec1544d45f7647d9aa004a01d5),
  (0, 0x121de6b5b6b0894e9e37b15e4e01c396e391f32ada48e080124ae40bcf9832aa58ef444ee378fad1058e4630122, 7, 0x11660a0f866d2a268c8a8619bc18a947e58a32a1e20f2d4),
  (0, 0x2115a9561f3779af0b79c74377442326a6c65be7635e3ec180bcc434f298cd8b553b50412be9ab94087fe367e34, 0x72b28a207, 0x617d351d4ec15361befff2d366659f2b063eb8f89943f8),
  (0, 0x95377bd8ca5f0c41e6bfda1f298e93f0df215da62263cba9b22da1616a1353c97f477f6a6c9baec52a, 36, 0x1081543e1f3505892dcca9ce97c0583e159de341b1),
  (0, 0x3f1d0d1a6d8a8b37322488c436971dd1fdcb267ac1b06f39ba42883cd8144eb01ce703fcc05a88074, 0xf9f4f, 0x64c39075f41dd937799ef1d5805e5fa15a773a3ea),
  (0x3f0ff246a6eab6cf2ceeaeedd3041a3a3e40f846307fe15fa51be1e519ed43106d14f73e51dd, 0x1e6d9f7a206bf55ba97ae1ac654bd4cefa1ce249720df388633255c226736d570b32b3139e33, 0x1e57285dc, 0x2abb82e1cb0af49ea3a9f4bf327ab5529fa46c5)] _ (by decide +kernel)
    exact row_ok 48 121 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x15a8ecb559e1d402f09efb992f367e22618b93281e605c1 := Ecpp.chain_prime
      [(0, 0x66d78e766b7244e0501939902eb2ea7c0653ec145ae4a, 0xd428190, 0x500ac5bef767a280f2c918af),
  (0, 0x126a92365be34da2c160154d6ff3d3f6a5609923, 0x1a299c5811b8587b, 0xa4621975bbd677d170a2),
  (0, 0x2b330ebc2f02666fc0d7fb80, 0x1351389, 0x119f3b6bfb80),
  (0, 0x2aae8f0413b74ad1af, 0x1040cd4, 0x2a1046d701),
  (0x49e98e324deb, 0x4e804c02f520, 22947, 0x2170732),
  (0x18f860c6b, 0x94c9d0cf, 34692, 313445),
  (200134, 95656, 242, 2747),
  (728, 90, 14, 97)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xfe93f9cb0eaa0804e3f9c6bff9017edb5db83bbcec09f2c405c1de856553e4851a4421a101c94a166eb2cfecd3a819aed := Ecpp.seg_prime b1
      [(0x35abb1d027ab428d45ad95684d4bd24170e1ef6496079cc6d368bb06ab21b6bf88cb3f21db2562a62c08f3e808dc65e7b, 0x106eb1dda6aef04cc2db8d1f534237addf46289022b6468579a70d0b6945a7d9f4ef9dca079f51721522819a95bc4a329, 354, 0xedd9eecc20653cdf3d362f160c8b2a8532c8d01618a596905),
  (0x6a596fb318852f055bc81f0b2ffc7c9050bfab31ac7e9090f1dd129c25e57a97277fad982bc0504407e2689ce4a16bb, 0x154f252dc96805ec843b9674f4a247aa8bf865dd5f12f0d22905e7e8bffca15e380553dec8685befd725b74bb159242, 936162, 0x48013db9dcac1fc794ce305acfd221e60fe484ba720a672d),
  (0x99c481d5f9c922ac06e2262d6498ea34ae0766448784432aaccd725cd61660caebe9ad08ccecb6225d64d026c3, 0xbe75068619c3dfdd3cc9ec162a55f7a54e6d0d14583acdf695fa6e4068d25a719aab9326c19e20c01175116329, 1362, 0x39dec713ed60396a2909b620549ebfa5c1978c312e63b),
  (0x26c1407c5ea33e8dac7e422c5b3b15c798c9aa7eaf9b41f0b4a7c4584b0eb1ca2e1f772dfcd3a37e2b4f3a7e, 0x2521d96ddddc90896aff849ae63045f2215da2aaddfd40edccd02dbe385409e66e9782dd2f97d0b421b7d16e, 0x184f36d6, 0x1b9debafc280f852ea04c4de9c16bd8e769f868a87b87),
  (0xd1d2b3b7882b7aa113993b75053d256011446a35c17311369a51daa32fb9bedac9267ac8fe918abf, 0x117928893db399b4157075c4c706ad8e10b02c418ecd299636262acab76742ffc4c4661a84700120b, 286082, 0x6431e81117cd9b8b41f4c19066f9fcb6085d3f18b),
  (0x49425be848dd0e6ed5d78f4eb8e4e50e30ff811d0911c7128e68c13427978bb0d3bb6703ba4d, 0x2424ba77e92405a4c3f4e405c86cd5f2b5c8236ee8caaf21fe180b24545a22bfff3bcec5b18b, 0x2087ad, 0x33357d43dba899d0dc6ed0d410f2e1dd0e12a8a),
  (0x14ade42247404ea820c9bdca4fc9dffa9f5bc1516da83f60f9cd28fe03cebebd7797431, 0x18c87778f2ab4d5b143f368b10aee3ac74a644db5bc5bd72eb0ecb927eb1383402f46d2, 7, 0x7632fb20a02164a564154f6d8ee6932dae94),
  (0x5bbfe9eedb4df3e09fb5eff83a8c170c11204668671f8d65796d8472dd6fa0361cae01, 0x1db953e288e77dde376f7d30f3ad39b2c3ac4ca8af6ef533b4bb7eda20c3a6d695f05a, 2517, 0xcc1f3da19f9493822e0bd046738690ac762),
  (0x46268067978b87d7b1ec495bc6e8b3602b2dbc9b77cc037e4f6bee7ae9f447a1c41, 0xa0cf1695a6d58d85d5b4b2d91ee62b64dd3937412053098fa3dc3c9a28b476feb5c, 890, 0x939b4e0fafa1d1b23f14025d4cd082a7ad),
  (0x279c578e5664a07c9173cd37266f146670ea4c98836ecfa37bb8d60d9fb394760, 0x261221035ef9b366a1a42f9ab1b17042b93141a462be4eefd06cf37a9c5881582, 0x192033614, 0x68d01fc17724cd8740a47cd826da26a1b),
  (0, 0x1d052065fbf7570f40a177aaf2cf27e264426f1e5cb37129870f3e068, 2007, 0x1ea079897ea2ec5290754a2c156b8),
  (0, 0x15a61cf696ae0b539ea29af66f2bc562042e6a495f4cddcdefa630, 0x2f3cc62c, 0x77b54f139d66a1e0bea36c36f25)] _ (by decide +kernel)
    exact row_ok 32 121 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x3007c0d60097de1b7f27b540e436d72dad3952a90201723092b81291 := Ecpp.chain_prime
      [(0, 0xd52c1048039af610500cdcbfebf8accc3c861ae6426d604bf202515, 0x14f31f, 0xda3dc6cd0a533b2eae261f56029a),
  (0, 0x7a0d20b9824d8e98ba6d16969301e4e0c1f46b360a0aee4b5c, 0x550bf07f, 0x6dfdae84ad11303f36b5f44bc8),
  (0x5e187284acfea9f71d5fc1b431757d2187d372d9db5, 0x4b2cd51c58789ae646e2b8cd9b70e45987e5f3638a, 0x4a370382, 0x2befa2e1316cd643aed52f),
  (0, 0x72980c054d98efeab7a279cd251774347d, 0x15fcbfbb, 0x14aab615664c66149f6),
  (0, 0xfee54301a9e49307f4c7f2f3f9ff, 0x20ff49d51, 0x5da646786975ae2),
  (0, 0x20e63ee9126346313616, 466669, 0x8f12d50246),
  (0xea2b2bd5cd95a59, 0xded9d83b7beaf62, 0x5090538, 0xbf6b8f3f),
  (0x1c2a41b71, 0x324d640ff, 3270, 353267),
  (0xf9035, 0x2c112a, 381, 7152),
  (333, 11629, 21, 210)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1326fe98ae2dae8acbec88bb635e787f940f2669c1f3e65fba422798ee8b916856a57ebd17077a62430a0ddd3a1f1cf0fe51dab93826c659e5b533a3a819aed := Ecpp.seg_prime b1
      [(0x83ccf9f3a4b6a949f24e1a74d4a93abec13b239ec992d0b32a8db81209f7aef64191517214fca72b57362d859d58f154b91624554e8974044f21c57bb81cb5, 0x3c1c21386aa8f950b7b6290a96ac9e7e1b4168d1d6977458657c7cdec4d94e6e28d3756256495e6b4e86637f543b5dc498cd9782a1299afcc6d76dd89399d, 0x80b52eb1c58b23a88, 0x61471dcca255f85c8f27e81ed3d50303f67652f2e1d9c00e839593d512c2be5b),
  (0, 0x3a7f7ccd91c5d69c1fb94571e9fc6d6e20ee2288633343b94472e83ec5e39d90e065bf17ec3cd2ad1010d9082e16007ec6aa0acd31b9a, 4627, 0x5cef892633c27bba63c8510e1be104d7b1663f9f71231d7c64cb3e2),
  (0x1073e43f9915ed109877969c42881d3913e26be887cafed22bc971dd1d028ac21ee25411c9b0380ed254854c620dda44f16b62b30ba, 0x1759f3ed7c688322a2f822d7fdad8424bfce3346ee0c2f3ef13aaf646b56310b67b72b3ba6645c8c70a9f918c561b6e27898bab088f, 0x5887b2cc, 0x285afdb6a27481a1cb8bb5d158dfad8568b039f4f0773ec364e4ab),
  (0x2b9483bfd59a5652dedabdeacfaef6bc0c73abd00937795c7d0c5dfa6fc11b714d48c100f525cb26b1d40790d4f2d25ac2b, 0x295bdda03e6b9df905037ca9dfc1285a685d280e0427216267bb48475dd17d2ee2a337caed28dfabaf8c740aec780e8253f, 118, 0x6464b5c37a7d6a4c193df4dc0ddcb1bd0ce4b83550ec10f8af),
  (0, 0xc78db2971ec37f38841aac7582fc83f672e95b1a67409a8a897290a8e1c863497e5e1f6e8591f7db9da13389e9eb512f7, 2791, 0xbff824d260e6c4605025ccccbe4e53a1e79c861e738f30db6),
  (0x9ae28f1acd1d6cc2980b171a71104550e1ee902558800f8256d59b3ccb76b44d77c6102e37c1b6c4875c246ba2db3c, 0x4c83b91e0ca7849e7cbed833a2722028c0029d6824152db8aab9a91a56f32ad573e24ce43f76050304d049a191b71, 0x25887a2748, 0x20c55a30e7c3def791d70c65d3909c22beda5516cdb606e1),
  (0x52aa2fb4626006f0d860bd681c29174331ead4a66cd3a654dbf0d152c20b87a958625c61718b7644a150d, 0x1af86ccc76642e14d89486ddde2c6f9b3c08e1f0cf5e11a69e52ad32acda19f1aebad62ba8bff1c83a0ed, 24271, 0xa3196e78ba4bfd7a22ae5c3cf081a4247c5f33cf41e),
  (0, 0x4b76bf549c425f4f08711ce645e15fd11d66bb915f3c9c84ad5a852ab9051acaac7e9e8aa5b07b749, 0x46acb8bd4, 0xaacb12aae87d14422faac0480698e918affe7eff9),
  (0, 0x4f5136e005a313b7753954f07f96f38a7e15a35d980461660655c18d5b81e17c6b41280ae, 0x15870814, 0x954f773236a80ef4577fb4242dc87b03d236d),
  (0x5901bd48308bb8be62b3275a06b5d2d1a1bef81ebd31bb7c138b088487fb72a72, 0x2ada336753c04ed3383f7635bff19af304230cb52438655e9193a21cb9315911ec, 0x140805bb600, 0x4a95ca5635326ca7bc0d0218ba795412f)] _ (by decide +kernel)
    exact row_ok 67 121 b0 (by decide +kernel)
  · have b5 : Nat.Prime 0x7140df7d5abf4b71994074df5cc59d := Ecpp.chain_prime
      [(0, 0xc0b7b6e4257ccf0a9c07eba4239ee, 175, 0xee37341875bc0a2),
  (0, 0x2d6c218df1bccb4863eae3d195bc, 0xdbee1b24674, 0x2e8b85237093643),
  (0, 0x4f80e357160ac68d6, 0x3e53e5ac, 0x198cd0963),
  (0x2dd1dc6cce, 0x12ca745dbb, 216598, 209431),
  (176879, 374089, 136, 563),
  (4727, 4810, 40, 289)] _ (by decide +kernel)
    have b4 : Nat.Prime 0xa9fc5f2c3188c4b747c9698c904b46bdd37067a6141c3e81ed97f808e142302b14dbb3b6dac2c9813e95a3cba1056de3 := Ecpp.seg_prime b5
      [(0, 0x6203d9b4caa77b3235fc2ec8573dbb509cbe585bfe044e53f5d3a461d97152e6e658ac7ab19697d8b5be849cdc24b09a, 0x385183, 0x3810f4958d3a94fcf67a0da18804a0ff3d5b8c32f56589ec2),
  (0, 0x2bb434a7c7d85566488ccd7c5d15e77ade16a1b4d17feb7c0706e27956af9c9aa17c8168ff087dc9a817b4b5963, 14929, 0x757a5ed0b009a871b0732f66da4f37578d280256a943f4),
  (0, 0xa188b626404caf1bf046be93b3bc1fa83ffe5b5744a9db90bfe39fe0e7816681200148635f20c8a000d65d, 0x1bdecc, 0xb5551088f7bac48eafb1f1b7d56c4bd8d0ea5d60f909),
  (0, 0x4ed3ec45378957f5f2188272ae4d6a83c43bed2ae94c1ad3755da76caf22af90adc5d74f43fdf1b8d5, 183, 0x35ffd185ba6a31c538593e1163a50bc798859f9a04),
  (0, 0x24d6a5e03c3ebc6ed299e8b7ca7befd13db9b67bbc573c0cc945c5482a3fbf4ca8bed2ca2a59cc42, 0x47094d, 0x133ca00499a33267229dd4ce90da42b003cc7c73a),
  (0x1f657834a54a3e3d88a843e11183431cd2f81bf64c628ce4b56aed1072f4a41d43e7158b25b, 0x13bdd3dbfcbfc1d41f7170aa679c469a201ff69980089a1b1591de0d99546887ce01d229b3, 369, 0x126690b1038d6027a73fdbc57938e4a6d967f2),
  (0, 0x1a55a3f63054e15585d7b8e0eb0b4da86b5565563d201a10150b9fb31213d052abe94ee5b, 0x42b4e1, 0x2a80cbb6210dcb6907a1c6738470b4f33d44a),
  (0, 0x2a2f616a0d77da5037d86ae24f8288c8b07119f5eac5f90671defab6c2ea3df5cc0, 0x157767f, 0x86334a89a5c3d943251e526d3202cc8b48),
  (0, 0x1faaff23582aa92e07a37126b1fc018d064b01ffefab192b6d1042f29f723, 0x523ee1, 0x45139e8f2cafc10ad0b6878a26dee50),
  (0xe2ee5ba4cca85a5a829bf2f293b2b9e9d85ca07df3791f2edd5ea8e, 0x7fa4502a9578e5c205f6b8974a012f5281cffdab10d5050b5850980, 36, 0x89bea71277b86ac0ee1f7a278de7),
  (0x12f2ab8aa377ae2d8282b6d3576ae28e0513d447a81642f3d9dc4e, 0x5c2c9e94f774c0d7756aaeca21d1de3ada9ff7510058808939ff58, 0x3e1767282, 0x219fc68313f411cad25a945becfd),
  (0, 0x8c6763b3efe36b21c570fd726a05ae7350b97ea4dc4a2, 215569, 0xe35b53aef2d080fb63e230c),
  (0, 0x79ef7627d944ee2245c2556072d6fd14227d07038, 0x12a46bd07144, 0x3e16cc6a4cc803e2057fb)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x108d7f44f12889b87235e05855f042089b98938e519c680a3ddb1d5fbd1e598879363bf8fafd3719b157c432095a5c677317a9f0e63cb3dc1524254474b26053536f9ffbb4ece4ab7d := Ecpp.seg_prime b4
      [(0, 0x4408d5fc95f061e62d3bc75342a5080528ba9a53176f258864c2bca0fed4b5bdb3770f7d787e7c26385f33acc2d93a6b8fdfe3148a03077b4ce506b518a3217b24c9aaf3ffdbe51d9, 0x35560d7cd, 0x10727d3f3e5635d9e716f9106d632dccaeae764bf1f1d87266feee2452b6e82d70669a5604),
  (0x28793e127dcbdb79c42658f92e945b75526aeea5ff6896c7357e7f964350fcb38781b6952a833c3fd664bf891a98ad05fc86dc74a658486d635e9b1552a1d7bfc08fc838b, 0x7511879f48131d336cbde882435820afdafa50fa94d641240a52faf6ecbedd6d51e41d39c365e1e637a21f96c3cec8f798082931d0e15253b321ec52f79ff5067b05d62b, 0x7c3b30bc, 0xc0307d25761ad56d59440bec91003a1e249ab3f98deaa84227ef3de0026e82c7507af),
  (0x92e3ddd952e00378f53d7205eebd1b5094fb6efdbc4c2ce11241799b1ec07749f61029f2b4e112d64a0e9343784aa97b0078ab4f04addb7648678e3cb239633be, 0x2f003f84820e0b2d0340abf1c8387e55124bdb18f3e1dcb596c969768828e2d72a9d34e88a09628a1ee52918964e3acff437ccb05e60018ff791d67df4c3b0920, 0x4288421e1, 0xe1024981649f98c8ec355fb875353c5824078b3f739f889d05e6e540800c33568),
  (0, 0x179005f5d2853f8e2ca2bed3ac79c81fce00bd52e5214397bf845005514aba4bb79a0207ea7a62a134d5952c233633c9984548579067b041fff74abfa, 24427, 0x409c13a0a44af5f475fc277a760df348f6903f5595e9736b140f00574c582),
  (0x2b38ac4cc903ca0cc29cd295197ee949f66c5402d176bd3f7055fc5ca589cbfe1ceaf2a3fd49cc6beb4cfec2ca474a152900e372c929f444d4b94, 0x66c47e0bf727cfbf3539ca61851e215fd275392cafbcf8b351f785e95a548e06e2ac061824dbf37affa6a41ccc532894f0b2cb6eac76d257566fa, 0x2b8a9341dc24, 0x2e1753089e7533d93fab0730b6b9e347420c1a283a639f3268204b377fd),
  (0, 0x21cac90e221f9b9f22714b7b84a84428c8834bb658ad8da474d0f8f216cdcab465331cb2539b55da8d54df2a7b4077b629d579b6a4, 0xaddae9, 0x1c4e5dba73485dbee1c7112a72a57b4ce5c7540588cd0c7f649a3e),
  (0, 0x33f45a116c48e5997cdd9b5b46335e9242a41d6b637f2c8bba6756546d95220d78a5772df0cee81a435cdfea3330c5dbb11, 787, 0x191d80f5f9dab40f00b93b5fe01cb9f9ef9bf04e3ffcc3782ce),
  (0, 0x845122ff589d03058badec48d5e1a0d88e49d4656d5ab039087efdee87875f6f8a66c079cceed24b74f5c5521c831664, 28, 0xc281e7682a57e6ce1a5f4a6db78b23d824bb2f149ca81321d)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x174cd63911acdc53a62d03865d3d42795ac7c41b78e12319b8685d029a7616969ec8f9c31df9c501f0598541f095a4e7bcc6bb3e3b130c9951f6f778004d28ccd4a029d2ed568f198891462623629b311c45c03efb250b02f24ac3b22d := Ecpp.seg_prime b3
      [(0x97034bcda229574a00812cb1cdf56c4802dacde4ef6881bc9b19cfef237318e8d43b06d212c0e140b0960eef8e2af5b549c6d84cece68387fbdf6eff88d869736437092db30cfa435b1506399bd888f5b89160f5787bcf309b1c5463b, 0xe775f7ee44202702855b4030a8d20adbfaf623896336468dcc0f55817b42b9dc55964180426ac6486c90ad334312223ea5b6f083eb3ee7c2a28b00590f2d9a2afbc36b64a147b106b5ecb452d77de4ec6c21216f04f2d32ec42e26c5e, 0x2d71df70, 0x6cc75c6340724d3252d709f175b3d037520de1f1721cc952229263f30581e5d4b42629f9e8e49740d7c15c794c783),
  (0x7471d780f55402f6078b488de369e44f7a35f22da634b25bd47807414720fa809df5e5577ec41daae1df239d0e1155c596b4e858305b4fdd0b96af2752b732408e3ddd03a9460c531685005255b25027139b336588f3d12ad1, 0x5ddad223d22129a43dd15333a4af1d141d59d5b90defa82738e413e12280de26e59da5bdefa0ddef3170bc1f825b5590fa22ab95ed5045d21305fd8392970229387b790b739c875949036dca4cc89214ac467e0e619627bed5, 1421, 0xc39196ce8ce64ce346e9be5b8083f442459f9d9d15876d99f5d769d9aeebc6b34d224ae2cf3812a697df057dc),
  (0x1504a5bd1bd5d441333d0cc38abe405c7053bdf64feac0e39d50ae83ff8a9623e4a38a7b934528c083364f497e0149c065560f5f378d70eae3037345957788d527db2283fdcdf114c70d966a9d38bec2f3647fd8716d669, 0x11003a96042db8d37c74a86c921d265c4ae322ac2250fd3e4aa7f315749dcb3c909821138192b86c6759431358be7ee611078ada1797018d485c073c592784fba8ff294e3b0a5e8dd301446b557b0cf70c551c810b8c384c, 0x68e390da4f8, 0xbcd04382b7174c0e1e1c97927eea526dc8ecdea12aa4edd5355aaf46d8b1ca2fafe112aa23ee798ecb235c0b),
  (0xf0007cea25c46e4fb65b011285d2f362adaad83b9d5aee82fe6f19fb1a5ec6cd8b5077d2a7955ce6bf8f80a57906be9c79b2f020ddcb34f66e5372a11a8dce4924c849f97c874b114cf746b266459d03e31e, 0x2ec51bec968daa76a0c47b74b6aed38d0a58561a266e5cefc98c211c8c04cc6ba9525cc721902b7fe99147a2142ef91b12fa045bf56cc391da88abfe0e9f0b9fd986f756f954bdc6f8c5e172b46f083709e40, 0xa21889269, 0x4171ea1fc92cca4a754bc43e120962969173cf3543146aab99a41b8e404940cdad16a81437a4e156abc),
  (0x2437bfaff6a520ebfffe118b16370d7028cb1a7013de7be0d2fd045477590edd85fcd4348909a7e4e41237bbb5fadfbb5cff94e8c17cf066276aff4474476f40aba2b410d17d1e70f466d31ceac9, 0x16adfb677d465eaa51111bcd6991ffae47882c98437f14c90c59e0fbc07d0ecc10369da8fd0192b64a303bbf2738df1a2d12c621e9131819d2879b7d9ad1eadccfb84a6989cdc7e24cb9b9157ba6, 0x17c7cc5c, 0x1e6ba1f658893b551a95b8cae263a79bef5a35a9c5f11a1015bff7c5b5b4323a1231850625f37a1),
  (0x303fbc64ef53d41e10e16b100c3be297b6493dbe11ab9fa769d3beab7a42fe13ab9da6231342268172820105115d855f5677214867b62d96418686e6c5cfb3a4be36ed3e1b6e1ffec6628, 0x268f3c5b420226f89b8c8a3cdbb614dd9979943dbcffbd580929048477d4c8055dea7d575da6f6c7565ffb17ff448e715550e9ae262c26a5ccc6f5c4a4f0a078605118e6ffd6e141ae8b5, 15175, 0x14a962e5e552d34c012cb3774f34f42f18bc284c8eeb9c841762ab34797e36ac687c74e088c)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xc0ab1f5826a6fd0bc4b7ff712f478cbbe9de61df60131e2843260dbcb7755c6641d0954473ab56a792027d6642c258df2712d227bfaa73220092cd11933099ce22f82da6710f393b348c1145e51c8e01f7d5fb393b2b11ee98021c4a203e06704385febcf0135a6a0d7f6726381 := Ecpp.seg_prime b2
      [(0, 0x70bf89f4539b5c20632f8d8de81e14488be6434c59419ecb0c76a441ebb7695bdfdd80a791ea0af39e3cc0b89c656708f52c51470e7383d181afd9f77a1b0ef7ced8ef56f8812dd15e982eb5a07bd54f8782fdbd1e03b6ba6c2f609f58747cedaca4fa1c401a6d367806d93a475, 0x2c156fe3c0911d, 0xed7398f316efd45469c6fb2f73bf5ce433b72bafc406c357d9478081ac8017a4ae5692a505d08cb36f7afb9a1351c71ccf61099c0c3454),
  (0x3024c73feb9332ec3294db6a614d4828de7e12cf49c42400dd070e54ab97d7a073c3034914045bcc4ab9537baf48bc4da4d9da53930e5684c33edc6f493880774e3f372cf97fccd8b61abcd8a6818d892dd46135920ac7c661c90c6691d18898a3a287cf7c751, 0x420fb0ae3f4b456c54db7b3d0c258cc55936431ce9eef08d738b3dfbbaf0ee758e4f82407de32b212ecc7bdcd6a9c8b2f71c481f050947e0b85e2aaa70fceb434e7093db8cc625e69c6bc4b2f609d87fdfba2bf0318ee1d0476184090a99ad34f028a787663b23, 0x6325210, 0x30b973e84cc7edc5c6cdda3a677798f3a6355a2e034ac6127e2a30c45652720204bfa236560c34235e55a18b48964b645a1df7d7),
  (0x7486bcf814dd8f51e0c7845f4ce5001b0d8e37796e7a66aaf2ef31636b657ad100143a2f839897bdc9f753d135784764dfeaa2813f168a3031f4e66203713bb89f16defb3ca5d6d9fa3398b630f253144c175bf86180d7aa6a004d684296bfd6f8f523d, 0x418d3c1e259bbe69e050bff4a17545a6c419e66a82e511e81f2eb9460206cf68e4018f86e1360740cec943a87065cf738ef3046edfd2fbc74bfcf6bd5c90971adbaa20404d57a906a8d1e070b3d27e5d875a47d0a65d4f755383203d95f98dc47f36bc1, 0x5a2a4cc, 0x4cbf580faa2e8c62c87efd8563e123545b809ecf7e24d27c260c2398cf3a334035022037eaffc56a3eed11ba93539c09dea5),
  (0x1fd9b0604c924fe3df1a4bae08365268afc254012c0d7fcfc80c7cf3e39fa8e7cebb856e31cce115e0addd6541edc4b1e51688b4f21712545f5b6f7bcfa6114a5564fab95f89b79aca20357f47037998ce9efee2c445cfb307f950bce2bab37a2, 0x106cf1ca7f921d1b1c6009de559788e74c31723bfd686e4c5ba37f487e71dd2b3da4d217f3599dbcaceadd678cf42cfc844a014ee876075b55936a519699b2c98b79d5977f450fb90cbdca5c69777e41c4bed2c383b27b8ed1a4679104e036c4c, 6, 0x45967e6dd5bdd202e3e98ce111dc68d456918470a1ecbd63439a8694de27880959de3034c7dbbd330686451f6bfbc24db),
  (0x419b5442376214ca3274903cf4ebdb7939633243cd4a6cff3fb730e09f0e1125108760033c232e13d76e200daff95b910ad191fc55342b32abbe75ef94ac94eb2ac03d4d0afe558f1a322e38c43899b3449602329e164cd734408f932b943e18, 0x3869925d2812ad9ba3d783e3d26876cced24bcac4c9f2f97871b8f1d3b704c031353ce3afca04f6382a22833be785d1cc4485de8f565372ed1f4b1d1142a7957d31e8c4d7b07131fe2423d71aeab028a55d2d9967902410f599882a0ac5b1faa, 0x3aac134, 0x130183e78178bf4df337edf7e8f5c2ff35c9e4a9dcdf614bec9abc306b2e911f6de00191075b0698a8c3abaaa979e570b)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xa4b044b8d1c1e77b25dd498a8448bf1a01a7b85f64043d6020f1b70d3cb1810715972a793362b30576ca3213c5dc261d2ead341d9034abc6ad867cd5211c120e49279f1ad920efc80da08c531c5f8c61f9fc7e42537c3c19e66ce5fb07edbd7d0b21a878d38bb24bde883dcbab22d22d9e5b533a3a819aed := Ecpp.seg_prime b1
      [(0x104bfe88b7dd06d169a8187544c191e704689164eb67afa0b63b9ef7864061078d7862278b83b9d02179a22a58ae3da444c4bab17bf66ba837e361bcf68ff75a16689ef86780be86edd44737b856c660cbd157b665aaf644304ee5ebd9490ec0fbd61a9dd8f7b7b77046004c293755d7d951f3d6a4babea2, 0x1b386390300d2868ce0b7f8b0342d6b4618182c54692f168291a3ccdf4f8b94164ed13f9869529c3b7b249d28922b6f618bd29d16536d2d5b7003db67aa7682a0ed15de0bc145da37c1f32e4b3f33d3b38ea19371398ba149e28c3c26e20f37fca4e8e49a315a8734366ce598b32c8b6bf274c2ad7dfc59f, 186572, 0x150aef03c3b1b6c6e1bb50344f2389b6e20e82ff294bb7e7af135cfc9fb58cfa44ab8db0cd6417ebaa110653e09cbea50e35aee300b7844e24b332bbf),
  (0, 0x3373c47db6d4a47cac20d4fc10196692d13c5fe3e6e283c9e093ca851f82684f5b0b4fad12a57fd753f649226a0883451cf51245c3f22e2fe297c9f208c2b1f3eb2bcbc1ee83b14a13df1082eea55bde3e997f37c852fb4e67273b1451b8b5f6119c6d6057ce43da703e8f67c375a54a92c7e5bb557d, 741, 0x1710086c56c063a9d860bc72425257066ff7d3ca14de1ee2be6cfc6067abb588cea5f3a34a8760530a404bcdc344ed85fc55fd6af0369288c6a7c90),
  (0x5da0c500c17376883390b074c7ee23f4762059f924cf260e67fd150cd216a1f66b43c3123f329aa137cc6fc0279df5a398bff5b0d0a054466ff75d5cd7ac8b0cdb0b670b81132424099e0043c0da26b79a660b6f99c661fc0b8e40c7ee0ffcbfd3d5770c6ef0a031c6d14279677bf47a6902e1a46, 0x10a9538d39ed530e04b5bfacf3500c55d156973fd1151fda1b8c53cb0d5226e46c024578ce67b992b5491a4bbece0655b94907570368a7d2735ce0cb69632d9b2d247f0900694ab7ff7425ff6f4df2d1149045808a52ff80db1f006db1b47fa1691dbc3cc5514c0d9203e9bf0c83ca26aff2dcaa68, 0x18d33ed2, 0xf3cd6b8e21caafafde1ee3c1c35bc510433f1b529c4f7b580d34ef821e2a1fa3e10d99618c5d17b5f6d80d5ae9cf2abc680be2190aa258a3b9d7d),
  (0x894699cff4939e9749ef806c1ed26e3f70d2223fe03866d4e0d6a47db97779f91789dd3126720a0df6d63fbc27eff8b0349393ed3d4ed2b59da8372e383ff31c04eb4c78e276bbb1d252b4b32ea9928ebc5df484e6b7917b1413cf0f88026152ece3ed10670a53f04d3e2aca749ed4ce40, 0xb1f56682e89faf7a84b7372ac7973cd87dd0151b3474eed8f757292d5086c8bb54b98ce75a1b6b6bbdeb84db815917cc2a536a35445e9c0fabf4f62ab460dbf3564dc99391192d8aa894fd806dceb95c773179a7b2ebe9197ea9be46c7641ae494b0acc3416a07acfaf5572ffcea5b79b7, 0x111d6d50, 0x6f1202ccc47cc923243f5149ff97316bb63714af4f0b1efcb07f0acd9d2f20f6f70d8dd236f82587b2537290cc25cd428e915585aae41e7d7)] _ (by decide +kernel)
    exact row_ok 204 121 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0xeace89b240d5b64993fbb309003d90f6be8b2750464be7e22d99a7f4daf7940a221993ac90a58f6a1 := Ecpp.chain_prime
      [(0xe67789358028216170cc9f74b60da9f2ae5d787e2e5d5145a9e85af4368899afd634fa9ed0120a733, 0x9d43139e477acf1adb72a6abca054a46a047c8ebee6497a25739b5ae65fce91294f9e12b76c65b470, 0x152f66625d4, 0x2721aaac80495d0d18db5c5394492da46e6504da3),
  (0x91a7ed4a2893b33779126b2a52d705ad3ced9fccb9110fa5209fe9ec96f725336ec5ced, 0x13888df8b57331043141172b28992a070a6cbe825193a052e7a03676364e59903601fd8, 157427, 0x1ea51ea97a5f9c7fc5ef95a7dda1bf9a9f74),
  (0, 0x28b5723709aa730939512288507aadb28fb22841702727f59bb182d907c4928e366, 0x1dc256f7507794, 0x54947c8edc06d08bc0469535ba0564a721),
  (0, 0x403548cc3c154c732da2392106142d791d0bb4987a50b604b76a, 3796, 0x36aad08b4f90f79a0d53f65c7b1),
  (0, 0x14511053a392810c1b0841e851cffb3d3ba78362501de8f26fa, 39, 0xddd4706d83fd01175d4482558),
  (0, 0x61d484dcb3e7815d580b31c917482dbeeec3614577acfa072, 0xe37924, 0xbe3badf7b71348aaaf244b2a5),
  (0, 0x485d3cefbf4f60de6c0627ec95d2046e8682371f7bc, 0x7497394, 0x18e4796b044d408d3bc41c5),
  (0, 0x25640de4f7d54c459bb9744a662a9a40cbfbf, 24213, 0xefb0e1792aa6b32674),
  (0, 0x2709744bf6663e69215e42800be77cfa5, 0xa41fc754, 0xce738bd38a658a499),
  (0, 0x929705de61e236be5de9694e6, 12571, 0xce36ecf013858),
  (0, 0xe12f454fcbf442fc7799b, 0x1bd287, 0xf9a73289a8),
  (0, 0x45b3a1337191c41c, 0x108d8453, 0x6e99bd1b4),
  (0xa49e971dd, 0x1c4d91ca06, 86724, 0x1b1e1b),
  (0x14f5fc, 956864, 564, 5063),
  (497, 479, 20, 191)] _ (by decide +kernel)
    exact row_ok 12 122 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0xc3d2996d30f1f4e74b478a14ac5e0a1517f08390b95d2bcb30f5cf32499b6c61e477ef619224663 := Ecpp.chain_prime
      [(0x28e1d52930276d9efdd3adbcdf15433e211782d66627c639a2dc3a6863b123f5c64aa473bb3956f, 0xac85d672ce4a6443477ba4c12299232b1c3230be365e95ac88c17e7a0f0b72a3458d527d6f80a8b, 2864, 0x1bad900d0954e363fcfeaf829859591eeebc0a4d),
  (0x10cf60a019664f4e8e1bb0b0f057bfee6d15ae007e41a59920389cde42fb492436c0da6019ffb, 0x4b8182ed20dc84ac952c14d1ca50c43155e28006aab2211e94e60d10d04f61bd689833d5aab6, 0x15f2fd31b81a5, 0x1f8df6e7d92fe237907d36e506091271581dc8e),
  (0xb1d92cf731a90bdeaf58adacd80c9ba98db1e2a3d6dcaa5f6f813ec1b65628aa, 0xb71405aaa827a8e88e302921700f9bd7dd940dd2ad773d3a1524c54009494be8, 6, 0x18b1e4b316db78e72b467386fea699847),
  (0x127a33e306d85b468b89c6ccc8ad244a0a3dd12b74d89b3829263de204ea5009, 0x11704f617e1bca954773368e9bc1b6770cedda98641ceb528e57466971c2e1c, 0x1611972, 0x1413a02c492f7b4f7523028fa736468ef),
  (0x1562e906791d56e2c46bdc2bcf27d3967f7e89ef3ccebf6701457dc91c, 0x4e8f6c529dd090a88f98fc4e30e14b8410c8b9404ec74a126b7814ad5, 0x2eb3d0, 0x11889f48137ef74adf62b4533de2ef),
  (0x2c49945cc127dbd40d0608ad31393d64c501a4725122335fb87b, 0xe61dbac4e72e8f844d304f76e9242efe74de6d070d34a1f7b64, 338371, 0xfd3323c12760196b42f1b4e9ae),
  (0, 0x13fde7e573889e0127f984b896629326f98cd7097db5f535, 0x557c91b5ad2a51eb, 0x128655cfd2b0075588c740984),
  (0x480ea3c2637e20b17493f7e2540757d0, 0x67ee47fea3a71e53a5d1fb9202ceacb, 4240, 0x1860f0557d3b8d757),
  (0x2f75441eb11ff1b8c9a49ad62fc15, 0x1bad8aa4a2629b95bb793ffbf6c61, 141, 0x8421458dda86620),
  (0x733dcfb17ebb9251faadc99a184, 0x4f59181b1e1572418e50ee1b5ec, 0x892d36b24, 0xbfb91a4f55c0fb),
  (0, 0x12e8e6e8c7de2a7ccc, 0x422ea05, 0x2a92457e38),
  (0x22b5d1059377, 0x1bca43f9ed09, 0x1cb59c, 0xac6e07),
  (0x218f5db, 0x2038061, 912, 10505),
  (3449, 36306, 80, 671)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x5b534cbaa16c2bec2d6a9ded295014acb74c4db702aab55e2ef23b386d625299e2b58c2d3dfdea2bc8809c28013d86d873505bf0c26a3a6310e417c8a023248806a1 := Ecpp.seg_prime b1
      [(0x2627292d17199906bcf02dd1ee44c22aea449f90d2d543286349cb18e387a99f0b4f4dee9c49f2da886471d5093d2112b4d6731c15112d97295acbed233ecc0acf5c, 0x15bfec3d20a2909cbe825adee3243d2c4a08b4b6179aae4b3e41a2cd9e3cdb57405e75b864a4b6755bca7e7ae839e53b6aec39f98ff9a7c343fb0d6695f394dd7ae8, 0x53f274, 0x1a0bf8277335db9eca6893223906f0f60206aae7b968d5c8e854f41a59c54391f53),
  (0x18b5b5571976d72bf9765da9e1d50cb7cbddc150aef26f5748f687b0bbcfc07a48345eeea675d54a98f03703ed652162a2419e2d6103d38ef675dda0c98624, 0xc2e430ac4f54c577732a096df45caa2634b0bc4e022d1bb99ed31fb0c88634549682c03e2110e93b8cb251d48b3a83280cb8a2b64f037996f493f74138e1e0, 24677, 0x5a670d0223f1769a79798f4925945098732523acfaac4ff374ad6a4c3a0e0b7a),
  (0x2a6d34e433d109fa388adfe567e037f93490d463ef08109570aba14423404dc0c2db066af272db26f3ff350919f6c65ab580e1cb2d300d0ec72d082adff, 0x2c5601678c416e38ad7b3174179dce529c579c0a2f6998f23005b8e1d20dc968ba5f0e2daf4dabd4aed004386df77771d6ff04766901724a9c2613e9e6e, 13, 0xd1388b80f75e0842ac5601749aeb05e664fa62edd0de6ac4caf885b94e446),
  (0xc32b1dce822e97e039c0b0974a68a55fff086d0bc438802fc2af289fe627dd45df4f5471e9761ac3ffea182d170ac7fb803ddac68e19674c764bcd732, 0x2223b0dd2ffa4a953c2fbad1b8568c4311fbe8a7ace66a071f551de97b1670d16daa1a98297cca8aa5f30a65712c3538274c71e7b6254ab31f7e2de083, 0x96ce790, 0x104cfba43117e2d8513e040f90e2a3c0b2063e2aa52fb372d1c25b59ef8557),
  (0x359571c41cb2755ca2169eb5f0a42e2e9f5c504d76c85feabf2baee2c7f5e57fbe53baa2e00050a45a03d49676042ed9f578a50a41a668cf172, 0x77004bd871919250a72d8e58d3f62166ba8f935f5f80c5b7bce7b6e69394fd9a7711fdd1039214b4e08c229373af73c54473843c1d99ec37b2, 0x73db34, 0xc98adcfb297cfa24ee3c84c59f55b6ce5db76ceb502a015040f5955dd1),
  (0xab3e96057d7199bfbcf6e03cc6b4112217da4724110ee04e37f1897060b1c55b4d631a8305bc6c04c97a491ed3de41156c89a41be62eb, 0x7e66a5e5cfca06d54ffb761b9a899b33fb073a7611d34e64f816c58669913fc2593c8ecb97fce5d17d416732408dd69bfa05fac0a40ce, 0x5c7f8773feb83ba0202, 0xf0fa32109ddd17eccc936b724bcc69e87b72e40a6061291cbd96891),
  (0x1a395d3274777aad6bc577af23d5e0b161989dd951fbdedc46087af97d184707154aac945659db1734646d38972, 0x2116993bd2a9880683ce6a31d164f2cad7ba3ee83e2ca4d7be1bbcd2798d70c01f4b8505c02b752c578b616fa50, 766951, 0x5125fe38c5889804223d6dc4f085a96ae93fd1e8f1be96),
  (0x2984d2ad55a4d4e61a59a3b4c8d68cd50b572b92fff191eab059d5dc56367ceeaf18d74f1df835f214911, 0x2c1284abc603aa340b9a4f138e9bc64233fedea5dce08652a895a9955eeeca99594a26e44ecd015b24c65d, 0x41faa84, 0x1ade9382e757983a72d25891512fe17a949a2dbb069f)] _ (by decide +kernel)
    exact row_ok 73 122 b0 (by decide +kernel)
  · have b10 : Nat.Prime 0xe9f241c35baac15296c4239b35f745fc426c3744815f35cafe55852cda641d5 := Ecpp.chain_prime
      [(0x1899f1962bf71559bedf75f0f041c61b2af56e142cab5322bc262da8db5ddd, 0x814e7afaa0201fb03dffdb52bd4b38ffdb7a6da7480d5f8d05bd94e477a186e, 9007, 0x34edc2b707fbc2825fc60fe1ed4f0faa),
  (0x6918ca3c1ac9f0e96c2b4308c7a961f6d6cf134dde24e1417732a49e1183, 0x2aeb7a37d7dab77eb263c53f694d93cdcdbc89db1fb58953ab87689b7705, 0x2e4fa7b76, 0x2e7d3550dba86f693c1105b5d8ae50d),
  (0x19c76b8dc9ae5414b38e38728f5c43a2216bbe5fcc9ff149ccae, 0x14603775ba58ac0e8be802cf812eeef05a6d00e6c248eb7418cd, 0x6fa0e41, 0x759d3ec8c4bb48d0d5a010f144),
  (0, 0x2ae3b23ca7fe30d876ab5a3f19222e72ed98a1fe0622e, 63487, 0x7031183e0dbd4bcdc8844c2),
  (0, 0x15052b24c22418e3c94aa5c81daaef0f000846e53, 0x8ff3d13, 0x35698e57b8253c26a9c00),
  (0, 0x754def2ca045f65a665d80e3ed8a3ea163, 0x4a623b99f57, 0x11f1e935c4501a2f1a),
  (0, 0x2d768dbe8dd355143f4ec01, 0x80137516a5, 0x1670a31819b64),
  (0x9a02cb59be782, 0x1ef41223562021, 780600, 0x2a17a571),
  (0x32d86e178, 0x37d276350, 17107, 477460),
  (0x13390c, 683540, 393, 5130),
  (574, 2461, 20, 137)] _ (by decide +kernel)
    have b9 : Nat.Prime 0x9a0f5878ad3b4351687d5c1e01f9bbd1b7110b0380b2c695d514f17011135c095f7362ae76db7d79b575b63d6937d2150d781596d8efaee3d := Ecpp.seg_prime b10
      [(0, 0x3dc79d097a2ceeb03196e01cdb45438a9882ebc97569ab8d3d7cc015ade5cd59b9862fa2e0ceb9327c60a2708f3ee59be6e6f32e12a6e833f, 0x358786c3, 0xb5d8791b14595b62b26da53e0ad0f3d12f5a19fdb9593ba0a9db089e2),
  (0x141fd7c5b064f61929a290faf8a6b214102599d1b86b4d6173401bbc858d5150cd48a1f538622c02c163014a4efff13d3485c482b6, 0x1fdc6e6b01140edb9c03a814cae27720ecf2c7671f76b0e26a424ddb072442fb59c51b3a844b5040e6d6f9f1891f082c9064edc473, 162, 0x194ad5fefa94da0a83dc17ea3e85d565e7c885615e2c8fe34e7e11),
  (0x390fbfcc48569bf2f380e86fd24c45795e9e96f983e7dd4d4417f81ad9597541fe873f1e7dc6a891115ef205d4d8e75cd3bdacc7, 0x382a087be8333f1b6ce4cee940779c9eca3018a44c0c5334cd30b2fcc7c9bc065984bfcdf3b531093a58b2faf0f67742660fd2a4, 116, 0x1c1f6f963f5ae163d192b1953433535ae86a66a0650efd7915541),
  (0, 0x1254a918579de3544883085fa8899de577c712b0d3eed810696de7aa0f2822d5a62d48cb369dc071a0cd9c03a54a39e7f21579, 0x30414b2c5e1, 0xac8c59137eb9c13aa192f18bb844d778ae04235ee974891726e),
  (0x6ee494ac738636c466d5ca9899b2e3166263ec1aaf669625befb8a5fc4bf824ed7c322ddc91d820ae80b5578846, 0x2cc6e7776f09eac35cfebb879eb4d122461eb64629e2831617bda1efd509245160bff62d9d1220bd488c11a655f1, 144, 0x132d19fbf00be64ce6609c8de06074c922ba2fcde3742b9),
  (0x29b06e99e03158d1f5b9f5996648d356dff1cdc4aabcd80cd0e18358b442bd6ce4f2f009670917157c014f1a1b, 0x286e0e9912e367a5925492e3c6490fc24bf4bcaaf87b314033e858df61bef5d0b2d0be6810a6a963217bec8b9, 0x1d13f2d9c, 0x12b3d038d23d1387704130409c0ceb8488469d51b959db),
  (0, 0x2bfcc432f5e9052af4e5c1b3739fab92026b5c64e92df3483f3b74166fd6ec77ae1d323765fe275f1b, 387, 0x177768bd598f047cc10617ad267564f62fec8b623c),
  (0, 0x52c853dd0339e5aa2cf64a43666bc5799d42dbe6db7e180c9139ef202486142adae5a77749d9ee2, 0x3c715f, 0xbbe280658ada5fd099da84fbb331aed0d741981e),
  (0, 0x433c1aeeee747f000a27365b6bfbe9fef60f0e170cea345bd3318345eb60345bdf3a91d66, 0x2ece89d, 0x25581c9a28338086436bb26b8a5a5a587bf4ce),
  (0, 0x9107c733b26be3cc950985bc01d6723943ae785b083f2c4ebd6a29ecd46a60bbac6, 223591, 0x1d52199cac3e6ae051237fa38d17c541788)] _ (by decide +kernel)
    have b8 : Nat.Prime 0x78f29828b2f34c00170863ec606584a53c2096b672fdbe541cef690be215e77fabe122a3b389a91dc818ad218c747b0d0d05714af1aa74718cd34bfa1d590f67357bc6e52b83ba677fd5759 := Ecpp.seg_prime b9
      [(0x2ffe489238ac55bef99e1ef123856bcf14f97a5dbbc9677db01caddde767c7f9ae21db321dc5371022047392de6eb8e99da5b6c191dcec7563fbc588f14354d1ba3342ffd6719678f18fb7f, 0x3d5d01d3123609e17a035408364d525dbfd963b9ba03c58c054968dc88153ad5367926d262412fc6f47db60ea9e8f1fc47897f85608b534a935514eb99a6fbddd51cd5c18b55cc1bc7b9c82, 0xe8e3c931, 0xa251abfb8c0c62db541beb13117e199fe88a40de6116854b7056688b306ae8f1f5c9d87dc9ae),
  (0x79c70b1799f5584b17f5659748b868b02df32b489bd74beedf8dd16eecc2d58e69880f6495d04c563e32b06523eaf24422194401ce2925abd8c93b5f7c025dc2e4cc5493fa2a6c0, 0x387a54650a2b5a3ec93389eb9c0f81d99295b05173d9f84aa80844451011443b15b270e2f893e6c59fd977f24dc285b6093bab29cbc08950176aeaacb696ca857768764b17e54d9, 24, 0x8ecad6a1d9ee69487fbc3880b34601a46a2d9ec88515a5ace4abebdf08a0d1bc4f69d6f1),
  (0x51b2eedf54ef1be3358062c922f20f8dd6164e14527e796b4a2a1a30243e1803b026e38ece119ddd2c6f521721d90eb3b518486e467d693b3250ce14029af9cd760ff19ae5e762, 0xeeb58c196dc277ad5822325eca7a0232318ad18b1b5d91f32df5760d0382003aab0b66c78fad57073cc64cd22c977bc5d0f7bcc53bc93871693aa3f694846a55685405b97b9c, 2, 0x30301572d77fa9ed7147a7d9a5881f874ef00805bdb8a44fa0ab6bb6c03ba5e9367bbb3f),
  (0x7ff5beb2170e651ca3ae1a98bf8b8bd59a347027d5319f22121f30e26e4381c3eaed99a2cc7147c3f35b694b2e9544b080dbae3ed501c46e5b6f8dfa0287c1b2adc46b75f5f6f, 0x17834eda0138f1e8792bd1de4b354082d351bb9aa6fa5e1fe41d93e8227433b7db599eff542af1cac5aa37120183a4f0b6951d1c0a736a5e8fdba73f6fdd40a44ad09b01e197b9, 0x92606f4, 0x1c9ec11430f7a8b797261fec19883ba309c9810d450e14cdfeace9cadd08f1a3644574e9),
  (0x16d9595e7994106e42720fb56dbd001538c8b52c47f5b7fc71ab95483fcd54d518ba00baac793a8fd7a69e5d46d094d0bb938630eaa091f300d39a5312ea0332d5eed6, 0xa607ec36458a986ede0badf41385d100b5fa38f207a872d7a70ec8e3c76491eedc3853153a3b3d1f7a89ec69271c1c01d3acf5a77f107bc7421bf2d709619d29fcc049, 0xa521d8, 0x4839cb82f391380972d8ca7d89df8ecb95a5864c68755435b702c45e7fc922793f11),
  (0x792584459ddef5ad0074fa0d0d0d588751910a9a7804a008f1429909d7c12990f53d77fee9d076d5676c6235ea0dfd2d0c7246c87d58dcaf8706c6bfbcaf9926, 0x4a700149ea54097d10671fbce193e6be5e51c1482cbf3bb85193ae7b09081af1d45ac5b5958779e8660cba531baab02134519469a0c0ca13387d958cd09546034, 0xce7a238d1, 0xc950251aba24fa1cfb047b95a2c29016369d255ac4eeb84a86a5a7ebc381273d8),
  (0x1460abc6c33c1089ab723e0bbc02a81236ed4d722273911810bd3a6305179ede3db8ae218d117a3e5b587fbd9114d55c068641daea54e79d21ea0cef, 0x5c3299a9edf4f22eeb63e19002722ae13e4f68f49ef3878a1c8ca91422cfb68d1cdea8391c93c40af33c20e7402e1772ed477ab03c7cab514ebf8e2c, 0xf78c64e, 0x7986e43c8e4686a43a4f6c3c23d34f2397e370a026dbf153d7477d07e05d)] _ (by decide +kernel)
    have b7 : Nat.Prime 0x18dd074dd483d393e5b9e7d4306c080af133910fcca00c159119dff31611cf3e7b93a6bf986d60cc808f16c5b9172aa48b06d2467684320738e12c1bf239846412ff4718ba6fe4ca9cd0f21f04946e89dae31ebf36209 := Ecpp.seg_prime b8
      [(0x171954c965870b4be0de1cfc4993839ee71ab46a563dc7b0479baa596be77966b9a4743fc079d34a0b2e2ca5df189cb47e19679f96bbcb0075bdfb795eeaba560822682c01cf0fb651a7ba998b7174980373787d7026b, 0x6bd41cd332ee42cf0d0617bda1083d919cdac179ca530c6a1e8c40bc6b7e16bcebf2ef257ebabcee3b97a500f9acaaa5c5743f8565284662a2d0d6c8c0d3c7d99f973e11b633f8c8cb83390f6c16cac4079163336235, 0x1321684, 0x2d9fb52f4587397815259171c146e84a6755f7f7e4c3af4e3b7552163471a30b66aa027b9b344ef6516f5fb),
  (0x650c5fde0695352f64495bcca7d02c1488c612a86a833b8b95b21875edf66ba54c680eca0a28576c61a43a09cf5f6d669e5e29cd71977c9e39f894cdd23843842be82aa596b6a2719b9c0e20bdd9805c0aa9dd, 0xbd8c936926b46ab09a7d0d9d285223719ff74b0d79e9d7fdb603fbcf46756a725291bacf5239116ef36b506710568db7a71166899d15016e0cc33348e63acb3f0fb5039e28d11e937f5f1b3eb3c43f9b7ca3a8, 0xbd4382, 0x371dceb0bdd6ed44370640c16c0e18d9226f0048738bc369f149fc711e730b65aa2b37c9d7e2746f6275),
  (0x14d0fa7453f9ae5caec0fad9b7b8f996e1e44fc7d08aff89507594d6f83d1e9c5ab8917ac83a98d4658361279f80a339b3d5ef03856b4186f531dccf8704e6b6f7fb9f9aab13967d6e26de6195f8ae070, 0xdf4c922d43c7c506e67a47b4dd4840131836ace15523ca2a5c09a4892ad68e14602aac88f081fa0ec9d0727532b21ada46f92346664746e8f45a15a06ae79a65bf9064aab7d963cf14bba3649dc24649, 0x3ae6dfc, 0x1795d813447fa3d05ac3e73bde4e2c17826449783fa447bbaf30fc6d8815bc1da673733f8061142d9),
  (0x1e2116ab253a5ff88bd5c680f4b0805dca4c8950e4dd74544948864bb03e6c674aeae26ca0329f3a611a62c6a22f7a3efca693a2c0b92879c48e84fa82add8692b5f80ccff29553a0f87f0ee6f, 0x2bad173e176181dba5eb9cd4e49b41fdf47ff37a113d30f68f64ff4fa0487cc8ad1e94aba8a4b087eacdae0c0afd6638a58bf456cea6e036c74a991d896b1ec47229a39fa6514d9d7b1a5de9cb, 46, 0x342ba916a8e5327300c64927b54fc28393adc69aff779e266796c68b9a84c2a94728e8a56d60c7),
  (0x11410c7265198318868a386ca5c7ee4fd6e5470d19cdbbdd1d271eb430bc649bb2c5c44ae6bd820eef4e633a66509ae96c6385d1b808e2d1c5008d5a06109faa0b81c82daa3d862517023858d, 0x22c4994696438fb8f796bb93183b0adb9672d6d19992ce161f3bd4a39a1b99dd698cafefa87cbd0265420e55ddf34be243026f47abd39f76fb4702bbb50078f210af14c137f7b727ffd768c21, 10, 0x502350e9eb796223a89ec1f40810c52e3ea5ec36c9953a4e398b2fb6f49c88c0f0e1ae9834b05),
  (0x3c1884c5eafb65468d55f9f41e2b18450d016d0b9a4c344225f6a2767d0969b5c2fb22b426ea25784e7b50ecbfcbeabb0b85be4f9fa338145e7b99fc83d78005e467446fa5dd1f24fb74df, 0xd8298f716d4bf648d193eb35e736b9eecdd6f96478ae4223c8d3e9498e787fdf03eddc3b87aff4f32a5d93c77c39ffd55adb22bb2d4916f25ad98cf0d71cd82f0bef79cdfd2634916b36834, 9, 0x2193786612dd2287e29dd15a360342d397d4cf544e2b6902892778566202e2ebeeeb1447c8128)] _ (by decide +kernel)
    have b6 : Nat.Prime 0x26c233bb99ffbb3d20b5c5913127892e06b2ba3f8d37baaec8364847edc68c7dd705b538dae5a7b95f4bf8892a4e8a23cf3acaf0ad77dcea8683fdf71ef6781cb6eaeae61045693d1ea0df41b3b588d1b1e71381e037cd11a0176282eed2f3c9204fd := Ecpp.seg_prime b7
      [(0x13b7cd1db17f6bdec8f7e1c86e8941da26093834698424dae0a68678e95531b8b53dec425ab739af4cdacbd5341787d4ad398cab3af01736cc8f1cb0ce02ae68a007621101ecad8e76efa61d15dd224a244005f2e4a7d37e2adb3d547856428280990, 0x1619aa49c5923d45ac449da031a0aaf2c30d874bf47245610e8c854298b810ce5f90353384e7e701da0143fe3509bd7bda05140e7998eaedff22183a52f6e70e019bd942b3758595e3f788d0161b4246adf13df67c68ba82dc451e78f144ef27901d, 150629, 0x17145f6ab7520fcd04d26b8583f98bc6830dc7aacd15daae792a88403e535876ba8c346c5aa17fa6876d1355ecf4e40ee2e),
  (0x44825e49b1c74847a9f4116fec2af39ecc42ba3ed28984af41221a42b101d053053ec9f1fce490e11cc3954e18ed0a6a8c242d1bc3a9e2c2bedce3be29ec700d3437df23f7cd705f8a69de0b9554eee1f6676bedd7817bc9fe38174ec78c080e, 0xbea347a8d52a36fe32e29705284d35b9bb7864edbfabbdbf25e640b23d90ead49830178038e8a6decddf4d7d9f6b2ce9a6d30f4c906d5647c19e9befd7b5e658e895eb06fccf6d2d6d0737e2352997dc0697ac2d9f9126c0f0e21d0bc66b48a3, 34, 0x1fa241a82401a6cb39e620e988af97c4e20f9ae1ddb1198a5729376a9c6d02a617adf003a3e384668148b7ebd8e5f3a77),
  (0x65b4aae39029c72b48e4616ceca6f6e5286c21e898cc8afbe42b5ee10a43d31e0bf87922d1f2a8d723cf645477d8d63dcfaacf0f12eef9edfcd8b4ec7115008694e4de1731aa881ed8deb331fe992c7e3bea70289cefef3de01e6242827c21d, 0x75b73dfb962ba870bff4a42c9e1d7647c732d30eba879c0f6e751a0b0d118a9ee27b5464356b763316c61631beeab22760d7a72fca643d6e5d5ed7775cb72de9728d3f4f6129523398ccd1616c9ebf8b77d2e0778ce7053d227427991ab640, 280, 0x4f87998d35046edf6454c45512aa3507d80ec04500cc1230800fa336c711b44ee9a3167a1bd49bef25c245b011b75415),
  (0x608e21a6558f304e616421e39f9278d3df4467fd119f76441956206070024a4b25e190777e2745608a0436aef8780357b07dc175c334b976cc91fde7551bc8fa604d6d9c3d38597eb8377e1793bbb44f870d4be2d2ae4e8806c609ba1b1ad, 0x5898e56ade3ae044cb4433db490bb393686c2d8e9396f1857df8a4d3ae74fa145d2d9b265bb1d58ac0d3c15738c4bc11b2ea1d7e2b23f11fcf4c88814311220b76bb1c98fd37d6370499839442d65f597c8c233b671a4a7cb64ca7b9167e8, 4, 0xbe0143b2e3535994fc76fca9fff0967ed3057673455d947885f9d2453144bdfe9dc6378babc8eca6e2cb46dbea362d1),
  (0x10fabd49a6cf1fca75eedae06ef1c5fad6a5f9b60578db690de7e7196170246cb9e853d97e4992818f65e270362e5ea75162d2d587997df5756c24805bc5a0f100dc919ffff1d2b550c025f94280ff93707f40514aa75a313e6e8253b5c0b, 0x12c706eef15bc4941793de4885004023d0a0dc4f756959e9b78848090c259765995883cf05ac55db7920af721deb03803312abd482dac2cdf81f2b803fb8f2fed644a6bdfb1f643046cc84655a9d6f4a41df5943838f0b0d7d88019fb4303, 0x12ad0925ed7d6ee13, 0x225d4298b466ed87da0f5a1052d39a98c0ae8d941942a843f05097bc6ad7a98b513b790dc162cee71cb141eb7908bae)] _ (by decide +kernel)
    have b5 : Nat.Prime 0x720478bca618ba88441347ea21df781dabc6a482b82466b4907aba9a34c7e2c4a4a621b09e7be10bb108ed42f2bfc77db6f015fd530f039c3cdadd808281292446bf246ff36b96d58654c5e4cfc30acae33d96f75017f7df496131760ec8bcc2384d22a1c277dd3cb29aca814c39 := Ecpp.seg_prime b6
      [(0x83eca4666266c1bcd5bfa87a9bb17a35681441289b8ac7b7040bab361334900deca8e655a4dbd6862793344da1c799404da217c9848de36dad98311ea67b96904a35c5c6cb67dbef747d051c03a4587073c733685df451b7dfd238fe1ebf10768c592e172448da03412eb270aad, 0x2476413664d01a038a33b295bd15d475f198cdcf9b0e48bf7dea684fc3817d864cf90f6ea958843d2f901b150a04b7f6203fed7a0bf3ed9e4b334f1cff4c402bf7df2c81a3ecdcf7e1b87cbcb0d522a29cf85377b2135ed71a9055037b6b6997d72335fb8d0aa9389a88d3b42ebe, 0x8274db, 0x25d8a26070ef651b6873c3a6fad19d61ad2c34539259bd02ee9c00f3dde9e21c14395316058d6e1f2a7c778fa0e0cab7ee6f799b07a26b6),
  (0xd55798dbd0026140aa730b61509210251d0abc4bd016291a46f9dda954ab6b4958380a5dfac21bfb91c4987a7bfe96b3e8abb00622e73b0dcbd525427fed0ae1c322352f4eb46c7a99ea2b3a0fe056a88ed4a408527b3dda06a4540c02e3897d788eaaf7ab5b3a45e9bfb5, 0xdeb8c68c6cdaf87dd2f845728266709a21308a1629a17ba23e74820adbd8fb77bb41196addf35dc1692819917dcc561eff47a39fba5401c4a3cd0367a26df69dbcb262b713b0baa4160b933e4cc12ce5bf73a679268a729a665c6fdd81d5534a16e17589a1d94fed9d955e, 10, 0x61dcecd91c67ebd0559661324f7f2f4c6e91e8d46ee7ac370e638234c7591832d98d6558bd1d4075d86d6d1801560ece8b5f152cc5d),
  (0, 0x65535babd6fa072bc6c6d9074a478ee59ce69ea5ef70a4af19941c5db063a03d5585a0e4d93dba15ec36d3bd0505133e77610c0f2b5fb2eaf7bff3bfcbaa1fd81ea252ca1e777dce03d5017ba444e8cf31e623d35ed9719d0b22083041af041517229a3b203d59b6769be, 8967, 0x18cb2f1f73c6e69f6f7d7fecacf273439985a54d903045fca897ddab63113b784c53f24d75e538e79f3233e7c58f69059871da3b070e),
  (0x3e000c37e007baa82bd41dca734a938015e0194fdd0273d23735b1817abfd3a7155732c1df1a8edd9454d1a451946cb67e0d4ca3d309638eed4dc2d048c83b6d70332e9c5c11474014908d82e897c2a0ef758c06a38d0e95a0f26c9e189ab3296895ede92627a73df8, 0x90ad0470397da16e4055842296c042f02ddaed86e9c51b8ca340965a4f894b753564f74313eeae3bb9ff8deda9d76f232c5565e29b71fefacedfd632981135f84e2c03702c4e76e6f57a9904cf7351b0d1943a5b038c56f0ec5a18134da42b42d8701c67ca8703e6e2, 133322, 0xfc45d3edaaf8679c3c47ff6e8ac311f66fe386eb2c9b38f327d3d28cb21ce3f1b5a290a82a5cda851f3153450c4f2b803052df975),
  (0x1c110bf8bfa0d418c241ad2daf5898dfdde04535efcf62de0fe4d3ea8f7523e5d5da6e3af0bc20059d93f5b015ed892d7590136b1e07920426527228496f0ef132372e4461eddd1b0f9e19cf7dd00af0c8c6b9a289242fa397d5a6e214cf83b798916ad76c45c9, 0x50ad06c872c6e6a2296bd4f0ecaaf07371873a53b7cf202a6bba11f00d3cd3697e509db40257c32df7deb334cdcaa58b5605227e20374db859a90384f54b7e609473a85c2567bfafbf240777241dbf6460a365727564e70c4986c2b59b505ea39aae96b16fb6, 0x212eb5462c, 0x2c364e59779e994103dd1a9444baf8015d1cdf15c8e33242072610c8faf45fd876779ecda9c4843934074457871cefe111dbd9a5)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x245d3bcbbbc85494cf919883eada38ea983fce26393a09ca3e535df8b86a7d1332ecd9f2a6592b68983f4c492267aa574af0541171cc56ebe90507e614390f4fe5322aacdc9cddf16c3e73b3945a5ccfaa947b090cd0e7b2799bbc4b465eb8af4970447431e3cd962d8d0c370b4f854a1de02dae2f2073c161971 := Ecpp.seg_prime b5
      [(0, 0x154503a6ae9d8032d4330178c7336517db1d3ad836130516b072a76f658f7c9e5f7bf9021cad04089ac2ca9c6d1c58f9fc33033228df923bc4e23a3fa927becf760ac27fc1fd51a74f978425d4a825cdb5ea31b20115445dddaa88e5e204be81eaa8a7dd54cde96fe4539b68be415efdf044f2f66ba3c44c2e693, 9633, 0x37b34725f1bebde19476dac44b216d52e291d2ea1319abfe14bc6768b5170b8fe6919f7554271b06d82f4fc9d73709b1830e29a9992c2070984ece8e99e),
  (0x87634ec00ebaabda983c1649ee729e38e4aab5475e9683ae065f9f5350d439ebd2acb7f708e7af84cf10d3fde38c5d1fa0777888548c125d3ef7e84b557133107cb59f98164d16aaa3ddd5494b6440ba8e5c13e2dfeb605f36b59452d11a09a5f06fc0686d7463b57bcdc28cadb9d6e20dd06a27045cc6b3f, 0xf4ada1757b00d9d5914339def46ea7b1a15c958773585a259bad0e2025d7a82cbd261a3b60f1be174b9f7bc0041f38d45af7bff1a2cebd35452ec1330e5c6d92d260bf9ca7a13d6afdc91b6bdd27881b46ee0305843ab8400f6915f5b8caa623ddf3e4e6b7e341a897812ecd2f1b84fcbee2f93c7bb0d3ce3, 0x3ff50ae549, 0x928bb50bc361ead24094477be4ea30711871a98de9a50e1c09f53d18bff4f2a0177efb0a2d28a81939bf23ab22e884dac179f09293b69bd56f06b99ce),
  (0xd42f6a3324358f7cd0cb2a7b26ab7a33c6ea319b092e19ee90f624761bbcc465de88025bc90e682cc99faaafbf05b5b930e95e386eedbe542be7754cb6bb8470c9099aaf7eb26df7337ee48121422798eebe586058aa9312f0feb43959079e6ad0d9fe765c61af4146318fac691408f61edb1b1, 0x2bdff99000cd41c32fa3fe890562ccc90876bf7f6c501d92d918df93d0106dfd0fb0329a101f734e5d7110b4b0749525b51c10dc2ff4bdc02c22843c741c27de712d2d24c35478997584137919f71e2bcb817e20e989faf649034fa7ec51ffdc0288ed399d0722e5d2145775c7c858188571f4c1, 0x3ff2ec4, 0x54ec8834f52045e3e85f01288fa0a2267bf02255e83d64f0cd6a74d8acb7339479395281439a0fe05efde5bcd1e48bcf0068074928f45ab0e46f),
  (0x1625d858f7d485d3d8558f39fb522f96d6ea8dfc792e14444803d3b72ad5ed13262a392f09cc60f0ff49e09f86c576fadc0682b2db42c50201ce990056ffc1df76cc26f11bd4449a043e904fb2586e56024059813561b91287df084389acefab86a3930c7861b2374b8dda2d9594707c5, 0x72668327c84966d17da3d049c77ec20a25c3345fe6a7b2cbc441f315d090eeb20036c43fb266938f9758b822a09d5a923f12f686abd18c5453fd89becd4a923af1a30e45aff3e181ba62a688a7e2d7abb52e9846a93bce239e44a39efc285f9688e9cf0dc698f84df790cbb9d27e5e89e, 0x22c494, 0xbe9eaffaaac132fd220e7680b8c78291e385d1e6a2202f1f6be324605e514ecb6c8c570e8129f009c4f697542d5b50d6e9d36d3e2bc9e1c23)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x1debad01da11debbf8f555c0b3932078947b1f969a53540b98b7fe2ff37fe0ffcaf4cd890a904c6f72fd55f1b799aa69d2b9ecfdf6f0190a97eb5083a6a69e55278eba0737a9ccdf36d6e78a79248038ae4e1c0d6bc5ed45418997550b1aab2d4d2e64e729f6cb8961643335a8a0007491cf90c820af8cd8c719d86ba6fcbbcf306fca359 := Ecpp.seg_prime b4
      [(0xc22194117c7776045e6ac8883865eb09c1d7d92ec452990cf2c303538b28c2ea3e8fc860383410eff3f97d962ef0ac33e0bf5ece7981c08ee532f0196d0f7d19087044de0d0aba3709d399c2f194c9e742234938dc9407d6eb81c8ca6b77bf6bbdbea24a917bf74769fa3e211f66b9a0274265d4bf7c34b35914cd4e35e819e263e43091, 0xb644f3481285fee1a3cc31cad6ba418d4b603235d708293f5445430a280380154f4ee50bee184da13578330ba1281e3f600ae700ecf648deb41626a25a934c69833a945e90b3dbb3bfbdb6ab231adb5a260868181b118da78c8dde12991da998a1ec630b1f2af1ca43d1c7cd9e91042906b089ac0c993fa6b53b20a9fe76b3886528caca, 68, 0x6aed6d009c0effddf2fb67b6b6629afad38274c6dab8711ce3449e1aafd6917ae98e5d8aa9b0e19fbacfa72e28d1eb9c699f36a16991448278991d76c396b545f9c9b),
  (0x676ed9009a339d4607b671586fe1c3273de4f3aef8560a573de905f249c6d2aab698a5934d934e9c53bc0e2702b7e3a3c42236021c5b95fc3a37fc73cf88d4555327223340d39f67e231a44e9433e5981c8501e4e7bbc5cf3a267c8fa169d570261f4e12962ca28554ba4b376fd9a168b2b4dbff1a3dddcdde81946f7c8d97c04232ad4, 0x19766b87d421627a1ca57ded086ccd9f135ffe6d6478f676f875cc0cc6edf251f075d2cfacce3bfff7d4ef77998139578159daa4145496eaa67608c8a89a311957a216cc76fbdcf5f84727f0cf1a2ec783a8b8580a180d6275357b50cee38d0e08c079a5861db9f963b344846dd785bce5642e45e3bd4dec478793ec1b87b17ca14574a, 0x17596fa, 0xcba7d05437714ad43126b86996080410805e1427998c856e18806531baa2c54c65b307d6f27f8c0b71e238445269eb343537263772dea26095671467f1b0396f35fd),
  (0x25e5bd0368b66d8c444d0414108f6d6775c6989bc77f3294d19277820829f0a7f5b6e47ef156cecc81993b421968c321d9600f5fbe5fb29cf32e2c67da52332faceb44eec77f8adafb7ec2356d9acff774986e202c4ef36ff39d1d06dc1226b2e49bd378d966e8680e3482229471bd73946287dc556b6aaa550df2cfb980314a6, 0x22a81ec63c64df1087bfc77ff4808a4f2746204dc03677fae8f65291d8417fa7a25169a0aff76864e4548c0b5c40331d6f5e9e3f419a6e17162b747cb51426cd184960932664187ade7b9e798713eb2c042430995fc56057618aafd798231baab0a05635526c1a33fa5c1f1f34d1502e62c058235eeb09ca6a7fd35cb67a5a130, 0x340fb928760, 0xb1ee4b581cb83f57596f43bd1c761628a49f9b61147b4be4771f4dca34766054df8a08cc033849d5239fabf81d7102fbf72eb75025a8f52a40f6c9d05047e1ca7),
  (0x1559ad3407d227fd94cedc717184f2ab13442f9563ceff9d2f18f19eace6b016d98806ecaa08853e805bc7426c61c556a3713ada7a5cb929c4d615b12ca7e3f63031978fce887a5ae34585bdfe1e4e77138562dbe55a263fe1482d07194e9c147a3d8a00a83921dcae79b86f3572951e94272b369123503f782d0e6, 0x15bbf3540dfe20f9a8ef2c398f8e3b787d5ff2956a2a44443cf14ace3b68bac256ce4f57fbf71e59124c8962d3d0f9264d580f7b2d881ccd5323d4a620bfb0d158a58c53ce9c167c22b683c3bd21c7fc9917399e1c2e9732d74a4df4e7652c82a827b172ef34e5568ea3f5f271c8223a305231267f772b4a7437c3c, 167, 0x376d927aa0fbad4344550c7779ede78a6b35e8c389a5210b96c610e00b7b47b59c636920b3dfd89501dcf1a07bb89c3cac825723c67573defb20d32ca2a8)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x16fccced5794bd18e742cd6347c1fabc5fda87d8dbfc795680b7d94a244d2839293fd8903225b727e5105f927ce9f4334f58beb0be08f6997cabfd7136dcabf812d8039fd6cb3aadcfd5daccdbe2b423b1c5e678f197ff2eeb84f4e51b5d654e9c7322d1e6057e5ddc7dbcf8ca0d344c41c4133947595af52aa0cfec99bff028c41e9925cce30da27e2d6414a062e0333db1d53a9 := Ecpp.seg_prime b3
      [(0x416407268b31e3f78ba107ee63ad6aa4060ec8ea43031f89defad17cd536623ddc614872f7e17b6de835ee1ab8041c282185f6ef6a91f21989dece8ac6bd6116e1fb2f6d5c8e25c4df9a81c038a5e4ab0354eb479f34d6d077bdce2f14ad880dc5c4381adf1bf078955ef5172e81b5dae59ddc42fec10377703087894d3bd8bf98a5757184b76ae9c19508a32994415e5d5f48b1, 0xc1dc4527ba87a72e8fae82101e8ef62484626781e4b5e4ca94d1d72ca969b37e4140b63aa12630510ecf0dd0bcd951931c6aaadfb06fc2014e8da5647031732e242eb63f56e562333f4e5e0a473117098e415f5a886da2982c05c4915a521e2a387032cb8e8af294df49a9f3f1cb4cd1cc41e739e1653786c50f7442c927c4a762ebe49860983c0f09d178b1b7249f05e66d19fb, 0x5c431460a32, 0x2e8d4e47b523030a71d0fc9c9dcb294141eb696c3c86d255d48d3dc83ba7b9278e1f0f172de5e913fed5b0af662a22db458de2b6a5f357fafb0da7f3da16c88ac28092e0c2befb6801c71),
  (0, 0x7c8d26f80aa9ec23c519e0e605f7838713b2da362e8c837b98fa885b789fbc01b87f1fd18a944748d654304682dca8918519bee36f38fbb02da4e777a558e3a91b20343204bb5e91eb4416742c652556cc1cb0551227ca70fbf7e3199323b3fe0aeb66b548d593cfaf8c9826336af5861429a74109c1e2a8c37a22c8ff3a8a513fc78210a605c0f628c409a15f982, 0x2e6d9fd93, 0x1550f5713144e1031b6ddc96f153e66c12f57d2e619978a3764d0d7b1d77fc249d039510f5553a2ae21f5a57167ee98652275022fd85c50c289d6ecc18dccb9a6fe9fa627f3cd8d0),
  (0xa7e63ea691742a7aecd1e2a76cfad7bdda6fc4e3a00f1d2a026091eace0fa38370e34dadec5e2b35f68914f2bda9908c6720547390d3cda02210aedac2365642c8fe9151c4a1ac040d14c7178d0490ae6b3d6f37a366d680650ef5269e6f25473923e7466d670232dad3d3bf3d13b2990db78539291816bb5ac89fe6b25f613d83135148a76dcf2b10873, 0x89dd1b56ad8aa9eb7f0962dd20bda33f8d751d3cad7db03a36a05147596779e1f154903b95630dc0bf08eb018fbbb817763f9929085c0e83470e79b80c7ffa0cf79cd19ec8d18e9227899f59ed74add08026a09cd719bbb7dffa464647ff4a25ddd273c7329426eaee98685b4ca9b152ad1ddb02c8ada5cc0310bc48f0048b9fc511b59fe36c1ff06aedf, 0x63d18824, 0x7fa7adedb0179a125759406752fee82bea9870ba2c38ec276fc3c5feab4121c735f4c1e8f324eaff1cd7f25447b5d545d31de44a0809767e73c229638de225a3ba08eb40b7d),
  (0x306f197b6bf1d0fbad140f1185613031a97fe827b2146fdf178ec94773c2aa0dd591f6e7a3a7221f88addf242edf0ed958da6677fc4393065458bd6c7cc27f93a3110fa2d784f9aa376d0c50356bf0c8eb51d7164aaf7ebe3df82afb55a4b4383d6294d867a6d3fd4ac61505678c9e9b75c835223c3ae49ed83161895ff7745f27ace432a233d, 0x1fa08957f2e779094d7de81a7f5f1d713891bced95621c7cd76fb26b96ebcec8876006b305487a81afbf1a5f8baab08e31110056d60ffebfa46db13a6aa219b3a1f58684545b4a5524d08608bfee5e43fe874df925365f381f206b3a8e5fa378ecfda9215c896dc1715f7539010508ae9bdd75d082244083e5a80dd2a2406241497cdba86449ae, 0x1e254c, 0x11e7ab1d590fffe7ad4309be8d2b65e00df3606eecbecd0e6be939b6a97e089ab8e1d00b3da260f6bfce6755c377f396958c21940d94d6399702fac36bc31ebad1c6902b)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x28eba7f387659fd5b2bc2489791ec88d10498ccf032a2127024645e7413af15830f3cd4c3fa4af581e7cf3814e289f5ace812403b36908aa1db451ba66ff36882bdb5403aa65e9c6a3f6e665f2be4a2ac4cc6a4e406df0853f9cd821ece8a6e3367db3b74feff6f6c77942cc0cb86623ce176bd0f7a7462796f892f0775af1fe3e8faf9137addae14400ac6f5fdc9a3f2597fa2ea4f93b := Ecpp.seg_prime b2
      [(0xcb4f066e3001e9e9a95dd63be482accab699d1e34196fb4378c866c9fc3b3618243987cfdb0f8d0db33f1cdfe85de071e3831f61467f76f72156b48c3bb1667fc1b416e62c0951ee21be8aad9b16c7eeb7d4e2a768680e084f31bf0acec948fef023ccf0be9dc1bb6fad8626058bc1ff424b8bfa819df79d34bc9db4aa50c069c1279a65c86f83c1a9b67397d3d98d7fc38a1b3bdd49, 0x178162562719be3490c0c1a2b047c3043fc00224892eb16bb10bd4a6bb596f30e2967562aba18f1968d8ba561a714635a8717f58f5c9c2d251cf083263cbfde7ed2f8ccfb296610e457e196fc798e9ddb9d06336034362a32213de5e099b6d71ef1d6348ed290156a948e2d617079ee6bef7e0bacdd8f0105ce7ac51922be9e719d51640bb3a02e124ac27e6669d59cfb7dee7151980b4, 8333, 0x867e8225dc8f35d6e7b40b94fef27ec5464911309242977bba92bcca001f16b2b507276d9876645bc1c195c7e764c8c9a04d7916e9b823397500593df9353c7f5aec3130e82897f9910753c),
  (0xfd4dcfe17da4ea8b6b1ac32d6952a4bd69532ee572bd185ef6a86cb4d0b884faef5582f0a9ee57e3ae80779d2ff067b74222e34ca3bf03feb84b08e898197b50064f931f1c6311d60dd4195bfdf6172faa24223af83b6f6429f287571ce39b2165210592dda9847c9bf93b66252fb12a87bd23769e9ccee032196d46ebaea7eecd66745ce0deb6b7967f33e3f75b20cda590a75b9e, 0x2f1d4ac667daad59c6622351d9ccf58a35487207ac6947f524e440762249587058288c240392820ab83e33086a41ecc1c131e1579cbe2cb37c2b355bd3a4e15c79554f017b7caa9985a31fdd5b41f33829a084a14003c6146daacf941ccc3786446d8ea50b276defd0cc4accac1a827994d1814c37d58d6cd08234dae75fdf4d3a93ccc7586245cfacec877bb56ae7535c6f8bd850, 14, 0x63ddb28ea690e8e3b2329e2a33b42baff756b292f729f7a97a315b5afcb3099478a877845a9b1bfe4ded74597537527b5bc71dcf71820903332a55cd3c70ef460896a1a0f674abe8b49d8b),
  (0xd339e67a7442d4a73744a4e1f01d6af42b0e3520f8597978388527c7bbb57638c4618e57a4861df3ce8e4cdb7b3ca1aaa89c306fa50bd6660ddc9f0f38228d65544af8357de4ec46ce5a5175af2989e450fc875bd65cecfae65e5c5311db2f4b7f1fc9d31fab19f1f36932d43d25f4fde9b4064ded35def9f91b5f3450b8f1eb7afda77806e39b779666a15102937f59d193aca5d, 0x62220306136419dbf2180213eb8e42945838677cafb62f26c5f0d5b64ee7ec708b4136703e142ceacbd366eacfaa1f35a15a4fee5d997bf62f7a511dde61d29b847f10e3126bf16a45d55ca6bc938b44c605686d5fc3540e9303d7823cb28f1e5a9a3490bfc83d06e23aa1c34f8b825b8456dc95232d18d4b152daa4cfea9c4191d9ef97896b26e25465dab5e1d1b96add4edb1a6, 16, 0x67201defc8fc76d0e4605c678630c6b843f85ccbae003eb5be7d348ef52cda88403436391e9b188cba5fbc03b0ce2a8cc31170ebc755be130b05b1840bd2c5d4f33b304e0cc0c745e9b97)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1a7df34749c6ab083e07841373425d0e2d4f0da3d30e1cfec30dada5210028440d8466c610f83a90906f76c765f60588a33c770916c9d273904a7489d6b601fbb326da3a9470a898e350cb84ed619a659b5c9b28ce2d22d4dc189ffa16ca6437069bd13827cd78df5579b8a969b17aac22581d6845d0889ba87e6e6afb35f3b6aa3c37137a84a5c21ba7b7b58a934fa57ae1ae417c8a023248806a1 := Ecpp.seg_prime b1
      [(0x1560bc9c0f6eb11c052dd8221fcab2673f4462cdfbe109200957f96de06888752d1cf0e3e6c5180b9f0b037b99e302a28af5754f12152c071a35186b77a4454972a90511063727804127551eaf61e160552be04acebb3f8ee9eb4d17c99dcbef4a7586d99e36b31e9905638f71d438dcf3dd8c8eecb4c49fb36146e1030dedf015c5a6defcb1b87926329ca754dda74c565760b830658ad1f30d941, 0x18a099e8fc08c5d6b1bd68e10d63a7b2ce78d56a13391ef1c6aca6b03861d54f5ceb1ff92bf41f20b1beaa215c60561a96c47be45acbd0a502dad781cb7956078dacf5c3ce359e511229fc4bf10149b830e3c4fc2651820dcf82b8b8e2f6c4fcb623eb4d38716ea2b006845f6cd4709baae4baf2fd037c0a39ca83e7afbe7e88dc6ac103a0e639c8086645c87dcc4505436c62812e1d1c77740361, 942, 0x5e7c4f8b9216d80868e2c5d188d9bdf96aaff477465ec2620145ad38e60213edef31a7e9b1c0a44bac76297d298452340d4a430c5205ac3b32f5e65f457378c447e7b0393b2ec4a567447cac6c0d),
  (0x54cded504e6b8d9f611a6f77f6d1d30d345899b4bd952440a2718fa8406e8d07ed892589b7269aecd9e512b266db31896fc9263aea87ddcb38ec3d8d3db0214999486a4ccd7d27669b91de3ef2c5dec8a345816d4b88cdb1a45b3f07b2aacf2e7ec57dbfdc20b266876ef49c3a11f1b1f883e56faaaed79f5179f05c3e8f91175242878155692d7a077ab5a0e2f0da085846edbafccce0544657, 0x526ca724178e417453943ba1f44a6cc868b24b585c3a30cb363f4c02b7fc522f3901b7f4a5ec3eed66511b51a4929f450a9b49338045b9487f9f3791ad645f9ed22932531fc10f202ba50a64d35ed179c9bce9d0f6d9c3452f2a702999cc4b46288a4d583656a789c4e293a730ffef6b5ea0dd85ceab01e6dd4575b6fd4ec59c6f5051978ef13e9a06da41503c1fd35148fcff4f5fb4187fc0bf, 37100, 0xab421a9678530597a834b1ae407a310c3339ad9ce5e30ce81a5fe2933d02f6bab29715727601b345034b8f760b76a07dd1c3e93d579546d8f74313203b8d715e4c2acc460193b62c42d83dc5cb),
  (0x8ed332e6cc4941424af2b3904cd1f880f694c37cddc2a61d5e489b7af73fcae779494dd29f79f91db92e113f9a2bbdfe1b7a647a4c1c8998628b1f71f5b7a330746af1dfaedcd08be2d168fc57d01dff9d74b1fb80ab956e884142921b19c2dd6993295cdcf28fbb73d3ec899c13a4229baa7659e21b0335b1690083cd742926f0b7b6d91ddaa576b0f6b05d76a19ec64e6c273daf71ad3f, 0x1688ba755762a0ec2126d81e0dfec81a0b5f5a9a0f3c4c72f94b8c184d41213fc5dffe30c29380de8286ca3d9d6e95f19d4bd40806d82229330739f19c5917858939ec3f25aa5dbe253cecb334fbb368624eb02fbaad9201da6259f421d33f71baa39b4366b8b5eea4b19c16b1f236bc048cd0d7747dca3c9adaac3bbe6b137eae5cb24d7bcf112f387b5dc7b4075d089670e22345443140, 1273, 0x353c173bf0e669c2ccfbe1a107bc1460665c5dc9acbebc00a379a962cf9fd5970548a6478c11c8be9005061bda16bed1712273728cdc81de1cceca2fae70a29048ad3261ec2464deac87facda)] _ (by decide +kernel)
    exact row_ok 288 122 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x5606a466954310dc90b4622a6187bd2eb67d9af9f26f2a9afa44a466762f2f8e36128a6f71c3fca8e3f77b3c507 := Ecpp.chain_prime
      [(0, 0x52919df801ae8e9a165041f83e1c501e04ac2852afa7139960b87e5c50280961ae56a59ec5f3013caf42f1f0e2f, 0x37e01c80c, 0xc949903e06f723f9ca8daca95773da0b08d804d3a100ad),
  (0x47c33d39b24a8a153863d43185032b2a7648af811ad3941d8a2ff7f188e8ca87d8333963db56a6b8b4, 0xe6d21415b22639c12e3ab562c4cb24bcd35739314407736484ec204f4eef82f4dfaa963ed8870cadfc, 8716, 0x383b6ad931424e4c9aff81a3a1b2a2a60b41212cf5),
  (0x9a06dfedbc62977e3ef7676bc6c4863d8e5092c14abfc5010485c01091d4e5be2a786a3380be7cf, 0xb806b0aa7b092fcd643cbc6f39753dd5f62f1fb89b125db87cf27c3b54cd7b9b4a92dc731c003f3, 1762, 0x3e6615a24940dde7430602f8b43688308efaaf17),
  (0, 0x508205d2498474316006d42d565c7c83d7f2752530206b03b0dc35f534a21c971225d6081a2b, 0x2cce69, 0x2777049df60f1e169d3a99cfa7207148699d758),
  (0x6f52835af587775a4eb140f3994e7931417913ccdf7c655f91d773bdbb47531501b96cf, 0x93a2ad5269f21b84e4da50a8789c3df7ef58972081a10d3f44bf50eb01b27afabe4f4fc, 94466, 0xaea858046f5ee58ca84279eca9b200d9e591),
  (0x1eace7319db5076f927f4a3e019b8d3a6be13d56f539438985a44bae5525bc89a3f, 0x6354ea84e38da90d25566ff6468d5f2975cd88e9170a0b1f64e27da19f0f0afd8b0, 0x134539914, 0x53e2585e493d2062400a034fa0f0fd8f27),
  (0, 0xd161133734af46e0a29d79b81eae9d403708af0276b1dd57e8016e9119, 750675, 0x35225192d04472447981e6baf2a282),
  (0, 0x428b95642a67bb67fbeaa8079f5d9e1a5c7eb1c464be0916d17533, 0x7a37ec0388867, 0x9c19674d4b291f55079f6b4c22c),
  (0, 0xa65fc8427e5e5dafa1e5fc60817759c739a4a9b71, 0x36cbd716f7ccc5d, 0x13e93d40ac32c70d5ba6fc),
  (0, 0x3ad53ffa63752b26bb5e66c8419, 269469, 0x50afae8910a4aa),
  (0, 0x458030ff234ae0d686c2b8, 351, 0x4a97643d83b6),
  (0, 0x3ac2ef06672065ea0151, 0xc8dda2b4, 0x13304529647),
  (0x10afc4c0a0309, 0x9c0ca3013ece, 0x17d912, 0x3a9bea3),
  (0x4cfd078, 0x8cfd6e0, 2284, 56057),
  (83627, 11111, 124, 665)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xa674d6463743048d18663620ea53200f2fcd2d4ae401f7090ecd5798e9d8848764cb5f3238833438865c268b11f681b9e74f37adbc03ef2afcd844a830b1f76e06773b := Ecpp.seg_prime b2
      [(0x24a7b67b7bed6df6940cfa4ea1823a8451c040b72a0119da3c6b96d20e786db61d7995ac40c1c3cd639bacb53559a359dd71ce8de64fbaed2d95d81e83b822f4f9dc17, 0x117582ed0b11738d5ce8bbd436a6779cf52d2ce579cb416816b3e08ba3efee9f58dae26969e01d7e9f8564b4c686426f973392084aa75a26b27ffd1a6a22595534b5fd, 0x4ab927, 0x1aa4fb35aa6202ebe78b5ca338d164e1da1bb2a92220bd8c4eed0484222e64871ace),
  (0x85cc31dd1d885d84679c05a8eb1e8653058d9db9ecf18b9bf083610dbd5a85f861c24e97081eca76f2a976d8831eec371df8b98acc0668ec756a9dd7194c37ec, 0x8af95ab15bbe54ee1caf8238f73f9ec59420d750e77b2f10618908330e708b378c04b19204029e9156efb3d5f3ae186ba39610251325cb1ebd4eddc011db5b8a, 1172, 0x5320aee9443e3cb060fc34d6e2d9755ca572de035949567c2254a8fa00f341625),
  (0, 0x2d04444193f51d3cb57a8227de095e4a0830f448bd82353a7b62ae08ca687c8d8ab64375667f5ffbe96947f604966f53b11e2bba1ac9fbf1264c81a68df816, 0x1f8e1c, 0x272bb9ccd48f20a486a680256876e66ad032535de7203343ea3f4081db51879b),
  (0, 0x3189afc18a0b283db1784406d50bcbb8d462529e5eaabcc9c3dbe420309024c65e66cc98377fc1119981160d7b0442036e8012b3d52d0f9027da8f50d, 3, 0x7f626d60e084f51b59f420fabd14764c14f4335271af31b50a25e5f9344ca),
  (0, 0xbb963196a36d8f6d16efd2f8a1ac1e76dbf9e7a499e9e43babd2d7ee5892fbbd6c66e196eb37b303752df4e0afe05cfc9b6a58876346671484c3f06b, 0x199701910f5c, 0x5e41f7c11635ed9a5c3d12afdff9675cc2287a13da206a0eac9476d4f1105),
  (0, 0x2d0c6d2cf4008c5b27b1b3cf046b66d72090dfdd2af02c925e37b2087204a92fb38d773e702879196aec6c6f9277ecad810055198363, 0x99aaf2f9, 0x3ecc51235022d709f301b2e9a7072d742fd3daed186c9f024b6a786),
  (0, 0xf618857e4cc1da9707fc688ad49d6264bfd27cd0644971c3be1cd29463128628fd7e0354b805ac3d0997f3a9af07343cab9eb, 21, 0x18c3831dbb645bf902de396b887e580742b55a47fe2337f94b6e),
  (0, 0x64c5f649e7b9e3a5430d9820eb38956ca84f324fa250eb31e67c9d7b8c7eca0e4f2dfc53e353c75ae1eab199dee9eaaa7bd2, 0x31b8c3f9bb, 0x4b4f9f15e92d460420d172a60155acf28cf928952fe8c2288bc)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xb1998b2619e447d3c6f8b61cbf5edf29d554e54735cc6e9b2067b7afe99c852e08da667418621bf5d55eefb4916fc3cf82ccb9a85bb6a35de7a747c6ff9372cda945598f9a3729f097c1628bb4e08e3b666867476eb20afb6a82125 := Ecpp.seg_prime b1
      [(0x82e1d730cc1fa7fd1b1b5ebae4e717bd4821f8c2e1da417b1984130056c7dfde5f316c3263c15ed86ba18c32de5f2470e28d5f00b2225efa5ce618edd0382e89863b9a3ff44ed80bba713000c9fb28ec37213381759c9dd24422e92, 0x4b3d5fa22be98901128d6d35e19f3c519c9aa5e1a922a82ba7135c81877e6b1d9685b39e0ef87d986a580da8a1f5a364c5208115c7da6d311d924953f2f8e26e7ff08fd44c518be7b53dafea7084c81a8876711ec25a98f2c1c8db4, 0x14f66d588c, 0xc3d77361e4631ea3aa00cfa878b526cef07dc3f58ec1aa1226dd10b93dba55d361f2d58c244ed8bb14c54af78717),
  (0, 0x5a0f2a633668a1b2c7a4b4fc3fb5ff6a8bb27d2a64ed0004083d0fa9a871249b9a4b8edc05b48166db6bded6c5fe14b4fd0f26cd0e095c6c7a6a1a306051025754ac6278c4c0e8f87ccb31d916527f76705e10e304645e, 0x620ab2524c, 0x373773dd431e039e2f520ee5ad8c136bd3d993ea952994f28216a1eda12bd0e3575c2e06abb26c791866de37),
  (0x109bf90e04778eb3ef5eac7963d261308b67f40776f29b7092d6d3bc0381fa5ed3f3c1c515899f0d2ffb4930e75c08a9eb7a439c668f3695ce75abdb9e97e39d860990af4e686a5de832c2663caa7b8598135, 0x158f4d365376e05c6c140a54c8cd02d22f3d7ef26b7473b9d9d4305fb495370d73aaf1e4bddfe6c50a4d6234d5ddf98b1d6163efd05ffbbb04e8e4527dc300390e7ba0b3b30bd987d06ed83a3f648fd058e39, 57460, 0x37cf9d9de1dc34b9f0dc18ea7c428eeb3a97cd1dfef8aeff1a676f5bce1567ed44800166fca04de76e7),
  (0x15f4585f8232868050b7e3c4b9d8f23faf7404636162b6f23a86b37001f25fd4c1787a36d68bd07bde15218f238cf46878ca1057c63fdf9403b01105686ec62b97f7c1f012d5f1d738a8ad60f658ff4c9, 0x131c99be0a02efd88ddcaead46c9ab6090acacd8ec5138d753b49e74ed0c209d6973bde1c415528fa0562eff451630471dde60296b61b49d3c2ef3ac33833faf399ac03cf5ec0f5319b23a9ce1a906536, 0x325cdfcf, 0x4b0ae2e6d2c6acc85c0fb6ebae81e07bae3bcfb616d38d577290df6eb9791cb56ad299757adc297b2),
  (0x646e3502076a286fdc8dee712ab07bbae821f06b3301e2ab2ae3278b91e0d82281ca23ffa14b1e26323c2e3cc398f2e9f7a1e50f9b90a7202503b5ffc41d360da2c7bae6a2e73e6e25db03d96, 0x4d39252a2f3fef5b58a5d67c6d88bf14af8c5e1f74fc7bb1b016b247d82049e07927b0ebc1d444fc3e7540a2c20f7265fcd55663e9c340a3c75dc8111b774073d51b2eb8960c506c37b1c289d, 0x14c28a8557, 0x82ac119e592590783820c13f3b2974fd98067d570141213c6d1a312d9ed6355e1989ac6996ed8),
  (0, 0x485ca642507fb8a47a08d85fbfa3e9f46b968c6855abf36979efc414342f6bd8c53566aefc253a9f97ccdc41033b5c93770443ff642ed9ef45b2f2933f8a65f91283b588da5c9cc, 0x98056b4977, 0xe0ce9246c009eb733d563b02bc2a429dae2e5dd00c9c7159c5b5d8825f26b32aa4d9e0d2)] _ (by decide +kernel)
    exact row_ok 134 123 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x13b1651b8e9c724dbae46b195ef075d1c59e668a84d127b4f6335e94f83f073724e35e6a89d := Ecpp.chain_prime
      [(0xabbd3899eeb08b93e9c2a250445beb2244c0ad980cd9a28ad6435397bac4bc647aa4b8ffa1, 0x11a01c6c6002e47a4dc87ec868a3f1c55c3c5fbb9fb9282fa2334bc767a03c9855e72872059, 0xd5ac87, 0x5cd6064255164159e1c0f44d9049740f4e9b02),
  (0x118de69ac9a849e2b23eca5d6287e95aab9984989bae3eedb0f74ad35dd1abdd3b1c2, 0x6416721cbe7d444192e7a4b2fb40fe9eb894cd4e8e8d8c913e5d9172027ff19c34fc, 0x99354000e49f2a20, 0x62deb3c5da25725b07fed473e7c7822b0f7),
  (0, 0x142db9f62f259534439b6ab03a8f97aa996c9dac0b273554e204, 0x285e05, 0x3e3ca7e9496ef07410982f5ff64),
  (0, 0x44da149f5dcabddd04bba2ae9a7edebb015a24596aa5be6, 0x4920231, 0xd14f73effbd65a5450d828b8),
  (0, 0x28563dedc604811c01e38e4c3d81d1c8583a33d15, 6111, 0x17d5efcdc11af5d806d46),
  (0, 0x6a24a6d8e2ac5f4252fd63deae153df02025c, 0xe90ec0, 0xd2f76907451ff33f097),
  (0, 0x950512ac9d68ba6e1f8368611384125, 7329, 0x194b0ff91a638f8a4),
  (0, 0xd0d462bac810dc2df18ef48705f7, 0x115a7f4ffab, 0x22f0351172032cc),
  (0, 0x3337c634359b673279, 0xd6ff1d, 0x2c07328e96),
  (0x12d97436beddd, 0x16ca697b08b23, 0x2d8f21, 0x448adda),
  (0x5443e96, 0x2f4e5ba, 44, 39437),
  (0x1abc22, 0x32000f, 714, 7073),
  (4079, 1069, 21, 300)] _ (by decide +kernel)
    exact row_ok 3 123 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x10a7bebca8795160f0a6a07fced9 := Ecpp.chain_prime
      [(0, 0xc62a954e41b509dcaf0e10673e8, 0x1bf9da10c3930, 0xf7b750c67c9437),
  (0x1fd7ec8c29c6691, 0x3f84998fc336d5f, 0xec2e458, 0xccf3506d),
  (0x97643d4e, 0x576fea7, 2165, 69836),
  (741659, 431194, 501, 2018),
  (95, 269, 20, 197)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x942f1529111595424a86ea5f3bc9f7d21d851c09c9babb829c4483e1fdc9fdba9e4b0bf62111cbbbb611de4ac4cf31bafb6a82125 := Ecpp.seg_prime b1
      [(0x586897e19a4af0823f51521e16e8442e80342d5aef590d2499bf5da1360dc4c201682d7e8fd5975eda72aecd9f4955f5cf6fffdcd, 0x5930e634c4fdcec5cc6db759def64574fca3ea4f7741171bdec6b0007198f7e2eaece966aeb6a92f0b0cf02d72d9db8d3efeca510, 140708, 0x342d9e0cacfa0150ae792858759b22ae99de52169892ace5af297),
  (0x1d357d20c5b07627c14b2e4e0753d8fdd1d1f0f3530a701f8e84ce65ec16686828cfae87e226dbc0dcee866f5caa3f1985fdd, 0x3e835b20ee2ee423ac74dd22c9a4ca04afb0c6d775ae2e9e2b3a7a3451ff4d261e0da0f19b626c50c63ee2960bdca93f8813b, 1327, 0xb921bde31d10eb43af277ecd469fc660fae13aa44a1cb7e5694),
  (0x9d149329b0d8f24ee9c7361eedf9d94ae03e53cec1983e02dc4930fd6786dae3d51ec7d5a9019d2c887c1943c376a08031, 0xd4d752ecf11def4e1a20a3627a9fdb7fbe20e9f558239a0154159e0e28318d80cb43bd2ce8ac3c23d679ec06c1b346ca42, 0x830e5d08c5ef4c7, 0x2dde726701b479d58ea853979478ff8631a97b15fc8e24e36),
  (0x127e08a9da5c07c00f324555169de0b3d106acc747e2427c9ba9ea75d7831d39705ead2800a37d01e25c, 0xed44fdbef7eb282f37e1fbf230b5562a3f0216451d4fc8d6e91d74a47b485fee0563311b4f10b7e2272, 0x106c92d365, 0xead5845416a5e5271069510db323b8bae79010f5da),
  (0xcf705ca150f07f1d20ee3c4f50d629351cf3ff38a9b78dd4b6341fd297d7e94455f2c9e46d, 0x69f62e2bfea2e0260eb0bbf8f1928bb6f938af5c1e8fe02dda9af6b5591d3639c79a85fa35, 647887, 0x669926afdeaaa0d8f39cba72dec69b93a4256e),
  (0x188dd544df67cee6e9d4ba1a09b211d04d63ba049b3320fd507c2de080986a0ab1f075, 0xc3b33ee7db3b09de6e869030c31c19c99b4461c4f36b173c55b1db51214e33621eac3, 225551, 0x1b59b7b807eecc27b69b4661761e8e697808),
  (0x6323743dcc6b99a3488d5b76cbaebd27a7946a97e16c74e9c5f88110b6607028, 0xaef13979a9aee02817ebc72c371bda2184d02270ccebdf72a2d6f4ab1b858e3f1, 96, 0x1b22b07f3dafc305d237cab35ed97975f),
  (0x6be8abeadf71cecf749a8267f46bed859ea956c438950c3b4bd8a8f637547fd, 0xa4c29a2ec9f54682ba6cf2e57ddedc5cc9925b4da5d1cf02d3062215dc48b8e, 42035, 0x187fca41941e2b48aa9a1e77aef98e3b0),
  (0, 0x28a7c95f2f42e32860c4f40e7d1589fdb2f45fc80d05ddc4ccbb9a1ffa98, 0x201940, 0x1def2d37ac4c54b65cb58fb92612e8f),
  (0x3e22240e9f708f831df320f5d8788c9848f9002442a2ea0645ea9e, 0x17e3432a02fbcb9d0a673a430ffc1bb767fba953ab2c3cf5e85299e, 1593, 0x309b713a4b1dd27ca6648aabb3b4),
  (0x2a531969b365bbe6d0f6e4f34bf2e01861c7798e977dafb60da7, 0x15ca5ffbc71862ea8fcf3f6061ce1806817ce203025fdf68c1f5, 56148, 0x631e1ab79897fd911e879c1fdb),
  (0, 0x41ee73911b84136be1d3b317076e5824194ca720102e0af5, 0x14660145d9c, 0x30dd736e409cc13230477209f),
  (0, 0xc5bfbe0870c5a01c1b44b6670ed599c42626e, 0x37d6dce0e2c, 0x12f599b2fa530e17ddff)] _ (by decide +kernel)
    exact row_ok 40 123 b0 (by decide +kernel)
  · exact absurd (by decide) h3
  · have b1 : Nat.Prime 0x4ec196eb05d79deaa5d1fec50d4973915 := Ecpp.chain_prime
      [(0, 0x3f692a684dbaf3ee6706b07753b05d6d1, 32763, 0x7de5c6cb4e7a8a24c),
  (0, 0x9b0e2ad013a17c578c8acfddfd02b, 0x1f0ac785, 0x879b891c9955a46),
  (0, 0x4184d2f5a926de5621b90e, 0x26e114, 0x16865467e1f7),
  (0, 0x8e76e2d8cc7b36a9, 0x1576c65c, 0x638666379),
  (0x1268284134, 0x1233ab1340, 25352, 795739),
  (0x368419, 0x2df238, 230, 6655),
  (7270, 11489, 48, 555)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xc6e39b26a374d643d21b2345fa051ce6a7a9328a51472a5697e3c06150206e6253d0196dca1a0f3e9292d4841c1148a5b9 := Ecpp.seg_prime b1
      [(0x669d054d5ee5a8772f8b56322863e79cde24dce9605ec1e887dbbea26ffc4975f2a8a89ecc70396b14ac4b8d2f254ea13, 0x7568dd121be7171f59fe5cd70b1a0a9c537ddcb57e6d65a5fc457a6558258b722a94a311d35123efb93339b03a38781b48, 0x16a2d8, 0x34b9694308ed832bd98f59d7b7a98386ae8dd04c011e4a936f),
  (0, 0x5d037191d5f5f5dfc1ad185acd7845f36bf4e57a895bac856de4e04a697450dc053c420daa8436b790fe6008a41a8, 1812, 0xd90b6a02e8951ecd1f9a32abc8e1e9a634e8e90cb2c7b55),
  (0, 0x11228bf75003a249ae40aed8a540a18489574e74600223398baabae5280fce4ba2dd88db3f3c2c5bcd19dcb8149, 3, 0x28b56d35a6871585fbcbb4d1ded53c52404897bf55a802),
  (0, 0x405425a0eceff5e5196ecec84f3b39d0c1214f0a2be36a37b1aabff426b73d4d23867fd5dd423802289dd741d4, 62473, 0x2f95ae77ee8a25cad62ea612acefba047ab517f4e308a2),
  (0, 0x2e3ddc5aef94c44546a64839f93b111dc5514dda541e5e9cf4bb64feb7178acb9d22a0159cc07f6cd389cb, 0x18d9094d1e9, 0xcf394e4d6c6ec44fcc0c853ba77697570e5c924b096),
  (0x805fe6a0393a56b83aaf1b9f3cf14284c03b37f2f079b0cf56d56fde01485ffb6ce0741142c, 0xafecb9206904852784c87c3106e7782435545a97131f83a4844ff1deb83eccb8829176452b4, 4896, 0xf7bd518dbfeaf0051767fc3b394954c40d6b97),
  (0, 0x25f2de55e34b3a84498c4375ac55afe01a6ac04ff20b9b9f555af2b2ef68945b946a60144, 0x2e5afcf359, 0x63f4ee9534787aec1db2117dca5e48c3b1aa4),
  (0, 0xe6689791e73e467dc6966c56c456e7ff28f315b6a3c0c962f15c44dc3a360e4, 0xaa4c5d, 0x160981576342bb5a6470dafe464ec5526),
  (0xbd8fefd5a80fbd6e7db397e979e4f08ab6a30e42f1b9167e62dcbb40d, 0x159157d20a04fded2ceae041433dabf9bf0a02d5ca7bac190798add1e6, 0x1307b1b90, 0x19260f3808d006d5246573ab029f79),
  (0xb81bb8229af197a07b91f9f275cccbf59c90aa41944678a8b, 0xe93e96576b975cb3f25222ac946e95f907629a83e350feccc, 0x15e949044, 0xd4f2f00e7464a578f0b0a8367),
  (0x7ae453b4b5936c5b4282afb1b04b843b8133b8815, 0xe26fefdec358f520d6272594ad9761563856dee29, 4, 0xc852b4d33d675fee1732f),
  (0x3a8ab2e330c74490ff1e6c4236bebbeaf30c44e5, 0x2300b8bbd3afa257306c4db4a91b9687a0a5f77ad, 27, 0xb544b6986c6ea1e52e2ba),
  (0x2b93c6c3a0f2e96935df26d2143e6de15b7410a7, 0x2812e326d3fdaed1c8e1d0e25fe9ff71e57f8690, 0x92ed3b4, 0x134f6a92e247ba169263b)] _ (by decide +kernel)
    exact row_ok 31 124 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0xcdaaeb9db69159e926fe3fd85c05b41be1e399898309933042c28915d := Ecpp.chain_prime
      [(0, 0x3511b5285b8ccd81339dba0e84af09737ddf41200bd161c4ded1e5e47, 814113, 0xf255d0557d823aa0781cf805cd732),
  (0, 0x127eb03a1f416568197bd4d2bdbc1be8f45cccd4624d60b2fe13, 3997, 0x496991c9c8f670c2168c257cfca),
  (0, 0x569108c3454cbf3fe8b973af1f4b09e7934afb8fb269ef740, 0x41933c8406d, 0x7c9a41d276bbb8b67d0a457aa),
  (0, 0x20ad935e4cb793c19e74181e5833a0c28511e2d, 0xc44e87, 0x5e2f2763e92da9e272f4),
  (0, 0x1f434867a006c4d3dd2bf4d6e4d4bc8fb, 931, 0xb454c29e862368c10),
  (0x369945b35011e38b9d66e431305dcb, 0xee485f7a8fa76e8027b3638c52a47a, 0x29f0c356, 0x5bafd4c15bd5b5db),
  (0, 0x1c6323163cb34911a4e9830, 0x6a3b5059, 0x8ad90a7c92b4),
  (0x136c7338481747f, 0x110337cecb854cd4, 0x4244efc, 0xc3597d6f),
  (0xe2863e4d, 0x9d5791, 5241, 573688),
  (969516, 493879, 766, 8941),
  (81, 3830, 29, 212)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x114039902c2b53ee8c6a1dfdb2805464ef077900a11a74b9751b2335f90a1ee43c260074e40838eadda1fbd4fae21f38a779ea36e9148a5b9 := Ecpp.seg_prime b1
      [(0x6c5bd9a7307e4451a733a3b05a9394f4638dcacb55a91ac80ebc5258eb5ea9fdae7e15a9366dcb13fe062eb2dd7317e4694758a40e59f362, 0x5aaaf8075f574fb9bde6ddbd33661e3cffab7987d2cfdfb626387f06ef25e47980d8a99371ffaec2278138e23f87466bd1a1df266f08a39d, 17328, 0x21f9522825daf6133749db9a0a26d9155be8afd841b6f096ac590ca77),
  (0xcbfd231499fa848e131926441aef8e1e0f104a62df144e6d7f1ab12e0f1d9d16f481b5c10258008e0333a703479fe96751eb1e63bdc9, 0x10705a44c237b7f54a122a898c8ed181561f168a07f9d664d6e7bf1ebad3a8458188676f1ed32c6b45e6fd32c263e6a94d5e16d8fa15, 73, 0xbf4d077c8cbc4519ca7fff2c07b6fd754061a6dafbbe03694f10dca),
  (0, 0x99a6f085ccad767e5951732fba6043bd7950b5a260e782d83946ad008b4f799d3be326d0062e3b32fc1e7839af760a4dd21a2015867, 100, 0xcb0c6082c4cf4425e4ef71b79730d1e555636563195c4d82f9911),
  (0x10428b4bbc133eae3627ace18d8347b4d396be4aaf4fafc5787bda618c6f11f2b4bd065811a18767b2ccd27479040fcf3d26182b06, 0x1b6b640d92ace70de534d82f8b79af37ce29924df3b69c232c5029efda1b154d956b4affaa8e093d31d7a22c31dd7a3fa2414ac2e0, 138534, 0x1a0f62575168a463509fbc6d76993f75d86b45d5a2c9d0a1ad7b1b),
  (0x3ec7ec25f4628e4025423f2bb079391734e78042810e252f287b85d8f3c2d00beb35c3bffb5e3361574b0737bb67cc6bfda48, 0x18fb358ea379783abe948c63f3439fb5b0b046d324d55059f71cd667a27efdc3bcd50d0ed742057829f9d205955971276363c, 0xefaf58df, 0x7afbb1c30a72302ba694dcc44fed2027ab7be11284a408bd9f8),
  (0x108e348b6bb66be860a13ea2d6c16da4dadbc73f38c96803fb7fe049a16d528a5d6333cc65f8349d98916669a12a2a, 0xc4683541a1b2d06f8f9e8c4b54778e217217800efe769681b75556065fcb45c3c5ed3fa1b0bd28074276f940fac4d, 0x3bb6588a9748f90, 0x171ac3017aaa23e4237c5ff4a2fde07dcd19930061102d87),
  (0, 0x4589636463d68b0b28611c86f07801cb9d193de20bc9753ea32ddc30d5c21ac244a9e76f8c87cba, 0x29977f, 0x832cfb38a7ffd5cd048654b4e0020dc4b68b11ee),
  (0, 0x1b18c72f97f5e6193a3912cc3eb7f0670a8bd2d62bcda368ea56fbee00a0dc60fc6c95df0e, 735588, 0x147f541b84cb76b6b0534e7c00f9c41e917fe3),
  (0x568635d4050ff062f94b17201cff9cd3bd3821da31ae76b4d2eb8d510852cfe9f073, 0x183513562bda2f8a716d62f9bd9a65694544335533483516cdb35e3dc2ad08ccbf1cd, 0x1bf00540, 0x184db6b3cb84993df8b3b1f906ece00da77),
  (0, 0xa3c7449dba62b585d13d935722998a5dc2c2e8da9438f5975790b100cd639, 126976, 0xba7ee2d91301ddbd81fcb8862b0e73f)] _ (by decide +kernel)
    exact row_ok 48 124 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x1fd27f3961d541009c7f38d825ec524781f90484c2c3449e6d98ecafafb6c61cc613d67fb1e2eda2d7c31d8e0f148a5b9 := Ecpp.chain_prime
      [(0x1e1061f1be34d860f0ff4c97f0d4fcbc6ead80d974a5bf79588bc1d4569389cb39321b5408586971d4e5b97652ecf4b6, 0x197b83efcb5bbfaecb0ad43545d0b9aec63163ec5f0bff505e6e544c0edffe9cfc635edde4777da968a2b5c237bca362f, 47, 0x48d4002c0eb41749c1677826165f5e7fb4ef4a0d0d156e1ee),
  (0x6d1ce5a078e357b5cc1d3d597dcaccab8c23fe48608c93b0bfb92a8e54b0def71180f374890fa48e14aa5eacbbcbfd8, 0x39ed902754150de33d24499e7f5d6e10b88e489560903834c40ed34fd1608d1b340421d199a139c1c5be0bcf4dcb0ae, 0x1008832b809550a, 0xdb71a8abe3e3bdb29c69ae51248348dfefd3b226e3ae4159),
  (0x9a1122d66d6a10272db57134cd731e537cf564689a9cb011f67ed921a055cb3fc11d3606d98fc6ef3, 0x68f32dca4fedb88af72f01be47d5e910a376bf2e2aee7ad72fca6a31a160a2f1187d4a034754f5b63, 0x6826d840c, 0xca7014489c2e17d9eb6d3ec5330cd686a7d985707),
  (0x5c8dc3198d249773c6a254b8267bf2ec60103b26cbd600c4f2fa204a63b18221fde670df, 0x5c9d4ce62911d7e8bf73e7aa0f74c6730ea073a7b2b98b7a46945add79940b4b611cc8fb, 0x1ebe0642, 0x46ce68a3c067dd3c83cb022ca8afba08bbcff),
  (0, 0xccbcbf6217f4646668b54b0d05ff3e2f0e7014295b7a09cb303c2d54c269675ef, 3297, 0xd689571250d7e4840e74af7733fb7a514),
  (0, 0xe30aa3d48f588e08b9de9fd198d2d92adfcdef1ef83d861dfe17f57333421d, 0x25ac64, 0x60af15ce226a8b9f491fb7cf99c7ed63),
  (0, 0x40a51338cc82be4a1b85c41c73952c4e53a0a2dd1adab3e5b15ff53b1, 0x1d730dc6c39cd2ec0, 0x453ffb636213985d09c1549a035a7),
  (0x27a5e3c89a3b8f73e2e2af39fe0afa1d9bae06f5e, 0x36de07c3d6b5e32244e3d81c3eb470a00b24b5909, 0x5aa1e721b28, 0x5c4163279e0dd00b115),
  (0, 0x5f5383bf795aa4204719dae714d19c, 0xb8cad37bc, 0xcd359a97cabd139),
  (0, 0x370d7b6d7fd5e4b2c9414, 0x4d22ce18b, 0x4fe92c57f0),
  (0x29260d2a96bb, 0x286f74f543772, 0xaf3f7d, 0x458d75c),
  (0x152474, 0xdb3a90, 3157, 30820),
  (17811, 1725, 44, 569)] _ (by decide +kernel)
    exact row_ok 29 124 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x7838948aacfcb41a06a72c95b19afed4f070145cac161ba80b71390c05f0940558cf6308c89b5d := Ecpp.chain_prime
      [(0x4a42e5f62a74d64bc068ac1c55bc61c9389852f9013d2cd3ecbb4e4cdeaf407968517adcc221cc, 0x65376883f3cf1822ddd2c21330c7abf5dead809cf129ee0801e8f3cf51c45c51940874f405f2da, 0x68f201aa, 0x342c1c89b4d88e5d1af8e0e5d2144547d7213559),
  (0x2f4ea18e80aaa5ce16814b33a6f9ceae0e260b2b0901b1529a10be4306a2dd3003f071, 0xfe46c157862fdf737d9c3b0020f84df12cb07b5be7d2f1e4b4f082ab15be19200cf613, 0xdb19b4b, 0x418e9248cd5108794aaf1b449234ecefc674),
  (0, 0x859f34fbed042dd901fc5046370518f5de3f0b4b56a177f848d93ab85b32816, 0x46aec15397b, 0x1871473fb1ccac5dfa1f78e2af82c2d66),
  (0, 0x39ca9422e0a7fda4fb7ab91e3a006ac3199527ad3408255d76f95, 0x5b8d86a1e3, 0x9ab88360a732b6b10295ba50e08),
  (0xca5e80bbd436950674495ad8279a6cc8d3e2964fdc7, 0x44971ddfe1658a26287a49c06372e3da285d7e87d48, 0xcb379b4d43, 0xb2b395799840bdca324b42),
  (0, 0x9a32f3980fcb136fa1161753317dcc3fa, 0x1b7bc955, 0xbe5d14af775292df6),
  (0, 0x4decf87439b56546f7a387402, 248976, 0xfa26db6408dab),
  (0, 0x24291c268ff6d64670c9f6, 0xc6176eb9, 0x123ccb3f3a1e),
  (0x12181068fcb320, 0x28fa9b7fc4543c, 0x295986, 0x14797731),
  (0xf5fd8fab, 0xb798f20f, 6419, 169102),
  (551680, 364544, 344, 1321),
  (2026, 1194, 10, 155)] _ (by decide +kernel)
    exact row_ok 6 125 b0 (by decide +kernel)
  · have b7 : Nat.Prime 0x5516d76d85d44d958d3d997c0158d63fd729fd609d07e1b1a0d46a0118705a48f25a114a87943 := Ecpp.chain_prime
      [(0, 0x1c96443ad7659b164e4458924e6b3b28c8b15f52ad45c8cf7bf314730c7a1b9332f92e2f8dcbb, 35661, 0xc9ca654280b2df70c407b047081d1b50b762a32),
  (0, 0x3eea867de5f291d0c34d302c816527f21e85968d79aaac368d0d5e2d174a2b53fe8025dff, 0x149256ff, 0x21db3fff016ef3bbe9a34af93013f4be1e7f0),
  (0, 0x554e7a4fbc2e4d745c58b9ab1bbc5a39f77c749e45719b6f6a531739951c98fb30, 40588, 0x22b2214929c7de1cefb19c61d71ccd581d),
  (0x14ec3c202bb4f4526e2ce9ee4419c89f4f4c66e28bd53ab1106268bb8a418b, 0x8fb7e23649948a87a1dc132a8c4b5ed7237ec7e052be4aae29719521ebe61f, 0x3690212, 0x3fbeaa7df75374820ab4b2c5db0fcef),
  (0x265296cdc83920b7d5f6c5993110bc051cea81e6e1bd8611f9a28829, 0x1dc22707912cc32c0a3d31ae6915e91b453e0ce9f2d9d811493fe7e9, 12826, 0x776e0452ff3ef8d9375029149d29),
  (0, 0x97339f0562614c567c934683938a42a47b6c5a6d93affb9dcdae, 0x831b97604f, 0x331f5c2053638d3bf0b57967a48),
  (0, 0x21b047bd123746a0fdb86e18782a8235bf8dedf59e0, 0x128d3e4, 0x1ac5a69be62df9368647a1),
  (0, 0x1421466842f3277703063a2d7e4086c889f39, 0x30ec316e45eb, 0x6302617ff9b016570b0),
  (0, 0x2ff3e6a999a8ab922962d0b17, 0x80436eaf43, 0x3eb33e2e4d5ea),
  (0x12e214b7a7aad51b, 0x13cca12ec9ecdf4e, 0xb4096b5, 0x8eea9aa2),
  (0xcc1d0467, 0x255f31cb, 33063, 109364),
  (161521, 172134, 38, 631),
  (4058, 3838, 36, 353)] _ (by decide +kernel)
    have b6 : Nat.Prime 0x18083291990080d1d2c4c799590074ae72a4d8b0c2a786afbeeac00a0c576845d6db1fa5a6c637bdc2e8c6da68ff200fc006f698a6b80637e0869bd2e06f71bff61915c5858aecb := Ecpp.seg_prime b7
      [(0x6ff26a743181219cb294bf227120b3e7be97c1971aa0fd50d861c3aa29f2d3085ce2824c0f906d76567c91a713834991d30c5cba5dfb0332f5d1550154a26991379a828db9d225, 0x147b5cd53e169ca71e10e09e9b3b2fe42aca94fc4938bf6579a09ec59021247e0fdc1bedb19a5a43b0674c5dc08ed65ab44ad5c1e7eed556a91996687fbc6edc048a20f5b333f11, 0x1a4ff60, 0x29fa47d0acdc982652bec2b74a792b38b837f18998e5cbe5b104120ec108bb53a18b1895),
  (0x8162850d7be9e0fd24f373c4fe7315fe2b69f10ecb1e82d9052754461a31aaca06c15a7a45ee1a7fd833d22936abc55d63e90b48c2e1c96865c4d5db56098631df31788e, 0x203879796fb2d6986e007d502a6080c56aa3a8684233f3160fd37a6d62fdaaceacb61805c3007be0f66b30c682856498f9d275b78bd5674b5665948e0eef905736ce3b06, 215600, 0x1ca272673d0980f4cef174884e01e567098e73c7343bdde251deae0714705e997842f),
  (0xf6a78640998c8211e2919de1ea816058ed51ff3cb19634a20ad38fd1f02d79356523ea9b17d86f7033057b68e34a8964fe2094d83f23b341bb84dad6ba600552843, 0x10c4bfce429a7a6cb00dd9155d9457cd0deff8546064627d09db903c45e43d65d51ef4c1155a36473007779e65cd8275f7ee915c6b149a40f106bbc7021cf3effe53, 0x7be06ae67bc758724982, 0x2726d5f55d27990c4c01fb868a97d3a6aa3237c855f4cf1a3c40a031459d4a7aeed),
  (0x53863ef8c2cabf5c9356d8fee9cf5fb0b3c6766b226c8dfadf59bb62feae8834115fbc7d7b6e9e5ddec1f5cb68890457b317f3f099708cf1, 0x6e16d378cf04ccbe3e679cb3bf2e25e49bdec91c85c6aa000e3bbf81bad88923e1700da3e7781394092749c25b6ff58a9d7d073c14773d6d, 0x2c9cc4, 0x12fe2cc359e27d97dc52f4e53a5bccf865841b945ad7e64617fc7476b),
  (0x1f1170e96be58a8b0dc3b9abdbe8adda4eb39464cd6a06140a7d2f874a44d1bb3f265fe39b74760ea0b2ca1088f484357fbb34b15a3, 0xd059ab864a976d085ecdf7210e181e702caa07d17c9a581cc3b2e482a66f7dc2419fc8d396d7084b456b0acd45743433592da1be7a, 603076, 0x187fe33f5dcac96e296339bdf52715ebe177a35d2adcc90a607ac3),
  (0x143a43f68f2d8cc5353c1af235f07d4fa3969a54e1669fed5b210e04509c079e1e1a80398be4c4f78b5c8afa938ff1892a0707, 0x35b20107924333f5646b9fd34c57164024d6a84a75337d96dd2bb1b459f8c22d9b08dd285fd9ab54cb070a4a63db4295c5d89b, 0x378242b594, 0x1e652531a4daa6a9c165a355ee3f0f2ed3ec3aa24f262a821af5),
  (0, 0x28c441752dcafa1118d65c170e562a0505f98c4d14ec7d2241d2560fd985ef5f5c422c163fd7aa4611e09d6a4778, 762412, 0x19e5fb1fc2a4c973a58ecb4db91466ef685e0527738e1e9),
  (0, 0x4e7071fa1e5469549c07d2276f6a71b1d62f0b9a3cd805c31a88b717eb6ad10d690c0388eec1ecc9c9ed182, 0x6d3d3c61ad4, 0x7bf4ab9355ca3d13a45789de8389fefe8d7d15722c87)] _ (by decide +kernel)
    have b5 : Nat.Prime 0x1e2f09a0c9584d0d0779e789c7ed7ec3364a065d944b8a8829f52f3caacf058d7067d8de2156954fc549ff6d3e3b0516551e7cb6bc5e0e592e06defe266992870faf8f1a3b6cf3185ed2355cde04978e1743ed37aea3b463 := Ecpp.seg_prime b6
      [(0x1d4f9dc8dd830e258da0838ed09cfb1cac40d8504d7fb1ba2ac5a39a9c9b480be604eefdd5156ea59bdb1dc7d317486c93714eb308442864dc2ee0b0d60cc800e0a0e48c6fe3bbad5849d0bf6d0b55afc698709b187191ee, 0x1c5b8460fbd51ecf9b943a65abbb1e196084aea066103c78635b3aebc45a5949e68e1d8aa1eb07cd67491886c650bd8bea34ab160d4bf7385052fe9e0b4a2ff6b26547a8bb3b402485b6f68fbae45fcecdb3b52c97181eb9, 3, 0x1a0b812a0aa0c3e056405e26ef5d2abaed200ac091a6c7d5d0cbfbcf135bf42cf4e42f96ea4466f82d94c53ea),
  (0x546cb6052f7844074fa81be9a0b6a628479bde7291e566951064ddc1e72ac9e3b6291ae44def11723bb38e83f28cbc802c3e9b60708fe64f65872cc9407f8a49d94416068b73d255374092a1e89b527908a4dcc7cba6159, 0x5ad51ffc18d3f9f2e436db9a88f3c38c755c79a0d0b26c7c3db9d7de28f8a30ce698518c590555b286a0467e6570d898a905fa6b2badaaa3fd471c16b88771c725ce349d4a473712e8d99fc7d783c572a0de0ab0cb107ed, 417777, 0xe566411320cfd14bad63e89b89b0c40b2173c272da6f671ef017d70609becd409d8a010997c092e75409105a),
  (0, 0x15b79401875b73e5ba58595571674ef20dfac1a6c05103c3e20ce90a2b0adf165090325022367330a27fa5ac4dc65ae7fb92538b373b281ed2929de3f45cfa4ab857e74e12078695d4dd2b79ee35a8a39280cbd0350, 0x13565c55, 0x4d6f0e09872e51a00449030c03c1fbd4723e7fc0fd742f69cfab98c7f05b4c48b3810f755bb97f6f4e637c),
  (0x11e17a48d873994b26beccb38e2b0147bd7824d2c5c9a509cf59d600ba8ff050cb3931697abbcc7b509a5e3fd8af867c5928d7ba6a7be3965586d76485bb8a0e483a9d43fdc002d84991f265901635b631d7, 0x129da2dacb35100335d6ed5402d117b675336a486dd69e4594c49dc1957649e8b73e5275e847a85ba57db24039dadf73a2b37f2dbdd30cdfc6f45b7685383af21b97a500342e77d6f0a731db302d8e5f7f3f, 77297, 0x6dba102d862aea3027af86ad463fe7548b0dd634cd53fb8812982b7fee2c7c521c1f73daa81ad7182c),
  (0x11a27e5e0bfcbd92b59d814e00b389ec24ba56bfca53bbb7f83c9e0d815c49b0e303344b5c422e17821e976c2c02fc13b147fbcbd357b9bd2c70839dddd35a2510b4378df2fda2013aadb75ed91b25a2, 0x2c18cc9b5ca2769416649c42430472965f0c8c492b869c90b1c52665e15876f73e7cdee7332ffb9562bd22015a292a4aaed5f346a6b31d362520b152cee0882c8278314e9fee29867bd4cd0963b33fa, 0x3d8a69c4eed, 0xb73f0a04a9f3ac9542a984512f2b85324408b65a2992beefb13b11dc3e631d5fd747898ddfe841ce),
  (0x8866bc06aa1bcab95aeb054029e87f50517ba09e88c0f219164e5fd439fe0a78e320f4efefaff1467b817f8e364c9b7f412fe9a9efe826f9f85bc94a1b27b7787f5a91fac565941ed640, 0x6b9ed81461dd3af2f99a2deb87fe1b2387e1a50f64ff9f1a3a905f84be4049ede1015baeee397c65f18deeb25df99dcc46cf0062d15c159221e0222bbba651709834d2c7bbf5504f606a, 0x3110273, 0x65a3ebb5c6eb547e561f0268845d41ff5a6dd077fbe59213a56a581833db631e929ec7a021a)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x1a4b5ffbeaebd0bdb1ad962e57c3f4e68178bb5b87d38b565af6e7952d0bf4fa0a8aea94954ad95067722ce8d95c3271bf223d2e51df87bcb1a7b86c2856e96d26365fd6c2b279f375ea59beaf83026c8f86872c8dde908283e4bcc4812c22b6995b2a594bd7d := Ecpp.seg_prime b5
      [(0, 0x98806bbb2fac708ea5d2dfad4f7d8a61f1e37e784c010613df89b297c811b0233b509696ade67966b217aed16001ba7b617e84b59f8111a3896b7b028560935c83567d6b85e1a2ec3a5a9303b4e623016f688bc690472d3cc3bded1530d30b0b37f4aa27961d, 0x9b85f99, 0x6048f8dcfc856d3d0af071daa3ee79400afa8131c9a431f3b6041a8a652cfa07a695690c794c9e21e2609d3b89eee7ea839f3ea),
  (0x418e1545db5e405922a882d337b5829925ee4793b3b2ac007638ba985649ad216a5385acc1703198699e3f61abff67b848f144c543515854de509315511e30415e5c0ccea50533fcffe0d3b6b5612a33b2c31101b4a25d293fe7582be135def09a328, 0x110eab19fb992304b127f62196265dbd1bfe3d0bf8ebdf702b5c2bf8244734749c334a524395a76c54eed1b30f2642466a0e6ee5052ccf0a841a2f13198d5e6a6b7def87ab41890c543b385f1c56b75277fab952a4330bf8e7909b144d38892d2b0eeb, 143348, 0x34aa644e376e90c7782af91181931442ce54232e2be29c6866e255cd7c0ce048a76d7920d2d0ee56b892d8993fff1a1453d),
  (0, 0xfaf50c434d0be3874d3c01b33256cb0c1182d974fa9d84431c8aeda178750a64195784fddd3673ffdc2e8892e7b5eb3951bab8899a841651227e28948201463fcd15bbd3512722b331648c5b98d5b6e9b92aa6ef9cdb0473c7f0598619a8d113e, 18333, 0x11b57858201423b06458da38fac586ff895d037ad81c6c7bb16971cfd0824ccaf7c8535d7d716119fa6ab08f630437f82c),
  (0x2218d571bc36ded17d35eaad75e75924a669386a10e52dbe0135435606ae7b42f2ce65f4bed1dba0076fb51499d2c3b994aae276bbe27333bb308d52959c345e19e7ceb2c3949282115510dfe303a11d92374aa265a8e4cfba7c23e48793f2, 0x2936e91ccb01b2e65e78654ac2da1ccf69ef23435b10a3652cb72b1c3d80a50433ff3a8174801228bedf572081a6499e4e3c070188704ad42fe2c2f10469bcb1bbc1ca6d0ebd8d6578306fa4a54a7b72de4f745466bb31931839dfbd096ef8, 0x23b9dfd4, 0x1b74a18e644080c684afb231e41ee45caf23d728ef730aa9bedcee3b8caa3e38dbc0fe81bd32a5d8a14d99fb36d74a31),
  (0, 0x277f4124395765ff12d2c1545dd841227724a50bb5cbc6ade1b1859e4d3741656dafb3c3d00cead0204a0ac9e93d4e42854f758d3095e3338d689a7086a73d22ecf34cf7ef84c2606f3c5c088d474eaae50adf70a0a1736d1ad49b, 0x10caf889, 0x5488b1ff473c0ced16933c14293253fc043b600754b48e886901506409785cd32b4b16cfc0413122e9661d2b940e)] _ (by decide +kernel)
    have b3 : Nat.Prime 0xc10a2863e56015ed35e09da28df5c674bc94503ce61e407e1d9ea82cc50a4f3b8e0fadad6931a12ffa5967418989d9491b198dd8e39e3a66be0165d016cf745fa2c8cfb6f5ca1c5eea5664952beaec6ce5cceb95ef516ec97083b73fc000dd2c52da7d5c206341727d0776a263 := Ecpp.seg_prime b4
      [(0, 0x8fba9440cbf36def6556b3740515c5300d38fa4d004a49f28c2ab089b6e75d3ac41f45bc037e2eaa57dbe6970b290a2769c4cb36d5378ab0af939887de147991e0b2d11971e3773e2cd41ab49a626a072e769f1801c7c3111441131ab566e670ce1953ffeb563482de027a3239, 9, 0x1be859ad19a62b496e28b345a49033bd9cdc50adc7a6059607f5f41997d27ea6b220349a45949115b0db7956c91053802387de3ae67cb4),
  (0x130668518a2f0c66bd3ab022e96134d49385dc350f5870ab2be901131117173b76a64d90cec44b67de6f55bcaab0d6e77d8c6dce1d497b9967b95cd65934489f180ee1a733ae656c892f77bf4c93bc007e8de70266dee9d27a1b7c4c115ec427219c6c0392067b6bfa2947644d, 0x5de8b8e04e6fc97c5861decfb555f92bb6a5db5089df70572f014057e041b254cb1721c3b9c997de0bcde1331876f077480d00cf2c7f79997a59d73a4e6998b340a7faaca132da13c40d5ce6de04b60135ee6ff015f9afbbae0d4b6908560113f752b888655ccfd1344919b6e, 0x274f69, 0x184d631f9fe64e1fffe9fe5afe79527d322784738778e815b5397436d638bfbc7359ef514feb730c2af18c48060033d43db8278df17762),
  (0x3a1d3cbf5ac57423c478a9f77fda51e35f2122bb2d1dcc2c146306085e4be4facd9d5cad0ce6cb9b6373c3069f8dd7a6e206b627adb6cbc8efece4eaef4002b88167b5c64bfec06e02922f2ac3bdca137dac0ed8098a07036464a8f37ca501d730adbf5663b487c49fa0, 0xce29ebc8c15e736f9d440696f8810d3e0a0aa74104dc2cc13cc51f5ce163a7cd05806e95bdac5543a39c10d57cb525707331d572ab812b15bb91addd1470ce33a0cdcbcf3275381b30c4d705cf2f3cc78ad27c9a9935831a7b9b582642af66b14fca29d1f17b92a3872, 16, 0x174c2cf1dde5ca6e3d457bc66f7cd76d782f4bfcd84691ddbe56a29802d0b32189821cd5d442ef6778a07436d29f96ff4533e6fdeb7),
  (0x894b2ed738b200196b6689517a2ae33479121e5e3c6f02835e348542845e8c2dfac3850e455ed880c0d12043c83514ef143113de63c679a575f5505c18cce8a59eb9097b542bea034ea9ec9c91751aca5422a1814ca8b0595622d3305681b2980986ccc2671e36e39aa, 0x283e1501cba46f875603b6ae34729e24f579f1ca4aad37294ae4dca2c0304344696d7b017f88e449f99fb87fa7c58d95ad44b0714f760c878120a6de98db14bd20cb3edc502074ac6cb109110b7d94d6b26ae5d6889a545668f213a75bc9a31846da892795f12271368, 122, 0x236f9625dd62966052bd3f84fa9883c4900d98f28e52264726d0898db7383b9a83f26fe4e43f32259daa15c3c014070a448018ccbd),
  (0x11facc4632e7d53e3d04e23918250ad039af048c0db0e7c093094092beec347b2d4389adcd9245e339110be542f30bdac4ead88acfb1f00644384d8b291ec6c5b2e9524384fd2b8d61313f2a2414c59bfa014015a8f54f9651eceac82ae3f41d4359579cc86b950626, 0x3b2c0410e198f264194c5e4e97d9055e2556a9aea1d7b3d49f6a1b156c690794d2621f413fe40000ad36be7a3f7f6daf78f75631d91eca09872a0ac740174ab84bddb133f494948d61bd7ad761a4334cc3c8e3f9645c956f8cfda83e190fc4f63873655a19fd719a8, 730525, 0x179f3d1852df84520baeee1532143d514d2ea807f55e90b2cca173eba6e6d4ad74e02076e8eebd03864751b3cff9986034acff4176)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x9ea5e9f537c769a04d1a17911f9a5c2622df0f2ae56feb271df54495dda993af4e7830c586077b02c4f22b16b82c582e98d227165e0d613583b4ec329a72f1e11044a8690ee0cc4dccf178e8a52c796063fc47123fb7c449e7ebd4909f7c2dc87881f847a6d62073a974cfebf55aa143602e1e9b95b98aa9798f5b := Ecpp.seg_prime b3
      [(0x39523636af85c14c37a729fc8367abe6e2e82077f33a524584ef38eadbba44df5aa4e7e8d245daf756cbd9318df266b232e4eecbe3fb78454fec118ce84e7d25667be6423d6f32a67ec487e5394dc705b6f20cdfb1738e473b4a953f94090d9481cbc5e311f80844c4130e1fc33341cedde8b5594fb8196195192d, 0x668453141aa097607453b08036dbe3ccca0b1157dcf3d64708dc724a2475767d6400c9e55a2dc0cff1252289b7167f470ad53aabf84c5df7e1b10f095ddfb6f04569b8d06a813c9225ddf2f8fda2202d8907a3095fc2b0f29e965173bb6aac4b4a0c0e7e4b8d2b9fff5f90f98c3cb6417cd1dcd9ddfe62c387136f, 0xe4a1f4d7b218c, 0x2e4953fb6f55b3e8c5b142949c5f5fde55a4126ced1578a7d281cd180a4b4f0ca5732eb0c645059a05fbbaf3ebb871c8a47ca760537809db8b82c9acd7e1),
  (0x70f5bea2e9e80d7d833c19cfbdc791b5bdb0b5658fa4f2606e6b8355120885e3cc45855ecfeeb08170b658219efe418183830da4ba0f6db8a95222d2ab1b1e9027d4c0f13acc0404318fee4b34f5a5d2c5db16176a2fa8c1e392af0563dd7de062b039478516401e027768ae5ed3c2863e0e74f1a, 0x30fa22430da26d5857c53d685c4c09c4676fc4cd2bf30c85f3aba855c5caf220424697f1b176779c6535d4390899b11f34a06aad659a71608bf6247cc08370e4bebcdd894a2d8e74bef229a0795a2f9009afb371d5dea365254146be45f4c4f006a3f7b5470ee828436035d3fe87ec5ff4b5161f3, 76, 0x8fc5288e53d07126ec81cc471bea959afe901a9bf33868fc886ef77e2d0f38dc5e24873e13df434e1c8865c3675ec5e6a262198f8fb5883a196af),
  (0, 0x9f1873b6578b84290a2a8050a953e9408703b093c4306a173bd7c3757a3bac6923a73de2196ed6c33eeafff5c0096aae3fbce434cfbcc8608857b031781dc4fa2388d0cb292a6b0914481f6a9f8a0d427735722c1c007d148fef6000bb620d6d51fd855e0002ed8a6c3561baef7b366f4fe8759, 0xa240b285d9, 0x10ca5de47c87f727ba261ae7d48dead84b677aeb9303b374d9429f8f25eb5265bd7cbcdb2126b9f661f6ea79564487ed09d7506426abb0b53d092),
  (0x14fc95f209a9f7157ebfd960d12c4c2cca7b8defa08ea639c42b28713c131c229607bf0b7bca22dba844dd789a8976e523abcede9b5e3923c1c4515eaff614c61ded6e3d283dce447a5b9b77b6946082d355c3a09935119b026af6800975fc67745ab0d88e6d3ada47fc66a8c870bd, 0x2b39b02b6474f2a97a9a4a9a2959906f9f133451eb7d1681aab5bfbb4da06c9e6a28e2aedb6a77ed42db0d2499923fe8d5109f08d97cf9dc6a478ead576c71efc4ba324fada382a832bf131e09a7aee8893c046d0cfd18373eea7db282123d16efc398bb440835acd8d3f33d451900, 20032, 0x940c57a1a9131a6ee990fe0ab0175235c96e5bb8b89285096111b47998552b257d0bf269545585f85d2c17c3e56d440f9efa3001aee008f)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xa67172922748aed83241070a2b464a07f4a96d069d63449e89a57643a052723a4cd9ca0dcb495e3fedc9661f57bf500471281490a44c5d7584c5be2765b669a504e6ead8a690e36e6e3c65b4047bc0afe85a9dd5f8435cf5056488ae15f7a270ede0353e7b9e73ae873f5daf69267e3c6037573988318d5324987ae5b22db00752fb := Ecpp.seg_prime b2
      [(0, 0x37845e558efc70b8f1b087ab86db6ee72d6f1565c20137c21841aeae91d3cda50a3c58a98d2af8a67830226797410bfef65c6947e9e4b45ae8e63cd1be20475cd7c19050638a7cc8351b1bc2c966ade68a9b7a7209baffc4b43b027ba417b13bcd76fd7a6dfaed0388b419268248b53b0942b6cb034784d6f46fda0f5e4eb2e914d2, 3, 0x293251b66ef0a2bcbed7d3fafc17f04fadc234e63258a50c982342a83b5739ab692c543520551d0bbfd6012bf60de1832b91fc8a45366355c3a3f5318d3110e58e6),
  (0x2b3c1f8d9bd95632f2bf7bb40d7ed3190cd9e3b803a162fbaa067035e377f69f9e539b82008d1407d4e62f8ddeb6e9256a56072c4fa996ccd424e352af704ac34a64257ec63a15dc86debd9d9d2ba35d696bba704a5993c09660db03bf8e5ccbc2c3608227bcf1bc720ebc9ece6e217a0e4a5008e226b3abcf6d841183ac0784415b, 0x2bd48e1b2f0b51fb4fc8890a4db48c02014a403aa7d103451c1aeb5a42d2f75cadedbb282a9a2f89a21306a183808a01ee88c89bdaa550219206918ef6a2180f6f052681c11fc8cc21e5e93ae8de29ca51a1ef2ff416c389d933f848642a73ecfdc4b3a8cef03d7e8a3de24578a5b738030d94b352242fcfe1a62cbf5bd14cc26eff, 34917, 0x57eecee01838fa91ba3cb2421861eb32141ec20f6e46669501590c236f9cdfc40f8ea9f63868d4d2c4c849c6c914d411bdc81f2de049a73663a6a77d35cd0e77be),
  (0x29e2ad4ecbc8a0a633bcef389145adf9933e483942496af9ed1033f432deca3c0e2a7020fe689d223918e6cb72063c3a96cfb1fbedbef390165270acf9cb06988402d93938831db4ee9d48e4a4115f1e53fce1ed7baf2605442829cd6d78966bf5e4bdb7dcbe3593baf8fa0b0ea7fd15208809646526c0d82b148536302c0e6c, 0xdfc0e9f510ebfbdff962aee9a450c7ffe3eb3146dad6944d682f6f63cd0f93fae4900d4ab923851ebb1ab557dd3aae0ac7a263991d2a4f4ca565c7c763dbef77ec3cfb0f2a51aa2572d298e5fad20ce126b02d3c4c38ee620718442df20cae4b11963bf9e8c4c7a19a0a386a0af42bbfc08871317ad14831373aa1d324a021a, 29890, 0x1eb0203eba1fe04c856e0e90f8f3dc5d8a063050fbf8d43d9a378d26713bbb5589e5f710cba6f99e069cbaeeffaac4787ce2062a93a1c38ee6c5c365898a5a79d),
  (0xa2e4fb11912a8cd0f704d7c3e2092c234ed5a794819b54db18ea24c3b4029861edb6afb4ac5c13920ec41662f4df5680971bb9dfd1b99102af4ce6de200024d9c49b61b2b8f0178640837aafee294a374983fc7688d8da03b2dd406369fa4f366478da3ae00b4e2d839ba1d3abb83101ae6f4a362dc86010396fe13893a2, 0xa93d8f90777ee884a93bf7916baa205e443be64fcf111b1cfc935509fff38ebe7c059bacc20c60ed89fb3185e99831e3341c2f3de930e07cd3b656b3324c02a6b4b1d26db2e2cea05ce263586ff00c4081d5c7de66ac25ed14b1e8a21d5cfdff9516e2f4d0682405b62ba34a03a75b725840362446097344dfe41cbd3327, 0x1706c4d, 0x2363c7f1d3e9b38276e2c762bf43ff40d2abe74d1b6a4f3c996a9f8a2bb98a69b9a3a49314fad4af629870152b6b1b24ccc23508fa3bc439b7b49badcdc9106)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xabf15fc44dda83dc5688ea5d40290778ac00fac3f3965e2faa1c0f8a96929142a2de4ceeaad02e24be784dfc1b7a63035ecadcc699b522830c6e1bfe65345065f92f73f4d05fa5685ff34429b25f4d995e5637b52143c436fed6b5437392260595fe61b26d462986dc75a463e4faa95800311f66e482d2c4efc780e4b3a4a9ede3cd003215f9cf63128d66b3c9d := Ecpp.seg_prime b1
      [(0x6ec89f8d5f6a2c90c6e2afacef8a3c64a0e9a100733d6dc3e623c87ef02dd1c99e90a99717c50b1d55e5c2341d4bd3e85c2502076bb24c7e88292390cce000ba5040f904439a7bd1d47a57a1263e38072f01214f583db4af31466aeb2ca15ebcccfff94adcb3032f3ff518b0e676f22211b9f1a17b7e816acdb0ab5a06b0e2cdd1badb5544e3d9f31258f84232a, 0x875dec6eda989f5f2896c50e2f03bc316407404e853a66cf02c6c52683b6e56b63f656039884f64d93083fbaabeaca254380393c98e1815b1a85305adf153a0cc5f6cf50755eb87d757d04a7ae4ca755db11e2a8f44112a9f448841cb9714c730bfc958ed803557eb6d5a2e4c4822a916d3d4e6a5cc0ad1e848d7d7e4062d945eb074853e5fa1e0bfef25ea6964, 0x5d2abc2, 0x22eabb51a1cf30a3acf2a0a1d6b5ced34d5bd6252b157358cfa9f3d8f834550e3b1b3c35f1873a07175860398848abf2cd03eb7d5df06f3a2a76364d0c72065bfe09f25a9e8a35),
  (0x6ac582527363e6517d888256bf70aa61ea0505e02832910be43c5c64aaed45c1b36f8fa3b1f41ddedb94503d6b2416c06f75b64b1e2e9ca3e357a542c24786c244e40040c8fe4d4ccb90179c57ec083ab3add8859ae90f5a5a9cc2d317e7eb1067a8f195fda69a84417213b22f8915733aa18b7a84068133277f2d307b875c1602a9879daa477db24a5d, 0x8c7eb1afcfea5c5113e8aa3decae73e22cf000308120b5f325586f4eaca06f501d323f058f5cf5764e632a5daf177abdd2cd1a36ffa06b8a7e161c066dca0a6d01115803f01d3bd3ca2b5dabfc5fc1725b4ae485fa9bc70be388483efc0c6412cee533aa7132f38afcb9a5f233606d34b06f3babd6d00e580a9f23437dfbd7e3829f3efec5462e41b7db, 0x54ec2ef0, 0x15577b4fe4781f059ec294c748991d3b656bcf15da7aee80132757bafcd77131a4e5897b1cf5f88179119d8aabdc02fb0c10635d59d5925b4b3595c8f75533cbb2a19254b47),
  (0x4748a88c98eb037378578a3f857efd7d39791b805f3db2b3dda7283dabff67ecc755ce719b660134dfe1a53cecae65eb54aff623d580b06110983fc4b342172c0ab5ba59d88c861bd3447ef535dddff90e39f44fc0562173b315bc4675361dabfc7ed1a95a1d3af8b42aaf9978879c7b190a571be57602c44bf486b9e3057bfcc65e203ab6553, 0x342eb42aa6c24475614a8ac2348219220acb09817d8139f1a2187571e57d6d9023f4d5617c0391cd911ab6014c47bfe9e937ce3556df28e049ec2edc4203d918da6ea366a7d0fa83ce402bc86ed01fc05bd253ddb20376cac5ecbd51bc7bff6f71c6203eb163258a23a839b1c1d4bceac980422d234d330fc1ac053bd4c1aee2a7a22a2ba67b0, 21660, 0x4872d3b011a59824b82020f6e68073ed8175df1a69112baafa78221ad96894e66c8c9c3495f8c8d66677ba7e867ba995faefcc164eb95537caeaf9c7e94a0b55fadce09),
  (0, 0x6989ac95e5203da149cc9da4d4baca51464b43cd59440eec45c436b9f067cad1276c52894f2a04a94bcef66f14168fc0cfc01e0af8ccbe3dfcb9cd3751fa1c9cff66537a782a6753fdd4fe7ef96f525be44201ee044387da066a89d75f2bbe3b62989bcfdcb2738eb40758b8acf42cb94482c05558f47cc39cbf6a3ee450a45d59b51e7a, 0x19e3e1, 0x9931b7d5a491dd7f8ff9d18dfadfe97ad347b12cf7b09b934082cf2639e05b048e8cc000262c9749a558188c3c3cfca25851084d560db18a7995390331353c65e05c2)] _ (by decide +kernel)
    exact row_ok 253 125 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x20583f22946f56c1d97e4457f3578500dfe36c03551bb277cc050cc7f0e94db620e73701 := Ecpp.chain_prime
      [(0x19bf568c6a7655daab7078c913bce2fda42de1cfc2c808bc6b89e6eb7d74f31bd4d1cb43, 0x1add8cd28feb05126d59485481f6a0fc649b0fe36468b3ac3088ee4dc67e90a23f9456c8, 0x2f96e4, 0x105104cc25779e17903e5ce1893e4677bae33),
  (0, 0x7e11f4b23d379ef071693470f089aa25ae74c0f8a493a7bfd0be5e70b70b1271f3, 217776, 0xd2dec3de12e3bfe32ebba34eb2f3f5a1b),
  (0, 0x1f2a4c516fbf3c40b75589c4a47b7d0ce116c7dd5e8e8e354baf9e7f7d265a, 0x2a353545, 0x73583179bd4e3e00dbdec7095096988),
  (0, 0x51f5d58cd01c11439f8f52e348f4896207f133621ad7c18f4d03fe, 0x4a728087, 0x3a7796a144ea8e0ff26f3d634976),
  (0x1fb3c4fb431f9ddb11019ae8412e85053989d8d7e7d201f, 0x12cc96137123a5cd686113f89dce159d696b21e262b11e8, 0x3332ab, 0xb1a432e7d88da95d9510cdce),
  (0x7ff88c1b35fd28733d671413f248528891c52e0f5, 0x366310a7ea8920b2be0e1c92b1f474aaad84973a1, 0xebdaf4, 0x18cb928118e150880816ed),
  (0x13c6f1921a721d7f946aad8be3a5037b8bd9, 0x1263891c918a411398853228ea97f5ba7f0, 0x1e7288, 0x66c7c378f3ad6befc5),
  (0, 0x4af8715e373ad74e4d49d7384a2d53, 3952, 0x1f9630663d914ceb),
  (0, 0x1ef80e0d7118a0947d1b1629acd, 0x6d8ab2cc94, 0x529f0a588a3d5d),
  (0x1023af28b8d4988a84, 0x9b33e22d07c33699f, 0x361cc524, 0x13c0fbdb9f),
  (0x649fe0a471, 0x1b353b6114, 95796, 0x33c68d),
  (103157, 0x2b33aa, 519, 8040),
  (7090, 6815, 43, 296)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1243dc25537c08c8d5e21f95d51004228b0f42be33bbbddfa2fd3f0b49959a8c4fcc6f09f98b38e87f1f8078145afb844b9c10fc3349c72313f9cf63128d66b3c9d := Ecpp.seg_prime b1
      [(0, 0xb6f87b5f135a8354f1456f32a12a08ffeabbf6291a8d34ad03b30080930a6430402746ac654c860ff1babb12fd33135ee7c3e7c8b2b7f7afa1c9367ff3ab59f463, 0x2226a8ceafdb4ab, 0x587ec5850195086429606f56cf274f5eaea83057b718c4b9dcc0a18643b798389e),
  (0, 0x3c706c970370fa6158a088f9e58d906ef7a6412fcbc348c7d1cc1dbc98c2488f07664d59681d484c0876dd485f433a2055953adf8b51c185a260, 0x4bc44fd, 0xe17479d415d38e0c11c11dcdd7d48af0ea281be0c83ae30c94683ab8b2),
  (0x16dff78035b35235faca3e603ca36e4d78510c7780afe308bcadd74a92a5142ab701e3ef57a7dcde12166a165e71c717f6d7c1d2d5ac7d, 0xe015216f1488c7175218564818712b5d5abd5bc3f4b0043c16627cdbe3464d6830288bc6b705cc6ef57eee5358b214db585277d967b8a, 4383, 0x577d80dc48aa3419cdefe6af159cd06a0ddd6245ecdbe218331a32a),
  (0x1ad64817831e28029fa90c5740ea638d1846e5e2ce7ef19b2e0f938c53dff632fe321b9051d1e6ebf5abbdb94da36dfb320619b5ac4, 0x19fe5fd6beb12e50b7234b739289b75b6e45fb19cbc38abe43c7b08ae3b40155507ff200e6723d8ebbf7066101c8f95755f9f21aeed, 4, 0x5e562aacfee30369d17d53c219eb137bd52f9f00b0902931311c7d),
  (0, 0x4853bab776dd230f98c4f2cd8e20a8b64f3bc6043c9467ae6abee3571f00da0cf9c5b6d7e79180b9f310d2d47405bd66d9fd51f6fb, 0x4dc2d7c, 0x2d803711e18ee1aee3fb9b1361ce76aa9871f3225198f6c3a66c07),
  (0x56d09166d2180035d68e8b1c24b87386fcc347e3d14197f3d05a29266f6e96762270d16fc8eca2930f0c52e090fe7245cb2, 0x437b83827bd785025921a46edd05b5efe9929152b5f89b75b63f59612058c79c72044ee3e06d18aa2ee5589730b220c2c9a, 0x7a37c2c27aa, 0x962887c5085e43f23bb8c686c06f88203330901fcd612217dd),
  (0, 0xe2cfd285f7d2054623c3b65ada534833ac55cce8e232768db69785f7a038ea2d43379f64371bce7a6004379d, 979083, 0x59cd816f8eb3a64becc0dd7b13861513353c105b6c5f6),
  (0x2e7b36d295f41aa5fc8a2aedff7f91bdd113948493fbee809c80765497c550731a34049250fc1eee22e6, 0x2e699beb87ecc42cfa05a1e0e59604d4454e0c856b1d5c0d1c3eee7b0201df210d916e903f3d310f3ae3, 0x7b27fd34a, 0x1d31146a887c0f11d0aca485824c876737a23e92073),
  (0x5a4578c08bcde944ac8d86667619452b962db81b927626df2baefdd2e1ea8d9dd65160b91c8, 0x18afe6c2e999c17347d17627aed73999f9a0a7eec143a1a911dc77832ce868ca94e751358ba, 13132, 0x7a25f70ce44267392cfccef3d4884bd76c81df)] _ (by decide +kernel)
    exact row_ok 69 125 b0 (by decide +kernel)
  · exact absurd (by decide) h3
  · have b0 : Nat.Prime 0x177b0dbda1a8d8627905262b145ee315a62c0198ff191827b44f0c73c89c1f1a7411dd2a0654b091 := Ecpp.chain_prime
      [(0x13b1b673e180be09b8f30393a0d6b5dd4198d3c748bffbd0c09ce84cb150f81ec60667c017c0fdbc, 0xe7dc3ed1779a14e4632b73ead6fa937282c177e79be5af2194caffc27d553775202f7bb94ac5e5c, 0x264fe7c90, 0x88db9ec17feec0f6ef947c7f9aac133f55168ddf),
  (0x2cc40790e6b6bb773a142d26d6cdbb97d9272f837ac72217870404c31b0c7831bc2bd16, 0x1e74752ded91c20db71aa1085f1b55dce9189c4c8673dc7f9087618da50f491b765398b, 117148, 0x64e8916cb75d732a6fe012c1a9431a2c8d85),
  (0x343d13079027531d0107471cb70cf30baa40e58d6f68b829bb016950eb7d4982e0, 0x458e6865ce2a916ddc10cd34d1b00166a4677ed72930c272ae2de33b18402a589dc, 0xa9db9381c9fef4c, 0xa9df08c66e8e23089b8c2f00e2106caab9),
  (0x3f368552de7e3275c735cd0ec7798d880bf713dc3331c8a37355, 0x4e916c3a40601671911018f53070206c1e0635b7107d0613bb82, 80502, 0x3331630d2f993cea3e61d9c812b),
  (0x5fbfe6e9a35b8cfc05d98a2698e14ec6b2636860933ca47d, 0x3b961f6f05752f1cac1e18efd855d8c2e6f128fba37f0e6a, 0x7f5a3801c104, 0x2319949472418887c671b1503),
  (0, 0xab45201878ff7c803382072452ed79a47204, 0x25336640f4, 0x1a776548fca58f54f3b),
  (0, 0x20b1edb6bde87c84b64501bb6d9, 0x39aa89, 0xbf295fc0b97992),
  (0, 0x361d88162a29ca110c0bf, 0xa84adbf1, 0x138016698390),
  (0x186c2a58923db6, 0xc175915f0a122, 0x25a1dba, 0xe658eb7),
  (0x36cc41b, 0x7cf496f, 6425, 56788),
  (28063, 7718, 80, 645)] _ (by decide +kernel)
    exact row_ok 7 126 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x39b6b5da6b1c9c436fd0f7750ade6e8737acec4973d050ff05966d1860b8c796e03054319cfbc2a96bb2d0e5ecf0716797 := Ecpp.chain_prime
      [(0x129bfc8905125640260c61cddfb65c707ccae4bdf9990d01ffa4893572f8d4e48395a0a4ff7e4a9a67392297d63876d916, 0xeee0410d71e5614382a1bfe70f6008ebb6f4f8d3674a350f3ad1bdccdf545fd3298efea281c6d18f5c982bbbdb50b0705, 0x53d486f4e4, 0x89aa8f3ae55440c2b8ab30e1818cc41953e4490209c39f375),
  (0x2d6bf7b1f61830b8e9462978e9f3de3468fc344dfaa40cdb7da7a057a778c87d42234eafe6fcfca86031fd47, 0x76897709d58748cfabc054b8f426101620cab51a7edbf587f554b656e8ea010be006ecd144c3d4429ca5024, 39, 0x3a8d2e1c3acff13319a5a1b3d5190a14a604b79d53192),
  (0x38311dd385f9fcdb19113f8e2e53a6db0a7ef24d37ac240fdf1c10c5b242f3a098de50b0113a9221f237a50, 0x17126d173a1af79140ce36632b71fcd0de05a942297d66265119f7d42ed202aadddd274d30d1ff689bf2976, 0x593ff14395ba53, 0x7280b9ec4a063996459c2e790e91a10db2307b5bc80e),
  (0x2c43152b13252529673393bbacde4b6ff09863ea93c84b98431f39ec66cd728c4853cb1bb, 0xbb25b66fd6c877fd394d3d5b1061d1644e792087ddff8e7556ddf30109078e983a715a8e3, 0x2855c8, 0xeace4ba2e5c0fe7a9dc7b58d31ede66cf7f95),
  (0xc6b75e7c0e182c0441c04da48d869c491a99ff945388e1feac4f9546d040e0edded, 0x3ae534549b7ca005a21a2f21437ebef735ea100481747d4b10ac057999d5c407945c, 9, 0x12084b37baf8dadad460ffd0c33b96e181e),
  (0x883b7a415b7aeb582edb0509c877c51becb0efa25e1aae5af08b48c0d7d4302a7d, 0x7159f94b7828d0b3491942748b9a2925b850086fa782f93dc3aa25a89ffb5c2f130, 52, 0xdbfb3e06bd53c55cd642b201d5ff9ca21f),
  (0x28268ae54f9a33f4f2c2cca2a471c2fd801f4d8f8d3fc6cbd116c373388e563b3f, 0x2fa441c83ac5c5a47d523f7b6d9a724e6c017ec45701a32170e3bb5af9d48a650, 0x5da4012, 0x3144094571645b9c9130291d989d9360d),
  (0, 0x4cebacbd2a50b2c3e119a8927d1e6b6e357c4ad3ea03922abb8e3d705c3, 36, 0xb3834428278054a538ab3762b6f7d7),
  (0x231fd5c52aad55f688ef8c7c01ffea82d194bea691a912a851a8a16a42, 0x3318c01770fe8c6382c772c00ecff22195600e33d1228e654c68f5112d, 0x3904d656, 0x1e1e37334d35e57e2cfc7619789cb7),
  (0, 0x805021a4dcdf9394809e0d5dc9f8dbe9845e20626e73cfcb3b, 0x14173d3e77c8ffb0, 0xe00f3b946fe0d7dd6b6243f7f),
  (0, 0xbe8d5f162cf9be69aa358054269520120bb, 0x19a27d61, 0xefaa30a6f481554702),
  (0, 0x1df0dec149b0bb431934d4044b14, 0x582ed69bee38d3, 0xdf4e5ce0a141e8),
  (0xdc8e55f37e31a8, 0x58f0663223bcf8, 0x8f12bcd, 0x3ad8a24e),
  (0x58b2e23, 0x2269a5d0, 5410, 77407),
  (39704, 109484, 39, 506),
  (96, 207, 16, 47)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xcac87944a42c6fd3af434d99f8b9eb0d8e0fc5084e5f59d50320fd70ee5564b03d116a38f8f9e74dd06fbb550f5764a3ae0cb22cf9c7344a92020601876fa6de10cef5cc30182f11 := Ecpp.seg_prime b1
      [(0x3fb2030fa111d01215acfd690b5f6a220e0c71f06e9697118b4705a6b1e4de75b82775697dda988f25caa4941355d106de6e7cda31bbdb742e733baf565c087ba8eb6840a040aba2, 0xbf7b1ebd39000d9d3aca6545d2584c1fee17a38b88d4dd6c23e43a239b5e479a27e0e75492f72365e85a661fbe29f58b347aa2a928d21a39f53b1f064a239b7fb7c0eb8733ba4beb, 0x2816c72b, 0x34212f1f091ee03181fd068cdb7018ddf729cf5c805bb87f252463ac3267c3d136230c6b4),
  (0x2c65f1c5da6e1f872f9357a57bad393788797ef7c3578836ec85a1081320c2fbd690b2dfb46e4c1b64561c4c1a353560958fec05c43536ca061dbeaae0e31c401509abd9a, 0x19dce5a0a538623f3efbc1d6f5b287f86d845e7941ab4c2127fc7bfcd5f5e77052dfdc806643eaa8e0a211c8e56705dac78398fa56fdb26cecdc94b8626a8cb5c953156a6, 866, 0x60b515464f6924a1e97ff4ae5f3393174d86ac808ac91bd740d7073ab855256df2a8b),
  (0xf3c381e54d749543af0dc93131cc6c58461668ad53bbac8d3d59e9c3a0ffcc92d157004c7b0621500fae48b09f44ed4f349555a11a62b262561b7b851d7b2ddc7d7c6f, 0xdb0c0ec5881f06ad8f348b3f1d447141768535ab55f73ec19eb3f22d19d186a36a544a75449e427f4d2dc537744d7862ab153d321a70aabdd1dd9271ab870269053f0c, 0x724cb8d806e, 0x66bc584548f0816dd8aac45a2ac47254f4330eb77d9cf329fb1dde4224e1973a2ac9),
  (0x4005d13bda45289884e9a7c07819e37f75217224f6cb068a543274619e68da62239d564d67a6a457ecea3ed245a41eceb229f770c885092fb4270251bce, 0x1b94b679f58909e778ec42c2f9d008564a142f6b5fd2a8b7eeff957fd4ecd3740986e5ffa59f2c3e1f89c4570190b8294708a3a6f2e1e8ff9000c9f0f16f, 0x167d3d1837, 0x7525e3132b5797bf1d18c993fe70ff2d7bde577dbe95d48df627a358c1f662),
  (0x6f548b0989ff21a8b756c2dd01f12fd330fc357fd435ecf23d05a4f296b65dee7f3aed8bd98965db9cde9286baf3dabbe054147fced99f4ace, 0x25c0e54e59d00b9b18537b8851435a10ff3463b8280fffcc70b80d33287e2fc2cf9d40a124e6ddbd17e22a05f0fdfd220bd67dd0b4c3c77fffb, 0x108862, 0x1df2d165e7a2fdd1b047de490eecc9c3ea7908a110f3be0660d20f8d51),
  (0, 0x12ec3e7cb35828c9847ee50094801fa007feb6a513fc3c2b3709b388cc74dba95a73e6f52c09bf4361ed06a609a5c2d627af52bbcabd2f, 6096, 0x3f03069c5cbe61ca36c0c882a9094a502dac2a90281b1c1ec342fd7),
  (0x1743641dca537b3c93f92f0ce9f4dfc658582b92c7b0192749254782e64b77cf7f1963405cae4f2b0d1d03ec5c1442c67df455a9206, 0xc0518d580156074f472abb45e3018f21cd50c4bf4afb0d170c8979ef91ec974922174a9cab095c5caa4634134bb847251e822bbcba, 36, 0x5947218eee4cb238ba536db4344f3642c977df83d66c248661ce67),
  (0x24810e17ecbcf85715ddc1cecea84929d0d43f03c52e10c65254bc7de3d927cb04576864a5c8b16d8d1f502d3de3c88b51f9beddc, 0x611ac37f44ef3fececa97366747928a1a65d14214e8edab8f47e166e696e8c97c185fe828bf1d6ea95d412cc710e0e473ad748e81, 0x30df2af8, 0xbafc3c3745184e4c4d3d0c9eeb0b2166daec19e40dbbbce4e0cf3)] _ (by decide +kernel)
    exact row_ok 85 126 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x1a119c3dc0c8e97955296ed007edd45e39c30e30eef004a121b84862e9d45020aa48cf8adbdc65599e25f0138eb55 := Ecpp.chain_prime
      [(0x175e950f58f3cfe8a37f46752948a24bba60f379317936e59e3d54c7c50a659eba9a9b1f1d5979ec401e19f7c4d2f, 0xefacc75c97fcab5c6882f138e650f30993d372f65782e3e1e4df8516c148ee5d9e92a22f21a36945da8ede90ae72, 0x23846bef32cf, 0x17e9d19c3591542a748049303002b7ea78857e185f1937a),
  (0x2c4f64ab00f0ca5b3cc240b274d60dfb91bc140e843b99e6ba1a0a57ff293315a660ad088b6a7943e, 0x6a92041cc3c38cd08cb10b8f5f55e59b950cac38138e701f72e383386f8bee35d0241de001707d3a0, 284516, 0xe66ad67b39151b2532e16732e76e96d1c0cef0043),
  (0, 0x19e8a943c5da42d1a8d125e24fb1e4f496a1d4273a7912baa7a0dd2b6de834fea646b547d5b65, 9, 0x13b6d8c0ab699abd28e7466f32a0f69aae491ae),
  (0, 0x3f4d30f0b95d2ef90c1e31e91d44cee43014eeb55cf560563bfd701fbd4f3d8c33b47a37ff1, 211743, 0x20d417077254951029d01dc4bce0fe2b459d33a),
  (0, 0xae038e58281a15d90f0252d2aec9a12d3b62f609b4cb570be1392fdcaae83a0cf9e670e, 0x85abc99f93, 0x6e580164477bbc83e1600a0399ce51b6f39c),
  (0x70a544b8b40a776d9c22f4febf3b3f9d78d0d72f3268e3d2b9e8485ba076f, 0x177115101d98c94805e1ee8f6ceca3ed2a245b5959e39dd236d49daf702222, 0x444b6ea, 0x1d4b21bf722f3022d296b6ee9637d971),
  (0x895b37a7d397d8404da16283ed9db473d26378f26d167d483b405f2, 0x7230a6cadb63bcfd21c018a7818daa15690eaaa71c5eff5d38f114d, 0x7efcd4, 0xb3ef87ee004cba0a32cd6f8bc007),
  (0, 0x15414e26606061f7fe0cbe0e443f03f9ca280de4aa244a97b2, 316, 0xc9a7afa3e984107553bdf1bd9),
  (0xf330abbd06f6b0098ae55f16575684df16ead4d02ac3d5e, 0x7ffbe8d091131f6f01cb069e727cd569e494a2c7f0194cf, 0x487092, 0xa2ac3827350497624acbea11),
  (0x1407d69c5ab99a7683057e6b5d3abb296db1c18077, 0x2cefec6d178fe5fdd4c2879d28025f3e51d4b760af, 7496, 0x4d99f4086f233f6ac50b),
  (0x966e2699f44a3fbd978b91ab0699478d58da11, 0x1a711c366dcbe951e1acfd31290e76dc9d1e165, 0x644db177a4, 0x43c8e1a56623ab2e4ef3),
  (0, 0x29dc37ded7dcf507b628c25f7d8ae, 0x436493251, 0x4a66847b57298b0),
  (0, 0x11add8a7bdef539034afd, 0x167c7d840, 0x1c0bf7c76bf),
  (0x600cbe206150, 0xbefae02e7ede, 0x6de0a6, 0x3a8687),
  (0x12fbd8d, 0x10b70d3, 2036, 10933),
  (11695, 15958, 64, 425)] _ (by decide +kernel)
    exact row_ok 22 127 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x1b55c9a0f1789b8c4223f8bb8d5481e8755d42498d064eb6f451f3797c03d719beb129cd52f91f6faa63eb55 := Ecpp.chain_prime
      [(0xb61e6161c0cab9062c201ae303929f1f8f36298582c2ad3b96524acaafe82b7acb989eaf489e87641ea20cb, 0x74a751ef789c09b0af4ba554b80a399bdebf6c30b61443b20e8d5a6d81fc59935c592a0ff38d3ca5f3aa5cc, 0x10e6ac, 0x1a3857c484cf7adb1b1abe85e6d5415fdbc42f308bc07),
  (0xbb856293abb51d20cf3a2a890951c0b5ecd7f814bbddff2957f036412ebf778a909db94f515757e734, 0xf8eadce5af76f8891ad290881ea5d1de2c3bfabee49ae2adb25068be9af1df2470afa633e8fcc3d1c4, 0x69fcc19, 0x506e1936499782b9eebd6374e718a6f3f4b6de1d0c),
  (0x2653e4f76b71b24f16623f1c38b34c67103f19e34580a54a9a1b87791145094019c7c3c4d573, 0x1bed412a465e9610aed91007225d11b19854237630d84e2403ab6a6f5092d94ee4557175bb82, 0x241707d, 0x16b577ba6e1b9ddf25bfe48378f81f3f910a0ba),
  (0x52a5ea6ead882f1ebb79c26e86946784ad8e815f2fd7be52d0f4fb3469e03166c0cc2, 0x9b2b5f9bdc18258e57ea63d8722220df7c2c636f02e35569cfa1f3532a2b4171f104, 995, 0x17520b3ec6b236f1c8a3a7754d9e94d35490),
  (0, 0x3016ccc348a7a477d6c5e75ebd57a82f9463d3bf72b414c20b03ec390bc4b39a813, 0x7209fd, 0x2b01b3e5e7b9e44f2508aca3e7ffbed3b6),
  (0xd0694796e47eb7698beff5eb8d085469dd74a5d94b94e69597201111a81ea, 0x3b2cb50578c90637cdcf20b1d4dc5fcd6af05a8dcdff36fe8af7dcbbb7702, 0x1e45a2bcf86d4, 0x171dce5cc8c934eb2413819e54f34605),
  (0x6a8f64e48f638a5f54946715a797704a10624018e9666c96f, 0x7e5f8b0c688cdc1364eb8724553d949f9b33d02388d735958, 3, 0x5f6705f7b6e236310d4e62e12),
  (0x18e5cb80c590642a342b668682b51d7758f1adb9098ee0ffd, 0x2c9fe3cedfb6187f74a1d01eba92a3de1ace99010c7e69a93, 54, 0xd9787d45cdb42b9d10357f4f),
  (0, 0x2b6d3b4e689b6018fd2b1ab860a985e0df5aff4604c8123, 250027, 0xae3574a4e17731c3c329d6f8),
  (0, 0x16d3c2c471fc7f5afb724e1e256f0f5a83bf697cb99, 399, 0x28ea5e12e0a2d1f3c0a1c4),
  (0, 0x23349bee77dbffe559e348d7ad366f55619bcc030, 87877, 0x12768a33938e56923ad1a),
  (0, 0xf765d4bba80b7e23b9d7d305dec02ac89ebf, 873, 0x64e2b63ed41af7128c8),
  (0, 0x6fd20e95d60175129c770cebdb749c8fbb, 0x146922bb3, 0xa097e6458f634b9da),
  (0, 0x4087ca4fb384b40c539c1bece1, 0xfed09, 0xfa60f34638534),
  (0, 0x20219fc6daad7c9cc33b, 0x10349f47, 0x70f6a384906),
  (0x3265de0926014e, 0x10ee606a75f82c, 0x2c476ee, 0x28a0911d),
  (0x1227b771, 0x14056c25, 9640, 98917),
  (34296, 1997, 120, 45)] _ (by decide +kernel)
    exact row_ok 16 127 b0 (by decide +kernel)
  · have b3 : Nat.Prime 0x98e0f616c6c166fcd23b0d53b8bb1d37acb20e956e0e682dbb4c310ab0e62a3fab4f2b6c0e3f38b8a66cda1d0af := Ecpp.chain_prime
      [(0x4aeb72d6e459c6da1bfb1eae50582d3110e7d3dd50d2460b7cee60126a07ebda67a1e75ebf2bb4744c9ef60c624, 0x24184bf5dd7ea733a013f4b69f7b20f5380a116c1d567a0549c9fa1207b50f4e8a7981c76d68009b5ca720fa600, 0x15f262611, 0xe12a1e25b80a6d447074ead0733fee9de93b533a0999aa),
  (0x43bd093af4c85db15966f67a289cd30cb85a29f9ca4ff9ff17cc4e6b74fe9b630cb2dfbf39abc10da22, 0x661f4f86629de3cad45212330bcad351ac3c06cc0350909eb175929dc8b976d407fd0047446988eace8, 0xb0366e887c2, 0x980ef80d081f43b8f451bce3368800e2ddbf861245),
  (0x6e6c4baa19e433124a365515bdf84ee2c33ddf8e81a4e2bd3037e9118d223bd98a3073f7, 0x16548f921dab0562640f73230274787ebd5e512e9fb90707f4802af3bad7cf90d080a75, 0x12352204670e, 0x24353cd98ceb1a57973ea4e9dfec96055c0f7),
  (0x454832cc164ca1cf66df6486dcc5d23593fedb6167253a04fc987051a9092, 0x2a8f7b191a360f8976d09aa5f12e2c63de0437d88ddc43d8453d4506dd81e, 13472, 0x40cf1d7f3c2ea44bec597f354caddc7),
  (0x11f0b147f3dd80ddd9931ef18dbbc873f14e35f1cb0c76747871149581, 0xddb597750381fc7ddf1f22a27ab88ce82eefc7fcf625063cbe166dfed, 0x146c846dc2, 0x7a251c58c78590a1f00c68eb54411),
  (0x1ddf6f6a754a50969f7f180e0c29e4731357fdb7052c060f3, 0x21d9a18b563d831af17c2fb17337cb1298828e6569d6e20ec, 0xdf257f7bbcd1, 0x6784bd8b5ffbed1d0764ddc0a),
  (0x95d0633ea60ff1513b706cdefb7620a20e22, 0x9d761b88c92afd45706bf1c5a9f1e0df9957, 0x5fdaaa797a13, 0x51f2f266708b83ed2fc),
  (0x3c4d4affd26c1fe39cdf85217, 0x3c0b5b93362c373d99bcedb7e, 0x1270554a, 0xa7be0b75d1975),
  (0, 0x20b3331629b606d893, 0x2bc952d70, 0x110531015f),
  (0x186383515, 0x6288ee7ab, 75967, 498604),
  (710270, 774322, 532, 4093),
  (1369, 837, 14, 143)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x307bb321d0c730237616c998a5ae773460f03c5225676892c50fa28610355d5831134cab62c442a5306b125a8f7c1fb5f41aeb3ca03c13ce651ad7ad5d2636de22cc0360bdb9 := Ecpp.seg_prime b3
      [(0x21237c573fc42e84fc3f89e4bb0ecca5db0ef8fed81b5704f81d0c0f8c60f3b2be4bf010e6899064e21eb29982d1f3f275669b307236d8366a81a3798842552256ab6f4e6d3e, 0x1840651186aab9d08b36c12a21f0d003a96edac9c048d8edc318fb7cf641e517bc15613477c6d863942255a7a7dfaaab76d3bf5137d92f582c5deed334a4abe4fced281813c3, 359448, 0x3825422e2e29dd4861f39b71b5b0aa16677238f4e7768929b6e18281e85e85a693eccf),
  (0x77fca8b4a39a3040e25756c71e4705db2d465dd4a814f49803fb6daa57a0f99534fde6ce7f94f9099333f1aa7a3fe8097cb62c694c83dfd548d41058b4f67d16bfc19, 0x70abc79a1dd607162dd0a053c04007a691612ee99165a634f1f976dae0597f10029bb013d67249f4dd3bb9761cf0e78586f7fb3bf6ab078971533c1e188459b9b76672c, 0x2a927155, 0xbcc318c5ad8232b13c1adfa1c33e70d1c551af1514b7cf3ae7ce152653dc12a0e844),
  (0x30b77f3f1239d3cb0e50fd0a32c10d9f430e6925ee13be2fec7d3373e6036766688e0c8e7c97429ba1cb20548af01d934abc5061aee6474af785a4dc8058b04f, 0x237bb19ba79934fe76e4d6e70a8b5eb55cdde21b4090d4fbaae862e1e00ef9d51403865bf555d0bac93248c2b71c0f437b23c6a3dc615b1bc6963e530da4cb05, 0x15a89a2, 0x16b1ebf2ecc95da5d2ac97b898ce53ceffd0738f917f95f5968f991bfb35f783),
  (0x131ef951a88edbd9b4e3d1f4ec9317c9396a3c82fbfb74cbbc4ca5a656a7b0d0b4b977d14fdbae0f396bea42e770414f3cef0863aa04036ff884628f19, 0x11a306dab6c3d6b8854ad296a1bc542081877c8cb87730b3b6636083115516725c8a5fc7c63164050ac7554b14888f15599892fd0b70ba14ae06d787f0, 157446, 0x60754abbe33c8352146a78df7bc3309ea738aa350b6db550abc917917015f),
  (0x8c72ff1ac510e081969e9c304c2f470d527702c900e042df1077077456a3ed57adeba8cb083b52d24aa5e062fd70b4448cc4fa82324140d495aa0, 0x3ce954577f6d6bc267758054539f856474d0756990f023a7ceb6f829a9057e69de72264122dadfc17e6a3b7686141a2308b6afb60b9d129fe6c13, 0x12e50a9, 0xf190ea838fac5df80033e2285332d1a9a60c58c50f408088f88b0f370c0),
  (0x2b967f921407ddd0672ef5ea00257692aa66f4dff1c86a2d9d510243a6abda0d059800d124c012d4bc6ce2c45c14eb812e626422234ea77, 0xd83d81e30a1c33f8d4e9dae47e8396f8c294f2d91acc44e4360c5b5b17bef11635bb779ee67de59705caf87aab8bac0de56e85066c55171, 700, 0x9bcd3a482418f7eaf1e6a0a81240da879f4de4e6e87a2e4df58ab589),
  (0x33d064ecb1d3559e3b61740c46df78ff0a41f582dcf169c6f4f54fec2ea4a6a90550c6eb5a9a27f04fd68518c40ed24a9259e67305658, 0x612eaa936d2deb54d4aab27c287b173c6f3e99cfee5222df38208d2d44beeba67ff02dce1ba271c4d05c7cacb670cb1a13c67e210c43, 0xbd17103b, 0xbfd341806c2f3a015397b1977064f3c016194ea34001f252c5675ce),
  (0, 0xeed6f997d0209833bdacf3422fda6490d6f2b387d910234f796d71a41003279563f97237034aa4c09c7690d8914832401fa8, 0xb79bf8c1b3, 0xd392dfe64df197a3610654e4332d399be8eec09f55af3a2eccc)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x1d34e977e52ed277d3022852965919a088bf9e46122dd78cc78511f5bab23ef5028252458d630b68f690dd81e5588d5ff9229fa35c3476faf04b26c6b9e08a37af2fd1984e210a2546262d82640c62c3d203ba55 := Ecpp.seg_prime b2
      [(0x10c299d4d055ae8b9c79e420aa26e6ba170e0183fd61111feda16764bad8dabdf0b14ba46f17493bc12934f86fff1206c6e0535104ab5cd45df52f8e3195dd45114be06f820a52154e12c9c258e710c8371bd453, 0x154c903e1fd74552f91a0e525c28c6cd56df67a4b544e62ed213696398524d35d4144d3c05ebbdd5ac750134547960533eb62dd93b6358261de8429ecab6f91dc59b5dddfc55512e1306d73cd25b2f41401d254f, 0x150c1a0, 0xbdd225d748d6cca83b913a6f70e20543d8b48aba403a22eb88cac1e24fe46ae2734d2b665560cefc664b),
  (0xc31f514a05091e92cac61bf66b7627ec3889e29a9787f0c7d4d26191c09535e6c696ab0c3ddd86194b3c88d270224b4d57e830c5fcab81394bc11d4e75b94e6cf2266c78c6963f29ceba34cd149e2dbd8, 0x2753fe4dd9d0a2a0541bc1ba21808af2db4e6367c422334e6bf869e066f087b17318fda29322c250158195de8beb56c573135e4002d8aa83ffae6d4ff3c0cd2791e63cec32066c40f604158bfa82bc47b, 0x7a7b6590cd0, 0x695fdb60562cde98f43a50ffa5896748c5fc56bea1b0dd9a06db0843d4d7c46c9dee088ff98f517b7),
  (0x1e54e59a1419335ebdc8d9cc651160469ba60b065ff649f1b4aa26a27dcdcca291889602ab43aa4c91da1d2bb98ce0cceb5d2dac0a02265fceec3c93e8623551968f72b7f9d561334e144ce, 0x2006566fae1c2afc86e32ff99581e616779702d9cbdbe83962964e2d4a41fec87b4e543275a5f630f4816f3e889cf34c3127d6ef1c65361becf41faa6c0dc049f7c2d22b41a0e2ea5b20923, 32, 0x40d3cbd62c2d7fba5eef99cc0deebf119da4ead4efd055ba1e51f0e7e8e478807b2af0b8e6b3),
  (0xbb224df3d82280d57459b90ed99bfab04ab0a2d9af4cdf9153063b1dcd3516e7aede20aebb3bf38d973981704fdc902201c768df660b81af0fca856f74e153d5a9a7e79b58d7689753db7, 0x43d4974f0ed9bdbf6e2ead8ae1d2cb173b42d3509de8014bc87a84a5c9477693e9ca7f21e03812860c61b8963b8b5d7ec72edb199f3a5d03418ee5cafdfff6a1c6f0abdae531d714976cf, 0xb8caba, 0x9b044b3ba5dcbd2338f5de253f107034ec86934f428ee1b7bc01ea0ae7034fe4f24f5af856b),
  (0xb746a8bf576bbf7b5ec6b67b9a585c1c55463eb11341d5c9088587c0bc0443fa6c2eb6223115fdb7d3bf072b681f94e5799d88dfd9cc6d9affe4f7a1320802ddcb70c2894325035, 0xc77f13cae1172a5e9cff6de4d21618d969ad2196de90afbb0e3ecfe02fb2b74aececb2bb178ce60a138432300331da8da6f6b50566ed7ca6a6f10347de1c2bc728317b8928647ea, 2, 0x1ae9cfec135ac5139c98f7dbb6c0d0257f45a50f895a6ab5e6239c1ebf174e845aa030b1b),
  (0xaacddd0d5e3c007b627ece3910c2e46d7145ca6b29a4a5ce0ed0bddcf3c12ac09c76fa7e9b40957cb13de511dfbe07cb2a777b5f9ea27bce9b4cc059966624626c52464c68ccb72, 0xb424ee4631e59e0789df5d6237cd31ce5edc2c939785077731854cd2a70f2466f2021626e04e3a0534defba4ecf54c908bcad52d0fef99d9556c67e24f48392a7f5fdd5b2a0690d, 21725, 0xa0088b74c834b27b921621e063a23b7adcc687fd326c985ebba4e09e94c975e252df92f6)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x3c2c5349876b4df390a8a775800f4f52219c40821d70f0a6ad6f5f38d8f59a273fc809c7d84aa28624354df04d3eb148cea0ccc3e217b9f042765d8ab541771ea284abd9de90f8867fc32b179e6cbd84a2558b14983b3f0504e4256540accfcf078eb55 := Ecpp.seg_prime b1
      [(0x2bedb57833f498d4c41f5002db53fae703a6f3d706a91b728d227b818ef3a8d5bdec49e831ebcdea413791cf20e7de57044b5c3d12944a61eac33a5ccc41ee46a4c62cc989030545f27dd47911c72617032f0b6aed33506ec2b43782fc5748dbcf187c8, 0xdfe810fe8c3323938055768ab007779a11d490682abc04238daa786192619f85eccdfb306f1e04481d370f5abf392b25dc652f211d306653b94b9945b43ec3544569f2ab909cf081c7c9369b81b0efabd00e6512aeabeeb5040b7ca8cf130a5993474e, 73136, 0x564a46f375a40fa91ef117761f7a38648ed48fda1394dfa58af38f53f9a2594bb9450f5ac86ede27b08bd1895a45c185bcbb),
  (0x17d1c3092a6c6db3d99d73bc73805c951a349c0b65797919202ea8da36bee956b44bc7715cbea87d9805f8cda562fb6eca79ae0c34b85b6076cf3c658bbb5d3d59593b22be155856ed539d3213f79c8f54d6c9297cdb1437be006564efa40982fc8, 0x1e4baf7b835d75c7ba89c0c5498c7f5df8380f3d3f03eb9c9d2a5a75148e4482c4d267b37acb24b9ffc5aa373229136704fece3ae146ba0092759b9602d2181153160ac78154b8be786e66d37f13675610924cf044ae0d76637bb1370921d4e2429, 60002, 0x8a3005c17a9718182c4a8d82bb08393939b7f11da7972723f8b40641cdc690784431d3026fd6836d44bf199c59e624fcb),
  (0xcae39e35bbd4191a8f27f42a2d4e356e4d32523d04ea2ca714db51621d70deda2a7e9e7f61ac7febdc1e6727ad066373126673f61af9a46defecd4319f898bd0660360e1319e66fd143a1be8734c554d7c09343eeeac82d76b6482b7709bd3, 0x3691c50723e59dc3a4d15ba91596a0151f3a36734d86d58fda427445a5630f956fc10f3f5b249698a199587f670e4b540d0626ff55f2d916cfad49e9778f6ad0f52d44e7fc9243b2885ed6adbc720a32af291200423a82fafddece5ae536a3, 0x173df182b, 0x649769de89f3e6fc73adb90188ed79484abc501f339f420c03010ca250df6183fc1e9f0e789d916299571b871b6c4e24),
  (0x11ab81785b8a06a5e8a4e4e5bc78c1cbd003700a103bf45e3509495b790ebf6e1122a68a4fccbcdc41c66322929ad6f71b709d3c8b9c26b7d072d61b6b5180401f5957d048d9943ae29f79b1c69f4b1e05644a98be3f3e4678add6e, 0x74f58822cb8eb63bffcdbccc20b5a85b40a7b067c72462e5af747942274ee87b9ba19de6e146267c8010c5a51d6c52e7805c7e790e9b34bf377e30bd023153904345de1e7a82038abce1777d0349ea4eba8127d9e21af9c6c8b9e4, 0x1ff14ee97e489a, 0x37019b044a837a83e477983cc338783278f0e567662404d6a7329585411da5acd081295f22ca6556ba9e514c87d9),
  (0x777bd1cb067fcab4a7b58776ce65a6e72a15fb2b1d9e61407cdc9b3da0b3bb0de216039d7046ce3437d09a56816b2e9ebeba4962c61e883fd65e3f475dc685a9e0c4f65405f184d752a51276294a18d61cc4b8fb0, 0x5bc90cbf3e1aa6631ff50e07355c1fa1ab32d99bd5101819c08224ecf7a0cdeca9248faf7a16c208a2ffdc00c3d5ae48f19e1b44f5d1fdc8ec19a11392bfed4d3ba4ae207a6641c89fdff3c5a9328c919be3284b3, 178, 0x10a76dde2ac8e75762c7bdc88d1b0744dbd4f17fd7e3a3120da79a4cdf229700a9f279a1af60e2255df535)] _ (by decide +kernel)
    exact row_ok 150 127 b0 (by decide +kernel)
  · have b11 : Nat.Prime 0x6d3bd920e274e4fba836b96a6ba889eacd8265e38eaf46482f8661030cfd33be5fbe97e1f016badf2430da68e8a71a84af := Ecpp.chain_prime
      [(0x5ddbed84cf728c835806792b24072b2035a2ab40b401b4698d3e061695c55e65578a2043361a25240f05b21be32afa995c, 0x261be3b23e463e5c07aaa05ec2721f18215cc9ac54a75a6536bdf42a231e598c15d780948ba047fad4b2ab21f6c19735a3, 0x19862c57afa, 0x28fa4a949ae1a08196511deac7df3d9f7f1917913e145f648f),
  (0x40b9b5c3c5914a7e9ef47a47de3cf26ae8c5bf84d9e3dbd5f2193e8c3f6f2a74b05e0d9579f9ad268e96537c, 0x19668460867516eb71111d2be573ac5d5c0e1f3cb3a88eebab94e501069e3b2ce4d1750a597b1f7ad3738e8b, 0x3d020420a3f31, 0xfdff9c1ceb014317651ff8378f4c658880fddc4f0eb0),
  (0xfcc4cbc1178d489f2ca72b92f6e8a880fd8841854c5111f4d8391dd86fb0eabf268a772d1a, 0xfa040ba63b44a046cb09a8cd20e77bcb6a1dca4f41d787001a1c9b3ba3595be1d1f6bad261f, 7912, 0x13bafd8401b7062c87decb547b3258df9a0ff9d),
  (0x4e23eead4682944b40c31979aace8a8c4a64b6901f55f8c643162763f6fa6446ca2721f6, 0x6fdf41fb9ed8de7677f1fac5b4d2d218c756c041c451060e664b96e9adeb6a5c37134fd4, 0x8de0010608, 0x355391a87e9bbb8885af5d60d9b82438bcc23),
  (0x7c14bbb8d947f7c89633ed42f52fc8444d23a0248f507254b87c1f3b4491b4, 0x3c55fea675cd0fc9a67015cbea27a9b351c80409b945dd28f2389e2ef5d82b, 2, 0x1f7b22951ec49aab99485658f53419dd),
  (0x67caf2af2f4b87f93c694f1c1c6da6631ba4dcacf6e4985296bea3fb28360f, 0x6e26d4f0e481a416daa780db5aadc2204b0631099ee99a7fe039841f071168, 0x5ce04c, 0xee9c4404187c3927ca1e2f9e20e1d93),
  (0x26d57e73a5da82f8ecf0e33a8907e0e42d0f39bbd7e0e97a79914660, 0x6c20a408a1d9c66b827a48c82fe29f42ce38c96c342c06b3cdce8c54, 728705, 0x298d358cfd6b245b7a87fd4737f7a),
  (0x130ca39cce890f5b55438e686170d7fcaf6c0a23c10002be8924, 0x1169d7a96da36f871a7c7118195162f1966e1a95bd025a1b2f1e, 36, 0x1b7a841084290bcfd24f231e11b),
  (0xb8a4e9d05d18226d8bbdf491cb801cfe83183d93f2d5f02342, 0xaab05f6291a8ce72baa0252d585eb24f6e4da8cd434fe35700, 0x6a0b37dc, 0x14b47c7de02b0fb82959d7be1),
  (0x1aa8b7eb0014144dd9233c105524185790914ba45c7, 0x17c3d2ecf0f2838cc7331ef019b1976fafbbc362627, 0x8f72f16590f25a, 0x4c07f4700108a2bd5263fd),
  (0, 0x16fea7a7b8cfa4ddef703821e52d5, 0x1d5f9d7, 0x2da391b98d284d8),
  (0, 0xa6e406f78c4ca48d7e46e5, 0x80384e0bf, 0x6c2769f3430e),
  (0x2be6a175644107, 0x1905f94db2ff16, 0x4268c59, 0x12ec1ec6),
  (0xca28206, 0x43400a3, 6287, 82624),
  (1644, 24168, 60, 309)] _ (by decide +kernel)
    have b10 : Nat.Prime 0xf4890176174c757899cbb67ba4d00bfb4c5615196d45c0cc5b0086bffa4dc636dbce9b3ea7def83379b55bfb09efc05f98cf9f4043b56b56a152d8b4ebe91569b13fc245 := Ecpp.seg_prime b11
      [(0x55001a877a856e2238b8c5233e7beb723309f96df997dc8cf15986f73bdd5d890c9cd37b0b70377b6103aabcd9381ad87d1e49e0ca40e0f745f1adf118d9e6a04ec60120, 0xb16d5aef72122b533afea71a620395ea631086644a4cb7b3f4012f488246ea3c81003fdf6061eb6a2bc9e3b23ba74c920a44c0f26656adcc44e692723df3b22a57864222, 0x1f21bdc, 0x3ecf5c0ad0e44dd621c280fdb35f88bc0214c8f9b7ed96ae707b6795f13d3725ea57),
  (0x5849742cbebdd867f72278fc1c7659f95c161226401ee3a659a91f153627f9acfcfc5d99d4e7fa29b9d1f977b5f586541662cf7ec3aa639bc4357592dfcf3b779b, 0x23d626bed53bd00ef144e18779b2299eb9bdfaf8ef81ef5aff5744631c9773c8e379fef30c2d2cf2d5db91df79b2dc12a0d6b0cf728336edd6929ef2595e98d8f2, 996461, 0x17a4327fcab66903d8ed3fa0da6eb79e77913e9c429d9bd9b2ce2137b1439b06b2),
  (0x147930ef41a0f038c4ffbf7c1f290ffd99a0d0189b9d4c5a363a484de603054bb6cac0d64290f8df1a57aa6faec16d8e084080d4d05a2ece8f866e376fca6, 0x1dccfdda973003c77ceb1c96706bf6b873942c41cb49e9b2f3271c7ff41b2c2e04aa12562fba9fec10b0ef0094d41ddbe895f076ad16f383355d40ee3cac9, 293547, 0x252ad05cbfe143fb64609fc27decf06cc5ab55aa44a2773f35abe2256c436cc),
  (0xc5cb68582b2442798e33000bbdec6ffc54033b8fd780ecce78d9e62a150e2589c6b4543be02afdd2ab9d851184346c18d54f65b648530fb2414c6786, 0x1cd835a2f1df98546a9c8a64919d25da66268fc1f36bdae8fd71280d6c12f7f1c8d92473242e89c311036f2362ad5b677e1305a6bcbbc9c9695a5fd39, 6924, 0x14e43f6bc3d777480b60bd97973fe5fbf61d8495186ced10c87686ef34ac3),
  (0, 0x5e316b40936a0da7caf23971d716c0999723477527e736fa99eacb9b8353a58e06c1b02d8e89ef020184afc88a62d6debd52ae953fc2d0e280779, 3, 0x872493de2540ce9024c9458ea5922a4fc156e06625bab17eac3e5503a4a),
  (0x1d65d00ad15310d1d539c3cf59db1dfbe72d90e8ced99e4753217f3d73f8ff0b8dfde3d546ada3c0b360dd213ae58922df1264e58f8b6e45e7456, 0x19cd0e777caf4004109e74d877ddbba38d49fd20f9e9c36bf461e3fbcd1f7dac478ab27f15e2755c147e59fd0d96c15d3e576eb8b3e46fb57d769, 32562, 0x32ca184d58fc404f87b70948b983a09341c4477319bf6aae0d74a4c91e3),
  (0x27f7e529eb66116764b32bd8c9a449d923ddff26ffbce8407b2cea013c9e9c34412c53ef8fd01c1595c4a1ce62640954e6558c950448e1088, 0x83a15a3875bdac7b00747112aa5cc63ee42b558977ee2acd153d663b92f8e3f819962a298753cc53a978567bfbb84dd7dc5386f0b494829d, 0x2b5980b0, 0x97b17a66a43d880d62213b853df39f3e2f414de7f5007945eb4ecfaed),
  (0x12fb049e789491b45127d10a2d8324194f1393145be5046858c52b4fd7b0fbd96fe19a3e4a2f38d6501fdf3a061ce92dcc8f49cab0, 0x3c9da86cccbbea5ac4f6d346345f6cba775ece1a96af1e95d4fc043770169183c3cd16a35b214f2435c19399c1e4ef98ad8be987fe, 0xa22d1b92, 0xfd8a7e64bdd1b040255a11521323677f73d9de5fdb4d5a483e74b)] _ (by decide +kernel)
    have b9 : Nat.Prime 0xef05e675302faf01c5107017cc6d55e5d93517e2b02f6b3734dc5b61fcea4bacc3809f33b1f5d9cdc55a586a17c7aeaf09c86282505a3983d7ffa68a4f95cf4b108038d3b226f1bc265042e239d4e068945 := Ecpp.seg_prime b10
      [(0xe1c8eb29b834f03fc4e775a186bd5ddbb9b998715475c3b34b07006afb93bda39b7222fa949d41d4081f499eda530bdc2f9a64f5356c905147a6e6a61284234f3ed1c68196e267035a29c6ccc23afb4efe6, 0x19d16423d673bd50b8a4b546def9c4eb7694caea3a28e6cd1379af21552a795cb13174bb723f77182e928940e0829536fe8a1442c0350aa2b97824a1b3d18943a89a6c5a04e8a41cd74fccbd38d046dbe55, 20, 0xdc144a2b145202e201ff3d75018c8e1dc84e7215546f74d4e69da7039981fae40f545753aafe7e9a97),
  (0x491b79845be65bf152fb2679aff50e44351b3c06515238fc913bca748271d4d31dafb76d3a74735b28bafe024b55e95e20eec3d5f38e3fa2efc708336f2d9838a42c50fd82b48ac63510d0c91126479e73, 0xb36fa366385e11dedbb8e6514243944af0fc4e2aa1b6189efd7968dc632a2ba8987e831bb8bda58ea0d5d11c06be6978ddd57dbe3bc696b6a618c21d18f5e72ce2e23200caae16de084031de2fc44d766d, 0x583418, 0x91db1aaab92f8457292b3b621829b15bbae5f301a6975f2bd59bb3d61f0f3c505cc1ea332a572898d),
  (0xb9a8146ffef5a31c7c25264cd5a0a0ef27e3565cdb264b5a23329d16a935eb67b3d48abf154fd6113375d926b6a95604bdd398385cf0c0fec6333e3fcae74c6918d131b7f237eada130ef834e8f8, 0x207eed163b5c6fc0b28cedf27525c2cadf99a16a8d13ebf7140c1d6a6cd38802ff51c7a6aeb2c82b17ba35450442a9e4ce8d760fff893289038291466e27a4bdf647cc10f959d6e086f3aed42787b, 155948, 0x193563b4432748f4082f3cd92cb70d2006d9541f0370747eeb3eef92343c15a9af80ac84816c8ab),
  (0xc21338182f73199615d421d87a002b1af2748633cedf75b819b9b91cd61da663210b4316276fcf9bd15a9bbcfce52f5395a1393ae419a4044547fc0b4ab2957054f72759c32ece715a795ef2, 0x483b9683c8d0bc6352e6e49d3965fc56f66c5e3626ed78e6f6a09f3132e172ce8fd2d21c5575c029e39abfd0b3263cf9f7d2d0463634589fb69639ada3ba7ca1e9206d3cdb48c2a87b598fe4, 0x20676a85, 0x2b4ccefcf9b8bcb8a0eb98f8b70259ca340876773af406868dde2c31f7a91270c9bf0a7f5b490),
  (0x57c263261e3110c2d74a357732c3a5585135827b6e2c6cf9c3e1aefbe30cfe45853012a3ba748e043d0e4b97b960b28338454ae6cf2dd813955b365b0e1c5285e5e097eb42b9846c7, 0x1edce2dfc28fc37023699b2497f04a10327621b094cb341db6d31b253f12e658ffb5521ac03d62156c2d27221b516c03603869f9b55dec9460c36751982cde69dcf2f113f714cf73f, 972933, 0x8ef0aa493f6d844a46810c9de579e8cf799b004736772ec6e73e2bb38838928b65626b380),
  (0x1ab48b7169cf3121b1df47ca01b63f43cf7c14055fad9b2743d4a730446b836d118d7dd5dd47bd2beaa7a73d9471c050c3975a682a4ac34f4029accd67346bf488c47bbd051, 0x46a738cd8255a651aa99512fde130edaa71e3627317cac2f0b4c50d3012de41ac83d7aa985af13970b4891e3cfe694149f7e5e15c9d0ef07f5db7cef6258fc87e64e9a01964d, 33263, 0xd3ba638f42d32640545e8a44f89ef0840864872129bd9183ef6c7bca2cc4ceb79e8b08)] _ (by decide +kernel)
    have b8 : Nat.Prime 0x1b2564661c06f973340c4aab2d284955afa8e164799ef48f55c2ad71261ab30bf562dc77979d4acd76c8292b2870680cffe18f20e4acb5cd9704d20cc3050aa689319bebb9fbd752c863b418a504e7e00229b8af3b41ccae98068165b5d39cb := Ecpp.seg_prime b9
      [(0x15cf784467adf3886ca388ad64c716fe4374bc2075c50424a6a44f52864f18f552c0f7768a40c0e4d7b9db89fbe94c69ff3dea1c36a6c73aa48589c7663fb1542c3fcf5d652920a0ba7fb49fdd17df95a1d13033e96620c88c6f1f3952a1bc, 0xfe5037bc2c1203b5ac174f578d3093782ce806ee8579f1ca4335f2852e734547cd9d96ec3bf8f21cb41ba2a831fc0594c791856770eb66cb053c6dd71a6b47b0cd13f98310c620c43ac2fae4b5745adeb3eb83340aa357be3d51aeb930ed5, 0x7f270a, 0x2a2e233dac99733f16a908f7160873571d50d96128d4a98de27a1d81912ff294bededd83083aa303e77051444aa59e83),
  (0x301a2a4a4d36a09b1cffe8d9ec1e638fb49e3a4f12c39786eba65ef869bfdb69a69504ef1514e111959e302502f13c8e514a6ced83d90d60313b8e520e5d31d76ecb0413e9f4adf11d377dbad8d4c43e4fffa8c466c9cf7dde6d26b0e, 0x1a15e076da5bf276b9c87614f86639a1ef670a28fbf9b273fc71735cf57d5f7a38b82d3b46a52e7791b67f99e3250ce1029d3999fefe7e542228979ed7b13155b7a02e1ae66f12e7c9444ba670611f21048583dfb91602548fbbf79bd, 0x6a4afe81, 0x5c973415857b43a5ab009acef9a5344ad82844511b3d4117e4b447335b20c2fd05a50abb1472ac1f26f576069751a),
  (0, 0x75cded1d87bbc88b2686f7b3277307e6a77d40a984cc236ad982253288be7f016acea4059853eacc9d2c131969b0ecfb0adfc4a9764a53c45afa85f9409ddbfb8a9359886fa5ae0dcafc7c6199cf1f0dd528f5b47cc74a27, 0x2ea067, 0xdbc8b873a3cfbbb28abe72e9bd92a2db52500f8514550828750d389eebe0b5d5cbd2044660a264380549dec68),
  (0x2ca06dbc2f3967bff1d388856b19918d6b4cf792f6cd77bc17b5e7292f7cab3a275f4800bdd742c8a7aebcc80c73bf1d23045168f7be3b7bb242e4e5f60fdf68ca31c7b6cde06acdab90b0bc3917fc270bae8b145e3b, 0x9de5cdd9ec435dd9385b40090783bdfbae078d2d9dfffd1340267484e0fe6e666a0bd81d22aec3ed9222300e5a71610b289847bab406cc214628df342657c4ddf602739dd6b3f893d2da0fe463a6f6d676eaa7aed56, 108883, 0x30c536184221c7afe139cee53f895d90301df25dc90c28a5fa71a48d2ad19b0306bb139d04a5b43690717a),
  (0x38659e4a17b82871249a639fedd7ca4f28d1f21c040cf715415a45b47dc213364a4748256f8a71c373836f5a1ce25f1535fc624666a06790449ed8ceba74d16d1d59a4d5fabdcfd16bacf63681bb874ef9ac110, 0x9e7d6a0fd36828dde819a362887302a1649289c5901303cc0d81b4dea5878b281e18fea6c9cf34364da383bfa90f8a26ddf13b6c5e2eb99c420d981f214272953db317d4b6c8883b35038c586b28393b9b87926, 119268, 0x114b19aa2adffb571041d62468c99b3f2cdf67503592f853531e02a036193ddad6096a3d2dc7030b4ca9d)] _ (by decide +kernel)
    have b7 : Nat.Prime 0xc2b65ab2203de1bcf801c9da6f3859c58c92b30f762055f641968a9d97de2a9892b6f481fc86a856f2f197a3cb4e2d972950ad4837e5a0d0faf310a5dccff020fbfbe4d4774188d9f4bced449fd5b5170e71d19daaad9c9f0cb59eb7e8f3a232208d0afdcb1bb28d9 := Ecpp.seg_prime b8
      [(0x9f8f5df8dc53795e4fa1ff4bd300c8dad6e5b014a143c065503701d74d3d724037e03fa10f7bc0afbc25ad5216b8b262792e30d1d22a2a9caa771c4a80516cff2775eec3f4bdfb433b24b5c24b88097891c8312ce21a43e7e64ab5b02c8c1c0da25be35d864a90774, 0xb1d83fcee9bb4c717ce806bef51d43d0a0b958cb58c1b17f69e69519ab3d946a02da8969a1c3843c69fe284cf6c12e8fd5e0fda123a26246a82439571f92086185721d7cdf9ae141f9d9512f4f7cba60a6568bf47aaaff957658bf68983ed80e54f5cc9562c8d7802, 84028, 0x59a64173d0e1108a7327e84952ff5a40969490a3ef3109e933e559d4aec68e9511b674314747a5c961625b09714e83c3da693c89b),
  (0x51c72142a0eeebf6a21028edebe2e0615e6e74441f2ef1d404f89bdd0c91cfb77e7e6f7a2ab2d6ceee92f11ea059c411b07cf79aa814e92cc9db6a113c2743daed1785d99c58df6ca9ea6686ca30b22bb94d7eb3c02b0d97c55430d5931fcea05451c303aadda, 0x58350095f89aa9e1218df4f29f18edceb51fab08318c3b61e634aa11f622c3c1e918c016e5354514dab3bbb15f1947df2264df1d1f60f25e1a1cc96ddf8ecc42e6de3b5d90eaab2076d6f1fab566de593b369bc50f8aaad725b8d7efb4e18b42519be90b1dd1b, 0x10e24a6, 0x3737410f1cebbefc8ab741414bd897a61f0d73dcfe1214619c78096ae1fb1e8bf86c837b8e56140ceb6150f8621815d0864894b),
  (0x1f30b89c26f0b6672a46fc55edb79b7af6c34824a45df63034b4ab949a20cf1b8b9e8ea6c4c9d8f60db40fae2bbf41797ca65d91fd6735c519061c91e38e05d0d7a894b05d8a28891eee0455bcc66a5d579770641b063b23e1dfeeb61681789ae21db23, 0x897e43ccc6e087ec182b26de40d9cd3894cdde77516b5bc2b5e92372988886734b9206d26ca213e21363b8e5db0aedd9a3ecdb493dc2e8a317a3ff3b917f88ec76ccc526728918caffbbb173ba9b6b843222ea7a65e0b7a11ebe9a879313efd549abef7, 324, 0x4680cf14d5b5e193ec1c0be46349cb9f5a4e0836f58af392b4705a6ae28dcae082d72a5504bab184e812b8c0d69546408d2f),
  (0x38edac53d5836028d997f22fd0c6acda12817634e6a5d633e92c8a78e189d5187a11f4fd089675bc2155d31cef0a3ff3095bc76b45d06afafa3fecafda1d386cff3747840e97aba14e7145ca82efd1065e7013d3155b4b07995e154c3314d1269c830, 0x289f9c04fcf54cace6b453c91a008af7126ed0490979446c289dab64633ea625191215c306c495edf4c97682e130a4ee18cd100a500215421b00e4c8b4f493fb498f1edee555380822070c1da5b718fb9f581fc61c359c0cf9df592499a750661f3a8, 650, 0x41dbe68f93cb8e4f328ad262cae21f111faffab666a5afea2e68e4ef7407e4ca0219e368a6adb77c8cf21f1b941bfcaf291),
  (0x239e9ab24f19d425c4615a7e3e657914fe0b5e20983212b3fb1f6e503f886f1e4f0369aa9446ac0602c05203d098d2603ac4c87169f93ddc4f98a77da42dd3e4df89325255d4f2e288d7d5fe4566f3a284069cb965226af05cc877af955c448f008, 0xb2330e4e32192ff44c233cca6581a58e9dfff71ed64075edb45c1a5ca57295991746dfd0363a17cabfd6680b1ca416f74bc7bd96a87e8cf51b23d7017f9c72dd9d44462af0d652bdd65bf11448d517f236374ee25386bf54a90a27fa6b18352362, 108116, 0x688282a3aee25c7df078fe799e2b6dd59cf9fa7a89a7e40ef655dfd88a3277f0bd7ce05b0fae524cfcf5f842e4be7aaa4f)] _ (by decide +kernel)
    have b6 : Nat.Prime 0x1f9b3e96b0178ad330e4b0bb745f976feaebc4219b54365d586e637e005a5bb3af41c2c73b4c258dbae8bcfa5d689dcc8ddf5367bbe44b7417960462b8b1139cd7d0b685f2e0386299b2acc46b91d1d1577ea3a7b2e85bd73ad7932ccd4f9e20b0fcd91f18403490439a1769cce89a254c6b44f8b2a9dbf1 := Ecpp.seg_prime b7
      [(0xf714896e1b711242607e928e3a85b1b3ff96d44540e4b0ffed3b7077a08589ceed69cd724839a489315e44dc2d8d8428d61f34ad61daba5dedbec146ca3471a2a2475e98c0900994e3590a04b7b0f1e0f9f1bf020c7ddda12782fcccc7f6c02569399332bd06ef1d6b7b118cccfcefda1fef3464bc2f40f, 0xba590dd4b1f01a701a2690d2b68aa379de8bf0fbd5caeebe3525827c92a27ea076e378b50c00e82b076fedc7b3028da2ea591b879a5d5dca41f61c2984bcbf1c9517ea84c4294bd5e0bc4ea8334f1a9837f97b548258e8d9acc00994a3b17a78b5d1c325d1440102efc08e869f1ff6911420c3e074b0472, 188, 0x5e4112d7c2c17098522269a248ccb1073238dc2ba75efcaa1b64a1338aacd666465284bd9f0141047217160c675d0b0de8feac4b8667be8a5f64b953),
  (0x12912f00035ca5c56b251929c84657331612e043c797e5e9c748b778b9a0c65074299cb8a97a2274e877eb8946996ba7a17f2179413361ea995cbfed84232bd0ceeac9619c1ea9e640a52b5ddb702c5aed32391fc33bd467bd3ff06bc360ed52518b92000884b824120f15b5a2cfd74b07269e29be55ad, 0x86c9eca6ecf8e6b11f5a9185b5300ad634093ac28658b02e1291d6f77a2d3a969349ad37dca60e2d9e5436c4c696d306e6b0089979cb326f5382b9b6f8e2c2aef6b7c4239bbe3fa3d23775607fd69ec7bb52834aea192c432ab64d33508ce6e115132442d60911ffe9df7cff183b0fd6ffd97ea5567ba, 0x80374913, 0x14b12d438867b65bb05e887ad91360459a112f5a003a06186871aa237e1c4cb9eac6aebcf47fbf47c1877793a6745b0892bf97f2bcf89499d5673d72),
  (0x3de6939c662cee62b005c39e807f943d98f8ebbc2710289560f8613048d71423bd3ed13c1f247900f12168d0a5c6d616df6281d2fc3b139d4423a1607566e674b659b5c8266d35dcd35a08a64012eea1498f0c9febd6e013251e0967fff86aea9361c98942052f77ffdb239e5f007af07d947a, 0xebad6f226cbfcd8316a7ba357724dbfab6ce28f0e4181099ddd2c76baab14302da5231eaddcb87f1205d56c0707aa2c8de12a3f2010df38581f00445b8518858e45867c87a7cf8de6a05415c8fb4a79fc74096a61c6d2675309d7b0df7b3a74e1c634da8072159af2c93eeedf177e8f870aba, 0x11fc0631, 0x149a14a557ab2b1cda145e22e10ad15db641f1ec407e3e53465d0b54c6b03b25e58e497aca14abe805eff23dbc352586d86b3e11fe9e345edf40),
  (0x3869cf526fca7df55dfca85ff8ed97691d2b269baf4a2f6c5806a6fa48ed9aa2140fb27382f2887fd84bd58ca51633f5c5733ad845dabdef2c49760db4d635f2e6a6ef5a9106ffdb43596d3b9824f8b23037970b11344b074daec2deb47e6b273b9dcfd60a0d43412ff54bfe1d0663b, 0xe07c64cc0e4f719a616f5e28a4225cd64e36002fe96eec4ce082c009d65dab8ad9f3765bdb1cb4ff268ffa9c42921fa9519cc1f39c52244a26a63439a6b0b2f58ac7c833d70f4d0e2bf35a12ba76bb8b0f00a444e3a52e105dc460ce9e11e6acfdd16326c109eb3808745e028c518f, 0x6483725840f232, 0x56f14bd48e03b52c33b40c669d9f7ed8fd61d6ad5212b938d6e0d0f6ea6ad0f5a7c9d6fa6d4dfb243cc9dcb89701dbeb14236357641644c7)] _ (by decide +kernel)
    have b5 : Nat.Prime 0x18fea187259735e58a280ca49cbcb25f46c57c1e5b7933086aa75af563bc7bae99a9de2487d130a0ebd9b98724c5c526525c0c7f517d2d37c4cc0bf19125ce4d0e6b2968d249e1d8317e6df67bd4db01ba2ffb4b98c596afaf4883d3ba3770ac770c15571f0392f67fef945755a60256f9a8e74a0062377f01dd278c22f6bb246ff := Ecpp.seg_prime b6
      [(0xe0ab88cd82d3635807f8e368b28dce353933fb5541ed3c29fd49be38760b5e484df4dadbab3af1ead86aacab3a5433d744c3cbc5ca271cd303d9a4b907e1fbecae4e9faa2a306785e04093694b25aee4fe215b905b0b59620169b68544a2212d22a59fff3b86ff15f9ceed7beb7377c6238b9cb0945c3553b8ec94330cea5ccd0a, 0x16fadab748d7932b9377217d456b6ca040503bb503dfb531f5c7aa70c86f3ff61d3d9f09fdf07eb559035cb2449c814fe4fdd155c353c47dbc8d71fafdd7a3b1b4ff0f17782960aa324e4a169d1b022d31d5207373425ca1e32f4debc87b2a22d9ac6010720d21129fb756d58f952956af8fc5cefac435bc8db9d6f78bd3298ce8, 113996, 0x23faf7e1e624d84a75fc74677395816ad0a2aa5cc3808bf04f4ae8fdff082ae7eeaa47ffaba8322b3f191e1677cae92678ff8117ad90e5d8ac1153f74532537cc5),
  (0x191abd81183309115215e177aea688525c4555b83ecd8434bf08f8cc09933afab2bf09ecf153fd9887d1502b6330dd461cdd5a1bc1c3c3da5b2a6318e89e7d5858569daa19bc7935c1ec5332ea304086da8052e97009eb5fe04174e727c832b70f6629ff97e06c12d25fea21b92c94701426877d27ad56e557c04acfb6aa93, 0x64efdefe39ac3a796001e3b3fb7645e4256e8574d92abb04b56ff36a7aa4e4babacaf13a64ad50c7ba67d283629eda8d3e4873a2afce9479e4df4f47510674caa20d928b228915c5bf43f2fdc585786984caf752abeea0d4d42fa87de8e8ffb28d4252c72ed51858a0df522311ce04b547d4781c095a6ba0a5c7864f7dfda4, 2402, 0x3a2a34daa139c4a6a2af8ec1938628c58b48195722507dadc46a9fb329e4f9598822bed3018ebbcfb97ae90c01a0efa3028fa91dbaeb0beb3af407e54fdb7f3),
  (0x56d130d2588d8a3cc4311d5cf0486a7ff47d0be967b4e4900f081bddd50626637f49b9c310a10d26efc7af9cfd97575383faceca7aa6e7b190c3094921657b2ece34664471f2242c21e6252f0dea2071350e1a2af9b0086dae1bc2cc87a26f905dd6199d3b39de51d9e15dc7bb1ba4c43a7fd4227a4db7f317103e98718, 0x16ef67dee0601768e8a1ce66f95fc2592e3cb423d671af4da2e7506ad45db96d8a7e09539aebf5fe196a73dfd22d10f1b31406da9cc99d95822c293c103514519770bf00362451ec20c41429b5c82838e596892757dd1eafce6a56ac137ed3e9d321bdf4a478a4af820af80a7dee2819a08a71a0513ff9241d2de35070b2, 0x2e0963, 0x17db3c4f81f57e09d59cf3f187a46fc519a5039c8be819bbfa2377c57a9b57de3fda4630b9dbfeec58a87cc45da062e7d4c29d882c362688b8af8ea455060f6),
  (0x7937d94778527c5c239c4c1587b2f2b0d99a5cf62d9c48c982e6eff6d84d84eeff5f307ddfe42bcbbeab471f86a11312c247692552367f3ab8912abefe9daab3eca282072dfbd19923920b7afadb20cd8a70de61d2bc046ac763cd502ab0f7b67148a7fd0bf5c9016b6ada162ba26d76c345fddd10848780fc2454, 0x388af9785b7bca0ef117660e087f3c111aa13f7fd29f89ac193e0982f285023b7008a667ca5211484a495924aff7c379d4d1e550d93432277da6f06cefae4d2c0175bab84400434a0778e4b672a2e9bdf1f6ffec9b95177827ca0051df2ce519b95332d89ad6c0fdda99c9f43efa6a02d048c197e236b0933f0ff2, 0x44fa24c, 0x2f2f3b00dd19d03981d468e78c42612b9fa25fdd3e2b2229437bc79ee1ea8637d2f83f6037c6a77f6e6f1d95305df52efe084fa417bbfdf8a74a535fd285)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x4acb4a69d904959803ff4d0a13a82e414e805fe0b928f4162e0a219e7b33f3b76b086d9f1b21666b25fa604b4bc837105f6f5316d16da90d6639a8720a7304470491db1cb661f840e58bee83bb800c24e7142efbee700456e4a087b5b9fd01809511bd05f65d711942a794138a37aed6f8ea2a9f87d0c8237a02d7028f3fdfac1c443cca3ca108a0096a3e54b5fe3b635e3 := Ecpp.seg_prime b5
      [(0x3f46929fc611e94133261b76ac758b98edaac340fdebf52f2b46f3ed507387f88fc9a64519f066b8268a88be49aed941fa5fa5438416779fc3ae87369cdd8922fc1c61b250a35fd072dabe1e6677298391cfa09eda780cfab0224ecfa9e2d6935b97868fc8b70a4062d0847f207c95ca4eeb978fcc21f1cbb2e91b8513d26f53ea685fa872a825c75232a7fa49b4ab40127, 0x33a24f73601205951a0091212d6e2215c731d599e1d27483275d4bf70f4bd0d596edc16bfa602fd533f76189c681e20e563ec4ded0134e581456f90f3f8c3af290bd3923dd523dcce6ef3c3eead6978378e7959f69ae0faa73df2e73a6328e9f4888b90b4b68c9d6740b1f76130b9dac873ca85e53cb094b3df44d034bdfb27221841dcddaded2a20615b1bc90bb9e55ca2, 1769, 0x82d0c43b1a28e1e9db93c0edfdc06d72f0567d9ed3c109b2ea2ea006afc8776b9fbfd8c2a9df35d8a660d9c446a73cf80700352d994b039fe96e3c7a3755dd3ad8e287f3b904233b0c),
  (0x7bb80728d56fddd8ce0dfdaeea2c80a662660d7091cd3389afa8fa90e841728676fe9f930c17a780dddcfc624c01e7a7b2ae2a8f2529e2e40da1d48eee753941708c245e93f60d1763ca1f957cf5079ff396952e65f17f3bfced978045333cf65ea1dcff7f297fdafbfab87d48bad5879000c1230f70d5c9eb3c7f9676d49e4115f2a3b1965a8af1e153eebf9fa44135, 0x91c7f784680391cf914e003165fc25aa6615bf85dd89b81fc100f707b2ad47723543d42af6bb3912b005be0b827199193d91cd10b5f29affa9525796a8ee5ef7e05634001e7e33a087741d1089fc9b08b47a7a3f4deb0a2db7c0c9aefa9de7b24aa1492d0fd559cb77512e597ff5c1f0f0ce29b1146c0336b6bbc173643757be7a6b51fd27ae2106a71a5285e0d1087f, 0x53585185ec027731, 0x5c21694b10e925662e46beb90a169c38392242350099f6526b06b424e8853a451b00b79f2129cd15b941a354fc0156bf9cbfce3203029f12c962b3a545083f596d7b871593b71da2),
  (0x1d9594713f67c533a304e218ea18d25da05343276becd13b64f5b1a63ab9d73ddec1911604243c24591b9088f3385ba7fa267c28534e8346c08fd4ad966eb9c6e35e30a5c20289e4bdbacd9df2d912c3bd0a4b8a946eb41a12f259f4a4b507eb2eec4d2205da3eedcee67d391f6c2eca21a7ecd1e12c0f2e83e2eddd1666a2436a1250cfcc751176b, 0x166bdf6d95e4d81345dcff990f92cdf6f339e4dd12c88e85825d9cad4d3a26ff7e9c3c455dd2eade4b09a57724acf0be79f033086a9579c44a9018913fb572152904114f70756ee3af0cb92a0e0fcb03a0392eff3bf744388c6579ea730218bd1c383a1c7bb07d1f589dce8d83fe52d41edb8b3bedab30db3b5668865979cc0f8952bc5d1c5517feb, 0x4bbe4d72490, 0x50dd1b7e13e1bc7799076a200be46f09075f78e5dc95c908a4aa622b43eb38c44e1650e6733eca03582275826d9b4a232acc354827e7c27ccba603ed434194f2e05cf7de7),
  (0x702b7b6a137c3edd4aaa626e0c562f2dd6eb90e26d203a95422f88cfe09a708695843b4902523c5736727026f05cd0a159b9e67947e0a53f4ef3cafe56d175e3576fe62258b3c4cd6a3cc6f1a066a1b0526d3eda931ea58264afe7ea0e210645773cac109c8d53919f42169dbefbdc0e06cf3c0e507319da6c0270656b6a57a5cfe4ce, 0x6bd2eb9f0e5e690fd21226368bb372b51719c6a3dd6e6e5ac6f88a7d18628871f95d721c52819ab9d8d868e32a7618fb7aab657d2a8b7a2d707199a23958bc0ffb1be9726e17fdef3c39f27b7b845902145b88c615253e4a002b6cc67b075b79b7e843692f7e26a5d276365c299d69df966e717482d37a8f71f9885cf99ec1b1217517, 18414, 0xc095908efd39b2486f8663227f51b41b7bfea58238f7e8ee83f5d2c32cbadd632b684c64c536b5a539722df93cee3863829f5c74c7e770869760f912d2534b9debb)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x2119a5db04068b85e28e8e3c8c45dedc0360b76f21b584b14e04335f058a51ef65d8391c858ffb7f375a3aa78399ec5697bc4cae551edb8421872b77c927863af14485337a50c3ee691f3d12412ad0a410e6859be18a31fd6afac17b9d2b676b1aefbff510db2a782cbb172dfbaddd8ed69572759317ae15dd9a1a5a2c880f935e427ca7bc2c01ecc20e6b789f72fbf6d1d1e113e3ce73838a00ac5 := Ecpp.seg_prime b4
      [(0xc1b772a4787e721143340c22539ede129b20920dceda860f1a427eb6dcedae76dd8b2822794fe52b6039caf33212b72e52d35ba1c854cb0f5cf9f4c817dbfff454a3dfc5889206ad2e638b189cc25a60959e70193904e78b0656c4b48312bc87c288e3301ea640e826ca68b32cac935ea0d0e671fd0197c079ac0c91a78c6e2be3f23d7d92bb480c2b34b4be6525806c1af0df4311792c9470ca9d, 0x18a9e861db1ffc6c538d162316aa08c9138f8b8222567acec1eae933d82c3f19f1b5620408e1079186670128b732754d4ebcd2ea67a611faf6bb5dfa47eb920ebf254d99c63b3a25d1392897c1d286c17d63c7f0b1800b662724a5907d90bdfb558eced11268c110bf0f7d407fb52e3602174817e1ce7e21098da6514e222a5334b11f1145e7ba9eb6f8492d13c87936dcf96130298e51fc3b74801, 0x6c7c2ac7ebef7d6, 0x1cf1d204a1fed5eb39fe536728e6b736a03350ee198c0de7f524e65dd44c1e71309dcc060806b18de7c112634f6924f348b5c4bc66a736e32c06653b4322905335bcbb534446610195b0a87014f5),
  (0x133ba247d0a610bfea1004e764ad5f6fb7840ee6c7180ecb4a213101ce99d22216d49bf8834181276d31e4b3c0f8b1cfd7cb5481bfec04d1c0d5426cb36484b1aeeaf84f5b6793c19c74837c981e46e64a8e4fb46432a983530c1fb402edf99bf0c3919b4a10deafaaa529063140aed59d3ccf5bfe1807216d720048e14296470193761af3a5dfd5bb399d30d86c177482facfab, 0x443b33c54276847be5a1d6fd623d27b9d48d64e3d102718ce4064b63620ea100759a26e7bb6cfc6dd7434808d4ffd403a2a4d26cd7e963ada43300de8756d0c7e80b3094aff2fa2acfd500596f1f72bbc7dcaab5114eadb8ec0fa3e657430dd11e12af3f3398c4bde6598df4099dacac73e9cedd440bf91463d718d170c7ae77dc4ba7a9b53e7ce875258fdd78b3023915fcdbc6, 227, 0x1bab72400e2152feded61aba7dab7b54aa84865036ea01a9320751e7972c34139d691aab57f474e0b33a762a3efb9db81e8b6c858a40f5383c5621213bf2097e0af945db9a22aeba866fe),
  (0x4e4d1d20ab218ec35401f274207e39f2588206078b8589ce08e7a67ffee5ae0ea35616cbf3117b3777ead383adfed983b3f40932c415768922d9c9b6afd05cd968922f89d9c147ae234289db1aae93e2aec912167a5285aff146d65458c11c06371f106df8c53c17806c5434e6b5b6307c43a7cfb1cfb74953de50cd4f4cce290c6e76d6707384bf0a6ad0780b36aef8cbc2d6, 0x4695f2061f41624495b3f759d5ea119cbd3f03cda988a30cc97c0a68fbf814a1973a70dc82d362071b9d543e17fcdf9b5b8565bff9fabef82495468c3f5f7d6a42f0a02f4abeddf3e6ccf20c81e72abb3247c57c0fc441cbd41edfbd63246f814c602233d010faee169ff4e8592e31d4b97afab9786f675b660695be3a7f5f02b2b3e3da19c00a7dd26fd88076ccff5e2192de, 4824, 0x3045de4e84fcb1ff9e0e21148b6de29092d691625a352afacc2f834f3c44255d3e7edf565e52e36d91406c3e3e6a391f9f0f6abb58c361c82cd5ffe842dd889d9581d6ce92359d831621)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x300002dbaa79e2562bbeaf8525ec739dbda504a84f64c4b523a25959801704e467f7319151fb8ef8feb78b2d765804a32d35300b9778b8bb9a1c8b054f28a7fe3058dda866616b88d663321b1adc38620ad47ec51e710e513fdeb5e2714b82a2e3a5b4525204e029721b7c050138bf165245575e7a802ccd8307c4215288d32612d926c4131cd6032e9ec501e92e7326959ae6f0f15f827b4167a894cd74740247b829 := Ecpp.seg_prime b3
      [(0x29e83b8e0f76e90f9079411712692046135411ce09eeb9ff2a3603144facfb7540283662e12823c02cbe0479b0559a14b3b85b664762b358a480b46f94e89489b8e173930e594bb3280770b4f10fedf273cf64c3814212c78a0950e4e117094cc9769d1e9a5fe027952d85ddd46071c37673560de9df47e174548c01ad33d9345b39b18440cd401a75d25df75707829cc4ffeefc818d4ce6d23f3ee2721aabaa9b6283, 0x19237042321e87efbbb7333d51b80b4a5df37a1f1fa61c113147d7c7ae017c8c9a79847c600654971cf1d8d3ff5cae0bfa1d251279b1ceb3a8c037c24d31d012d55d1f9c930c78e143c0757d77acf9f0323ef6d1d72af2e9633827313e440091b3899b14b99f31001f278455f4f584097ab5c14330c6c87651b87acab9939cb8376ed3ad293ee8cfe1342d5212cde71bc5c0aaaec78eb577d0471ff558fbd41fdc9f44, 0xf8b53, 0x1c33effbbcb060878ed6970eca59570a1f4beaa61cc36d500dcf4d412d75de93c41b0008bb3a7f4a38dfbfb2b62445667626fa6ddb6099f21b92441f488ac68129c80731d3f31ca98a73e132970b662e052a),
  (0x18271f067caf16ef6e2f0610c66294fe805caaed4f7f2d2e432dbe1ebf0c6483206a9c2783ac72a3ccb3e6997cbd83306468259656626681e9253a08a9d136b51daf417490c9a058eefeecacaa0243628ba7b24e43fd69a8dd9efb76527f7114e58b85415c74f5d0212756178a6ef2eca11a368ee3222dbfad2ef6e3b42914b8ccb581036df1765a3c4ad929fb053c2eef051b59c0467bc5b03bd259f5df79208, 0x302c6239de25a5856f09e98b6693c1abc0f3b66b693e85aa96b526f6405827bbc25add96e3f60d05f3d51a2b96f402d8524ababb93de12f6fb554bbbde406ae199914f3ddfef7dd05f1004186b6f1bb930e8c9da56ff6843f54ab33b3dbf2c1b9d86316bc88cfdcd8894e8fc8728ba44aff17f275f9bc9a36136330a4ee5c8a3f642ccaead057624900f8a45123121596005da6336225089f2dc16bb682a32ba5, 292, 0x59e6a19c19d292cda9cd789989cf4e930a76057f4d049384a51990c99093b427aa4e829328c73257375acacd4e2ca596ae8a7aac3b066f19250e8f620c604eb9a83f3f1ec78d1b05128b676340433bdeb),
  (0xfb1dafae93170847736761b14d2f627c813219d454fb91d14871e4b20a31810bc81f85139f9057d31d5bad1c5fcb2dba19a9b929f73111d10916d50b64d268092cdbab45a1e216d23cce5d5f2e9e2ec3c919b3344cdfeccc21c9bd717cc2d00b7cced23c772fbd908deaf6adfe3dbf9802ca3ceedfa8a773ceab0cf71059720bc1555cac73875f0780c439ce4b6b7a9d79301fe29d64c27a050f90642f7da6, 0x4dacd5cf263e4e7d967d3c79e4deedc7d4b11e62cb7b09788fc13f89c5f11b668b1d8d9f1a3d3c7f9fa817bae0456e13f594fb039061254b1c4c264ed07b2591c3d88c4da33a6f386ff20f92c356e98770b83ec92c39198da7338da6d92c84c8a72c453f1aaef39a264c4aba41911562582256b82f5c372e91ee55929bff0336c6847953485ef25ad4ae33e8d7e17ff26a48841f5ea9e1e0fa7f414b6e7ca9, 0x14f02c7c4, 0x7445b65b84257e7983470adb7c0005a162105e279135cb9292c80501061189d7d145076f207d2360a6dcbcbdbf9ae00e6753583f428949083d9b76439b134982466d9fd29bd8ff02da893d946c1402b1)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xdf1c733f0b0be6cdf40656994f1bedaf135ef72c4946f3770d8f3affe3542b3a89eb052e4d09165d4228f8b798c89ac3421e5aca6eb0efa882ccaef0b07b885bda8baafb9a2bc94c0da11e348d7f9067b8e09c2a471a24b6847f3f28307916aa87e4f4bd65bf5f2875d55ff72f3c76394e5e2d1201f2ad51f341436ecf61359ae4021b6625d347ab7b57b630c98535055e1ad29dadfbbbb457dd492a1620654ae9447fe3890247ea9 := Ecpp.seg_prime b2
      [(0x5ea5e246a2dc009d78ad1f005cc0e7f9d2a4f44dfe614cbd2a5a264f4c3bca3d95bbc229a6a31b1d01291a2450a7d83199cd6af2af4aeb97b0803569141391f192dd12b735fcaa1a595396c6d0d792ec6352231cf41eb96812ae9153b25f57545d2103149411d76c7b10ab9913af790db36b9b21a6909ab9acd0bdc3f01f2d19eee02e1b91a2ee3fec3675c3b8bd68ed6387613caffa2bc1c8a535a7486ff31addd2b635f2c760fc0, 0xd6ecff0311d31c228e2d6a28a6cc18bfa1efc3496d89cfd2c7c6e7391e351942a8ebee4872400caaa902b7df78810c31eed0d9eebae44a3a752888334d380533c2013494a1f572f858d6e9059ae1e1c661448d44d58cdeaa06fad57c481cc33f077c314ffaaf6f788dc554469aaf45eee5d7fbac853a04c4862985b117e7a51a8653de4e0b0c9ba7614ed34ec23ff36f803a8b18db7ea4bbbe8ae07fd647df2832e5ed325eccb20ec, 272, 0x151f893daef55fa6ace43708383f2c78dea7305f3d421ace1ffe91ef8444e4525ba580b1c46b94639a05fb2e6fecd69c954504a53cbf988d6d27898cf4c743fd0e5ed592e45ba338560e21e0a00bb9b2e560d2fe7),
  (0x194e55279413be399911f58bf297ed81696c91f1b72bd28a02cadaaefe3d11375877494069ca9530efdeb139ab4b8a82a8395a0b5bc18be9af46eca63d37d7b3366883f8a785d05d5f351b7bebd6628c209e6895bad887a05788bb9a8cd3a909a3a99c9deaa2ed92e27e9290704157801ea94cabe02dd37f2efa24594bcdd29f4e464c61301c5bc5de03f9b92756123a454536c439a6b8212ac84318fff61b3eeccebd2e5fd8dc, 0x715f1c60d242690929045e1d321caef410c95bf821324c3928728d7db87f933bf8e232695ebfda2bf23b59acd59e8f6d85be12070aa7ab62af4e44fa8ee67ef4ff0a955bf5aae765a8efcb1eba2e73a4279bcb1568a3865168a865a8816beedcfac3cdd6fe937f19fe8958d1dbfcec63f2a382971d92defd8676d9baaf78c01fc926c0d7296402eb8321c019d553722c5e13d7b1aa068c9440f93fb55c0c46b050ec4a6fe15f69, 721770, 0x552c6016fd0e5ce4096501ece3db32abad17caff70dd227cffc23ea6b3241876431e99bf4173a530cd90964e1b6eeb440823a922f6a168177a69cba8e432c43774aa3a60ad751d625d11e0876693795c37ef31c9),
  (0x3df5393337cd7e2e76a3326fcbad91d5495edee092811f17224c3d0df5dcde65fdb410ced66558cd972502aef49d3e84a4cf794880cc8ba24b85f68f2888da2a39abf9f1c33bf3eba2b595202b780fe53b8c7a2c1b62a83b555e43c46ac3a0ac480a360a086ad25d974fecf2500d37b8fe2242aebfeae9ae6807ca4f4a16eeb5fd1ac4a14ecbb720ee6b589485e0a899ada60ca994620d6c41091deabec964604d5221d151, 0x5c3b5b84721df8afbb83f44b01ec52fd4aa0ea002332e4183b034059733d711b358749f5e6ce3083bc2a89d736291b4b782bae8d38151adb580ac44eeb00e7dc88d3c674f68d9d41dae5af8f6be2ba33fee2ceb3d3b266de15d094204ba978cd11a95116db313630ecf1ff83c0e8a2ac6f9263cdd292ae69d268c0b39ae24339a851bfa8cacffec2952031ea4cefc765843a747d6a5c901270ac0affe30f57d19d98e3d345, 416516, 0x5a1524ae0b09fe187ef51edbae0e0cd9c3ae0164072fd1c5c71ba9079102da4fab0ec3fb4016f72910b04630a1d6e897ff736b8c89751b3db86c734ceefedac05b7bd56c7e077e999e5ecb2b033d13c8ecc7b7)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x18543cdac5680604c85484cf813ef4ca52c6e7883f2cafb87cf16cce2727a1a39ee9f9c7683a4a2566e8da6cca6dec3503a6c20cc5eb6d0ea8351281a6c114f6cae211d2d6040740122698248957db78c8f255546e216ed653c8527cf034b71c0fdda035468a9e8523363e1e398d62a235b3402efe5a64008c7231994c42cd531ed394d555556905cf59dfec899804cc110c50c6953b6a7b96558b14983b3f0504e4256540accfcf078eb55 := Ecpp.seg_prime b1
      [(0x2a8bec5f03f98039188e4d49a2eb1d2d5a2c1ec498f04258683d29b07311ec1d8e647a6f95ba7cb61d31b79484cf1f237fce0143483b3f90a2777b32eeb7a347f2b5ff97fab3cd5dedc3b79cd01efae8538dff9b2bdfac0a93666eda7a6c14b895ca42065a507316822f02a2956264459bc237ba7a28c0fb514770b52b89ad3dae8617a98e13cbd78811667e2212ffafb3c92b8b19495f5d707dcf8b709bb21fc23c9fc08c17939579ab19, 0x18f44d2f1e9d2ad144b5ef7dfebc07863a2286908e91f04f8bc1f7af6408dc4126e141ad9b5b624408db7fc2f19c43e392e5bf8b5c3eaa9ce6e1368e4c788df5aab41a3efe9c655768a0e09661f8aed28ca44b8a08d7a15902c353d1aa7001195d37e5933d5bcd3cc66c6b64c501f4bd2cc60c524813d8a0fe1e8edfac7058d3034a14346d1f9bfb0734353f15599aaa3816b12c6fbd2ce5fec50e29b62c6476ed83bfc2c5c4626fca51ad, 359, 0x637e9d12d6485a281425022690681cce72d17903c38e27403f6426f85be3c144174f19c1f6f4b1e7ba6b1e5eaf38abc146e1ec847a898fa447a0812a0b389ed987eef67670b7c0b0f3feee490b0dcf94ff83930d906a),
  (0xb7867f3d6c94ca6c14b3c2269666586dd4e3d0cec1ada2635e14a629864148c64b7c585a90756048f4c20066b94a90f0a7fea4b15c2b259eddce26fad08490d5ac96cf4be0f92d922ef00049fb81cd6bd745b0992ba273e7417b5b59b145e39a7d1a2eada53447dfb219dc5ea650b0336cee11fab63efa589fa9cdb5bd1b04e7d339846d64010f09b3543f70471fbc8ebde16081e7f8dba185e8440643e008f13dfcf4ce0b3f3653927, 0x34c9d3b2a9e07e88f6f42e3a27d3700137d399d22f4581b427a4636cfccfd971b75e255532661b83b8cae1228a90375bd676c466c0959b1532f298162aee0971dca2d2d98feae7f280b97855d0d4de8ed6942a47ec058253620701fdca2bef476290f296d9f54971315cf456e2da2c19b55eccaa31d68ec240bbd310c901f48e6022e7a16ddaa269ed956d1e00aa24edcc177937669bf48a5a5e2b4b8950a2ef0b5af429eaa324de08f5, 1274, 0x26f672a91e02331abc63796e461425cec9ce8b49a2089473bd7725d24160f26bdf5446e47b75aab21436f4b5ccb730d4514e52ef3c93978f3ce498a971899ec6c148ee22aa2fc5fda45f70065a0b8bade24f16480e9),
  (0x4c5717108377d1857c508cf2bfd19717964f3935ef3810c5fd573b8da60143ce2e0464328403b61fe7c35713454f8476644e710d265feb6e68b56dd845099df3e4e35f05042b02d38acdc32106f5e9f4949b93eef23fc356ae5563f9e7eae87b130367a24b4ed92390699b079038aa036d8ce428e2284f0294447c6f9be11cdadb0dff9d7516d698c2d20c10bfe4502ac039f4ac7c94c4e05a0d8cf860a388b1e28e2d3e52488a797, 0x1fe59d210ed304296140d65289afcd02e59d42067e6a59023514771827cfcabc8e243d410956ea7c0aa21d719be5227c4616bb2c45c527754894bd25e8d38ebf96174a0526da5ae6b1ded58bc23b6f8f9d1e430dd1c3f0156538671269454f66b33372bd42484cbbb24f54f2232cf8a464438b781d66a3c2b9d345d8a66e9e9b1640f84c0c5fe275f9bfa5a038e68807998e50ac7403971bf22379c0ba0c3a9591ac2c036228c77726, 4, 0x66c9312910f90b8b8d2e9904a5bee2894a41878a51e66f4434adbe1f81e1a7e106b0fb284719eb2f4f768fa32581db019e8de0107b191b87af64420ea0f37409cb8cdd1e7dc85ffdaac83f89eefb19669546dc347)] _ (by decide +kernel)
    exact row_ok 323 127 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x289e0520806f4960173f968cae463d07df3ffc3969a97f5faa30494978e069e9ed54b91da9 := Ecpp.chain_prime
      [(0x1703fb17232eb9f24dcc772ccc59f4501bbc646a89f185cb0d4897b9557570ec43f324ab95, 0x2586a8c5826c6908696fb011fe348f3e9dfd3c29ec199a5e8f4d7ca3766e12b58b69350076, 0x1aa7b767ae20, 0x1c9c43667fc40f15d221d197f119d00d441977),
  (0x122d9155b5f91f3bddb1e2ec1b6934b8eb71316a71dc33dc8c20aa5465c3843, 0x175c265539290d54317c98560be5452a65d6ad56a24afd9d8fdb518a237148f, 0x2702104e0, 0x2309dbd3c26892b4deaaeb24aedeaf97),
  (0, 0x5f0206e31d181a0941af3224adf73b4ecf34a057a3aaee1bf1a54f, 270199, 0x72c0cf15fe226fb88a1892c4af0),
  (0, 0x240d0674e2530db1a8a09ac268be1529582f8347496ca66884, 12, 0x14e45424f34c5fb9f2af8d7e11),
  (0, 0x274f4e3bc4ac3b780d07b4eba5a16997edd1f1977e5a1b781, 0x1895d9e07, 0xb12ec09f791915a3403ee4da),
  (0, 0x150f7360640153a9147f628e14d8c1fcb48590bab, 11604, 0x4fcfa9ad0a672dba7dab1),
  (0, 0x4051480e04e795bf126a58cda556200177e72, 50719, 0x57dee1a75c9ab051892),
  (0x9354e414e3190ec00e03590474e698062, 0x1112529595d8196e04a35d6a56b70b766, 0x149910443420, 0x513952b0e82fe7671),
  (0xbc76fd085900f4d7eba41f, 0x7b037982b5020c870d85c0, 0xf6a8b4dc32, 0x2f3a4b604b09),
  (0xc41e10b93917, 0x6b2df86e78ec, 0x6f6a5f, 0x1c523ec),
  (0x13a95d3, 0x15ac2a2, 2636, 14147),
  (10762, 3865, 42, 321)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x191a73f6140efbe09a90b726461d9ddb90fe79f2694983b143f20fa01323e0dc1fecb77c53d769f7e912d8c5becfd45c4e2b5e85c29b600f0b25c98a9 := Ecpp.seg_prime b1
      [(0x12f635ea292be1a4b93a9b0d4640b638d87497667faa2e571182c8a6a121583cec9da046d177f61046d00744950e6654f780cb3d1bdd60a957f4e251c, 0x15db76b3a01f2af2b9650d588b7bdf5ac00d29cb1a769158f6a07ced95cc6b7a834a2c956129634540b2f00a1a48a031aeecf737e6014abe7a8168ca4, 0x16339115c, 0x58ad536e967cea040da78aadfc7dec7919cf7958a23bf14d0be1247194a1b),
  (0x1d96fb324cd9460ec89a366f66a83731c6705f77f686e0f8743a847a19b5153e51539dac26063f7674aeba4a736d818e5567bd406a84659, 0x21b9f9936f11a732e9e4fe5443c52bb25f8d4871f58a848d1922adae7aafc6c18f22e8b4305c16dde137a3c0fed4c38f0cb000448301321c, 0x69009a02776, 0x3e9692b3b589c3e9103d920e68202def92a0040ef9edd04f2540972af),
  (0x286ae71cebcebf1fac8a2d295695eda0f6ccc0dbfed9076b25d2d3c0812b5c631b1c4bd73648499d10213094654b4b1285e900, 0x14883c79bef0ee7b484794db63d83ed2f6a183e38e3998bd5524b993970d59b8bbe77db58750860a75b6df113400548bb4002a, 75069, 0x1c96168d0bdd9ff4db642bad9db649e72ca789ce55506ce31e08),
  (0x1e110ddbbe12a826d40faa6f85fef61590a00176eba27f6fdeda7153385983f87cd5f8ffac550211e7b637cd72f48300c3, 0x2421e9177906d4d8fd7ff3ddfa330bab61eab7e2fd0dcd0199d5803182e57ca38228ca57d8f91368a6fa0cae71e1a9dee6, 566809, 0x17c84638565e287b67444125905ae60ad8f3ec745d715905ee),
  (0xd6ae5ac2035503c98c26eb9eb3b42311ac70b133b71eb23171d47a8a65a3a59e7ec95010d99fc6758f13c4a674a, 0x34b25da12ca2f7c33350bca9c2761390a1614b732fa04e1876765b1f63657c3d708a8ab2db046c450c8e50f2df390, 4879, 0xb5f0bc5cfa217b9b752c0af3bf43b83375d8292a869409c),
  (0x17962f4db903f7e21f123c6a3a472c2b658e74636b469a350131eb46e9c2e2e17ab92acc18c9582700edf1cfb2, 0x3078c28749999e8fd4031335682bde38db58b0e4b4b2e1d3a4141e02f7c38bbc0a67df1d596eb1b9086befd6d8, 42, 0x1c2efcbf3bb76a865b0f1084f157b42363a7729986760d),
  (0, 0x97df57ea27ce6e2bd7473bde070f04e78c6e924612ca0fc7b3f63054471fbf513a33145849436813776468cf, 633, 0x1cfd12dd0d7f0180cffb773262bd80f006ea4efc01922),
  (0x4928ac828871710a64ddeaeac09511186f5be97e0c66eb752ca9e625c42facd857ee88aa31dd01ee60b291, 0x8610a7f383f32741b1b74705fbe5c60a4c38113ab2bc5135e2bffc171163ad52165a419c7b9982e91732dd, 225, 0x2d6fd3cfdc5013db27d2b5a8641b9d6c621fc5c56b0e),
  (0x1be74d4f63a4b7c37672c125f8044cd9fa11483bda04d52e6f8ae9bb67c4b8dfa24bd20878ce63df72df, 0x360a7cd4fa2334000664e1a0f5709e502edc041a9a795f605bf5844b3bf9972b96003a87139c8edc406b, 4700, 0x1e7f88eb71dc11d30f8127112d45314b6093a6bddd5),
  (0x4bbf3512f03bd0d57e9133655dffa75e1f0aef70c70a0981ce0435661daab95e4406825bcdb6194aa, 0x7177460bf524ae908de08f0a633af8dea0e212485db2655c02847f91b1b874bb30333c0d9e83afa1e, 0x3994b7ca, 0x5540df49efcae3347cba3a4f867f611e312ba73c5)] _ (by decide +kernel)
    exact row_ok 55 128 b0 (by decide +kernel)
  · have b7 : Nat.Prime 0x11890280fc95626cd6f0c92a1897246d956fdab4e66c74e2b4eff7f0ed12f90786c223b3f5e1e9 := Ecpp.chain_prime
      [(0x7d3b80632f3b93b679bec7ca5730c8f1c69875a17bda14db8b7613258d5211f7e9274835c600f, 0xe934faa56dc2123106ec06ebf248c840f00e86b8365481bb2094e528227b4b707cd2970dfda35, 4, 0xd1da8358c31e8b46bc8c74bd5725fcd75a270bb),
  (0x6ace6db19791afe47a1b86f49bc4f5b187efa9055b622a76e3133f6ae79aed4ec9286e9038f7, 0x42d91e625b6f4679f7083e3da254d16e1ed78ce1793240989f9f8adbdcf06fe4dbf1978bd0b3, 72693, 0x409bd4aec99a9a1236422104bf0d05fcfefad98),
  (0x2b0605e219fb150019fdbb2c19ff52f37040d761b2894fcb9065127e6518e5d9221cf201e, 0x4481bd7ba1a8e46045cfbd73ac771b5586b3b30cbd4dda486a23779b98fe765b525f10d3, 112, 0x656b3e3ed4cc94cee3f23aa3969a49d2533),
  (0x65127abd4711c45fa716d871b90a3ee63b1ed9fd4b3a0e4a2452f77aec7c3352c05e903, 0x605634ecbeafae40dd102d6be993355887079f1d3d314b9223b4ffc87aa8519e49902d1, 16, 0x8d754805fc50c0fd44581ab451f190da0be5),
  (0, 0x400339ee9e073c5c8452b5b6f33b89adb206531300c300abf9af21c7d05d159baefbf1, 436, 0x17c39e99aacd612febc690efaaf4db90fbd7),
  (0x48783b88110c515e805f3e03fda14517b27216845e5b1b1cefaed435648c75e5c7b7, 0x2c8d874e7652640be6ae056e5ad49417286f4d7631e16b209eb160bd472370303efe, 19952, 0x106805d9958c3d365806325cbd13915d3ad),
  (0xf5cf0c088bb6293ecfa7e6f9b600e9f6d5da7ca84a5c32c08a1b9dd943d9f31d, 0x9aba7726d22231eb92352910447499c8f3fc8b9b28434061d90831b5c82afac7, 0x32332812c6, 0x22b36e15a9cd2cc819fdbfaac6f700c83),
  (0x49e05a489cd8df544921e45844f32ec28106e40666dc55da745e37a, 0x376f73a85a0a374860fcd9c14e97b7aa85d62d82564f76aeec44cb3, 0x12f33bea9b2a95573, 0xa617a81bfc9364b1ec753d687692),
  (0, 0x3e250817886751ae7431c61e98440b24889bfe2, 140032, 0x50a51f327e5a8f70450f),
  (0, 0x217cb71bc72450e1144cf064e36b2f3ecab, 0x1763f16d, 0x363c3fc08f24e59130),
  (0, 0xb51eae822a427e5cc8261cf8e70, 780843, 0x1650f009da0d66c),
  (0, 0x76f5619fc7cdb83d408138, 0xdb58171, 0x12afb1a11c12),
  (0x22d12db76254c147, 0x11cb2974d0946d43, 0x29718f14, 0x14bfde927),
  (0xbc83cca6, 0x61ee05b7, 22400, 123649),
  (97719, 67514, 138, 629),
  (429, 517, 10, 179)] _ (by decide +kernel)
    have b6 : Nat.Prime 0x5ff9894ee137118fa916797d7382e5adb721356babc2416c6af3981e1980b5b3bd87459cad6d1af472c04a3e3e6cc6821b346de0576ded83b9 := Ecpp.seg_prime b7
      [(0, 0x44d220ea7c1b2784a81cbb56ead7d8adb5c29bdcc52ab1305d9b4faa58497e1f88752f1442fe87c01cb52d6199920d0302657b648347ac82f8, 170373, 0xcbdd9bf93f7aaf0edfa609f95c71fa2320a850669260710882c823020),
  (0x2202825c5ea4fd121265d360620faac63ae5212721e3d7a4379fb013260ed404df05cc64ce4c80625fcdd528af09079854d74cb5fad955, 0x1fabebecfa40ff413be3210c9c1369c38c719cd0c14652374f17adfe57793881a84fb55d240fff09a5b6ed7330c63a383b8ed9f0c6e9fd, 8, 0x593fe47d72f3fbf06497a8664d691923dd0e0b9828c8c84d6fa2103),
  (0x3e67ab09e5912a6b3357c08e9b5422944167850f9e625ecc9972af4546b2b6bb90b90251217276b7b504a0aa0f3930279fd3cbdb65e12, 0x1050987e83af75056fcea97432e29ab3a9a3c823e948f31e878d61453fcb7540bb46a541f12a69969a2b47425d696aa71d3b387506f8f, 0xf4e66ccb3578f0, 0xb8593afcc1d93c9036e95ba6aff72c4e466b47dcd00d9953e1398c7),
  (0x425a306f819503bf0a13d1dcfbd0c0af1a331656a4ec8525ce94bd1f97cf2e99e084761f8be693d432d1e7f9b3d69e7, 0x2f2077d500f298a348aa6f5a70bdd1495a4d3daa1c8656a47208fdee17dc03a88f2ffa9c76223e03bc44af62346776b, 383, 0xbded3c4620d16f79814586e8131cc42acd62946b8e428dfa),
  (0, 0x2a20469f9ac4293466858d8c6510735f7987c1e7be81440f623b24b6106e2fb7f1691224454420ed31921d6dbc5ae, 4, 0x29c41e7921b51190598be38ef7beeb49b130808a9765b19),
  (0xc0edda10f08c0a2a4a95bf9534d7c98335a041b4d680092aa7c38c26269c3a7868dfe296e4e358fb2e397c1147e0, 0x5dc36c6c11a19399df9e7fd7f86e3758b2b30987444f5741c27e72fe261f8eb92a419eb1ab915eb48996e2751236, 98, 0x4a0fa58a4a70a86a0b4d8755e0300a95578ce7a330df63),
  (0x1bedbf284571c98fbc05243f93f71266c0a5fdc7ea4d72f2b0f50102b476048f7b5f6ab10c09cf6682ef084ae26, 0x1e654f581215c6162194817259fe6329b1bdae9a51832403dceaa1951e7d08578d09e56118ce6ef6aa2dcfce11b, 0x348982, 0x4d0bf5023271f326561cef0555f2d0c3f3bad33f326f6b),
  (0x4c6d8691f563d719e751d84924c854e0608106c3e344662fbc261cd330d05de22154274d74852142dcd83, 0x6490067de15f0c01e3cd2a8e5c3620e2e181937a97e6b3319178ac0c201e7e72fae3ad15972c8faa52ded, 131, 0x93d742d8949809bf92226d7e2096bb3da4c1a1b99d0),
  (0x6a36415cb2a57d7c8f74b47048d4c549abb8600bc8ba1741995ad07ed49704314646b8108f079312afb, 0x124494c58a8eef7e6e80f477c4e7ce51a9ca29902b9c928905878d8706b2edeeea383b74e3390c75a5da, 28379, 0x17eead01c6de843262ecccf9e160c5b87ed1e9b5be0),
  (0x57a53fd3e963260c6eff60d9d4130dbb6e48fc710a1faf8f587c32362fa2d6dbddaaf5271a6b4e6, 0x1dd6d97340af0ab6bef9ae5811d1ed6502a9d558d9f391e5a1f31591a24c7fb3dd2fbfb71b607051, 676, 0x2656c816b0f2e9e5710261668d9c1db70c7f0563)] _ (by decide +kernel)
    have b5 : Nat.Prime 0xeaafe83753160f9be36e7af65e112a43486f2cfea2baec15c1e85e2939133f7171e0d279ad429cf75ba132abc5e018270e9b72f3b01d2c662104a76f5cc4de5a35a0f03cb264de25c1d7f := Ecpp.seg_prime b6
      [(0xa85a5cb3fa3e91859451ef51f72f8771aa8ceb7b94a04b216660d80e64609a563d869f0eb8eeecc9685650de0bc6c5c606e8c5da7ed10c5acee7315c3e85e585eff13ff5d7341918fc8c1, 0x4714638bbffb1bf51ce00aa9202208e9b74b245c0d5c2b9b302f5443f02315f6b42c9345c41bb7de19f92f788e6e60b57d2cd8c2c59a2e4254a2abfc2296e5b6b2aab30e0c17bff47e0cd, 0x5f56a1344, 0x2af62a9e52734923beb71e731dcf4fdfd474e10b7b318c2118333d130a1e27cf9aff3f49abd),
  (0x96fc03c1b945e5cb54efc9a49f97137d8cea729735aaffd23c993352c41dc58b7188461e2e63de070c42fa3b9f80ba41d95fa484cb1794cd8771f222c0ef6481cc0b3821eaa3, 0xf56268468879c61ed913088e4873e27cfe940b976328c8aac9edb094743f50b12800ffab00b5ba8a9950a4ef49687a0c67fe338f0b687e2cea2b62ce04a289c6c77c25f2438f, 1079, 0x52d296386f19a9876c6ea57b6f9adfdd0526acc8df4860e2438a9bdd7e54d138aa31b66),
  (0xdcd7ea617e4cff759bfa688224561f4f56dee617dc6aecfab79f1c8166c2c963f902c8ae6c94dd7049b30efefa694585089835931566e9c54e95acfaf500af4494847e92d, 0x5f49f07ec479392401de7545ff0259c60f136a0b63d84a25ff4ad2c9cb6eeaef007c64c43178b6e5ba6f2c7f6d3512dea8f912ed133a7adaf2635b8864e6344f8cefbf5a66, 1208, 0x360941ca7f49238513c1f3e69718e626ce026383528a12d18ff958096ec78d3021ae55),
  (0, 0x17277d4f00e63d004162c56a709354d01d1a4cce2ab5e1700f294aa93e1458fb992d9d47c6b236c8f194326f334b85f31876dc4a133fddaa261b35df73e72f0becb9eb5b, 0xd25493, 0xb3239af55a35f747717efc81731ead58ec4b479a56b1c3507a4238b6f12a0ee7470a),
  (0x1ff9a2281e7cca92ce1209d75da03f4560a42e3173de697916cdc58938399ecce9e62fa5414612a47e7bb340cc6b51c656c2cb7d9ac92949efec078333e4704f73, 0x1efa55ac80b4ff0afff8a1d4499e4b67e2a05c69133cf09bbdc134b24235b51f885da7137f388e88d09cc4f30e8baddc94ccb5a2b662cad2caf7689a37a2d2ba51, 0xd7c295, 0x13a2e270c514271cf292c5dc32bd4329da4fc82f2c9b5b7c76c5fcbafab36f7026),
  (0x1a0957e71b2caf37e3b8444f130ea83013c82dab5288d4411bb2d10e4610fa9977cf0615410e393c3a2babcf33c524f565362037682ed2c0e65b90562310, 0x1555b7557be2202b8968e358f3458a86481235c37b3c50b994ce1999c0ad4effe4a396ff7b7a1353dd59d3d729a679acaf3d936d7353e480d3cc856e1f9f, 0x42c35e6c, 0xa6b66c803522f23711afcb7ffd6403170e14179acd2730d3258cbda7ac0c09),
  (0x696af2a997d259c81cc4ca85c7dad49c8f058ccbe21fce6ad1422cf208b9cbb38df4ce51e11f87265cdc600b2ea5da300ac45d11aa2ba3fa1c58, 0xa14e979dcb43765822e56e57f24ddcf870b6149107946a154eca71579ae26ffc15b658b5ae5663a1eedc8cd936eab765e1a8c568c1ba96319556, 468, 0x59cbdfca67f6c81d5bc2e47da7f9c82c59130824dea4f1df2d845a3057)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x9919b732ed85363c90812cd73c856122fc582793c00cf6c530c9912c9372c5b308f0b5ae0750018dede5be1ca07117c990ad8072b51ca7d45503448c41b4810474ab3a45e0a5bf4d540a0c4c28723ac560207181ee70d5ffc0295 := Ecpp.seg_prime b5
      [(0x446c488550136163c89f27bdc85245bea10042292f3bdb0a3ef5415f2d92a28aec64b15c4f1d63a20e5463e0541c4d1d920757d61799fdaac808eba0bea6489c6d3bbaeb196ac9cf10f9ee6e6bc37e8476963267d5ca8839ced8d, 0x36e1873d529aac0cea5448e55034ff353344180bea1ffac1f5318b598d43c451e3629864ad3122e2a5af1f8191c5eb0e428610fab236b2c676a41bbe4587637f7dbc1f68754cb51657253701776499c72d017cda9af2cff02081b, 36, 0x1e812ae87331ccb9624611cfd7e41477d8d8ac628ba3761eda57e371c0b51ed7ef55e31b45c068957e3af791ec7),
  (0x24c70148c464ea33be2ad454b8c533bbf579d4318d7e8dd811b1de88b601ad75c22e0121cc1f82022e21422a5f61da9d316df831d8d902d35d02f0c4805aaf3fc1d18264a0970ef488bcb88e733da7c3840ae131ed49204d0e5d, 0x2dd4d0344a1f4b05b2dae7df3408ef32cf189e12893dabd7ebbf4530c76b58ba13ed23e7739cce5cbd4068ab92a9037ce4ac8f38ecde6a37a161977d7cbd73b5829b34225a10211828c0bf512bf5b82666667170f0e2aad0d60d, 10998, 0x26e1afd4d29b4cf85fc79ed9eaac50aa038920f395ac66b4c1296832b8303f7b13159730fa3feced855ffdcd957),
  (0x9ce8e0dc046d94953b88680fd97d7087ccea25264b770773c56f69e36dd34195c1bb607b0d2de99d635f5d5293f0c26d1fc25ab1e30ca8c5b5f960fa035e390ffeb114d80ddced4377fa01cbe026cd75054981c831d9bd3, 0x12fafc07e9386870c28961bf64e4f2232d3fb304e0d6f12c6faf680c8989e93c283638bdff7cb67648342795faee3241f8ab1e8a78c1acc1db9449f90b3b61e1171ee788833c4bccd295e4ed6600c69847b96bf37e08ee3c3, 0x13d792c3b, 0x3845e4320f8e0808859ce76632be160be46e4dcb03f2bbd42ea0ec1be98b0d516e154cfacc80ae6ec20f32aee),
  (0xed03c428aba511762b74c0e0be0b06727b7dbdc6e6cb05bd254db851f28364c48b2991a4030617ff694e6fc70e8c170b1f7d215610877f182f20c8c8554ec7953376cdcda4df269439e90fcff771eea23c3d9d21, 0xb3f0dad2c452b54ffc1ff8aabbbba1533aa4638140250029acd6c992d2b2abc41e05a459b9c57ab527b7db9d2cb3f78abac15294822a3029b87650899be61235a923b0e37bec62f6681da3988388264620d280f3, 134, 0x42ac99d64d5dffed5fda54b40e32c73ccb51397fffc1166aecf882a2b92ed97ca4f6eef24a57ff5263dd1),
  (0x26f8e242c1b255042b0acd90cb1c6c957514cfe7c0d970ab1978872d70adcc5000e30e1474d3e2d4b527458197b6605532243b1e74af219d8b8fd02b3b08b8e6eba563b8d3bef9b730cd275bf318476881bd017, 0x81a3e77610020a706504a3a5d311f767f4983e41c5ca6a91cbd4932e66619e8ccdb92646a00e2c01cefe353c06259f9fc35e543b1a225c725abdc22b3df159f25cd00f352bae65e7bec57310152a42aec507b5, 0x4c8470d2378, 0x33fc66dcd80d190e7df82386f3c41fa79dc04e8f53ce592dc53a5bb03d900622f6e36fe3469e766005cb),
  (0x2df0d17b61fbf0299b26828aab029eeb81118277d9d49641c7d86d82d93a9b664724ab75d0641547ad230febd7ecbdc88f4af1153dcdde47a77857f5ee2768e1e49b8fcdb9939c898b32a86047e2, 0x65f836fe2d6e99b44000f6d91a0eb84aa7da517e45dc7cc03cf6e0f6f5e651140c5cf497eb14ab38247cae53a5827379bb19d4943580cd4e439173e31f59e1f31b853bff148eb87d78506fc75eb, 0x8e799cc, 0x1c90489fc61168d6d6bc09a1612ca97bef3e2f15d8a220ac78ac4caceceb5206dc46924a7b4c743)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x85056a7b2cb15422838cb30df3248f784e7b14819691d285eef8a46ff5c68e9e38fbc3804e9526d291b7bec0cd50dd018fa88b1a8ec4a7185e22e96fb867e4b1b63ad79491e15f1b97bc309df9166e6efd73ba3b26c2e8d32268d25aa0e303d93ffc7cc0ca9 := Ecpp.seg_prime b4
      [(0x7bbef8cf7a7ae049ba4d61c76b49d9b89981d1fc46b895b6627efc815d2992ca1def327e840c2b6ff12738e45efc6bb8be7b9f1d259ebee4bfd6b1b86063babd5daae7dad2f3f97aa01b10b6500a3b15e66a3d7a29434aa3280599074759a501753becb73fd, 0x4a858d60b12ff253af055bb38ad74d546a72efdb40a0b7dcb8370e657b541720ddbf6da33cc51f5f7ab71ccbafd1dc684bad78b8f3345e403c70f9073df5e638f0ce64e963c9aa6e1f3e0ff2094542280c0cf126659d1a792ca4ae9883e9ebdc485d6fdd00b, 0x316e1db0e4c, 0x58547cccddf31fe85dc4e98c95dd141d883e2dc7b30ab4926c9da9e8347a05691b45e926027bb5668b52e9aa1794b61e8368cb),
  (0x1831027395a63fded450dbdfb786deed997fcff16acbbf877e61e0d94b007a9851c0709ffb6f234edc8b7fe7d21da40ec76039e23186b3899ca22cfba561b92730206d287835e6d0aa0b23e6e7dae0966e231c059d1cb6631ee3c30ea9921bd18, 0x937807f97a75cc9336b70ed81eabdfa7d5bfa38c0b67ca2f38ac509a40d9aa1f9bce362614b430db9027c9725185645f32300276fe4b5d53b155d8e4469cba5dbcfc010d06e8b0dc6aad5446226eb81d1baeff2651384fe64dd824fc2a12a808, 0x43b782, 0x6b75d6b3069da26b2add7d29b7a3d69ebeee6554d82fe72e6a7d881cf456649327e3dd490adb1a65fadbfb48e22be72db),
  (0x74423b6c9f4bcbf0af1ab5d13e9c68e98b01bb9784570c6515e72541643b1659e02ef2fcecf44d888c883a779f7085bd9f42db21fd768b8524cf89b78f245d50720e402669c1fd52d9f71c094431a2567f0237eeecca02a8f67cda13831, 0x31e0d97f7d7cd3ae47144b1085c6c944cae979584ff20b8cefa67c45719afbb777ce02aeb63ad0e1caa1454bfdca79ced6a0352e184885eee6c599ce50f44565a70ec0464d9263aa80917bc555f3da781199a3dd889d1ce4570aafce6b3, 79, 0x76dd9cf737983b434eefa256fc4b250dfa98fcc8b7790c0133226de1660e3833e586057f33752fa9e4d8aacf87e0c2),
  (0xad7cacdb0afdd6b3f002f13d0eda59431700523e9754989b14b8a69604575aeb725646a0dab8434c85bde89f08612b907c6d66d776486451f8e3dd2f9b280cc1b8d31ecac335a71dab8eac1fc83064a306cd72310e47da5a5310071e2, 0x166ffdbb2fda5cb63ce739f6725e99d3a9180948c32a8762e7b3acf6f245ecf06438473f6f85a68911b7410f678f4be2a40276303f45b9a333d9188393220e671aa816411dabc7ca1810c001db4b89520dc7a7086c83851111f59ff589, 4, 0xbc16ac43b2c23f0592ef6eef3c486e2f08c9df742cc202edd4933924b282f4967a409aed8c71dcdebfe9884a9f46b),
  (0x1c7d3af22516954bc4254c00fdbc47df4418a1f4c8feda3b5414ac9b2bf5d42ca81faf70a5db6ada5b97d9807969ac97cf02023e82e2849bb7db4b43763f273e0d501529e80b9f42ec721e46e1a3808880224da76959279a4f74e3eca, 0x42bd88dfd243029f843e1196feb8c78421b038c19a9da459b299a8d0908043052a0f791fe9020dc992c5853366d2543a44e80dfc1932dae2b5a16aee5fdd06e0725ceb5c867d6b914019ef88c9546f7f8659bf1ed1818a5b00b2bd6c7, 56448, 0x45b65be9b71abe5528bc623096ae2aa1af59eb86df6ad7384648042ba8eccbf5abc8f7a6eddf1001b485c584e89f7)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x3fba7f12360c646d84f593d29ac61cb2da0b7f0f2a958da0c7f29b66c590afeba8620dc79021acc90e8130bbed94bb1cc845aff6ad089f490debd70f57ed82ea696b4521455d5889d8d7f48bfd01886dc7d14f893106701b3c442d3002ed494d676a820011ff7ddcb949de2d84c7f1c15bb2f7 := Ecpp.seg_prime b3
      [(0, 0x2f00b905652f34b46cd22c38f25066053582eac72467de36632a68d6a7ca2106169421d7a32a864637c8af1e422e232fcca7beb7c50e971dc4ff08820fa3b523372db0dee0481d9c0f5b84e622290fbd3b8964440822f2f4cd4223433d238d5ea4f019f604090e487543e35f8eaed6b2027e26, 0xd47cb4, 0x42d323c380879674915cfb054d8a65b9dda93475baabc9b43e3f1753b037f536e9a8c8fdb1d16a5dcaeac4ebc2d7d15f341a279ef83afce34b5),
  (0x9c65307a071cdd8480a0f6a0bd472ed1161490c6248d7a0774abaf893532d12ad0bffb15e35b6d030af870b446178d6d6cc192966d433f8415babc4a8883ec695e37ccd084543e479fd1d1732deb40460729d18a70b724ec9931bc4c1cf2557850dc64f12c45ad11408a7ab7d86c592, 0x1ef83671322802138f796578882814df4fb4fac4d944734c6a1afe1252fdaf7f8f4559479aac4d3a1ee7996d589a5193f3b1cd9ec4d0893e54f30771674a924c1d75ae8ab0618ab6b1aa1f7d9152db784503630c4cdaf0feba207d4e93679522cd4b763c09e275588f1161ce8cde345d, 556515, 0x14670962eca0d9a44f6be755e41170da12a720b4356f632a51ecaa762caed896a38c6e3691c116d71739970571e15a24fd30ae5b64f63882e),
  (0x75c4f7a5dc5b00cf0d6ba889ce8b35bc9ee1178fdf06b67e1aaa1b6fe081366679e2cddbe1cb4006467ff5d0898fd8b1027738b23201ebb69fe3934741f8dc6e93aae7ac9456009ffd83777b9affdb2c6daff5527f1550702222b6ed3fc93189cedb0dcb4d7e3cc839b52cb230c, 0x41a46896ef0a4a2ef0e4bada82a9a716b11f0586a9c618fcc395943c57c7e2185e7139730205f30e596a496ba933c5e2d76d879201001b27a8bbb0b63fef83837a66048f25ad94269c1388fd920d161b6c571b7eb903b3f76fddf723e76fc45b3d9f1a175d5774d0472d971e2e6, 0x2398eb, 0xd7e381d2592caee66e4be18ea31f6c759fe938d3d5420fb27f6f78bad4785d124ab567e56d318d5bfdf9c9250fb40bd18080d5e0e1b988),
  (0x2f5271da523d3bb9652cf63325bc7bf56002ca70e4f72d9a8c57a90d7147d62ebdb45e623aa2dff7fd6b4d692521a76e7ed9fbd2ca2a2dc3cac07d19d8d21a5e11f82794e6cb884ed5f873ebb337f01321fcb499920c4c666c1973f7bf5218c30e9bf119acc130a59a6d54, 0x2d98b284ee52c6ce56586cbad753cae3f66dd4d05517b769091596ec9f0e5978fd2510ce72b2dbf56cc98ca3a9d472cd1cd419573a14eb0d1eebdbbe59fd1a7b41b564e111918d0cb2d60813bc94fe81786e22bb34ba82191834802a5d184307c598b389d889c018a5ff4d, 0x7d23142d3ec, 0x2fb36bd6dd4a1aadc3e8badb30a86325d4bf5dc227fbede7c98ab9cf83cc6de8bb6cfe1c9fa679f91ec46b0eed92df81187b5759946f)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x9af71b1a191add24565a8c09d6d44d0f32958c02017effdab5c4adcc7a57da14ba9adceac1a6edc1f5d2ea33c414b4a9e6745fe305eadb4c1fcd0cc57353b8dd9efabeb0de64fd7d3e5d1bcbfbd2d7b21d404b75b9d529a98980cdbadc7e7c6c5a485ee04549cc9203dba6f88b0c8ea81b68cc907145327d132bd8958db1b67 := Ecpp.seg_prime b2
      [(0x542174c486f9ad27e1a3936843e5acc3bd9a1e8305a4e60373f2de02427f3d6981edf699f7778f45a97487912ba2e68b53fb2928bf42b8f6d36116ce307c5b224c4755d9343e5257ce8cc411602733e9d1e30153575d80917b8b39e44a375d6d2f64b4a43682447f512f88429607bc1282d743e26d2f88beb35fca6e528466c, 0x146fc5a554edbe7870c0b96818f3761721c9a7f4a72ae2c64ce403cf1bfc60aa3d94b3836d6e17dc202365af3d73b60197e93394891421900f829decadcbf0a663eec02a8e33a0a890a9b3c81bd4c333864d6b0d5eb7853ef5dd69ed3b9e806e5129995ddc930b162daaf184fcadfb5bed340387ab464a5e9c4d908e2f6105a, 0x3d49add81b5c, 0xdaf13838b7dc023f838a90671c30d7796e5a0c795978f0bb14d96be5858f9e0008acc24bea07b3e5e2e0bb8b122cf9ffc743d10f14e7551a483834176fdcfef5),
  (0, 0x21d33ef6d55545429b9e0d19961e1123fc8a4be7476e8781fcb0ca569c2db70f5177612530c01f55c9c434d61952c6999fc8bced459054b4333aeedb5d165ddef6b23043ba6e11ad3c4416479ef465adbbd5929258776238bf79fc1617e58e46c1c485d926881cb9f11f18cd8b5e9f8f9eba7ab66fabf9b489b, 1281, 0x9f089d344b04281b09c9a0b7aa96f700fbb685b894064b84a79000632f894eb2a7cba3154d10540f1fd9b95dbbe83ad05b1a5dbc70374ebc7ae0c0749e),
  (0x10bc21a6dc1420b714a336d0c8682588bb0562f83bf41f324dbeb2e357d0a814a62affe7818b4c8f60030a372dd07c1d189ff165e3acd36cb972648d91e205aeb01a754cd71c2d5fda162fe8ee49f9a1b7a214a109dc962519105ee42e6b50f3f10821720b81f454ec53bb40e647f39535826f0d5629e1da, 0x4068013683e04c4ad57411b7a64587783f1d56883da16ebaaa5cb0082d25a5843089f0f03fbfe737a7d48ad279809696f996c84d3e3c2667097cfd66f673e321c12ae2dbed603e4ef9c82e5ec4f17c2421ca9908205842e38798dc0a31edd72a68c7e3ec47c81a9264883233c74a716321ac4a9f4d0008715, 136877, 0xd90f02eec0dcb7d7f0ab7dc75d68fd42252c7b8c4c3f45d95e912a23346120baf9c99312a4cd137111c92970ad6a221cb0fab462ea997c7022be7e1ce),
  (0x79fcb3ad61d7dc002e3cba42bd203ed7404ca975cc9d648e1580c114e086f099ebd2309c787f53b37d3946d0d60a7f23459683c0aed968025bf2313681eda926125f6f253e1104d1e38012d8c4ccff5af472b34ffaec7f06634bf17789a6a7d929db2412a8f4b831e68d2202131f5d195192ce179f14, 0x273a13cd294b3d47ee4fd617c921eeb9d30403e3b47cc82067270e08ed65a98333da8b27d3992d74ab450a0d580918306d10a6b8cbd5c9d5b98d9c27dea761b1d20dce834f4e31f18fa2a4b40433ee798b6617335515ce128af25def095f563cb6f7a686d2746959dc7fc6aafd1652d32c8f0e5faed05, 0xf8cc450, 0x7eb7b1af6d81c3664aa4006a087b7af727441c9ba78e3c6312364f56b2274a692ecb2f6a91466279cc24500d0ab88687245428ce1857f106fe2522f)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xe15e73db5eeacd6fc5b7f6a5a49f9e5057d2c0dc232d20ee1c7cecf78393a054b84fb1449f55d7b83af1686d95f77ee94d4e6184c296171df6e5aee417887b130d6e9cbcd3d7e30b0f170a7417c0d3cfa89f89a6e0a4d83902a7e18b1e52474c8b417677ffb4580226457ba35f817fc553d93e0ea291469efabb766f9283b191874bafa43600f0b25c98a9 := Ecpp.seg_prime b1
      [(0xaca2bfc86b27e10439e195caa089d0aa217e915db2395d77edf702a93a33de5db2986c4a01231600147ddb6aaa5b6e08268aab232d06ef73d3a4094293b634360304f6dba079598184a3c0b49d5b1d75684482135a2e43b9535848c1f3e3ad99578b16bb77d252500f57d99e5bfb1a232387e35a33850abded7bb70da02b54499b2e1b7bbafe447ace9bed, 0xc1ef4addb5c208778ac7cfa69a340b5e7f0a3ef245ac3aa549e3e6f02e20d4df620b983dd690f536d40fc55173be865961acdd63904f0e9efda9a3bdb9c0c1c62a383bc4ae244dbe02371943ee1a34633eeb5c6715c25dce026859af1ac97f5b70db74497bcd6bc0950b6899c4abeb58445a319c7d5a7ff6c8bd9d884c02f28ab7a4e5b8ef9ab68fb48c20, 281, 0x2f3d2c591ffffcc16b96063496493c79780aadb5c63593e72fcfdffa64add4b16bd829d2f02f84779bd780aff5b048bd15fb4cf65f64602906894231b6271d67a1c60583250),
  (0x9e1fae925d9190ae0b9e47cb9b99ad140b1f4efbd77703a77264647f80f95f2a3cff8ce1a3cf6467b419e3fed763a4c87dc76e7870f875601c9cf505a5d024c2bb8597d7ad879aae13157fe3364ca4fbdf984c5e569cb0d57c790933cff56182deafafd31d856211db6627b739c5bc0e5b884c0cd655bbefb9df0670e46f2dae3f0f1d916562052cbc41, 0xc8405d3f8ef1bb87b75606c477c8cf423d57ee367b10c6defcd0b4781582c812eeac669ff57a8392bb4d89124331ebce5bde9ca03d4eaae67356e69e3dbcca0c12c6212ea9eb210d6d5f16cb4c797416a4bcb759b6fe7d3a82db817fc02b690fc57650c8cb6d02ec87e351bcb5f2321da763da1dc762d41f1a221bea4b2a6926fa12371f6422e2474c94, 0x16755ea4, 0x2e9fd3326c0bc4ef6cae22e447b9348e6d8a615943e9602693a1c7fb5cb2076a85263c18bf41c3313a7a470e7a0b43fcee7700b2f436668a2dda7b537672c8c1760bd139be3),
  (0x6d5020296f131e9bfc628673e7b171e7a1a6de86ee99917d27d21193149a3294779048ed03202ecf4232957d8bcb139ea70132dc1e90d56a1dc9ac834254cb5b26610c014d76269bf448ff18c5e3af6f573a390b9e997c96b17b0f65e98b4a786e0c0b3a5ac2ad15151404b76d74780901764d17b867093f6500889cdefdfa0a2a4a2742b6d3a, 0x8bd825654aa88ba06d3e19c4935840a5ac9a3c9e914867974760f10615630647a96f36fa3032960aa729458ace6f423e09fb1a66f8b4e9566375faafdae408f406df8ab684cce679a3e88254664ce3d827a41b660c8d24f34a9e6cc2cf3aff54dc909e382bab2f05f35c699ab9370d585df3f438dcb2f6fc51414d22e181d1f9a71dd8d8a2b2b, 621264, 0x78d498e0806e3e6b14cf575311309f275c28d70e280a32317ea68ef75f57b34ceb762ecb0f2d15f000aebc90e3b95f554319a90bfb9bb071f123406d8c32918dfcc8dc7),
  (0xf1c23bca726b70ec504b37ddf85c4f787bd5fb2a8d75d51e93f448ad9ccc41761aff52d48ca78a30f0a15621fa6cf943c02c84604bd60c85d4de4bf10a667c4e36da73fd6d2d2298c6b837e7fc0e54d3efc61a631d18f8ddbc396917f74b602f551f043fee3c906b31a7f94e95c7beab8b931c24446f77a90f0f5acd185d86524add1044, 0x92b3d41ae5530e2e50b64afb9d2098fd0bedfcc37733c1ae3fd99b176ca29ace571c3e7fdb1672ea05391a465407dc48a4b01e6313308feffd1d1311cec6a248b741f1d5e70ee2d5c20ac35b00b07ca5ef45ae192fa44d4774f317c48fce1f28013a3d89510033ef502403e71113085d308e393d51f9e4c954044bcc1037cebe4c20e0b4, 0x197d8b7d3e, 0x6b614dfe407b659e9536284fad22164ee2eb6b4cafad54879e5cc23e9da6c08550b69c0ccaaeba05cf4ad3af46913f2eb6bb16a5ee15cc3125886a559a7222eb8e5d)] _ (by decide +kernel)
    exact row_ok 245 128 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x79b34bec9200a8a715f7ea01efde888d853db4b8dfef726d9814737033a45928963b9c67841160c5ab69fd67bd9f := Ecpp.chain_prime
      [(0x3935bd7dd89bfb79782f658a5f99c18ec677a28faf78a18625e218624292ff3c5361728da4a6244251d6d1072e9, 0x375a1f94f2767ea7486012bd68dc88806944588efecb631d24422c0201e6355d6c0e5470680dcd0acdcd499983f9, 0x20142b41a444, 0xacc706d43027c74a65234dd0d682f24604fe869e85a69d),
  (0x2a905b9f01d340d3c8397ece49e6c9cc754d705ef264ad25f863349f811c5d4a7d952a4b132ff675d, 0xd8d5e31a628930b5419898c7a6dfe72e5acbd8b7229a745897bbe2aff0bb516d3495b6f82cc87944, 0x1f72894c7c, 0x2a6737be451eb66a51e896b55120ff2f11064ef65),
  (0x175117e49140c0b489b8accc7ef58ce4b6918aaaa1292c2e5ddfc3885d3a62eda4ba5d88, 0x555b969881fa62a6036979ac00c02e66e924ae7c89e44469dc4e52f59f3197a1169a89, 0x163420, 0xa87db61e13cd374687d6caaa7d5ccec405e1),
  (0, 0xedff41d6daaed3756dd3a7bbbd6d8d13b0f87a2f41046aca95946dd6bc20be9943, 10444, 0x2fb62abeaa6781e534506d111852a97ef5),
  (0, 0x550664f684ca50921025509648c2ce0edbbe15c6647c631b45d03fb6f863587, 0x4c857f453, 0x8839e81ab9a7576ecf9282a892df0ce4),
  (0, 0x73ccd8a2df6f34b8f6a1b3a738262bc87832e8574eb5ccf7972d4f, 1261, 0x163b555441fcdb8411c24c280a2a),
  (0, 0x50a48c981024d2f53c5d19d15f4bdc23495ce0949cdbb81e86c9, 715984, 0x1ab6e9196622c99b6b08df27c6b),
  (0, 0x3056f99f9fa13230322adec58a55240fb5d42e9e9e15d0c, 156, 0x7ab6dfa45527c4ab792be819),
  (0, 0x42fc1f973e71862349d82f131e51a02bb93de168baa9e, 0x6a1a6af2ae4, 0xf6b06b903c05991f988d8ff),
  (0x12c2505f64f1d444881af2980ef8a80c6c2, 0x210ef9bf9497c1cc2c6106dcb2f579629e5, 358006, 0x27815d9eae97a727cb),
  (0, 0x2612d02443a339f33b0f70d6fc5a2f, 0x202d5540, 0x33af0b22e9163de7),
  (0, 0x2f68a891d4ddf22d78987c6, 23889, 0x6ad2b8c92488),
  (0, 0x51b74225520b913a74d, 0x27ff12f, 0x6bcbe217d8),
  (0x2fae20b0b8f06, 0x1939dd074b374, 0xb6344b, 0x54e3e8c),
  (0x14bb29e, 0x4b7b1df, 3672, 18889),
  (8609, 20985, 70, 663)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x2487b84aa6f81191abc43f2baa200845161e857c67777bbf45fa7e1ab94d75b6c50a8ae5727986dc7347fdf78fc5effaa65e60a0508b152daba43600f0b25c98a9 := Ecpp.seg_prime b1
      [(0x95824ff1cda67cc95e64948f1b1bded4b722f0f6ea7e2a30a5d4ac60bab7bdd8dc6019bbc2930142ab16f86920f9220b4b50897f6c03b6fca59f1bb6fb46544a5, 0x5bf36d55dd3834fa02359e40c3b975aa9da1afbf7126b7c5d5c06a66ac4d6ff2df482d27298f425a808c40e411855a3f5f745f6fafce959b38ad0a73fef46dbb8, 0xa7dfeb, 0x148d77395a9190e03675ba990687a0aa0d6a5b43fcac88ecda384623ea302200f4),
  (0x34783f58f1f905da7b3e2a9a07eb6be23a69d411596c126a27ed89d7cad9382ec337fb680acb8b29726199f13b3c9d38931e2cded0f581bbe5c3c958984f, 0x16a57b451ce6ae8131508930e0c45faed449ecc8b4f14f218a8fc52c23253a3ce6a63070bef02f15cb08594099ce3c7aa9414ddab8aec58969a2be61e216, 0x48227d, 0x1da5f8dae611923a76c2d3c0838b93f8592c9bfce99352793446b2a0fba48a2),
  (0x1a613d3e87f5265053c8aa5e648fe5497e8f6a19399659857c2ca03193a3a84d20f945949eb83888b86c78b4a13ddadf5c4ceb7b9839944298c817, 0xc5a4732c3abea4101628b42b1548700a033d192dea5f0c91e377509462550f1c5d5b2db38f9a692be92526c0fc834563fb1ccac3c5e02d6e1558ea, 0x8decb0530be74, 0x38b51b77643d5670ba9a2b853c218f21d9318def314c2f41a25cc72e8e07),
  (0x5bf26a4fa5b95d07084166da5a6ab6c98e77e599c5bc1d702be79b34fc0daa971693d12d9eed3ab248a9fc2a382931c124e8aed32, 0x2092b20a1567d33f7787bcc74cd6a75c6a81f99175a827db1b504c1d849285de640ef989184be2e53ee3cd429d1bb25958fa19012, 10, 0x1968faf886a04fe5919a0b69922f04b3b3b251f9534cc5b714d4c5),
  (0, 0x12753d283d70195e572e35b6a765b6d2e82d1f827b5bbb330bf1ec31f3925e83755ea92d47f9607a2c67113286945e273ec9c5a2f, 12, 0x59216018eee8e83d2f3af022765a1c32eaba9fd1a2dca5b076c0d),
  (0, 0x2c310f1c55653f3934b01e3ea5d6369878d99c21dede5ac6b4e60e08c452c674a56859f0b587406f090ba6968e9a7077c960d1b8, 7, 0x1c259ab38a0c6ebbe3b64b4c930478f40ab76a2f9b421f6f87f0c),
  (0x1ee8461cfcf8d4f6875d33cd481bffb5df9a4048ebcb7960b56405c9d4c0bbb3828f992ccd2ad691e140090bff9a8398407275d, 0x42d0174f4f6080bb2d457b02e4efa0cbbbce1b4ed5c9008584eecdcbabdd31c7dd0a596f34cefb2963e3f6067083800f383ba5, 0x379f104, 0xd2920961537cac5fbc5dd199f418d1d34291e6c339f213fa3a0f),
  (0x1ce124b13706ecc49134c000efda663bf5784a74ccf5bcf7a1127c3453655ee54e04d11652c43c54e2baafab03a0f8211, 0x1009cac3480a5a98eef0724f4f2958c0ce963df925732346ce7f27a170bee95e38c673c87998fb5f2ad05eb95f9734ed3, 269359, 0x3a93498efbab062bcff7f530ec1db602a943676e4d734adc0)] _ (by decide +kernel)
    exact row_ok 66 128 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0xe78991102ab1b9379472ce34cd6b9284856b66eec0d907f3fec34b8638f13d8aac8b8efa5c3ef89e8d262fda5737a7ce37bcefb4d := Ecpp.chain_prime
      [(0xc78cdd2f6924f5d5aa36b931ff7d4681e4087b3ff8fb407898079a5f406bbb798da433d115c0de4f1ea54de0729fad924ed55cfdb, 0x576acf8f11ee470e159f0d418bd2d0e4f58febabdf0e1d8fc15fb1994cb801e8e89305c8f7b4b1964ab60a5a5ca3ac8886ce7e1dd, 0x16e03f6a, 0xd127353cba5df72360784e5ca5343ff4e4d6a342d9a7707c4fa35),
  (0x8ab36c7083a592cab2eaf467ccf57edeb26e50879663153f9c35c2f89c667df051ecce98b53a60f414ca40d090a8f19971, 0x727b571699caaea27d899ffdb180ad847729b34405015514e17901b2e151fcf8206de97635df007ed35426851d0d037198, 0x1670a4, 0x17eb85637e25a6c8e696b765118b93213c039786cc13659657),
  (0x3ac77986d96835dafcdb7c8eaed18df8297189649f9a904a3612125c8a302bedc5dca95022144bf4384cf778e4f80, 0x4237f5c6c04d462c92bdc278dadc5616d39484c019e5f4cb9529cbce5a3dfdb6381f0293b88e01c5aedda4bae4500, 244361, 0x9c89b1dbe48da3bee03768301dfaceb8af5a46f4e161546),
  (0x10d5fbc5af8e9c3ecfbbb0e1e3ec226731883d4c921563b520e13721a8a62295f295a43ffd3715bd32fde7017, 0x10d6fcadf0c5c40ae2c99051843cd4f19a5aa38db920a4d3bfc149c4e1b4ca4919c1c0864f3d1b1270d3191c7, 0x2e28da5d, 0x4ff52a6833beb2dd9c2eadb4618b2dfcd78ca88298604),
  (0x3071f4584f0617c65ff549648ffc940526e06b711154afb48ce8b176973a2080f18ef07fbc09fd6d6, 0x2f819a49966771d9ff610fa13df539da6d455f3fc0a3a6de121fee37e88b2274e8685c75d4f86d371, 0x1284cb0f, 0xbcdfb6cf663e16cefaa57b22a08d9824fe995ea34),
  (0, 0x57798c535de1795a00734b9110c0a4cef6161197ab037f915f908655511c17fbcfd1ea8e13, 0xc4af7652a5c0, 0xedd2973a902e83f4e943441b975dcce975fe7),
  (0x77f896a3ad9c20db37bcdd0c51c7e3e26da4631c587975af681941992db682, 0x23579d00dc6a622e1f2c601cbe4f235628c6c0f66e187cbcb7fb75ce92ead1, 0xfcf8410, 0x45950f34f021688615f27f5d392ae53),
  (0, 0x5caf4957a15c9c0f25010f00aa89ecb5c3235b347d2358efb528ccb, 0xcb0a8dcca2f, 0xee69c8bed41947b28b3b67fe2934),
  (0, 0xafa3fa68d6036d95d81918dec151ce570caae0583e03, 0x131aaad, 0xdce1c489ac842619bf8058),
  (0, 0x48ca3d90214dda4d0d93b53c7f61eb6f12d51, 0x1d787cc04, 0x3dce7eb8909bf8cea39),
  (0, 0x15a4b91124979b074e32407850444b, 0x460de92cda16bc4, 0x2c1b8760b739a0af),
  (0xe57466d6402c546, 0xe498f126abc6fa1, 0x21fbd7fa, 0xd32047fb),
  (0x896f4ecf, 0x6a1e0533, 22710, 183699),
  (91894, 134548, 84, 1151),
  (941, 1138, 17, 182)] _ (by decide +kernel)
    exact row_ok 36 129 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x10af1c507b61dd1a4032caa8952c9393c0b959a4746e541cb1c897d345d5933f311d580e07fc46b2d1316bafb4d := Ecpp.chain_prime
      [(0, 0x19cedf047d79cdcba0befbcd0ae24914dcace2c0aee1b883fa67bad1c135141242775d00d6faea5f4b9cc2e6d9, 3, 0x579c926044844a4fad3680ad04852d25943d16dfe4ab94),
  (0x2dd5b1866c4a5cc0d9675d25c9fad7883dc18336e0dae71744261e5fa61961b4f20093f210bf5d3ace04877eaf, 0x3097c074b7567cb3344662374ecd30e145f70ed282feef36f8f0c103c8f3b2a8decf35cfd739f5a97cfef83da0, 194566, 0x2b3238ada9f02b26c353f5e50635fd58f86d92954b5567),
  (0xcfd0bb31e526d3e17b8a930deee744464ace39a0fd7f98b3adba7639ce42f5f3d18c836a98b564fdb5861, 0x17afca8a630f540b67f66c22a8ff985e547fac8de8aca7844d26973c0b337ff70af8f5a1dd7269f40d03c1, 0xa1ff1b, 0x138097b763b19fe476eb292ff53845d499701661ed8e),
  (0, 0x204f00a65c76530be05c7bde7a748e9ad37d81e49c3635c98538d1e67c934414c69830968639245e, 0x55f3d8f, 0x46a62d761eaa4681ddfdcfe549d67163fd846c9a),
  (0, 0x7b83fe786108a3d28ed387b9435bc15bede08ba4f8ec361c8e556f8ceeb28770b57796f9b, 49, 0x279c1695568a002b9f780acba812fd6a9c288),
  (0, 0x205fb22495dd01a83ebcd7903e989827f1e32c06dfcaee959a841a7f8a996de76f7d4c3c, 0x8b52f43, 0x2ff69a8b429beeee2e1e62b4324e37e866fc),
  (0, 0x3909b72e215aa6b206d189c639b54b60703c02674700acd8b58f0dcc6aa944f2f, 0x2138ac94adf, 0x8017f01c932c481a9bc47d131921b3388),
  (0, 0x1ec131f99ac0d27245e4c02fb164391d2bb32f871f3563356eb3670, 0x16e0d86f, 0x6aa0a5678bffaacddf4d8afcd808),
  (0x5d1c15a2cd4821c53881f834910ede8fbb4c238be4c368c, 0x3909983a0af585b8ca346aaa4cb9fe42c2eef0fea2d271d, 704, 0x5d6c37b8ada625a5c95f7ef3),
  (0, 0x5aa711be30446838047ebd0446ddcb31643d82f9e5627, 120432, 0xd6990025c9e142c754c84df),
  (0, 0x2e17d7570d64b7485e621d2635fe82aff198fe4b6, 124, 0xbcba754d54166b7805f17),
  (0, 0x3ab5163755a83ac9182bd42fe3059a9ceb5b551, 0x91a4a8969, 0x83c837bb71519cfb317a),
  (0, 0x6650e8426d5adbd0b3b52da9027cca, 0xc3573c57d, 0x57878387c997da32),
  (0, 0x3368923c912f0327aaa52, 0x213b4fd, 0x1756e007df74),
  (0xbe288b170ca03ba, 0xb8cd41639b262eb, 812345, 0x979fa8e8),
  (0x88bf80bdf, 0x5b768c3fd, 477873, 0x38bfdc),
  (0x1ad76a, 568956, 665, 5138),
  (1837, 1324, 24, 97)] _ (by decide +kernel)
    exact row_ok 18 129 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0xa6d71b24d1d2a30953e0ac9804d8d5294fe284998dc61fe65b36cd117d3df46587bc240771dceb1986f8906fb4d := Ecpp.chain_prime
      [(0x7613b229174e4a2825b20fad7314b8140f5843c2e8802bfc8aaf9d437632f1e46aa8aad2214cd92c562185ee8f9, 0x5a2eb82ea8dd98429a3dd3e64c225d583a7f910b621bd08c509a0a95303f642361553d75d9b4007bb234ac1a4ef, 15592, 0x536ce6ebbfb5eb43092164d44009bbdc7c64581e74746b),
  (0, 0xeee4347dddc978fe1ce581bc4784a31e2c861379295608a0e04c2f663649c7841a959b99ae551612ccb279c, 0x2b2ff6c3, 0x2eaedcab13ba611444e3e1e1ac4a8f35d18a03cde34a),
  (0, 0xdfe664464bce377db49be3247bb865ae1969e241a60a1b926a225626158137348a8773b9173c7033, 0x12f9792c, 0x504d1cdd915c338e9a6454820aa2cb65732785315),
  (0xacc10701b84a0268b2eb42a1689fa96e04182f04690c75b8eb164f929fca1f30fad43f39a, 0x82e6c27def2f434295d8a02353692d7694f5fbe673345f68edef38e79510d4b3a049f7b12, 0x513ad6febe8a5, 0x470a7d2985a2282e76f5b4f9fcd2566b20464),
  (0x2dafa482d2f67ef3fd80e10666e678cb1795f06c96c478f7f54ac3976728, 0x18efe782e22c06a4620b32485760b56e40ad7acb285bab523f6e60b10cd5b, 8, 0xf9d75b1e32e7db08ee10b032b13c05),
  (0x3d7ed319a637dc43f18d9b0fa8e9eeef202b220837157509f96726c9dece, 0x1ef877033c7e74948f1713bd7fe979656cc4ec70e0fc1cfa9cff9c9597d1, 0x28b105555306, 0x30fe5171b1e0f4cf3c9dd364ca945bb),
  (0x10039ced8c542741685f0aaf2aa5f80dc1fc61a581ff581ff, 0xc4aed705fd4efc44d31fbcfb7593ab136a5598deb0a2f4c, 5380, 0x2337c6c4b70a789927f6612fb),
  (0x605b288cf6610ae03976a6fcd0e635dc0fa58807c60dc, 0xc3f1f1979d672684ebd5ca9a5e99840cb7cfaad58896b, 0x1ec2e24, 0x10c362fdd107f4b452e241bb),
  (0, 0x83c44909a2bc7ebec3c568bdb9b6f933f6a8b46, 531601, 0xe2694336b86188e2800c),
  (0, 0x1a1e34f19ba87811280239661ea18d8f7e, 0x27c72c06c3eeb64c3, 0x34af521e6a0e704b0c),
  (0, 0x915520f2242039c0bc, 0x224b088d, 0x330e970874),
  (0x351cb5064f5, 0x164d65cb712, 0x101513, 0x8e0136),
  (0x18ee1d, 0x43ca67, 837, 5748),
  (392, 5892, 38, 405)] _ (by decide +kernel)
    exact row_ok 19 129 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x1215106c8ef97009c8cdebd76f64a3fb60ab3d2199de60b0f111 := Ecpp.chain_prime
      [(0, 0x575be2b7f5b8bb39e8064046e26ee4fd4ddaac9b521d3223ed7, 0x64111005, 0x1504ee0c25a86e71b1b4f1c0442),
  (0, 0x1d86cdf70d9297b5e803c93057da6d1317c6b9f04e3, 0x14a6f6273ddd697b, 0x10e54fb23ebbf3c908f4ea2),
  (0, 0x184e5d27fd89031b7779e9006d88b, 244, 0x3c651d06f63d5f9),
  (0, 0xda9a2e128c74bbbff187c49dd4, 0x3fc9f110a7aeb, 0x59017e53c08f50),
  (0xb4dfa3c1eaed0, 0x35f45d8f22aabb, 0x38a6396, 0x12e1b09b),
  (0x15688631, 0xd7c8693, 5784, 77667),
  (61356, 57249, 118, 1175),
  (96, 300, 13, 106)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x5fc2f8fb66e468b5fb9eaba8f0d85a7de44bc010c9c37fde9f47f190a291e7cdf05d2a4dcc5a23b5d7abf7f7cbdce7545acb695c0422a214617816b0ae881 := Ecpp.seg_prime b1
      [(0x4c03fa5b3adfe69b24c49f4fb972873f45d7454e13ac41d199a720bd49d0f1ea7508056cc3baa083298c69c5196bd75d3bb15fc61b17d6cb6532cc9118b46, 0x544acb63ee958fabe464cdd6670e139b2ff5b1c6836c1c6c7cc32090acca2ccf6fa1e15527560e03e7d7c5cc0c4cef620957f489417948e1161f1b15409bc, 0x59d2a7808ddd09060, 0xad86f91b2de9c7336666f8656e7440985beb2d6f7bd03f1bc02dbb4bd4f8ddf),
  (0xca91cb92c0df5aeda3017f700105fa700188e9aece41b58cb532f77de60ec23e7cb4e0951e481a0a2441af76381b83394669c95c2db4, 0xa8af6db062e88f83cfa20b3a6b24659f61ac25d5d132a71fd2307516f0a5fcb6802c6c97c7450a220b14f464648cf73e8c92887650f7, 1464, 0x450a4b08ff24f0574a487072da7b82509862164facc3130ef6cfeb7),
  (0x211960f6d8dd88aca32a4cbdcf7e044ddd0d789c3af75ffd95f0820630d8d13861cdc89a0b3a53f290f30babab7760cd0c77952b53, 0x1ad18be9fd778c8b1d242f17525800b193638eec569d762e66e9a359b6416f314ee25b610140303f03e95c8292725f1c6b217f4e69, 389, 0x1dafa4e0ae6c623e80351a8d74fd90de7ac55dc3bf7f51671c6e76),
  (0x1a3d37063fb78e87cd09ca28432bc7074abf4c6c8fdea88f8e1e0cd982386f0e87a4f44a61032705cff117290799d58d083d87c2, 0x4826d1b18576625db4d30d313896b218e5db1bea4aff947bdf5c64fef70167bbcc693965acb2c9d7e860f7d8f097aa05c28337, 0x6c00d80, 0xdd0b524bf1975f56f0585d04052fe67a8a7a2000c56b7a37313f),
  (0x35e194bb19f0234ea8cb58aa33d565d684906ed8bc14c608d6fe456f1784a44398f0d137b01581001091f662ad7a7f3ca, 0xc6cdcf3d61d4444ef9d7967cd4a60a4fd0c28f84babd5806631462d52dae681520aed9c3c7f5352f2a84749c93e46ce4, 0x11f34f49f9ca5f7717, 0x660a5efb5d0bd1d620805acb1845b8ecfbe640d489cea1a22),
  (0, 0x23ef8e56ec6a677095ff475b2b832f18b35d4c2190fc8c4992f5c6093aed780124430c24c2079979, 0x106ac20c3, 0x128ba2c38b27bd97785dcbbd86156b8b35fdae6d0),
  (0, 0x1476b72a197ab6243d1dc06b08a2b66614d063430b96d542784f412bf5799c7aa82e114f, 168649, 0x2b2bc8a88966a19347dbe635f15a058104656),
  (0, 0xfeb64d8ec9a96123bd7b71f4b3fbec0e449f25ff1c278975534c2772ff8fe51a350, 0xd8587d2299b4, 0xf87a4610be4c71a7f8d55597193049bf7d),
  (0x50bd907b964cd33a561be51e1088870ff6c37f798907f3a6ee68efa, 0xb0b216d5433b2a4edd6b6dd1b4f08f510ff61bc674a658b05eb9d9c, 4, 0x6cdc04dc7af88f01ec6eb4f888e7),
  (0x16283fb48f06c003450582e27cc47368f5bf948f8faefc2fb3d2290, 0x3f07d10f0d9344df3f87f57fab4db80447da062a67ac7cbcc4da631, 1684, 0xd635b667fbe7b7f4915c464c06e7),
  (0x47b9dcda9d144ac08a228b4b0debbd1b227c53e3d3aa76ee2088, 0xbdf3cee589d555dcaf614b100e9600d734e5c48fc5cbcd08c4b5, 16, 0x2ec19eeb1119870bfe901265559)] _ (by decide +kernel)
    exact row_ok 59 130 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x3a1977ca0af58756f2eb3914e1075231e50ee45a13ce7f03a40ef18167aa0ac892c733c9dd377 := Ecpp.chain_prime
      [(0x2ed3c2336a4430706cd670807d30dacecd0981f5fb9dc8e60beb10848dc33ace43580d396bcf4, 0x12af58bf99d521e2074a287e1d8e0dfc542d25e51b579836987d7d4376d03023455ef0c99e044, 0x215366d, 0x7abddf0da3173c2ac540e05432a4fbabdef4866),
  (0x14f89d8d5d883d81a3fc06c183e460947c723d0a7b60877e94f6ceaf4745737062ae76e, 0x12da469556ec8bbf51e3196460b00c3ec9ba9fcbe2235fb224703d6f6521ad9c7fe3cec, 0x27a30fd2, 0x4cc9ac37a9db5ad865c75c02e3cc3f7c06d1),
  (0x8250635e75c4642f8be405449a935e6e2c3dd5f377a40f744f9f9f4ffd2067c, 0x2161e5836bf1b9ad8df487dfbf6253f2c59ed8400249449877a0fe33e8e4391, 8976, 0x232f40a7004088b59390fc12b0cbc4b7),
  (0x350ef6a2f5867cd383da7dd9450df90ffa19027a0a292951056afb1e5126, 0x596012982ec9bcb356eb1f1e14b8e23d34119facf758351a74db558e00a, 4084, 0x1dad1b585ce388ecb6002cd36cfc3c3),
  (0x28b51128338d5bd07e49bbab184935a194f96c5bb98d20fe7a525938e, 0x40a5e839c905da2c2c8dfe5d6db97ca68b6d7a1d740611d6d1bb3e256, 17, 0x7a855470c6c199b49d92ea3b54114),
  (0x3e673b627e60b46e902b51db1f865a3c510e1100a8e50180fd48b3f0, 0x3fcc7e0987294e425eb3421de4e1313a2ea836f0fc2498b358afd58c, 0x1501382, 0x223dbc00072da9fcfb91c09252c91),
  (0x2b403c55a1be75831f9da54b6d5caf834edf7fed6939999d24, 0x111cc890186e41144a9a35d84d8be66f7fc6abb6025c1ba9bf, 94537, 0x1bbf8c22dc96765f62d60fcce8),
  (0x174c182530b4cf3916a1233107fae5d1e73c151094416f, 0x22c9ea2ef13df72c0f31042fce4656685652613aff4cc1, 0x38932f80f004, 0xf668afbd17d169ee239e0e7),
  (0, 0x571a126a90fd063a931b33b55118a37cca, 0x154fd4c, 0x50171b50768470cbf),
  (0, 0x62a96db7acd788d029beb553cbec, 0xd84da66ad050, 0x32e6d59b489b357),
  (0x9e439a1830f591ca, 0x22659538e5392436, 0x362b574b, 0xc9fe39ca),
  (0xcb6051fb, 0x1335acf9f, 53458, 347041),
  (139364, 174784, 132, 461),
  (286, 1801, 17, 134)] _ (by decide +kernel)
    exact row_ok 1 130 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x25f9bd721e7f49bac504f6ed1425d0b08cc38550b9ebdded8811cd531b := Ecpp.chain_prime
      [(0, 0xf326b7cda70a542890915c8cc98d2a81fa839796174e8e7be9e7867d0, 2143, 0x1bc01750550dedb7a40bbaa6e0bc5e),
  (0x2db20df806cba9d5a946fcfa2e62f92c3e152b7c9ea95b584fc7758, 0x347d4a82ae0e3310dc8ad701b57cd751fbdae36e2d6c872092329ee, 194968, 0xbfc035d4beb39999d86cf1637f91),
  (0x55600dec003ffc8356f62ab059458789dc018e2a5df3acd96c, 0x307dd6d9e7e7d06923ce3a06e186c5e10e6d01af11c88f76c2, 0xb3850eee8, 0x5629d4af40e35bad852d6115bb),
  (0, 0xb5e5efa1e70d3fdc125e2ab33825cb3520de5d65, 0x2e0570, 0x43531532cd4925076f08b),
  (0, 0x8babf1c9ad2c00cae5e06724484172e89b54, 0x10cc9a6263f0, 0x3a60df4c1e7b0a2e8eb),
  (0, 0xad68a328333aa0f90e88f00b, 0x36ef7bc991fd, 0x5e65e57268e06),
  (0x28cdb3cf4d936b, 0xd906398a1dba8, 0x202e446, 0xd831c43),
  (0x190a2046, 0xfc7518c, 975, 57948),
  (226607, 330380, 287, 2234),
  (231, 1161, 15, 72)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xbfa3ff9cab4e6a7b43319980371de21182767c11bf547efaa3dae99d436971dfa4bcb342a877547734b84ba32ee46505d48e286702925b73 := Ecpp.seg_prime b2
      [(0x5acce02d5660d51b661437539f1e4e2e53c74be2191360cfcc69f222ea36c4b8c0904b045b25850bcfd50a5f794ff6cd45a4a9c0e92030cb, 0xb2389194fc3e800d9a5fde68bbb50ea8571979b82dfcd7d9a228357754a49d6fde7236812b2e605d885cbf4fffff7e92f7c5b8f017afb94b, 0x21769578b796, 0x185cafb32328c0d766664ff29996cbc63f8e69c4b18afeee68e3da107),
  (0x69c2fb42eb589b45ce7a2e6a1c4e09076d1203de50d350c532b90a35112f30712a46ef676a32d5bc6ef1316747aebb646db5, 0x417b2af9e26d4324abc05e6f6ee02455b4fc378a885d233dfcc71f6d4f87b25d0157c3611e116fdfa02850d632b7790c3fedd, 636451, 0x5ed9b62dadce6b1a1499977ec24f3ea1379bdce65ae2699f750),
  (0x15d661d5f66fa64a71b809ce7c5cd57d450ed1bef6964c98cd2f97ab80d560e7e594085112c8c2a61065fb35a6445998, 0x181b9fab256b66e94ca0b343e45eb711ded7b53e927f3a63a43c0a4ef2621e5f1d772cfe44c1d1d0df302e102f4f0354, 13, 0x1fb798dbe12bfc00e95e34df6104c3c3b60fa2b60b025ddf6),
  (0, 0x3548034fcef8f03ed5031262ad48eebaeb95bed70fa228c8f1a37dbaa11ac40e962ae609260382e357628bca8741fb7, 6244, 0xe9f40aabc4650d24d1a5f2d6a589d76e108658453d7e3425),
  (0, 0x567ac63a21bc67984ef098eafeef2fb9732ae2936649593c5a86bfc2d48d66a65b52b55a6dbaa79e1d2027e779bb, 671251, 0x35ec352210fb4ce0247e5c5b58478bc8aec930170868ee0),
  (0xa60b525021203cc488ec5d360d22281d3be891e87bd60a75f1326f1d4660dd526e8d1f1bdeb23e3073e665b, 0xad125c8552c2eec33f426de5f9cf76b15afb60c808329f170f8c96de8d6da437b162d512dfc6e0ed63f37c2, 108680, 0xe05a1ea01b4c687b0ebbd7216a45dabd279a367ae3b9),
  (0, 0x5a92fb2f5987b784bedc62598ac92d4df8bd2b1ae157641f2200bc9957a3a5145384c2db2d106cab266, 22932, 0x3d9a93194e7badbc4dc27fa42a38bd068abbf6eea3),
  (0x5366fa77ad49e943722ba4656fcf8f5cd066ef2cd843e46e9808084271af78e401f8b68b546c011, 0x53ef4b6ce690b127d2a603f7844f6617eb5d1ca5ad81a9de88ccf6d04b68834d77469dd6116b5cf, 0x104dd9520, 0xbd3840eaf9bf88c955bed06cae9985a9d9068d23),
  (0, 0x13f5404ebf4dcb1f04daa112ffac55dbccf3e1de5299ef473682397c28e845008e88e34, 0x1ee754219c, 0x18d48c35259a320c2398a79a77900ae5b3d6f),
  (0, 0x3211db31c4951fd6fbb0760dcc44dc17683a9f052cebdcd8f3f1f0e6f446e2, 287701, 0x3861b0fa683d37e7965ed6740af43aa2)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1d824258b902ba47935b9c0a6bdcba8be3da9e3ead94cc109b371a73f3071a059af6c21366c6a05c9c6298aadcaa214ad4a705c355ca518b650515fc0d98bf4e4e366427094617816b0ae881 := Ecpp.seg_prime b1
      [(0x7f575ed934e84de3fc308fae337793cddbf2bcf14748fbdb4c769200f0add55c7e81a4a75d8863ece7b1bf76373bc5fc87d842614e489bdb9c43a437bb1064dc3edf567a1704f071e42d975, 0x1b530651afc316c4c4daf63c1d6d49308a45ea36f8a09b34e11242f8e7cd3ca56d2308da9a80c58a7953a596a97907fd0424f89d1e11f5054043e54717e59c4fa612a0812cf639ba3651683d, 0xb26ee9, 0x14a9529ba072374bd4e3906dc0efccf2de9879bf2ee689cbcc3f5d8bf79fd264884ec8ff39be0),
  (0x170a8b6baeef439985fdb557198409e7ac26f7cc0f9548431fd153e4028bb9b38b1a63ee2d2e699d5414fa2e6d3d792a58012f5081abed7025e0df3a871fe3142886720dc53830132e, 0x51ca4064f2c49db698ea1a51c06fceabf3986bb6cb7cdcaca872a7ca8c30f9f3f7793c68adad147b6b836bb723633e07e824185f429697d921852a938c8056213f469b1dc0762e910, 0x5fce274, 0x6148340feeed92593ccaf09fa06c3e11c5890c283faf82f2f3ff10a996131954ae3800a23),
  (0x1f9fc8b89ad9e3a8e877eeaa92e3e0e3c51f15002742f10aebd270c5565dffa14674a292f8692773ee8c9e3b32088669424085a21bc310baeb8fdb1954028f01d6cce8dccbf, 0x61502675d03663bab34acd64c67201f6a0c3e315e4d37cd28614340ff93a600a4b972df66f90b17d2b3f121329cc32676ba8f5a04e75f0f09b49ca4b21a63d99913a750e637, 0x9b7655b7b, 0x3efe251a17b1d9e30a483e7fa7830e9c67e5100ab59448deed8670ddf831edf371ced8),
  (0x647fdb47fa35c1a210f0d0540cb056a72b8f4dca4a21a0e17c38cba28a053d1961c708e86cb6c79197c5220ef9dd4da6040c77c7c51c6480a0fb19d47d90a32e5f, 0x46289dec8a942842335719c629da51f90d4eaf78395a8728209cb8409f0a6ae53274b750d700eaf21fdf83414523437adadf3a5b2e1d3c6c72c97f4603f25c1ac0, 26, 0x14a2e3bfc6c4bf83757fb48dbf6057a75a2c614287c148498d1b8f4fff45794651),
  (0x492d704bfeba12e9ee6a677cbc8a8c6a844b882ffaf8b165cd57ee729e2a5232b53f1deeda7e95b922badcc0a5fe8cfe56340a55f3c75ebdc8226e66a7c6c1f41, 0x58f5089ca9d941adfdc2af2de190b3f4e2c0c2ff35ab1bc6419266680531cadb9f48f5410cb69d4e6fc2b765ba19bc5481b5f1649bb6d6f11de4bc820d4c630c0, 0x1dec4a8688a29, 0xd573777f34a25bddc5f3b28310e349d5a1c3e61bbbff1240fdfd8e940385ea780),
  (0x3319191541df9800f3b78d9352546ab9b22994666224495597915ee776c385ba47ce28c5f542e617eb1f2dc7bd64a2efd15fd0aa58705cd724c2b, 0x384b8908064c7926a8bb5f8bb606b46eb84a6057ca5ea86f92a55278e999ab0c1d1f9bb9a937ff8b42fa76cd882b4b0f8490c35f37d7d11da0781, 3, 0x71271f1e00739e0b42f05bfad7a8acb576b36237b9f7a3d792d28190bc8),
  (0x139744f86ed040ac9ed5f9cd33fc8d6de56bee6aa0f5598d91883769afa3db9a48a801b83f7a95abf0c1e6ab90dc1372ff4c71dab232f90e22f0a, 0x75193d4a115f38e36d393aaf150f24358b28e5ee6ed545702d6ead740bcd40c8cbb045882c1bb163032e950f02ad94945d06fa041d868f8b355c, 111798, 0x41a2a0a68d21875991b8985b26bb124c24b6a16d9ec769253dfd26812f3)] _ (by decide +kernel)
    exact row_ok 91 130 b0 (by decide +kernel)
  · have b5 : Nat.Prime 0x126bfef48f4d5c24655c7aaa29af3d033db5e96e5a2d89e9f4694423fc464a47224154195 := Ecpp.chain_prime
      [(0xd9b8b44aacb9498473397971d6699916a66aef3f868a9fca810c2a2a657547e1f857c160, 0x33961093046ffdc690b45c0479325246ba3ff2ca7c60c1d2b2a9d4e21a2db493a28440eb, 0x16d672, 0x434bc9153f57dd777d607c68e58fe3eaf9515),
  (0, 0x43dd1ea907bb1ad2ad2c1cb3f1e8b43153387484dd62b3f28979ee3e66954cc8a51, 831, 0x18f45224e585d132504637e389cb1e2f8c),
  (0, 0x36fd7aebf1698d55208eae5dc940ace4e73ede8a3e58f60281568ee3614eaedc8, 13, 0x458349e220687e13a36d8d3f2facf8dbc),
  (0, 0x248e13305c572ec98aa408fd7ed3e93eca72fc846c2f6b9a5bf0687b6e3a7668, 379, 0x25b810a64f39f074df9271cfd1577a784),
  (0x2f638f001bef5985151f8e2391152a5b02ec4b04166dbf148d3295116a5b55, 0x2776c66426a0c8fabf6855176dcdadf0ba8df73eb30a4581ef08204598ccd2, 0x105f1dfab6ffe, 0x120d48bc103a1c08abd601e7ed69dced),
  (0xc02417c0cbf69dba0c010274567cbead7129ce7394476a446, 0x301069f38a1e43ce9759bd13a9b466a21523e14d4ca6263209, 0xfe92c4, 0x1be83a8e1b8fbec719b29428f7),
  (0x2510a351e0b48318832a9de1d0d8dc4eff2b51780601, 0x1f8985eef30274bdc49270a94cbde9374df5904faf94, 20, 0x165e7a3b0e3a4577d8e5637),
  (0, 0x27d4ba875d7aac7f939c2d5aa6e3547e6bb43274ba, 0xccff7779e04960849, 0x17ccda0cad482914380d50),
  (0, 0x32b1c94ae4b79e01a150a3cba9, 0x129a549450, 0x18b2f1ded63faf),
  (0, 0x223af8091aaed2ed6, 0x1d9c7ac, 0x1633bf3c1),
  (0xeb9b8afa09, 0x76fe869e4b, 401493, 0x47bea2),
  (0x355dc4, 0x3c6267, 638, 3573),
  (1067, 4998, 29, 250)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x4c0ed2039ddd6d66a8d38bd5383b7d9e0eedbfbc7469a40fce51b0e6cee21a4aa964ec2144fe4a12776383269ea249cb31b6af976360b := Ecpp.seg_prime b5
      [(0x1ef5a009f84fc82ac3420230a5731678e3919d82d5c86a505fdd319b350ac466ea620c7e1675bce8d9d21d73b6715d2bf71bb134dddbb, 0x410c0f09afbf49cd1e8d4c7c233f967346510fa129e0264347c2754a830a44b11f405eff3a45f5deaeebd8819781f416f6eab8234530, 443, 0x8aff978ffd22d2b803d21bba61c5774ab2c4481ac880714a389f458),
  (0x20cae59c53a31dc9fc9208bda5fff4ea71fedd3d92e4d9d4fb68abc5d89dc9dbe1ae824fdd928f38ae925e185cacdc037aeb5222c79, 0x544b7f42068dd974c6ec21199eb8eb4e68ee6284f8fbc2ddd14641dacfa0b8dc4112e6eb240c5bf0dbb06788f5d119a06c4f81220f, 0x2dd650, 0xe1055b3da9d9f73c2eeb5aefaa3d8b83374ad63fcf8b3f226d117),
  (0, 0xb4a0d1a39f231ad8d705265a7182e2ecdaa31cc2c7d01b0f6838838edb6078beb1bb629b0821e7b8934da41acb86a51b7f53a, 3, 0xa63e23012ad6b26953a21ebbf2b0ec505f02bd206f46e43ddc),
  (0x3e57389d0343f9b27c3cb23a19afb6198ed110240fd0c5e6c526d5cbed2f750a1bb32c4a1462b0bc2c1a3244258af7e566ba9, 0x4ad061d596d6a267d13740e21a8647fa3578d459a347478aebe49562a91a4d378ee8713573ac154d2039f44cc8888eb08d2b, 80, 0xc0751118d51edc3500d24f6da52f93378d544c704dd8c493ff5),
  (0x9d7d3ef0214c06d0298c113ad0b876456dc046b3d322fc1c640dd213663c046157efce1a1dcec15e934966ff790bb31a783, 0xc30cd102c98782e8c186e44f1523a8c27fc6d36aafbf1cb3b049ec9b97aceaaa5288085384165fc24b86360f34ccd368278, 0xc58667c, 0x173d3c0f14c559fb091f66cd1601d6d61c9233c69cb6ccb5809),
  (0x137d79434cda9cec2961de70b4869520064830800cae1167ae06a45d467f9c193a8bb770a58db4d62edd1bc8530bb, 0x11153e67f0bc33673d83a4b80604f2f4e4d4689638586e905e4f726bb352a2e57c0780e45e1aab6de5a9ec5848779, 22541, 0x316984b757768257cdb1f747b3915771a4eeaba53d03c5a),
  (0xf02183a2c646500387753347dd6d4b33a2dfe496a63c444579e7872a7fd3518ad386be2140a9cb6d65eac032, 0x342c06ee26ff77f4f431921485f502377bcc9441b7359a02a2583092b64ce5844bfa406cb280fb7fd6f54e3c7, 1472, 0x7b76ec27632660325dc8c62f4af9ff4608c16436dace3),
  (0x9e698daf058cc5d5b6f984bd394f301bf6f97754bd9e01db79adb1ddd2273214f7133de2dbc3b537a2d21, 0x1bd7c37a9e8844882dc979d55f541bb8449057199fa1d8579565c1f6b42f23c7c32c13728f404905883521, 43083, 0x382b77d4a548fff1123e1635d1a7d922b40de8343b7c),
  (0x5f8ed0f7f278d573b5def31623a8c847f3d0fa9b07677d36a88413a175dff27a502c05c12e4f5f36e2, 0x7f65cebc25ccdafc120159e148e6a95de48a49b5eda7852be6b7a02ec3d0828f0eabf74de8a4a1c0fa, 0x6d97148, 0x2aa4f1853b090efa67c4b9cf7ce805f0311e697f37),
  (0, 0x20ca39dc2fa6cefd7227f240c33c894bd487f4a32ac94d95c2b60576c520cae87a612a62d84a, 8473, 0x156dd356f22a1eee663e6a1245fc7249c5ce202)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x21670a16cae27c3d31c62807788e0b5c21f06457ed6a2862c50ea92b01e217abd2c4665e570ed0a99980413155dd0814cec792bfa30def48952f53095060d85d6e45a73b := Ecpp.seg_prime b4
      [(0xde5a8077f2f32406b868314392fdf1f7f4640e12837adb1e2c1efe9ba0f2fbc096447f095253ded4878134a3ab657d96bef34fa2d12f5a15c0b7ae1b19b1c9f436fd5b1, 0x4789e43d20ece0255ff7624750b7de36ee234859191a45aeedb47693b162cbbdc16a675b3e878a962a27d6a0c5e9dec815780ac0610c2f7709c697d5ecaed5c34c44063, 67, 0x10c821c0270bea685d4d0053ee5d7227861fa92eea344ff749a00bd4bc6d58be7b5a4),
  (0x4617a4ff32d86fef24d065d566fedb778da210b7c7b14b2df1cb1fb90ca36918ce8d1116de203526b6cdfe2bb69821797c0df11d126e6c7b46fe864857167a2e3bb00b, 0x486396101bae4e49af0152768058e4a04fda47c485949e8babeeed98d8be75ce5c9220c58213400c6ed0b92aea439fc0ddc50b633b1661a3f5ea8e94eb11ac7658ce08, 2, 0x35c9b65dec8c51ea64283e6f22d7697bf8b7fb6086decfb44b7a8b92f7df124797d5),
  (0x1fee455843051f5df5a0456d13359ab5101eb373b0f3a4fa0007d97766ca4ec99f2573b37a3fb8a92b5cf3510c4dd8038cffffad103c2f083b7232a13517ce40bf0c7a, 0x753c5ae5b8c82cb210bc1ee88c0420ea4a2bcb327ce03de2d005d76f90582affb3bced37289eaa9246e75e91a22cb6cf3666fbad0352ab09807e37db0917f2fdc930f, 23110, 0x36ee2762613e0453cf01194a1b2727ae6fa7ccb240b3e408d7b8b9e1f698af2a745),
  (0xc63a0375fb5e5018b3d011665303a013b897b7a4322c5bd4d8262a605196b00034b193392cd820cf17d898bbbff70d7f9649220ad36642bfcf64cc76ed20e6c83, 0xa16657354ad5c18b153fed0bfb56cb4884b0b9bdb0b6d7854a772766b5e3b2d4efbfd04d39698362c484215c854526eaa8a38a076d7cf274fb2d83dd5cfc249629, 0x1f355f1c, 0x2445eb838c5f1613f50240c0ae266eb6fe5fd830bdfac52b9a8aebd1c591f5d575),
  (0x143bb9002bd612165c605336f6ba3686ff5eaa3e7a38d3c9f6854aac4dbb5cc55a34a936022386baae3d7ca7ca534f7c0d2ec26776e82f46decaf005cbe, 0x410de7da2ffbbb2944b5ddc7f84d87c99e668d4042c153bedeef5563ec133b7509a9827711383641a384d198d7b40bb5f8780920271a4900ca406f78b68, 8, 0x383df6f06dee8d142b32c811e198e673091d4d7748446e38b7b625c7df1d93),
  (0, 0xa836c989b8aa5917ac9b15704964c95db5f000844a605ff61a5841cd8a7b6cf76e0957e46ab4cd56d1b123fce8a0a0e4593776c0d4f00fd15f60e84c6e, 49, 0x4e20019e6ed426b577bc7aee0a3056ccd2cc3529e052c1dba43c7afccba9a),
  (0x158969d2df784295fec27f311ab3101e96c64739780151a22b9caded973535f1df475fd799fb972451c8e5b95e32630b083fd6879dd72b07453e07f2d, 0x280fa89c815f3ed9e00a495aea754ac1742de47576f9e5e23ee1414f92e700a026028ed44aa0b202287ff422825dfc53b40fc6c7946fd19e0d0dc17cc, 0xcbef44af6d14, 0x10ce94f2b28934ad4d99c5867091eb1faa1c677f7a2309b6d13102d92a461)] _ (by decide +kernel)
    have b2 : Nat.Prime 0xb47de0ebf075f7e3581e593cf4e64d28035f90c10d3091ac7ba10319ae45fb4a3497fae809140a050f90de372f82dfb659e9a61711b9cfee999b6f279497cc3ba44e1878c8c8df8d7d2a7ba956986af32d := Ecpp.seg_prime b3
      [(0, 0x5252ff20ef9a5f7573c02a50ca6a0bfa046171c966da201e4e1c2025884fb7468be38649f3a3d2ab572918f7fffb1c464bb3b7231c11280d94b1686eb4eb89bcafae3dc0313073690ea184de2e59281efe, 3261, 0xb64bca90dfc16f2b4889cee047d57960ab3fcede3c31a44a776aff54c9f651606a80b90b23a3541b8),
  (0, 0xc1680a59474626cbddcee937c39854f2a7f83df9c75ab562e1c60e4e4e86b21c292cd4871ea8e8c3276705b29921f4682f2670e244d1a7519ef7096817c8770169cf78a8d4148ce2d5b3950341ad51b, 7, 0x1f1a51ffd775771a4ccec36f025c08c4a4bdf2b878ab74bbab3e591e5a573f96d27ce3584ddb9aa8),
  (0x15a62291f9638d86bbc2c8bbf3598dc83332682012b5a973b518b9bee016bb5b4ff42a1bd33d6f2397e82a5f942e08c27be203d59f67d5fb61824a126dc201edfff9348bee6fe7d896114577034ed56, 0x11736143e5e67c080ee5ab916f5194c48178a16561994b0b5138c0d162b57e8c81a531a1572296c71b734a167e85b09a099e1f4b9690cffb0d7f694954b4e2874ea19787d523b7a62be412e53f3785a, 0x356d61, 0x2d8cc62bb775cccdda8da5dba95ecf5a56df2a79fd141ac1090eb69320c3b27d07345a849e0e36c4),
  (0x1593e4dcc387c5755dbaca619d32ebfe853fd1ffdf553f64766053f91fa0908d88437bd18edea6fa1d2121d04baf4baf0c4f98421a0357828afd55595b547b533d2d334379a2bbcc43689ce42, 0x5d5e8398ff8f4e99d2bbfed170af688871286c50242f76dde8646620987afc8be67bff0e7fcf4ef374b823b392b403508fc08629e891330d4084c6c015ffa39fcb70b1af81c867e42a1e7d7e8, 0x94cf628380, 0x213f6fc5241fa605d4bdf5c3166404d76a66e41a4121928f32cb8208d3b23d7f6065017df1e95),
  (0xfa5b3507efe849cf01e71d99467c16239af4c432f3217eda5df2fdc3380f7f0d259adcf366b38cf1c325253d9d85e166a24d22f8ad70c3b0eb9d632c2bcc50cda94a48fb2042f96, 0xda91f49354d745e991a870471caa3facc21060e22bf8d6f5eb23dfac929c49a3dd764551271529e2882fc5376614ca1f0487397e2177e387b01bcc8988ecb35b3a2c9da4355598, 17, 0xf71fb6db10168fc07e8b603e353ea38ceaa5b41c636090ecce9b9dfcaba8ead5fe281e98),
  (0, 0x9844d128007c3a7055af0004613064c4a44bb5068020598d8c3bcacd1453a769a6d6a520bdd2d7190559c67a791d5a4b2dbfa03129aa4211c774007b535926334795f1293546a8, 0x785af2b, 0x1288765c57df7fcba9b17e25c095f38315089eb6d273b4d9ccb3c6d35a79115a0eaaccf6)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x92ae2e7513a1d8a5c414425cfca3fb62bc4d6b8127832190d3c7e6e221338a6e0e62c48fc2149d9e53897bb4eedc6d9f02291e975513594204c56a17ecaf125a1cf1db26ce5a02860fb925308383dea5de8722fc72291ce5f0c53d := Ecpp.seg_prime b2
      [(0x29296cc9769e21f0f99a562277bd46b872472142abb4ebf0824a6e8538e7ca5522127abe8125696607f4e249cb2fa38d770b7b76ee10b28f9dc2aecaa42a2bfe6f493cee48e13ffbf837583bed707984110dff87b3083b5a71c59a, 0x35d411cc2ed8e06fd115041ac3c337ada6dae2e82f8d6f542879331385d24c2283015c96a1f23245003eef41416f493568dba129316bf885eb15cd7ae698c8cbdcec461308751aecae39c25be6097053cd6f32316a6bb18580c08e, 10, 0x7d7a9d41ab3a6262d229d029cee435795d459948eda04137db96afe19e153727bc55799299b650c299aa16438dd),
  (0xb748ddb016bec8aa93e182a4e5aa0bc4f82d8eb1a754291658fbe0365ac73420effa70080729712c6be982c57ed1050aae4c2971359ec115932f50518dfa46f7b9f309acd8872cd9b7f44dfe91d4d1b607e45fefb4a4e5367925c, 0xe9fffef2a1dfd208b1c69355e77941205d2f6e966bd894b6b1db10edf43a9a6a2ca7e90083316fd70ab009db70152dde12dfba99996644f50472bf8ac25f80e5f084f65439af76068d525ebc8d90efb53d5c3bd4b5aeb205ab56, 10, 0x6cb856ceb1a0b7fd08633500bcc4fd033d524918ba8488fc48054a69bf542c1c6403ad1a8f794355de311d11f1),
  (0xe211d79865d344b32d9a12fe6b7c3a4076717e07451e9aec24e9f719db98a62824e5a2d39a7fcaf44b0fa14cfd4df112eca1f4c08ad3b5bf73b7cfbd5a96c921bb54b639418202117a525ce5fd03d255be24587cd8e21f24d673, 0x1670870d866fc6266dc867dc31ee79eefe9d799ef2ab6755361f82da69447a488927e0ae8033e447f8cf0ecaf6333f1dd5474ede657d404a75f444c58df7429f672e30a4ac8bb26b196314fb45269fbfa0e1ca99e3fb78a9e269b, 55838, 0x28196656d2771648b1dde6a1d09cde7a88dfc241936cba5ff4599e73c54e9c77dde93f5afc22e7d2dda2e9450ed),
  (0x10b4f1db3ca858bfb4c0e726bec3247e71dde3a9e8477f47a2bf3f7a8e45e96cfa5c1ece7327b63db2534860b9dd7ef93256a076fa003e45abc1fed54198c0e836b461907a3a93264efa7f2236ad878bd8910fa3538580dd6, 0x6fcb6b1aa553de1b010be5c69e8d094dc1b91489676bd42f14d5781bae97be3c7c3add4a9fe3dde7356c6f40ff9b954dd4b50d11581f7d16eef745ae1786d33f057a406c6e833accc750962cc8fcf45fc39b60bc30ee8e96, 0x3260af, 0x55027afcf8c7eab9a31bd3910d3fb8d60ce9997e64882441cedf49118252c43634f97a0f13d7d1eb8e0ec19c4),
  (0xcff7b64241f5353e5fbf10d978683ee458a2196279b25ffd5f909cb4382ad1faf09e974f82571766ad9a297131b97bb90792d1d2eeed2b688a95425f86d2383f67dea945a5572f16860706dd79aeb9f8715ede2d5b, 0x38bb35fd4872ce8e7dc5b418a74a9bcb4ef71df14a7312ab6d01838463f51336913655a514cb11592d15e71206d843390547565eaf648a042dcbedd4f93c7905c810da5724ae4d5ecc1cf92a303909830fd3e125460, 0xc687bf4c5, 0x6d84280eaccfdeb99058b403e351f017965aa03950da7611a9dd1607b8057fc425f3db30f968d3e0e373aa)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x3e37b2f7813245549bac7561da71a23e3f76bfaab4a363ed47832cacf407c0547182a587ffc862cbf1859fc8f86b49b71e94916008ac2d5d730e5f959e6ff27dbfba7ebed470d238efe5e18f9010cf532d31e17663a9ddb1fe5867c4e90e54edc5736366427094617816b0ae881 := Ecpp.seg_prime b1
      [(0x2c5d48060815587137b26cb23ec8b087f21dcaff567ed8601de287a92ccc74c2e2685942c75a3b33b3b1fb5736d0024ac4f00f1246fe6b2e97c412717917e700a4da39ee0d279a5edb25f47535c7b8953b5e157d5637f6b4561775626e29a9a360abd5cbf2307b29a4d6d8bf32e, 0xd8f5027c22402049c69ad466f8653b686f4ae9f99db52a9873b2bef5261b95c619380df1279a943f00117bf4c52f1e43cd6680b471baa251212c68c9bb6f0cefe4dfbe9c4508577a416319b75bd201a3b8d64355d01d3c842ebf86a28caab9044f55bdfdbdbe63272e88aed00c, 8644, 0x72d970d8f57a6b1e79a7a0b55ccfceda2ba57814c174dbfef742fe3384d01104a90344c0fc0aedb6da6f2caca16138e86477204c58dbeb),
  (0x14117381babcaace1f0912b4fc3adf66d813fcd8ef622b320c764aa7aeec2fb353629c2262ce951bdb782b3a4f490ed82652dd0b3cd32ca5e2ab944e6103338d1639c8909d110167cf9ac590d2a242b38f2259fc1d115d473c40861ca168794426b8caa29c7d35739ac074df, 0x116e9fca97545253980ffd648efa9dcb47608e0cbae1066d43a9806e0d7187c300f5fa7fce4b02f45ac4193624a410863c271d09b4a45dbaae81079739e02fc8f020ae32abec4823cec881a7d598a34d0f9b7e3a4b2482a2a9e9e7ac0f35fb88f5b7e1b2a6d35dbe6361e041, 0x13ab352809d, 0x1891023a9666365d8a658ef0cfaf618fec6f97315d6e2308fb9b346cd19b9bd28e587935b3c97a60536e4402fe7ab5769a523bfe940c2),
  (0xf5be05306d84d826857dff95d86976789d350fc9ea551150d87dfeb356eb99d22c21419b90d2fa7115270164537156bcf91ec3405d219742012e637095c7b7acfb4f2c6736003ae11d8782efe5b42786e399a6d011b6f6931017262b5261b405e0831254afc3e, 0x10f172e97743122077b8814d53fc6f8a28079cd76474dbba1a4a10ea2879b90eef86c20ecacb23a567897269ff5fb5cd9040e8ae536a7600c36eb19fd53a09feae9d5deecf1048a1546ceaad36a1bf64af87579c967cd3490319cb164f20d21c8a29475d78c810, 451080, 0x779e05cbc566c8d3b01dec60710090b6e0cd0c9385e7f6e00302f392d2c5cbbe6dfde8188af18c019bddc95b95ae0804d2f4247),
  (0xf4041162b72fe8c33edc5f7b676b429b2700702e6cbc14f26fec3a0aa39597dafeb8c1c85ebdb92e2eb2629b9fa3c0e00eeffdfbeb2c9d737dcab941c917d6cdbcedab82fd0bb72cc0256be78299b962a215b195ce55ac677cd2362b0e94b94e95a64218, 0xd2132be8bbc0521890dcee14f8aefbc3e6bf0617fb48e7d86b98618db7cd2a811066c59acecb0819534059dfe9e74f1ab9b607a4a764e5e5c980e9c622af105b24fff809e282837fa41d938540ce0ed60b97a0f58b912122b985d0dfc2d9376c101d2cd9, 0x2a606a878ce0, 0x44e1889c214a2acf65d4ec579722ef7f075ebbf3b9e817d7a483c166c0bcaf59d830d995bad30bd0b395ca87996a29ad4cb1),
  (0x7abdd4deff2038ebb30dbffe9088fd44e36e807d06282cea6823e322af207dd380518ea13e3788625d907da82721ab4cc5a6a6b23d8ea1b31dd566025cf3d464c6e481e814abd86679e0d5a1d95431b7b1e78b09ff4e4c322c03570a5ded3, 0x34c041821733bde63c73402b60dd0c3ebb58137f2f3dfe3d5caac4068eb7ba508b86fa728701b19cbe921ca7ae7c105c9798e6c1ae026b4c237dced08c451e486e88ca8d165c08fda274ef349b39723fc9aa97fe766da5595adc99963f4d5, 0x24bcc7ac, 0x18569245d9aff5017185ba259bf2992fea0dd2e42ede2d4a8acaef72a42d837f63e61d14068ca7bcea3d79e3c800cee5)] _ (by decide +kernel)
    exact row_ok 172 130 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x1f4a832a4dd310606cee79e9b46bff6584c023e89c5cbf64e7f5f30a0f77416ae9e4e553e535e09 := Ecpp.chain_prime
      [(0x1bed8a996234e8aba72fab0c7b6fa5a7d377a56267ed9daf000e835fdaac5e20ef4428102c199a7, 0x1db19bd660bf562ed1be9188c972f4a6db291d966f41f8447d7bf900f861669a68d805b750daa9d, 18183, 0x60631b8c0fd38c4bee256f87846a87ee998af60c),
  (0x4ba2dfd9c88e9f37476a544f78f795815aa59b392db474f2712524dc136b4ca967baa57fcdd, 0x23815c76e9a765cef328e4f2bbc3cf2d1eb9a1445bbf614d7deb3ddef2781eed314dee4ab55, 0x532a845c8e860, 0x3f6723f7e6f69bbcd42b8bbef5a2bb2a2eaa1d),
  (0xcce3a024a0c3634f2f43ebcfb620e0043ca4dc85e6aa164f5785e0c5c61c3d, 0xeb67f146eb0a9f59f2134ddcc71b4562fb6b8627886fbced792c33cd110a5, 0x7138a246e, 0x4d17188cbd6abcf255f90178b44c80b7),
  (0x1f9b979b90d0aef2e2d7eaee45813ae53480e13e013340e9790c46, 0x2420ffb95fb1345b1ac4a7285c2567eaf416483d77271f188d3f2f, 0x32a720336, 0x1c172367112643395f7b51fe7acf),
  (0, 0x1cbbce9268b97b5d600c35c5df9dc3b38fd8db5e461f9, 4, 0x7dd3764ebb2645c136d31f1),
  (0, 0xeeb90fcb90a3add082edc243dae4511b72db9a8cd426, 85627, 0x3ee9bb275d9322e09b698fa),
  (0, 0x2042d41ecd737d4945fd708241059725ac779444d, 0xf969f, 0x42a365a2ec468f9e3b798),
  (0, 0xb88fadd4657916e4459967ac90236019101, 0x6c00277587, 0x168e7f81c4b79d8bf42),
  (0, 0x69b784347cd07773d959565b48, 0x7ce0a954c, 0x1c4fc3f6f231b1),
  (0, 0x226c32f8e0bc8796a, 0x144ccf855, 0x9d4eae9c),
  (0x7b672b5d7, 0x1c5845b04, 3212, 190421),
  (0x65bfec, 0xecfe1a, 1780, 2369),
  (6122, 269, 45, 188)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xf793806eec06ca485b0faa92aa0acae8b00d7ab3a98a25c1a7a40dae31f1c10c4da5e26d028d2eba53669fef41b704aa73f3ba3acd63862831e0d47b939d3d7669058c97 := Ecpp.seg_prime b2
      [(0x2f0e9bbb866a86018d360582b7e2c6bf5abceea45627a62f130a85ff517197f0148a13590f86eeeefafae4cbcbefcf6a5e808201e4e81a22b7bbfdddf961b63f9cdacb10, 0xf474e35077531ad22e4947c2d36039a8c4ae55d7b8a11f7621e809dd8090800f39cdb4df5d86a9e5f219f6ae19c39cfb195d8a1047899a4a41177d54a9f60939209f1cd, 0xce7891de0105a, 0x3effa81b44c4078206dce45df8465a922b3363b408daf1c1429037d52269efcccd597),
  (0x9282ad1e7295d8c5ba705b2bf05efbc8c32b128e9db934b706c60455103186ef4de31d0fdd07bdf573c20e405dba92bb58164a4e61eff872b34942373a6, 0x88b85ba3d47c849daad179cdf71a7a0acd86669d67912e9b9c461bd37042a4c68edc339fa216ca188a693d071f89355bb873be475f9934a6756cee78222, 0x1297f5a00, 0x167455aee86e9e6d5efef9dde135b76c88ca13262798d52891bc91e3b4e492d),
  (0xd5f519d04d739c652a59a52aaa61bc1a8aa7d7c80a9b8e99348e1e5e335e362b06f6489afcd6fbd4ecf7a8b164d2e7bca2f156d771ccd032b75, 0x155ffa693a3d6ba5406bb9dadd7c72b20307ccbb19b2c55780845b867fa0a63fccd4264c750ec1eb3968140af8f45d5ec3abc3818bbfdd2d894, 0x388a9d8adb34, 0x85ca9b446ab284b18db015b0a89d904c7cfc782d54c5c91f9f43e5e8d1),
  (0x382c84f7d6b124a8fdac09755d5debbf8dc9dd52502ce5d3004ebec0209623cc270f5082c7d67d7707b5a8208156faae438ddb52, 0x1449c4fef4bf2ba5fde4f0919bde75231c72b43690ad2fd30b6134e57483c48a19c7f56c3bacaf0091464e84ebf637f3b9ca841d, 69104, 0x1521da6510ad4bf22973f74b3b9e588f6c786338912d62ad73c27),
  (0x2548661b00a8b6b3058e23cde20218c0a57351dbf16b64f0fc1214123115cc022b21ab719756b06249199f476d9dac7bec3b, 0x4beff94d7413fa47ab4ced37bf860423d51ca77d3cf8e359645a551f55a66714882def0d47ed826880ee4716d0d1ac1bf9f, 0x48091c, 0x2dbe1d4f4490a454db14e9bc7e37813e3fb5e04605d8a5fa799),
  (0x1e8f0001c0dde448dbef14938442c5e8dc244b5c1cf26e6f727215a3d4ba709b7e5df7a1fc2183fae8308cd5d99cef, 0xb130381508643d2c6d87e849238d38b0e65b8eb500a1830918ae3b3066a3780832c9e63aa6ba6cbbcebfdd35aef63e, 172, 0x20f6d90fb1fe45be419e44879454c1d14a0e9869ae9fc671),
  (0x63f616abf3fa86c292f7dd89fd5bd77edaef83bff9750b1e99e43e5f50a5cb3ff3e605d4a8df4b17576021c17254, 0xbed9c9fb4b5cff89b470bd77621ac9bed94c0df4c12957da519d23033c1ff096bf02bd9ecba25a36cacb2b710f72, 10, 0x5e9582ea1ebbfcc844fea154239e6126c3611da73d5437d),
  (0x14fc9973c1ef1ee6981f5151af2c5d8447c8642e97f5cfc1a1a6a89a592bb9a5869476cdb50850443a817fb125b8, 0x10530275c06cb89a4b1ab463ea32575dbffeba0e0a6773fd4e8bc5bf830c0ed3252736d0aedb40c033e84762717b, 54314, 0x1a2f909378945257c71bf2a85dbbe384545f9175b9abde1),
  (0x219067069ccf265d5c275fb3091dc183fa5b67b5254253f5786d6da5c419fb8aa8ca8cb5bcb6bfdbed53d985, 0x2bc89fd20eaafc9ebc4366b7ecddeb34d3c5d63839a60f6851055b919b48d379e1a8bc8c734e93a7b8277cc0, 0x1722458e42, 0x8c5dbfbc66839b87e1a4426a25cf66e8a4414b22c049)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xc345e4cfd94b1c3aeea6fbf2468624f0f6b83c47dc9a1bed1d2586a075a4b3c9889757b67be2ab081f2a27f2101b7d39b62851ff91c166b371988a1d514e964e28eda696fa3c9964db40f0ff4c32e5e758717368a85 := Ecpp.seg_prime b1
      [(0x74680247fdcc823c2018ab183086e1c95a420f428969fab649085d006ecf43a081e6a401e603e7ace36ecd91cf08e3f65f3d8002164c3dfc77b986985dcb3514b5deaa3f7aec0ddf4350c0fede37bf5b2c6bbc7dd5d, 0xa6fa1748fc2ae092f37fd5f962a3618f8a886506bd22cb2cd90f2a6555e84c8ea01bd863b40eaea90a9214a823130adcba6f3308b4fc27a4d4085dd38f18d67d71877d58282a0920db80468b6238674b9e28dc92cad, 0x16bcaab, 0xbeda7de95c4e6084e3499b78a964e61c4e911f47ac19c435b049e1408d66f2631850863156ed5c67b2c6da),
  (0, 0x557acce7dc0bd4fbf618545b0da26d2e2c3b7bf1d2b4f845ee0ef9e7df9628bda6dffd3c4899d119d336f365a76a18c043735e29699058c6fbf5c1ed5f564e293c4c28cff2450d09551558a6f9c757deb2c52, 784, 0x22bb17656f7ef23b20e32cd71cee7033e045084bdbcfa19532d73fa56c9a9b9a02f98be173115e0b373),
  (0x282bfb6454ec0edaf81d2975637db452b9464ffce37b5051dfb201f9147a18a8e28fd4a345050134f3561d5032f975cc027c05211359075e58a03e9b169499b3d1b8a7c834c6ad955bd6b875e1ebcef9744, 0x2316b933500ebddad4f25c73e76605ec2f1257d4009ede9ec2785d6593e0f6f8db4c0d7a122cb749d24a26b8a95a6b056639ca3c7f060a0c9c6e4c4c119e9a0d8ee5f6e7e6d5c9d1a835f9a0f38d235d53d, 0x3859ba931f, 0x107e20dc955148563eb665930d71e9f3dc5fc891e663d56b584aec17e9b7b670c430a4fb4c189f875c),
  (0xa8db15437570b0f4d81c78c60607615ea49dba341c69e6cb6706de2e2fbeb37d0385eab7094dd955b77d7d32a71d24e832c4aec7a014ab9e172d63563a9e0bd7890d63c377e2ed209f76f90d7, 0x7a07304ac3b102a2b7ee67756e6ca8513b148b0f194177c287d711cea124d09710b0d8adb788f8582328236b1d53095f6122614efcdde2fbaf7d9d58e880379f1a250e79c90f1d184db623109, 17407, 0x13a4d5d303383cda4fb142dc3d065cd02700a9c5c2e776d2dd64a314eb2e6b5b2a41841ebb2da),
  (0x2f7f7900e837666db7fae110a2e0bd3e79cf7c42fa0d5d99a0f9eb9b9b3ece1d6c0cca63c5068645d98d3098948621c31fe6991e4d7187effb41f0b68eae9126a8d3f501f2ddf202118a9c, 0x2d64e3486406fcd6c5f61cf6dbe14ad19e5a35b5efd5c9e30f10a686cdcfdedef0788842b0813a70a8e6fefdf64805126ab02bab8e6d92cdc43fc9fb1b4eb8b85e3a2d2099695a99277198, 18188, 0xad83bacb49b0811182a561e26ac5828ea4002d3d48803c9b3a3d910e94506f05f67fa4240f9),
  (0x7c375576f45c0cc47ea2e32efbdd220672b1231b72ed26381ffb90aa12f03f552f93244854b187af6c581dbd5369cdd297f0540b36227bbb1ea16ec8d6ce6bc1b98085ae0bde36785f, 0x833a718ba63fa7bdbf6c97695acbdccf311327edc80fef88b85b8795f25f8fcff2cf86b9a8bc7e308efafbab08e0bc1f5033ed07a15eceb6ff1adca65454437c343b054ef37d3bcb37, 0xb2b6af9f07, 0x3963887e4d3517790806c707c8c87c580b04629b64b5e59236d8254085318a6d04e502218e)] _ (by decide +kernel)
    exact row_ok 114 131 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x2ddc58d6aaa8409949ee3c245dfdd7c241bf4ebd07d84515931b96e385635a2224c4933bb7e195965 := Ecpp.chain_prime
      [(0x272369f171bd89baf3b118842f163c333d9dbd023b7ddbc7e8fb4a509f9e69af5226facbe1558c1ea, 0x41439837ea0f11c9a6fcc9b28b89899f207699af4fbc79498d27d2d0b39d8a54a4c971f183b592d, 2, 0x6379dc42570d9dc435d7e7d5272b6940f97a80e55),
  (0x151b95e4eb21a802d74e760a6ce55d14417da035bfb025f9aa80f7802a0e580b3912d9bd2ec80d3a2, 0xae76caa3f009c9b05250a59c2ce621d6d157134e920d478c2a24c5847cbbfa885ef0f1a9eb28f577, 16, 0x3c16cbf179a79c40df96acc01373b6b0048b9c8d3),
  (0, 0x19c547a67263fef1cb4ae98deb1935397d377d9bd50e62cd0b8cfde5647a9b94892f423fd0c0cfd, 0x50460303, 0x197db7a4737b7fa11e9e3118d3074f261797cf68e),
  (0, 0x46fd554c4ee6c93afaf927c4b509aace514c66a82ebbd1cec23344f3a86d16529ac1b725, 1996, 0x303ec0290e7ab999f4a987f1eeaf8de526bb1),
  (0x4ea8253775fe06c015403246831abecf0abea60e1452b5523d19a08242d70f4928fe, 0x4e0f829e1cf93fb79972324858fa3abd894e22cbc5657af55d00491eeb5b2deefc61b, 540, 0x91f4f8677fd355180c806b9b102905d87e9),
  (0x3607481668732d860415bd0828c803201b2dd759d5f66a6ad494f7f3b9bc002f5df, 0xaad0fbcd38fd935468632584ca4b530f2ddd3c04cb5742528533579d5108997e6b, 352138, 0x485c9576443d94457bbe0225063d7e5841),
  (0x4285036e3db67a4d2e84722b0040950cd236817a0dcc5b34bfae462bdfed31, 0x57b0fefcd43f50fe51afb948f787ee8073813195322a28f5198b983bb670ca, 0x5fd1b56270140, 0x2cc5c29301b48d3fb9fcb7627be8dc5f),
  (0x5387c7570fbdab4d5c442e7dc473461ff81f97205c5e897e2, 0x1985181210f153c8a6ec7924374a360436db3d7e83207f582d, 0x6f3fb9f3640800, 0x41fdd971ce64eddea60bdf23f),
  (0x1962b9ecefada4a832c29c996e2d70f87640, 0x2790ccbcddc48ec258d5a849f48ffded4e55, 0xb2dcf462978a6a, 0x17ea56cddeba3624e51),
  (0, 0x4d099385e42223059dc802, 0x28ba6c663b0, 0x2e5435d7ce93),
  (0xb9a945d3e47, 0x182f3cfc18e8, 0x348ea8, 0xdb75a7),
  (0x12106b, 0xb690e7, 520, 3299),
  (20484, 135, 74, 471)] _ (by decide +kernel)
    exact row_ok 5 131 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x1e2778402bee4c6b035c31ce3cc6472fcf58e9987b6b := Ecpp.chain_prime
      [(0x57be7d731c4f45ff923fb149089b4e5f945f0cb6ca0, 0x97ed16f6b32ee0d16c0712341b314f902103d93914, 0x19057c2d, 0x9ffd07c35e444c603db7a0),
  (0x10724ce6478ab6b54c3191c9bd6ec39a373d7, 0x99bd267f9b3250dd0683b269991ba62bce6b, 0x1489ceb83eec, 0x52387317e14f02426bd),
  (0x5dc53ad7e9f3418bd64cee477, 0x388ed99647719f77f94dc05cf, 0xe7808881ea50, 0xe45f26ca23f21),
  (0x103300d99b4bde, 0x2858b83e82c4d, 0x5b5353, 0xca8aaa0),
  (0x1f4dde2d, 0x2b2b543b, 736, 48283),
  (151121, 364225, 398, 2577),
  (610, 2606, 18, 147)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x18dc7364d46e9ac87a43865a9938269bbffc397de61ab6bce384991b84217f97b0ad97436be2411ffc6deef4872368a85 := Ecpp.seg_prime b1
      [(0x1641fb188f5f9f065918be29cecbc82ad4bce908c0bbfc278567f6057de15f9e18fc7c9f315011db4f4b9c5cd623b9e78, 0x15fcc3db5aca11a348a1413507c60e338a702fb4140ff4ef0d447de26eae773aa50b54a5974799e80b685e077416a03ec, 974, 0x5501914b10dcbdff023f23138318455ee5c7fa46e9565be01),
  (0xb02be9ce040c6f567ee59e98b883b2526c312d7795caa91b0942a262797d7906b8aea27e44d34c5196cdb224e72f6, 0x396b57ac4f1db15c205d02aa9c0001f14d0da911c5978e45beebcadd37b11b4f51102bf5fc1b5c017b7e4630502f99, 58, 0x314342a55c7ed8cf1fee7836b5fac21ebe90c75dfa9e0cf5),
  (0x134de4c5bd925061c45e4dcf82a8eaae0353792597517b7655a720fcd27661c59ac06a35b09fff64dc126906f30ee, 0x7bb57b4250724efaa47e1fc131a7437dd4432203d73859843915c8cc49404e959971fb05db9fdbe864fa1e62643e, 1862, 0x6a23ea3dad2344408286fa351062ed35b6316c180efde45),
  (0x2b25b6d81e7af46954379ed59904e9f0b43d2d5a05a07545e2babe9e094e38f92f4bd791c3bf03dbe71f3161a9, 0x1fd63d4a154e4470990bf39ede89f7e1e25a2c2c8badf04b95748c83259307c6c3f2a3b52fa115e768d11c146d, 0xf2f4b3482f, 0x1f3068443ee890e14d5e7be8fee2fbf71b56811052093c),
  (0x2fe76f1329247a1fbc5320706c49e11f18a139882939357cfc0febf9d9409b17aac293976431a046, 0x1687ea32b22b68021b9a07a6c14078378954d8fedfb34ac4bcd66e18ce792f795d3d8016c1be7347, 0x1d9e8cfac4f0, 0xfe65a3538f5b5797a4797a3b40a4227bedb6a83d),
  (0x14e4f59c039df39b886f4ae7e0cfc2476d0489a5028a14385a3b5b196ec7811d05dfe, 0x886f7415756f914c3943ea861ea735cb99ac2761c10c467fc5d1946d9cbff9b0454b, 132, 0x1026cd3bdd7689177dd1ad4d0f9a09cc445),
  (0, 0x2e15bdf84104172d6f34b1fdec3bbabcb748ede4b1ef207480997d3e2cf61c6ed00, 43, 0xa5d030dcd317c33c2c8184fc799f7ffcda),
  (0, 0x69c1515e10fd2f2c5f704ebb582e97504e68e2e63a423753a1147f513c6bcf1d7, 7, 0x1328a64955246ab6cf72a41f736a2cda4a),
  (0, 0x7ab161a8bbd48d9f962988c85dc4974708989e6ca91033b74dd5b44180c11823, 0xa25c7f3, 0xb1f7a1cd676e8db37a193a5588e48c04),
  (0x11ce68325184fcdf6d1635689cfbf6c8b0cf1f3a5c2dca61d6be87f755, 0x52a021b8e542c3c932b2cd3b44ba97f9bcab0b847810df32daafe5ef8e, 0x42562ec, 0x2e0953ca0f2df4f6dbd51184f996e1),
  (0xf1d8d93ea8b6ad6377a3d575d1775e8ed452675e4f60fcde501, 0x1416fdc353620b6f6f3ea40424c4b590dca4158f9268f46cd62d, 332, 0xc24e0c3a2495b11d8e4326dcb5),
  (0x773473050ce95746a6d69d20d77b51887db456327dd1974d7, 0x10c720b7e36b94a61a4bb87c4b8c8ddb7beceff7627a19c399, 7296, 0x143c4bfafe04267a205d040b2d),
  (0, 0x3b31ec21241837737ed02d33fd00b2d0b93c3bd7dae023, 1332, 0x30e5d6a24a31ebec4a4e7dfd)] _ (by decide +kernel)
    exact row_ok 24 131 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x14dae3649a3a540aca3611b49743895caa0ab6a2bd67dfedf546c6119f6dae0bd44c8a34765db0cbe1af5b7b499 := Ecpp.chain_prime
      [(0x2aa5c5315790d2d3904a3a999f37d532617a5f4490e35816f3ff91d3b891841124cd5ecf52f2ea4ef344023d76, 0xec0921ff6c5901dd23abc3de78683d631c740a94a9e42d9b764c590902e2744eff44fd426bdb69175f340f21e2, 156384, 0x3c2d6e03bcc00f3a7a627def5f29978d7249b288030d47),
  (0x83419fa1579a46d79d05a479338c65f0646e5bfab4814e49c990cb33ffc1026b445a4fa6a2b99d6dec00c8, 0x168844460ede5d45a3aff381c58357fd48ad70f3d8807830b6375762ed997f9e7cfb62fa1597c37346d9f9, 20, 0xd67eb725e7ee5526ffe456c8a7d7fa3e719b34cdf7b),
  (0, 0x1aaaaa50577dec962ff4c148507992d5348dccc9945ac2297e8b88b9b552eca4de3ada04b4344df1ed246, 0x8cded0d, 0x4d93d3de3dab84160bf6402ae106e74540ea4263e24),
  (0, 0x1b709c95b81a93a97c0d195bee06035a99ebe80938bff8de21f40c181032ba3a3dce5a557628ce, 805972, 0x84e3bbcc68a054688d4de475a5130acaea63457),
  (0, 0xbb442518ef6717e5ed1efc5528edd8711e13f1039e6cb6a363c1c05b46e1f83af3407324a, 0x4e18131dc46915, 0x17b4556ae57383e962f9fbd20014c17ace2434),
  (0, 0x1371c883080b449780bfbb025f45a507e15b4cf1d7e81a6d6143c1e8d691, 21, 0xa96c3e01ac759228efbbfb27adbb0e),
  (0, 0x1ddd8c3c33ae5227a46dd9817acc501c045c910759d05eced83b3e1c6ed, 0x2932b457, 0x1902f61444d40dfc03f1c7ef96fa46),
  (0xbbbe63e1b6a79e94e106758149a85ac2d1226f2d746d321bea9, 0x29292119204aafc18d4fb4c5a7141b9a8c3126c3e569d8f45dc, 3680, 0x17d01ed80d2b5720602faf8a97b),
  (0x1003d55ef196ad52b0b9b4cfbbd9926b5299a774eab430ce6, 0x11856139c675c76dc9b3d16015dd0965910e25c6cdff54a87, 0x2dfc98, 0x2688cfbc16ac2f121a251d4a9),
  (0x755bea99dbac236526913039f8bbf1fcb3fae80a5b, 0x23a1b5694ba8d28e37412aaa2222b0f04adbcc48f64, 0x16fbf8, 0x305033409a59c9e91cc899),
  (0x801c156c66ae94b3b96473ea83ad81383a274, 0x28109dfd7a104c90e9e9a83a6b9ecdd44ba4cf, 32, 0x30a14576635576a9f547),
  (0xad81737657e7ad9382faff0f67e935bd5117, 0x5ff21bd14ba244f047f80c5258b150431c3f, 0x29cf304f, 0x5c2bca395e38707091a),
  (0, 0xa7dbf25314d6ed177f04d0de5f844, 0x6669d13d812b0, 0x2e775e08f1ccceb),
  (0, 0x1e69de9807319ead1, 485013, 0x685d359e6),
  (0x1397e0f28f48, 0x19bbb6c7ea12, 0x35c4a9, 0x252efa2),
  (0x47e3cd, 0x749a34, 1451, 7178),
  (6741, 3358, 54, 165)] _ (by decide +kernel)
    exact row_ok 16 132 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x12b660ccfe80425b := Ecpp.chain_prime
      [(0x12a566d2e398b90d, 0x3a80364c4dfa290, 0x4477c2, 0x107b9d487),
  (0x34a49ed73a, 0xbc1277ee0, 159531, 0x1abfec),
  (162570, 30001, 458, 3295),
  (3898, 3135, 21, 156)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1e591adc955103f1b93f44107920fcedd7bc5c616bdfb145f97b0a855d9fab0be158ee9bacefcc2acf527522541ccc10b499 := Ecpp.seg_prime b1
      [(0x7775fb96bf9de09d44e4cb65c239cfe8d94770b006ae1b9c5ca8c822b9960e347df279316bd22fa63a1938009a582206ef3, 0x5f0e6aaf025637fa204af1e1ce43bec8fa68e0b8c625f4841097ae308e34ffa6876667ac0e5da6169c19a50f96e4c9144ae, 48, 0x13f173416ead1fdc6ed921c643618047698785cb1ac8eb9ce17),
  (0x820b165230df993626eb903aeb03fda0af450dfb54a4c4fdcfbc3ca503a0061d500766f67e61d6f58cd019aa4a6810555c, 0x9afe79bf51ac4e1e0b132a8c2e4e2da567c45d75921f938cb8e9d81956302bc50b73bd52bbadaeda68aeadd48f5059e651, 0x21e35cc, 0x37f017dfb502ef91b71b52e3f6f597a89a97e2e6ab1823f353),
  (0x29ade06abaf9c3b7991c2ffe564048332eff548feb72d07dd2402a961d5e92fa2b8a8c477728f3b98e90aee2d095, 0x46d1c847f314585a8ef520d9004b8747edd959477e2b3ddc0bdd3c284b999e9b92dd8f6bed7ed27cddb0bef11877, 0x34ed0c0, 0x12402c7630c60dcd7512466827bcde22acb50c8c31a230f),
  (0xc140e622b4a98ae86350aa5ed73539220850b81fdc1686f0bb4a0281f813d7e3cb322147beaba69163b7d, 0xd3f1d74841bbcdf8cf685ab768c2fcd995f37ce239e235703665639018f951ce676f3c548e6fd53352ccf, 0x88c14cb26b90, 0x111b94c4b9567b40b622817847042cf351142c05a2c7),
  (0, 0xb2543bf0285d82cd05e40495234b5a448e086f085c60c2d8a11bfabc4e37bb55ef8673f04, 0x7632d792b30, 0x1957a709618270314fe2b35252d3b0cb2c51bb),
  (0, 0x1b2c2638409c2ef2c2d3ec7d18737221605224da2b915f0ecbd8280fd61b394, 81, 0xbc7d9efca62cc99729e3241adc1cb37a),
  (0, 0xdd7b32cb612f8635e89f2b692302b1f51b4e2496163a077929bc81f29a8a3, 217, 0x16b89fe32ee8882d3d8b0402fc033064),
  (0, 0x3ac1068f87c5e5f357696f70dfe71be1758b472fbdab645ed95e1301c4e, 0x1c2f4f5f, 0x16283c626b96c51e97d4cc6556daf28),
  (0, 0x4870b9523b7b5e51eaff466f4f9464d3d55f93fb4624c24d4f1c, 130419, 0x317984cbabf7d988cb554fc7dd2),
  (0, 0x41a8100878fa5d97e115025be39d03a0cd38dfbb2cbf24c5, 106873, 0x1433c97026cce76464b7f82c6),
  (0x3c4e757319ce12913f2c14827d46116339eb588cee85, 0x2889dcf5ea3279c3a119236178843f3fdb3ebaaa691f, 0x177e64, 0x1ad07d1d6043ff6a51dd193),
  (0, 0xcfa2fe682bb35fe7de2d17fe2ccb192dc6bec4, 460677, 0x7259dfa632e4d37db1ea),
  (0, 0x4d3714eae134c72b44261ef687a2b152ea, 0x3385cc, 0x30fc416004221b4405),
  (0, 0xa998449c51dd7c69c7b8e384f7dd, 32412, 0x38cb8fdd8b4ac25),
  (0, 0x18fb7bafedd0470205539f2ef, 0x32d7a9b963, 0x4b69e0daafee4)] _ (by decide +kernel)
    exact row_ok 27 132 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x7741fa3d3e0d16e8ac28804cd0b3fc6f8f59fffeb9533ca6057a35b13fa7df821497 := Ecpp.chain_prime
      [(0x3b9db18380e7cb455b1b54ea86ced2c830226da5497c5cba9652b046d2f7b067892b, 0x37a0a39f5ddc76f92a3628eded558e6bbe0091c3c4b273c3bb8542c1a84857a169a0, 0x45c8fe4, 0x291e3698434dfba8938c7af409a3be51265),
  (0xfaca7eb8555bf87a1bcb4d5364025d3ecf029d267a5578bf0ca0b4dd9c579, 0x1104d4126d43f4a623ff04582a86a61be48ef158728be13c9c25e784563c0c, 0x2dfa02020, 0x13672ac73b939b7617db6008fc1905a9),
  (0x26d890a2ceff4d0af3f453cf07bd626799ff601c937c5b69d2fc9, 0x94e882310ca9cc1c2816e15f3c63c31ffc479665db9e516955f02, 0x11377ea4920ecda84a, 0x27848c36d1e73ddda58e7d87879),
  (0, 0x74b60afa722e11d59905f457d72ed80dc69, 0x7357165003, 0x12be1cb62cf9d601c1e),
  (0, 0xa1ee70492e418e44549829f6a5, 0x865fd1f, 0x1ced42d32a63e2),
  (0, 0xac9a951bb0df931ac74, 738777, 0x7737b6ed40),
  (0xd28ea854a6c115, 0x3300ba74db9a4ad, 0xe2f85a0, 0x189f50bb),
  (0x100ff294, 0x6e19d9c, 961, 31242),
  (973019, 68039, 480, 2965),
  (1121, 2032, 20, 89)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xb4e37954a15ad8b36bf9b119407c119f8d8456b42983f841de1d4fd7b7a4ac4a031ef49b5438a09988899d3002742429fb7410b499 := Ecpp.seg_prime b1
      [(0, 0x4497c9e22ebfaf92203759793416a2c87fa8df926a9b1a7c344f3de826c45bd474aab3f47afac148703edf19598e7a08ae5ea2f86c, 285103, 0x16da44bbaa660860f2ff60ccf34b6899d2708a96cb31c3ed8db6c0),
  (0x1d4d916cde34275e53f26af919b6efa903ab66c0395e4c1bdfd91002085eab29a70cfe099ec0e6af9076acda6525d41f292900, 0xcd5de8dc231d6059321dc9831b90227f7d10d072284ec14d2a28291a72bcb5b14d0d967df52a9ab3bfbf384a90edbd7aaa36e, 57324, 0x1bbe47d8e569360a165c32956344a4e8bcfe8f1d645cbbcafdc5),
  (0xd366d97741e91f9584f4558b39c72807661ccb49a241c81fd9773c369dc272bdf15865b74c54f5522a2494f5f1fc38a12, 0x27c881954d9aedf56077b6394f75838f3d26875733e81c8f1bc3fe9277dea5d11ba8a15b9a8c37cd444a92126276385114, 626, 0x991e28940350bf76089746d4d6cddcf93874d91f03236792d),
  (0, 0xe107a47f59a637fadd1d6d465848e960e24dc758c0e9cadcf429c8361288a5426a8cde5859a903c0fc3aa460695a79f, 112, 0x14074c46ed2fe00ba9d97abe2407a62765ba64d8ed8d23473),
  (0, 0x4141802d1a4161406adebecfebeda442803b94846d295cca60c50fb244c4d07b2becb157a3debbc1ef6cafb75a374, 92533, 0x65cf52b8c2b2286f0ca4ecda6f98d876ce84fc5bba1a702),
  (0, 0x36476d3d47867c13a25c7d17b35985a3e8d6f50c1992024465bcba3bdcea62fe28178bf7937ebd5c1452fd6b7, 0x1358a705, 0xc351c11507d56880e736f4171f13e0ba89b4c2d26a53a),
  (0, 0x109fa27a4118c29879c53eded891c1c061ab90db90fe8cd430150a120ead7433cec8c6485128a441cad, 0x1d159059, 0x2976c5867fcc69f89ee9a38a121ec958ce85ca3e90),
  (0x3454c5e62d71f23f5151e1ea6ce2c494e4734b23c4382535637efd9f92487c174dd862c2dd4, 0xc5788aa0f3e5e5ee5ad50452a750ec82514529f790cc2f05f26dde479d89548b11e2acc2321, 571, 0x7e08dbda1c3ede3a2d65ddd731dcdae118852e),
  (0x2b3917d1a7562ee971ee42269d6c6da8aa4cffbb1d0bcee8bb3cc535eea04077bffd14445, 0x65e73e1e2cee69b7bd81026ad26cda1d22d05c37b95c6bfe4031330da24ca6c066f734056, 22, 0x61e8be890a1140bedf9aff3e9e2c0283f54a3),
  (0, 0x1f358ff71fa7cdbbc1f895b4708155284a65c7642f5a62fec3503c12474ff0167f7172f6, 41049, 0x2be2eb5b439c3dabe580edc99d1baa2a4e9b8)] _ (by decide +kernel)
    exact row_ok 35 132 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x44e1a45f218ac0b43b61ab0447c67ecdcb9ccd0c9445f563800b32ed21d6edf9 := Ecpp.chain_prime
      [(0x2635e82eea2c1b0bb9e39b7f5d4a53681275aa68a8840e098c99d4d49f310913, 0x2b661f4817754f1f2db278dde02efab213fae5740a876d6f377cf07106ce23b4, 94, 0x2c9708403548cec4b3a8aec5ffc53c825),
  (0x11df994a00bfb537ca967375199a6f2eb99ccfbb203b4b6fffa8e120616a53, 0x129da1f97c58baea071c2141dc0f8a44013f86836a662b8a44288ebf24c638, 0x1d3825b2e0, 0x1143b014c2be7724a1dece54be91d43f),
  (0x873db0f1164e51540e845b234e6603c760c2b33d22a5a446454e, 0x1b3adf2c80ac966e6c1e856dd29316e3fc55ac902bb8ca41ca884, 0x6459d52b74, 0x5441b9d86037ac0f205e109b037),
  (0, 0x3b6e0559f785c35ec771b535b9b86754497faeff7cd, 0xf7a67, 0x15ceb64a44e3ccf85a8ae94),
  (0xea9d159307d0b5e606a060018ea2810ff5a8bc, 0x6adb9f133e5a088903459e7bac343223d88e15, 54, 0x256e7a7abe7eb0b1ad6f),
  (0x43ce5de4650617b70f73a6c85777769b4ade8, 0x1c3d17e4c37f0d2791f32ff60837604764654, 0x209455bc40, 0x7f673a980793b6d50e5),
  (0x1c6ffd736d3ff8200f7d0b9b0317, 0x254907d96ca20762030065726680, 0xfb5f870, 0x1a5b0f8095d6b45),
  (0xa61b076cae68b7c435dc, 0x1be00a4f09ffc21645489, 0xebcda8, 0x179aa6d7171),
  (0x179ba78bf9fba3e, 0x1ae1d5d21a95729, 0xb503056, 0x2e2ae62f),
  (0x304e3afc, 0x6e9d0a1, 6304, 95515),
  (85648, 4292, 120, 305),
  (1080, 195, 10, 137)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xdccfad9bcef76587054e4caf53376b706a978766e623e61c6a898e9733786a921ef1c7b71d3d326041176506a0253b10820f1445386fd := Ecpp.seg_prime b1
      [(0x66607409875f0a13491174230ad7a540b356fa5bf63492e738ae819e276cb58656f0d595a40ff59efb6358fad7ad4a320e6fd357c92f5, 0x4f9d47f66412b5d4261ee32048673bbba0130d900dd57a4ee64e98977576d824b0dfd136d2bd2c51002ae71b69bba89309272af361c35, 8, 0xcfc78ed776e715446ce241f828d4ecdc3966d69842cdc519062484b),
  (0xb1c27d0dc4bc45cdae5869da522bcdc5787c4e0c3df7723f1414a8474452b106c2f8dba0728c6f0ba9b8319005aabd687e0faaf96f40, 0x11bfa320e853bd337b7ddf925196a2e9696dc7929477fcf6e9835584279bdeed9bfd4a5fc3aa5409ead6aad9ba1a5d3ef3afc399d549c, 0x3185cf90, 0x2e8594309270880920a979168757ccc6a29dd45d96006563091f607),
  (0x3870763e7ee8000ec8ca083aabba45cbb3cbd4c54de0cb7d3575f9334ffc4f3bd263bd3ea3b2b1aaca60ff28e77c3452ac5b3, 0x81c0117d84b1647d4ca59e0207cc38b0eefe0c8027f9400801328822f04e485efc1d5d15fc6e2edf062e3f0a7f336d5f22da4, 8, 0x687001ba87525f6043583010bf8623c5783bf5986259617c881),
  (0, 0x2d34a2dbb4441891f491f2ceac3685387ee47c17bee632664cf040d5a255fdef6630ccb28c1cd5e835aa239f3957a97bbb58, 0x157b54, 0x2228b8dd1c66176faf32b5872c06c6be9624fd46dfcfe29ea7d),
  (0x256d3cbe106a9805606f22650b2586490e310312660affc7b466a3e2cdd9ce6bcfc77f6bb6d28f23202340bb21a7865, 0x3ddf8f9865881dd245309a0ce404b3cca645c2e5cf4e2a291b4f0d4fedc4dbcd2f6bb80a3e1439f40d63efd13c2c132, 0x26a4c7a, 0xf3ecd6a46ac7523138efb4cff13e24d1b5e9a9924b9a4455),
  (0x2dab3112149d3661c069f5fb79d00976ebc7e54f25cde93f0b4494217c76913133b4e8072dc776e5db14bd34a, 0x34d88b3273536f3874245d56b05d0645040fe0cb627b83a98f887b7af12ea5d6a903590f6e2ae1bca1e6c5f85, 52, 0x5dc12594c3369938c378bdb4b8c91e7eb1f5f9fd3dfdf),
  (0x145eb856f9ca7301132264173ad62b32c667765db7fe298db897edbaf03e19453b13d2cb83682f532400bbd0, 0xff2740cb3f882001118cba3fabf5ab11bf82a1501f1f05e7578137df355c34eaf5ab7d345e0ed4ad2130f1d, 928, 0x1a0071c6af612d26b0636806760c1286259b546603fc3),
  (0x1fc65af04f4affb020939623cc49b6798713e3c29519a54ae437f6f64cf5f8310ab018671ccabb0f44fe3, 0x6068baea3e1c0e0faa8336787b85b4a6a80c1e496d476d2854f9684d17ce81a4d2b3000a4690309a868f3, 0x1c8b04df2f68, 0xd760195a6738e7c84c9fd8ec774f3484c989c8eac9b),
  (0x41a8e706d3003869f7462035647aa588aa79b1c27ac2de34addf78e654e07278fb098cb612, 0x2942b717e7156a4c95ff6bbb7f8a41cdba4655d34f8e90d18789028f009b8f8cc1819ad8e9, 0xf527ce33, 0x305d695580b851b74ad1b02fb7694d0769ef46),
  (0x76f0561ee5b3be2b3a1b3baed065c33177ed386bcff64e0c65e6446289eecda51, 0x3e6a8d2f8ae97f0320c2c5176eaad8f0036121db6732efc5456c3aac36209af713, 260, 0x199d10b0c2d56842129042e505c1cfd9cb)] _ (by decide +kernel)
    exact row_ok 38 133 b0 (by decide +kernel)
  · exact absurd (by decide) h3
  · have b0 : Nat.Prime 0x2cc92dec1225f66f95481b585ea9169447572fbcdf292f22e5adb8757c2f35a35f2be77395dbdd18dbd := Ecpp.chain_prime
      [(0x29568412aab78bc7ff8eb5f5a62886ffde2190dc184f1d9e9532992034d4face21b09c9a7cbdd1f3bae, 0x1a433fdba5ee37151294f353baba58903e3255447a2f97a1971c38483bee3d4008145d29c3da4da6cc8, 10726, 0x744a406a765fa623399d68b7bfc4bd6d6f6dad6d69),
  (0xeff90a34fc298b217d706b062253edce227c1fe26e33b7db79a967e376cffdd368fbe1f286a7c5c, 0x2cff38239c5db8bc59ddbd57def92c2c54370b69d9a56903416ed788911a510ffb0a50c0344cd2a, 1337, 0x7bd8dd4f3da7ace435ead41161d520b3e5c81812),
  (0x3876dba2f86e108a2c144ffcb84f2b09a9617e5677d6e996a60ec08282461afe894bfd08805d, 0x3e1217650fd9cbc269c5b1bb8f45a6b0e74541bae9ca905c97bd10344affc4a148de1074861c, 0x19aab3e00420d1c, 0x47c5b0db202df1c1bc6c0cdcb1f0be67a996181),
  (0x9e1e866560cc61edfe4b37a06124dc8458e8ad241750bf5a8aa53c13d56831, 0x1123195c36a6135dc1d1d7b130ce25cf7b52386ad180b21690005621ca9f6aa, 0x1e3ebca, 0x62ec18b724ceb27f0834844292256ad5),
  (0x32339b232e5eebbf2ad8d2d7ded10ae45fff9a4c1c563c542cc4f983, 0x81dd192f08dea85358848ca32b392a48deec0be47a3e4fcf8a0a2cb1, 2740, 0x32b904ec104a7c6217f16a8ba96ab),
  (0x103286b25ce04d6c3c6b3586a5afd3f5f3753ff3f09b87762f442a, 0x2077a2d5e1c805f95835e4d69bc5caf7cc4bb82e6c39833479280, 0x8fc45f77c7ae3294, 0xc89777a03166ed8a406ab6aa137),
  (0x19c3f7cbde98444cfc6d40bf3ac71661d0c964, 0x10317ffe78b43e4ee23a54d25d0450a853ecce, 0x9b1dace10, 0xadc71ba4f32c698af27),
  (0, 0x4b458dda582a40c62052a62c7016a, 12, 0x4a17a4fe4c08aaf),
  (0, 0x3f0e83c034f226cd1bd52bfb04c3, 0x2aa330, 0x133ef8d173e049f),
  (0, 0xb18df829af0a439773362b, 0x1873e2bb00, 0x7136137f422f),
  (0x13ab5cb99511e8, 0xb77928c466836, 0x26d8ad7, 0xf215e30),
  (0x2d129e3, 0x178eceb, 5032, 46753),
  (9413, 24777, 60, 523)] _ (by decide +kernel)
    exact row_ok 6 133 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x6d57268416ec53badcfd2c940ab8ba375c147d9b062d72e79e0f2b184b97221e4872ad6335337b0f3b32fd := Ecpp.chain_prime
      [(0x5b17873bdc7992ae6d2577ca09bf7c5ca6e33e214dfff7a1021e5db1302d0c056b64ecaca522496de9af61, 0x58aca80e7ecb905bd4b4bae0256d1934103f4e7fba2b44b3491dd8504b7b3a97dea8caa654708b365d8ee, 34786, 0x34c076f238cdde2c1fa3bd702ddbec7e798310bcfea5),
  (0, 0x8aa8b0d98db0d5bf22105b1c38f355080f06343f0d7469a407be4c89c02b2bf127b660aaca89a25a62, 0x167ec84ad9, 0x3bffd3ef6650dbb414469ad6731dff9ac0bd5d40ce),
  (0x1ec81e195fad32435ec9e4d14e2fc7468871d7bfe8fa8eb1e633564c88837d11b29c14c87, 0x1f2d9815aecd7e9427198e0c1692c4eabb366fc3afd6c117b8f5a74d5aaee6790297555c4, 0x1bc7e4, 0xa0fc8f671c7383fd371f1c1805b2eb65e879d),
  (0x15246c57199b6cbd511faa385546e0e5deb1d4904c923379ca31eb161a2d57be37d9, 0x5eef820cf71797c7078314972e80a169e18fd3ea53c6bbc97943e2e4038606f32c9, 1349, 0x10ec39ae95ccf382aacea2c74e728e2e8aa),
  (0x26d3b01b5c5a162510a81d6c876b4393a83ef06ace623e6af56defe3ee16db6a8, 0x701bb24446fef226e1e1b10342b7e933c6ec7082cb1c64e45b98d9c1b14c060a7, 86, 0xd5f9a8bac9eebeb2a4cd1073aa0f34a17),
  (0, 0xa2637a700ceb0de0bfbb9b85d4a40de8ae60721ca0cbd8b1c45430e65c1a4d3, 156, 0xae5dcda37efc3621e3978bdfbe4f5bfb),
  (0x2d4cf7969764b8129436ece9a62727a2ca998f77cbc696261a10aefd1dc523, 0x58d8729e94d7ecf6420d2a277d6b657faa2884eaf13a7a1bc65f342cbca10, 0x2671060, 0x2d89282b59e40eedf9483be6513ca655),
  (0, 0x2b0f48489c31bd013bd45dc2095524f664921b9ab08145b520ab163, 12, 0x5e3b6fce8a7b4861d725140c469f),
  (0, 0x23cd7e21633d24d7fc55fac9cb51e53851b6ad64676987e9eed612d, 0x15b9100, 0x278de5511aba4c533d0b145ce8af),
  (0, 0x56bfe78ad17e8fd6b6d5fc803cf8e90d2e0ed774c7a8381d, 0x1af836641, 0x6914fd224b9c498be037fe0d0),
  (0, 0x370624580be99d90e34404486827c0819a1db198, 136116, 0x30da04cdff5843c35a789),
  (0xecd0516d5db4f0461d637577154cc2f948a, 0x29144383fc6736583216cbca21bb4d2f1c1, 985016, 0xb9972e5659c99827f5),
  (0, 0x4dfa238ace2bc42d7a01d6f03d182ee, 0x1cd55a8c, 0x3014ab644a67d165),
  (0, 0x486dba5ed07d8ee5a7eb4be1, 0x566dd53, 0x3281e989253ae),
  (0, 0x1e2b689f318e345d5, 10101, 0x418543a02),
  (0x575a333d6b0972, 0x3b7c88313f27e2, 0x463eaac, 0x1a43a5ff),
  (0xe4f30a1, 0x173f118, 8150, 35959),
  (10473, 38543, 105, 306)] _ (by decide +kernel)
    exact row_ok 10 133 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x1308b50bb7846a8a5bd96fdb3ccec0afef906fba1a7209b60f81630a091fac57a55dd81d09 := Ecpp.chain_prime
      [(0x5f577f46ee1fd09a095e4964457f926dce8c033a8b14ac4532b503a7c644bfbd6d7b6955a, 0x37210148a28c65a348fe780e705aeaabc70e94a8eddc3dc3cee62c277f956e7d154e2fee9, 0x20df80f93af434, 0xa0aa80b2f0e3bec72ae83d79416da5e53fb4b),
  (0, 0x84d43d377ed9df85a087bb724031dbe7ed2718d5d6566d819fb58489722b, 14196, 0x2bb99f7e148942b23056adf756b76eb),
  (0, 0x25504d17c06d380ab0a83f801402465d8c855407bfe0397c04b09e995, 0x8cd142c2c0, 0x167aa0c97086d60a4a781975ee677),
  (0xab85c2d6f33fd14c1c6c3c834cc9ed28a3d298f9f8d2e9, 0x4ac91393b9393509c7fb4ce4c4968d769b01aacb3f06cc7, 11, 0x55e6eed384ec4ed8f031e0d6),
  (0x382559018a1635eeea00aa77e94b817ba09dcce817e7cb, 0x28f6ec282d195b4c4b9aa46619eb12a4fbb4a178d9f7b2, 135, 0x159f872381b3d5cd5ab37178),
  (0, 0x9794f2dd4978c7cdb1e93ff2223907a758a90cbf8579, 0x3b5af091bb, 0x11eb1758da59c4fbb0486fe),
  (0, 0x148f1b8e11c44ff3c559e927c29d8f7bdf, 1089, 0x46ded203b8bd04960),
  (0, 0x11e52863b92712c66f07d13f2a89c6b, 0xc286bd, 0xc655aecc28797184),
  (0, 0xb4426674f338a2903b48ef8ba1, 0x290b59ded, 0x297e03ba3c0818),
  (0, 0x131aebeadedc004f80, 41503, 0x34b3de81ec),
  (0x605de11ce3b7df, 0xab9ea42af7f32f, 0x60bc901, 0x12f1bfe8),
  (0x115afdf7, 332479, 8885, 41962),
  (20766, 47880, 113, 534)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x1ce3cd4a289288af1009281f91131724b85122a2119de6bd2a94ee4b99f2c08f4ceadd49962873b4084a056c6b11bb70e899eb1febeac5ee312911085f := Ecpp.seg_prime b2
      [(0x3ba131ba9500dec97e7e57a23d11f9f36e6e9adc1eef37de5dfee7655de93bd2abbef22aa2d5cf29cf36eea028a64907cb32779efa310aa8b4e8ef041, 0x22826390fbfeafff11091cffa910034b4274a7546f0f9ec7c8d8cc083b8e8cec6981d67f7e8639adb064bff344645b183f925d561baf11ec2f7998c91, 2, 0x1abf7f817ccad9445b31d0269875830a35693436cb893487b3fb77d64b1df3),
  (0, 0x8dbf8b6d38289cbf79d24a88a4b664bff7730b80eccbec98354ae15d8cbeb524fd492f3ab10228c74de145b3f826342d0eb6b2f402e0466b51ddef2e0, 235459, 0xbebbf06272e61cb74eb062363382634380b94888ce819bfb783c222f0b102),
  (0, 0x132e168a2b1592749cc86881d10aa3fc260cb2cf148d2548624914f04c366b907b84083f46961b07a7eca4952c19716daa41e38c5f373a012fb3c, 7, 0x79026ea3d1109f65d104a098d7cac9cbaa438039269a81b4c3e6a7fe1a6),
  (0, 0x37a2d15662a2c4db0d1ef0a5f3bfbfe92d2d59051163ca2b558f236da42163bef3beb11e797ea99ec13f58188e5b4f286c3647fd32e7f957ab6b, 0x1914174771, 0x159cc89efcc159ebcb23d5fb932060e486277265c774bc11f2a7f7542c0),
  (0, 0x1dc83f9e53d8ca8e9f52b2b834889427bd731fa6fd92b65a46644237abe5bc7437a2515f7f62ac5ef904c0ace47a14bbcc28040acd8, 0x20fa7c4cd, 0x4e94c13a7e8f13df1feb0d3b63909834d6a0fa2ac3e85c78f6b7dc),
  (0x133719f1a42a30975cc79b464b737be89732084b360bfe7f169d3c45c9bae1c42eb46eab6f0d49e89451ed90104a39854b2, 0xa1708f91791a123f5029dcc16bf9e46d6b25c213ff1f2880a887256cffc5fa9c5eaed7310ca4e19982046a3cc5e8638df3, 1377, 0x5905eddcd32935f1aa4705bd733dc5bedf7a115c970bfb2744),
  (0x7d1a6c0d1e718e6013107f567967989e487474005ccbae0e07b7ef5a589464ca471dfc1c8295c7c9223176519773907a, 0x1c3499a47653a2b392cc90d4669db71e0bf5599d9ffc2afdab74899ef01b486ba03a62ada8caa35375f5ef97a20f14e1, 0x385bc91f28, 0x269345dda517f1ebcb5aebd33f262f0c04cbd5bbf0a5d991b),
  (0, 0x1d22813aafb446e9186c539c8b3e3cf93a5247438a403544aa8e7181a3b4a2b25671263cb0db7ffa66d7a39, 81076, 0x1a524ad0d2b8a1f9191997b6d7451c210473bab9fa33),
  (0x4b616d7e00e80c88c5b96a04963cbbe4703607f642597f9cbb194678003aa02d6cbc1f866caf4fc74c, 0x11629e690440876f08cdddc4b394defee9a78f7dd9b7155e18f4f83efd6deb54fd6cabcf15c6ec4da0a, 0x1a1d7f6ed4, 0x402ad854c0b394a5c547fe65ece2403d6fc15d11c7)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x2f36d08df4d12a0c1ef8f9aa462df746395dc9fde287ace75ebe90b984d829a2918ad01ea008aa5d9073808fe689e29ecf2ac2c694cc5ff87977654dc867234c8a834da41f62f655a1a2f1 := Ecpp.seg_prime b1
      [(0x20dc6bf963144ca0ee606dbe793962e85c0ec0403030c529571dff8952cb567e295c201233265087e21ea985c8a3bd1c4a301f0b05d30fc6fda1603404104aba7385e8dd0cde8442dd4bd6, 0x276b0d51489fa3edaadf83bbf622b7a6dbc8fd76416a1092b5414a9bac6c093525e51f4e1e8eda12d74f3996580cab2ac46086f097e6c0354ba90170172bce9177a3c4b93a39ea22e0f1cf, 6, 0x8a39b54fa38e8621df919e0163926b3fb05bfafb0785f2c4d728f8bc63e47a7828b1cec0be5),
  (0x18e572de6a741db3d2ad373afe715681cf97391e85ff1707a78b609a7949f1e562fdfffc613342433e0431140e77c8e383712d0939a9b20a29c3f37347fadac039423fe2ff469847e1673, 0x40484c2e0bea240070001ace67a17cf642e95ac43fe189ae53543fd3d954710285706c4026499650ad91585f5b27b2fd37deb4271afd3a045bf43f1045c0c1ed5d2458f8c1b81c335fb20, 80304, 0xcb19544abaca80da64a20c129f43e6f84230a47468bf31697022f5a89963e87bbc0569384d7),
  (0x5860fba051c66f9f3cd10b447b9699164072dfe7737d17c465222078e3c8a9986948be247d8d3efa458a2e05ef4a9502531b42f8267ba4c991f185d7d866db09c96926d1ec0c69af8, 0x5349aca9510d96a5b6b1bd266a526d309352dea58ffe6fbd4dcd15fbe376fcbfaf45d8994ef4dd078643f35fe521d3f0ab27d9a3c8272f80f6a8f81fa28edc52ada5f6bf68ac56173, 0x4379dc, 0x5e1df7b9f66a31301e7482bad099ddf893e71a0c606e21ddab69c4573ef8cded42149c885),
  (0x1345fcc58bab4176eedeb0f25d6def5e8437289fe89867d0f50d8dc1295cee87159253460d5b7ca0e2b8b7813dad435ad2897d358deced57c7fdecabc5e1573d3e8d0ff35427, 0xb1fedb02ac255592191be1167b4a55df3cbbe8e64d46e87573d45f55a5ef13dca3077e69f38ba3ac84676f90ed4c699ee1b9965d4020b251deca61d9c3add6309fa43d692ff, 19, 0x1954d9163de333f90145fb6c4603584ee4d29f8f0a6821206f43a16621c5568a87afb84),
  (0x919cf9796c03f079b8129125e079917d3e58abd901a16aba8593d582eb6791ad8d6e4b701eb82175c577fe12a65018ffbe0502ba36f975138d71401c490a46c1095bf619, 0x426b743cb8938430a88509ae578be94dcc38d2e5e45c10eb8e1fb9708ba45b0e00b2cedf6ec2ed96170e6735e3ec640ac3cfb6147c4ba3284a220e20d300c6448e0840c013, 0x159e68, 0x357e3d01cb82fa2d6c7576ad0432cc92bc48c803dd9a8ec87011279eb829bfe544a9c3),
  (0x5647f6e947ef75997e3f9d613924814723a697fe70daed311eeef926e59e140f42a3abcad6f997f807863c398280044af83635b55fe3d0ea041c52163c6ae5bbd9c84, 0xd234d7b170d95dfdc5b4d6cc0267d249191288edd7f6d5b7849a9c5c42c76b17a805e6854693543d219f517dba7d6293918e9d9190efbe6e0e229ed58a65f1d5e645e, 59380, 0xc29f8aea5d6f351eec18547f61845c43c9bbaf7586243d87dec2b9a9cd9beb5215b),
  (0xd98796934977300175c0d4a2cc1cc49aaa635768a459f5e5abd11317f5fe07c495a5a60c75759b90d11b3e145e8a61b1b8cb59cd0404c423d32111ff895871148, 0x85a8c8c28ab4f97904ca61cf964ca1886f9dd13a33c9d1b7b4887b09d55e206a6dd5fed86d2500072393cebfa95bca69366ed54ed9eed5f7fd03c8e33c0fee575, 0x94818130, 0xa8dfe8240e156f1e7e327a77377920f48913917711df40d5c0aba66083cff16b7)] _ (by decide +kernel)
    exact row_ok 86 134 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x245fc30ae48ef33110cb11751 := Ecpp.chain_prime
      [(0x87870076119a3ab1b9f16808, 0x1dde4ea928bf6f8411617c61d, 90770, 0x506dfbebac749),
  (0x154ad4e87e9483279c317, 0x93dcb0b734eb5a7980a7, 0x1885d4542, 0x1807b9b8ebd),
  (0xb3bf462da072, 0x41ef74287a11, 179007, 0x242a572),
  (0x999ad29, 0x3271abd8, 16659, 87550),
  (56206, 74499, 147, 1520)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x2602b177b9c4983c3b33f0e0c7977426e3dd8dca51375818650846dffaa469f0c8a0e8f4fc842014d9f7fa5a35cb990824c91a8227e5641 := Ecpp.seg_prime b2
      [(0x9833942331e2d4e08a4bb4e1aec670a0416fd3a64102b9346d3334f3335f8dd849c804a7f4e4b7eebe32a58367c1290dadd0faaa2b2280, 0x1b3fcd9fd2deac38322beb8fe222e9980635493ccf6d5021a2e37d5e34a4a25b12f2d31622c526951b00e06d4212044ca36a5fda136ceb9, 0x6cbad24, 0x37e80a6e14f84b8b8d1d466451a81cb4f70156f92593636a99b7e843),
  (0x4570e5c63a413563ce519ba81bc5b2256a708ac743d0cb79f68cdcfad0f71dd51593b5aaf6e72f838c92ad3ae3479258c638d22, 0x45e920c0ee0b1108f0486e0df54b32d4372c0096cb225335c402db11fe1a277f2c38eb394eb6368e3093b77c5cd7383d183de4b1, 973978, 0x2bb7e21a2fea6e5d2761b00e148af51417fa34163257e30183a5d),
  (0x4fdc2d90e9cde59d62e3160b0a607855481084d3abac8618dfb2c6c5da9e146422e676b138a7a9814afee7030e3686b2744, 0x2dbaf0c57585ac4d77ebce45dc2b25883cabf2e8e6759ac8f86bb1bbf4e87ee4b2ff1557cf980d6a594d924a5fea866127e, 20998, 0xba94c79d0eddd6e505277bdd3d0cb167f31b97dd1179832393),
  (0, 0x116a85b6c62e0ba61f1e0c2ed7f676311357f85cb507d1eb0669bafb175d61ff643dcdbc7c40b6e4b3a99d61cf177e57, 0x8dd4402289, 0x1842249bc5fcc7455424a75c165fbe109fa6faad8765080e0),
  (0xb8641906d9a7bda318cd847a2b84f9970446353ac10e5d07aec305a2cf8a30ef11965781659e8d68daf2c, 0x3531e21b20d31aaa0530c58ef3273a3ea5eb5f41c02a406d506caeb1bb70ff9d153c3098b7113706cf9b7, 0xdf3be1d869381, 0x1ba613e651be6876c5c42fade4815ff6b16b699e38a0),
  (0x1895e66dfa652855f12ff7ff4efb0fda2057718a6ce96e09e3c2fa416ad9f080bdfa6978, 0x1575e04c9ebb3200fe060c564440f6ade4f06d0edd06541976435495fc0f195d7529d492, 4, 0x43a8b2b1a67f1f29c86f5092701110f875f75),
  (0, 0x1dfdb451fd5ac1013f71e0b56ca9ef8be0abfb14bd67bdd73940fa39e9ea2d619f1d9464, 0xa1348e17, 0x1bc7cd81126838bed9b9f11dee585e9a4cc58),
  (0, 0x4d0e6acc6e96c686ec567bcdd455f2d8f6c933b167d64e6c9975064dec6b5f3d, 36048, 0x2842aec2304cb20dfe4a2cecb54367d7f),
  (0, 0x1ad1f1b56994270c2d6facc1b4924fab1016efc5dd2cec38693fc07f8b017, 0x1cff45f1bdca4cc1939dd, 0x3d4c3667ee8faecade7158f6c64effc),
  (0x7724f5b17dd285466e68bf6751b2a00a079f1199, 0x8fdafc01b5815f63060250d273591e3aeb2b92e, 4, 0x9e00c59429f716d1b10d),
  (0x101a1646b4f604b1ccbe0c83f800d7ee509e92f4, 0x2784591ae5f3477269960256f0422e9ce057fb0d, 0x22e2b5f, 0x19d468f23146e86a15b52),
  (0x1f4fc875eb23f3478188f8a6f363d56b1, 0x1ba9134001361641587ba54b8063f45c37, 0xc80b9a900, 0xa2d40284b7d9e029f)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x4f364f5ed0215baeb0764a5025289fd14b7e28f73e9d3f173538e3001d195b54d7effeeaf267c0caa296a6aa259f409638175ab1cc91b53f1cd271352d6c034da41f62f655a1a2f1 := Ecpp.seg_prime b1
      [(0x4e37e7fb0a2a452a20be21758f36c526396368bbb7d38d734e6ab2328e77d446ca5d4f2af1e8cfed795576177839fb683ef6789c57178fe6ef0086c000c64648a12d72e5bb022146, 0x34d465f2c36af72207e2e1b1f486520d7d6eeef53be943547ceecf2073e2b352cec7caccb6919a6be9c0a381f43b74fd13016b8201b462dc1aa0bd419e085e1d6f199a345f30d1c1, 864, 0x1f298558c1ed684a37934f0d16abdca5bf27cff230df57ff48cab80b0d2cb96dacf22986f),
  (0x133a745a94d672e90400372ac64fc4d937381e3cc0269e0d9b1d29e7f0a2aa27d13ae5f9ca5fa8011a8bef00298f9e0ed5f050c547120726151187fa5dda1b09b6ed89e217d7ad, 0x171c18d6cb58a5618c2231e476b427750337800706a42e2e43a56f31294ac8dafe8d3e35bc5fa58915403aad515327b7b17f6c062b59dfb28807195dec72ed15c518038617ae13, 0x11db3adac, 0x15372c1c1de69112ca809d627801775e20b21e72cc912e1ae1b9a8f0dcd2705113b2ba23),
  (0x8ffe115a0548a196c9ac4e83770f022913037260fc4187037fd7acb9436a73a0d85d2ed90dd5a95182021fed07f4a47335b9d3e45474a296b373953f1d42b5bcea50e, 0xe3b5c73cb102f4c7bb1e0b3267dd62e477db865610f7dbb92184b1d143d6620095365f7bf6004fab53d8b2b80bb61c0f6277c3cdfff19e570cbe5979be5767407cd36, 0xc71600, 0xa60313821ca8c35d2f085eb8fa1f60acc3b3502b86f4448c144ea69636b6a6ed635),
  (0x186a40dea8c01e03b2317585f6e38700181801d8be61449949654c3b2b1a070b0d37991b971d4b40e264b7a7fe607c4fef69ac7aaec19d632875b725bd597351, 0x1a396f3bdfabb093d13790c4f3dc8eb5b6749d5302951a07b827f5c267537e211f1951df2bc6bd50712995b57c3213aa77222f0c4ebc5f90e9bcf9c5c1cfa1f4, 0x59496fe04, 0x15b3d677c24f99a11ec617018b7cb8d01a766d1e9d4e8f68c79c9f7f421590bdd),
  (0x28d6d0a94bc0798ba23a408c7710243ec92a85fe3f967d7e6e3b7449420649a7cf6947abe37e64cfde91c8ee5fdd549e57a8b7335ac817b2f5b84e0, 0x44c0a6bd7b35c72fd850a4ea5059d43647778cbcf96f00ac351968d68fdb374bd392786e3c90e2cb1e701aab3c17a15c5f76894da5ecf4c04ed74f4, 370224, 0x3ea32c13afb2ed4f6cfe550c66c7e36c9ce113559b42d76d5fb441c02ad7),
  (0x2c491db797f1bcbb2b1d405b245becedff87ee3a140d6ddccab04f9d1cc6d7ff20edccb2279d5c3f5d7c8f8d8c3e8bb32657d0a888c920ea68, 0xa0673e2ce1282f5fa219ef0d15208e4e69eb355b5eaa256d021cca079d66ac41733765a869772679804c7104356ae2518d524a54190bc5fdd9, 116, 0x3b048f21b3814caabe7db89df3db328c3f0b9d67e483d8641bd4aaf0a1),
  (0xb295dc1c6ffad82fde05958577bafd2b32b48836cc014d076f3d71701043630a09330f13ffaacc4b26374fdd4b67760faab8d059f882f7e0, 0x179028a6500054bdad8515801e37c2721bdb528603ef0870204960bc580ed3cd4d48928f264411e21c3d50f3c5732675e6998868279039d3a, 204, 0x2c16c884d65d60d88d6e7bfa29c4b1d05393b983e3fb44402bc897c83)] _ (by decide +kernel)
    exact row_ok 79 134 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0xa8773223ef571fa5933c4ce1832d3829ae564cc147d8be0a1f6fb3f2e2c0e7813fe4c2c706904a22bc1e79b9ab507f4731db7bef655a1a2f1 := Ecpp.chain_prime
      [(0x45342dc18342f64e411400fc1ddbaf617ab798aea0bf20b57ad5ee099c1f597f7eade40ba7458ef1115259e7cdfe075ca8e938325080c7225, 0x9b6b46de96a9a816a722c5d2bf51e3767c4801cc4a5a30134509a847f71291f0434741daafa6e4c5838796b44dd44078f72b0b9402130f630, 0x1427a5f55110274a4, 0x1ab3ec62dcb8c4a6ff8d2e42218db885fe62c2c1176d2563ff51dd8b3),
  (0, 0x26d3fe46fd1c7d1e864a69fc08c2c7b5a0b876ea4932d7f22ee9798366da9f8e1e39315399f22f3e584d25583f7352af5, 109, 0x8a52f4c55222dff7a7e7d10976b95e721301bb9d94f5732d8),
  (0x7c00b13b9eea90d528422ed6d8da98441095ac9b7d0b72fb9b940c93d5681f6ad75ba348e906f02cae88d3f783f490d, 0x120734a6793a3a6af55e9fc2fff5dc8189ccba6ec7276b822c5802aede8af62a8c5857acd1255909ee14232459794ecc, 0x3a7be37b3, 0xbc1ecf0fd80a7e11c0a42ce0c1928fb5b0b634c0c2bd8040),
  (0x19e5cb02fdcdb8e16ed850a8146e1e8d61fc16a1447efb83008db2cc4ca6296a2bdcd97df003fa27cb36640, 0x22f5db43de7fd90f5e91a0c06c362d9c9f31223d73b926838b0847a453f865a8694f82c01ec9292a360398e, 0x2770e911d4, 0x38b64f536286de11eb7eba228a28e0c263dcbb8f7edd),
  (0xd4d5ce5975da748c57c1efda790f9c0a91814f58473bd74abc1132eeed224b96f418f6ee1003a, 0x162c3e18c50202eb9957be9d29dabdaceab76559ad12c0b13bbc4c8d2f470a929c20c80ae55f75, 664360, 0xb74693e472057f7d779f57fed43c9cf496b5491),
  (0, 0xddd03410483f41bf9dbaf7c71dd525ea1c3ab6cdfd51c8280f753bef83883665997c0e4, 0x176eac47c, 0x1790cb07709f142e61ad5c97704b14915d699),
  (0x7d6e977cf3ef512bfbeff5347921eb58e6be17e810e3f7ca6aae2560e90d36dd, 0x136d82aad43963d68b66819428532eebc3a542329623dc4019e7244cb22dc14cb, 0x1bd2deacd88, 0x254b022b5dc022e11cecd16ba201dd99f),
  (0, 0x5ffb0c1a399acfcd8596fe1f48e380304afad96f33273552974540, 0x6338bb1554750, 0x1e2a19072d580dd7f4d2a05375b3),
  (0, 0x528ac833dfb0e0bdc89d5798005c8db4edf314081, 201, 0x1bba9ef03fc646fcb4f294),
  (0, 0x4499c4bee4c5370c66688bc1a9b13553efda4b8c, 0x9246c508b, 0xf3082b42ec2496fa3fbe),
  (0, 0x62815d8da97098fc832a76f7b0f3deb, 748657, 0xd90a8e9aaf6cbf76),
  (0, 0x892ef10f4d112559a74bee9d4d, 0x99dda004, 0x1a5aa2e26e69a5),
  (0, 0x11ffb33ad416226fae1, 0xad43ac, 0x417834e6f5),
  (0xe352f909d02c, 0xaca8f57b7700, 0x9a79d8, 0x51da1e5),
  (0xd3bfc8, 0x4b0818, 2988, 23369),
  (13670, 12121, 56, 217)] _ (by decide +kernel)
    exact row_ok 42 134 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x29b5c6c9347212b9716de9d232680c51c492c6b8c2da0bf30ff4b2bc793a6d5bb0d59f0076f3037d1e9c5d0eb5 := Ecpp.chain_prime
      [(0x137560b14926f850f8c7b15f08ff33287b3241cba43e6c22d0a148e5600e476bcda92c6a08fb6048681a10d76a, 0xbfad0d08d54da580384ddb5dcc84854c523b38d09dc429e8636909fdad1f37903a1f58cf5284d944ae35e9c47, 887770, 0x4e8f787372f18f31c4b983abe4a27c777a864fe7d486d),
  (0x177b78919b09c831d7dedbad3e19ddad82cbca920a94bd5c3861e22e8c243276e17529f11d73c03ae9b82, 0x12422de0144c36b20c7396f284cd48a8594588899f802e55a57fac928840bcdf751365bf44fe622e0eafa, 0x2f0f04f770, 0x169359265014b5ed784e1f6d24cb3fa0bb4a351107b),
  (0, 0x8216c36c36ff7b3e14db42c6a3ae4c7399e892eaea9677620c7d97b0fc4975a2e768be6846d, 0x6bd6654b187, 0x10adfbc67c5da8bfc2b253498290c7b66986b80),
  (0, 0xb20f09981ae9fdfbbee1c831779183e4fb5329ab55b7e95a852bd06e18553f2c, 0x2e616a14cd, 0x3383a86e5f884cfc0f7f83b600aa64104),
  (0, 0x5f1311f8df5a130dd53a3a0a25140542da5ad1e221d037b29f9d0b3, 0x6f62fd, 0xcbb12fb598467091cb9af20e10ac),
  (0, 0x93b77c8f2146a3cd6f016d68bbb3bb42270a503887212e888, 0x1fa58498e3ffcaccd00c, 0x59e5532345b2aca8f9badf7d1),
  (0, 0xf1d77fcb53d4d9c1d5d0e9f6839862, 0x24ce88f, 0xd516b4aec8032f8),
  (0, 0x62362e698f64dbf01e46fe52, 364, 0x204b7fa12ffcd),
  (0, 0x49d336823590b0acfa9b89, 0xe7ac764919, 0x1e268d8547c6),
  (0x4c5ca9385476, 0x55ef511ac3a1, 0x2f10a5, 0x31217fe),
  (0x12f8a02, 0xcc788b, 455, 13476),
  (26981, 40298, 102, 953)] _ (by decide +kernel)
    exact row_ok 13 135 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x2c043166e41a03069224146f78ca93fc3608b62bc216c19b62b1a7bf4dfa2df4cec5bf40899bbd8d1 := Ecpp.chain_prime
      [(0x27bbfdb1bec490009cd9f1493ef84ccdf5794d97b0ed63f5a891ce979efd5ac6038797eaad0177da, 0x1765ebfd08791dd013060cfcb7421bdf4ae1e66ab5d548c8e975d0eaa9a5f7843b58d70f18785b12c, 8256, 0xce2df079421677b19a5a9e77642cbeada486ad6f),
  (0, 0x82a2a3e5a33dd03e351f17028a1585722e9842d7e204514c6574b6671323081fef5d5f9d57069, 3307, 0xd56c725536e50689e61e47fbb0f7240c8803830),
  (0xd5f0102d641a99518bb619182d4fafe1065e95318d7a2e26f7f758a785a2d497de7b2daed1, 0x292e937f7d98103e62d53bc1dab8cbb6461620fca75a2fe8c1c1883e04d017359e52035e5, 0xa9a21af32b2, 0x451292b9dedcecac63f010b1fd104415d02b27),
  (0x16f9f8840daaa61edb982efe852cd53b902d01fc7ec91ddca47a41d39ba7905d, 0x2009e3e4446bec95f38bf912ccc10eca55ed38a31aaa1b01ef7998bdebf6c319, 264, 0x1cacfd811ac02026d48e5fc0846049eff),
  (0, 0x261168a4a588e5422c7202d434887a5adb70e003609a697913a3a0cc88b3f9, 0xcdd02dedeb4, 0x14489b7f2967ab702dd45e668d63b3b3),
  (0, 0xa802deea59dbabebaf4185ca537be699046b02b2e67bf8c65c, 0x2d578aa240b96fbd, 0x58ec466b27cb50280b0f823214),
  (0, 0x11315f8955d49b05c9ce58e2a40457a2e9cc, 0x2078b09, 0xf31c56c3bf194a985a),
  (0, 0xb6146093bafacccca56a7b105f2, 0x6c8464c, 0xdd9f07bd8f1f701),
  (0, 0x18ffbf7fc1915a5f312825, 0x2f98ee14, 0x4230194a1549),
  (0x6487c25d479a057, 0x668b41be6d174e8, 0x617e61e, 0x71c2e617),
  (0x722b4aa9, 0xaa75521a, 23059, 395386),
  (110197, 169911, 40, 347),
  (1321, 2354, 34, 219)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x45acfd7a2347d742a066679d0094e8c60598670ab038dd7f6b312ec51c690c0b224bce18ea9cad457851d2773b04012c1e10a6cb0261f905f8f72349ceecfac282eb5 := Ecpp.seg_prime b1
      [(0x60496c46fef9117f3a36460a1dad77e12603501f2b7d14f1693049b44eea7b6d1aadbdc91384415ce8e03690b65c541fb2bfda7f50676a5fb0846f179dd922678f5f, 0x43f10b635f6fe03a9da35eb732fdfa118f708bc262c12f0e5c7b45bde9aa0d41bce44471d9c1f45134ef6b5e199680e2d62d47abd345ff617a227487a5c63db3ee391, 0x1b01fc, 0x958899bb2e68f427dd1d233cd7cbedaf06c35f8241564d4393515ab0ca81c875d87),
  (0, 0x723451010536b56fbf3cf6e69cb326f782c5ef96c01650f76b7393c1e71e680449a73355587d796b4c919a6e6c41f4edf27f6e095e05aee24c7e7844c04d74b, 0x2106db6e3c8804, 0xe2766b2002ebf68104a866086bfa1c2ef3aaee28e0bb4ec4b4b7ac7c085015c3),
  (0, 0x1158aadbc8802007f16d268f27db6b8cbe6a74dc244a45118110b778bfa7b0ce835c2bd97fdf5c7c967802e762fcb50035a307d8b525dd0794f, 3087, 0x63638af0e90c94b2b8f18b46e9c3dd12003ba8dfd531743f943e4c96b0),
  (0x6bd1ce974ffee5d1290cc12e7160df886123654bbb5839801e923bb618634d6320bf03e4b4b05ce0e52c0904769da25fdf98b8336de9aac, 0x13463683e8f3df435ca01f3d9686537a1c4f59cd94fd0b27f9cca81830cca8b5fa6055e403b56de26b592d8df29db4ea14e4a1c2653afd62, 4178, 0x11c1911a0d67130ab331880bfaae2b16b5e074455593101eb70a8bbdf),
  (0x87de79cee4bbb476afdc150d7e9eb1b82a360c2585f67a341efe774a1eea294037ee2724630071c2daec56a7c60531c1a6de8fc2f67a, 0x77d8472ed9e1ad84a06084198b84b69bcf4818a1f24206018496366108a483ab6b9d620c2e4cac405f15fa1c516f970639929964dac, 1040, 0x6656d0695914a83b5fc6e7b316efae12bd4be26ed68d29396aa472f),
  (0x368e3cd669f5cdff555faa230beb3dc37a24d87e166bfe84c3d9f60a663cb62fbe43c3d13404162acc7f5d32cc8a6409eb1ff72f52, 0x11850799fc648481bf690e3657b941c068540d99dd1642854fa839fc988fe6da5f81e20ba8391eeac250f12071682136ea9eaad504, 0x17c18af6f9, 0xdea0ed178ea772b3cf2104542c87cf3f592ca09933a86c3895908),
  (0x2dbf9f4ad79cce2eef9b4d0e15486532d1b83c033a70fa26d15e02813f979b627c71733541cc163ff352e767aab2268b3, 0x230cf9058b0091a6cebf0aa12ea0b5e18d07caf623b5a5c6fa2474104c8072a0eb948633b96d89d228bc70b579104ca60, 0x132de0ca, 0x5b86f63bcc0ee11975e139d4f5354e0ef3ebd16fde7696c75),
  (0x2b9dbae47713ffd83ef8892035b58cb46519c1e72b174f80e7bbd4dfc35c14af37c3f14a2314de7df4c313168f, 0x491d557b9058ea2cef8015b65eeb826ed665766c12ec1a155f2df0318c4e2a0cefb26624fc08d8005c669810f, 0x14ec99f4a4, 0x1e854bee273c921cd8cdfe593a9c2741f87bc9e6a3efe7)] _ (by decide +kernel)
    exact row_ok 65 135 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x1d086b0f2a0535d8c3005640b37bd4e9e1cfae76b30dce6bacb0bcb1830e6191691c1475aae28ba4d3d := Ecpp.chain_prime
      [(0, 0x16feed8d5dd976778c6862297ae06e2972645d278ff48365c2c38d46cff2048ca101dd86571e5865e8e, 931, 0x6b0fa8a8bd315153325f267678667640580062c31a),
  (0, 0x4b3c16338f5b85f7f8eb0a27de282997f69092501ea4aa969d622752360986e778f54c241a633086, 0x63c66e50, 0x9e8017607f26aa9e328a943e265937b26f47e253),
  (0, 0x251d77f7f9e56494aca4da8e5e51894aab67e4084991211e1ef9f446ac4d24b4f3b5f9ef, 0x7412d9, 0x25cdb2bc5dcdccdf850ef9e7a57d5076cc624),
  (0, 0x3588897b47bc57d5f793db5f99605d3d036fe0ac0e7931995af2495414c4634902, 507, 0x20a1af535391b41ca0004db4bab37e3650),
  (0, 0x5c375c448780fe6543db38e222c39cdac185e88e3a43774c60dca4aef8ec4493, 32389, 0x19dcbe42dda56441c7d3876affca5fdb8),
  (0, 0x469f05aa4b03fd9639aef3e753890d656dbcd24c591ccaaa6c99cbd4d5ef, 139201, 0x67cd3b8a9199c112b6006e53d69c780),
  (0, 0x136f0c5a104b80bbee0a04aa734333f56b9521e2a7a0468744f52fb72, 23068, 0x60ee484333e7fe64918fc2c1a669d),
  (0x3383d45f10aa76dac8d53f24cc29c83d443b589f2211db3e3634e, 0x8d2051679de7248a3c2096f965a4fced0319834ec4f266f95419, 0xadcfc37, 0x151b7c56bd2048032ee1eeb32a),
  (0x5ade45bb387f1b9a85636cca051937e9d60369fe5b1ea7, 0x46ec77684d4b957624cc805212faebf110b2b63129a43b, 8, 0x1196dbbaa77e439f0983a8c9),
  (0x4d1ebfc747ff2fafe40b90294aea68d085cb84154a59, 0x2cf48661ca99957babde2c91fc2631b923b9b5c63b0f9, 8, 0x21148ce11be462e95633625),
  (0, 0x5170b4175c48004beef432c0c0a23c1037a3b11ec520, 0x7734388614, 0x52c0698c0afae854ac89ca5),
  (0, 0x2c9a1708e732fb51a0357fe9b7f939cdea2, 20388, 0xe6e8ac784cda81b9f),
  (0, 0x43a07889434aeec074a21a46144a26b, 0xc3718092c, 0x6bf0be84f99c11d1),
  (0, 0xbd0febcc8550f015c99dc9, 0x441784, 0x57bd51455b7),
  (0, 0x1c9a0c766f664b7f2, 25156, 0x580e83c95),
  (0x93a458e0aee, 0x1e80acd541326, 281818, 0x7f61055),
  (0x1aea66c95, 0x1c41cf1a4, 18572, 416379),
  (273502, 79216, 226, 1967),
  (1421, 677, 14, 175)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x139caa983fabb4c778c10f15e6c723538946cf4562780e6e8c040f00e67dbdb2252759331de3e57ee60a2c1f275a31c37dd60faeafce8eecfac282eb5 := Ecpp.seg_prime b1
      [(0x6f8bce6b20a657158d4a59ed6776785470f6665bf465813dbb3ee016093c07459bd1a4ea8abedb8f1ddefc5b0c4c5118ea9e2cf63f4da830ba25a004, 0x493f295a74d64c49918ae8ef4121da6d269d9941c962a0d275bd282e1d243d25680ca70d18b1d738c9b117f7539b06f0f47ae55f08e04a5c1dca0e3a, 4, 0x47f62507fa8d004864f4b95e5bd04701a04bbe73f83ca62e17342e55acb6f),
  (0, 0x5a3c1255225ff74b4cd81af41169e49ece9f71cb20574c106297dab3dc223abb9cbeafbed0d602eb7f0394b13e6da4472c0e731e5c425aea2bf2267, 0x1eb818ef01, 0xe98ec6c43c71cb579471f9f66eb3ecd134a676c988392fa3c9dde119b5ce),
  (0, 0x257b845af30d87c4a82c372d0c9df7c766733f09958f33bf5d483cabe1cbfbb818fb89a4dea86e8dc97f170689d74a650039b7427ef38aa, 19, 0xeeca4de2b4ec3ae9c3641a0d03d0b2be78320553d830f679215391a),
  (0x1cc82cc32cf6a982be97f81230c1d1354e1eeb10f4c378f4a79e90043ce729fe9a7203351e0542b8367ea1cdd93119ad64a975509b28f8, 0x1dd5690664dcd521edbfe6e5ba7bc0a4667137928d0b36e6990c3da0741dcef06e017cd55af4aa02ae4767d75ffd90a3351075d274293e, 1782, 0xe470c6ab00699383107a9e676ca07b1bc13eded9add640a7512dc67),
  (0x1660beeb2046cc9012b37dc7d49c362f6fcab712380891ca861170fdcd15a6ff5728b23d9f9d318398d671355bfa85fb3e32e0b3afc, 0x21ec0416122acfaae91c307b05f685449e1111a0f7fc2fe8cc019032fd3a25ffa66db7b2363cca0bb7a66d17ea051c835d167a5185a, 1296, 0xb8a467a11d77fc02b271b256952c76d7b751b72cc557b6c9e99d45),
  (0xa224539795144f9244b928b799a5f4ac26df037051fbb40db7442c4b06a49f786373b9711a55c3028f82129c1ad528f62b2eceeb, 0xa46da3154316536db896991164c05c0c79fe6264a9efc26f6e8a5aaad43e976c5e3fd273bb21e50a5835d38aeec3083403475ed0, 0x922c91a, 0x22ec257ffbadc94965ef0fb863ec8620256657920ce6689bed2d7),
  (0x186928a702dea124feeae4f2de20386c5d1aa4c014f032580c9bf0a70469e1d2f76b8eb12d81c1b8592f158e87d41350ce, 0x1ac4cfd58960e2369316a06b02a4c9696741ed5dcc28dcaca48f3d52a2016afde818e46f6c96a3c62c2fb061248524aabc, 5747, 0x108a8dedf1bc758aa03bc361959ba4eb055576428b4e9a4a18),
  (0, 0xad12c274cc6578871cbcb542360c1581c2bb6ec08d077d3b0eb9ab3fba7d1acbbc1a574276a68703a8058bc5769607, 7504, 0x31aca1c4dc5aa31095bbcf3125d851e99bacac5f08eed453),
  (0, 0x8be272dd0b7d0165f1649d956411c1025a6cbdc37c927bd0c7d1511c9f135f44515e3443e369265913c2156819b, 0x5dda8a1e5, 0xe5bce4bc52cbf674e4ff88683ac10e059c8cf3161802aa)] _ (by decide +kernel)
    exact row_ok 50 135 b0 (by decide +kernel)
  · exact absurd (by decide) h3
  · have b0 : Nat.Prime 0x82580d34c3ec207bf2d23194beff1716654607a938b0baf1815a9173812bce129aeed10affe37187579471ca989 := Ecpp.chain_prime
      [(0x46ff612cae721fb1b73f2f355c1897f4421570e3ed5db6248c14e3e0da2342bc5669114a2a3c6cacadb75158ae4, 0x31f3ffeeef3694fd3cd61e649e4c27ac0375e9679232cf3ad1c6ae807ecb3cdc781cc5ed3070e6c3f2ffb046b05, 0x1cd1a254, 0xd8dc7a4ed525b267ddc60a5f616b48822ad6c1569cbb9b),
  (0x33d2b92afddb9373949dec154bb5581dd33fcfb8fbbf98bcaa252ef1fb2e3c95c456daa5b0f579492a52, 0x4615840f71083509466d0819a8b2bfe98c3467d5d02c2fa28f72989c104bb76338c995e8b0f4e0a50c4d, 262600, 0x19913ba0fcfffc850dd64f25e0c42dd093fb7dc0ce3),
  (0xdfcab33a5f267575fa6f99dd84a3e80a0affd714c581ddcb7c20f46cb35b8229af563b2f2e4e956, 0x11b968b462ac3783bb494d05ae34b8e9227d0893ebce3afcabf9e1cefb45b980e7abefed67af7a1a, 0x598c10, 0x78915c5d712395f24a7dfbfc1135af7cab22544f),
  (0, 0x816f6085269f9c5fd13ff65fac8748c59045123c5009bd6dccc7fdb34db03ec053b0909af, 5767, 0x8ebb8c194356c1af072a003c62a54f7739468),
  (0, 0x2350c2c71ef82e6857d09d3d3578a96c5bb88bc82b18b6ca92140e2a30227cb54455fb4, 0xbe8dad07e55e9, 0x6f71b470cec628b92c177158d9a39a10d268),
  (0, 0x4cad000393d75591dc6ee6626d6b1e2b115cb4eddae5082aa65c9c1dd, 0x1f5a6b523ac8192b, 0x1e02c05f4c681f40b9ec78970dbafc),
  (0, 0x153b826938172d52f0533a96641153f35a531c0ed26, 0x642b1d0d70, 0x6625f1fcd35587545f361b),
  (0, 0x18d949ba1d1fc5fd7be1d47e2674209ab, 20433, 0xb486f8c8b7cbb6dbc),
  (0, 0x6f350241c3144eb68b760315d5034, 0x226c1ca00c, 0xe2f7bff57fe320b),
  (0, 0x13b5d693314d8457142d, 0x169d4844, 0xc7ade3a91d),
  (0x1ca7130578b3, 0x10fe08dc01360, 0xc5c19c, 0x70636f3),
  (0x1ca017b, 0x54732c, 4341, 28728),
  (6068, 19275, 64, 505)] _ (by decide +kernel)
    exact row_ok 14 136 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x1a28b29b63cc1763b05f3865feec5413fb90136cb29557c693a40d8c1062285e71638255 := Ecpp.chain_prime
      [(0x6d2a4d1c14f531ef06605c73462b9203cae52d5a827b8a3a8f13a8523188c92dd5d1b55, 0x1fb330d4695034ce5fb7da3122fad484eb9b2982c4b7a599304f8705d67c9367e8636c0, 116, 0xe04f0fb68314c35e682d12bcac8fb7a94777),
  (0x720d392f27cd13df54946521aaa6daa620a0181e34c4b7af0bbe64971aff49bde176e, 0x19d2da39862029da8c800a6558c4c8cda10291d3bb77c824f7036b9b3acf9e10f819cd, 0x3a74ee, 0x1d1ad0f05242a752dfc7f1742e58b69923b),
  (0x82d1db1bcdaa3b6e1c503778a0a64b6adeab464a51f2ae262340c4927e1200e8, 0xd2c8c29d004d52028129ab3af6283fd9e294a0367d2a9d8e082005b998d5f79c, 0x1c6b50c1f4d, 0x3994114de7de086445841a987949948c0),
  (0x2fdcc493acdad2d653ceadb215a6b5aa832172c49831885a857e54, 0x7e8f76e7a3cd00d0c2478bbf92568cf03d9cabfac5772280b97a42, 0x14bc3c7e4c5, 0x35bc5213d6768a26163ac4048f10),
  (0x4c65766ca1da916722d5ad847ddf3a11a6d06d5f0b96, 0x305213bc02303b1470e8580ab306119cbf17b9ad5911, 16, 0x21393e4975c054627e3713d),
  (0x338f53205c43dfd63d2634df69cd6fdd1453bdd265b, 0x36da87e4252e69036c45f97d53eaae85ce2c62931e, 3134, 0xa0ef5d2c8e9e0e1a345b3f),
  (0, 0x3213870f6fdeedf4576169c625fc43de9a32c7c4, 0x845ea5869, 0x1baed02fe0bc1e89e17fc),
  (0, 0xbf7cd6fb99fc98694730bace91085ff, 5419, 0x15f6b3814c04824fa),
  (0, 0x8715521ab4a767f3049128907b0e, 0x17b7202e1c3510, 0x3e06e91267569f),
  (0x222525e750fd077, 0x4619dfbb8d59c04, 0x7461aa, 0xcd85e583),
  (0x2f487b68a, 0x12cdc407d1, 81912, 0x16bcad),
  (961050, 768261, 483, 2110),
  (408, 1850, 21, 52)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x94d0cc34f97b9998c4284793effb3151951ddeea55c1837d048483ec3501c96783afed95eff5108c3b3fedbc259e05f5cf4a0311ba17 := Ecpp.seg_prime b2
      [(0x43d8b0a4590bb6dfe58e385fc1274b9af1f26faf0f7ad261c8d90b5d82d2390f5e766271af4274a7aecbfd87becb4e40d6555ef04058, 0x7d8009e3967985de65e3575188c10dcbb853cfe90c334af0358d6b82d45a0e2ef34c13a17d5947b8adeedce1265303cd8da455d9d3de, 2, 0x24b9269bf1f4f57c19979313c803ad05579b8fadea42004531a8c8f),
  (0, 0x1f96c87d44f0e1cee6cac07697cbd05aa49b910a05109d2faf90dd33f76061f3e87a898941f4cbfd1535ee53fc6d860158e62c068a3b, 4, 0x2032957e2c429fbb7c492627369e93082f6ab37aa9a10d5ef822681),
  (0, 0x879d02a1c1ff12800f9711adb2f6f03cb33c2d87428a522936e1b0e2a2da870ac67fc1f9b19caf1b8754cb6a3e8651279f9624f80f, 941377, 0x10194abf16214fddbe2493139b4f498417b559bd54d086af7c11342),
  (0xf5a80e1479b792bb82038e3afd17f0bbe9a4a002a39bf52a7883b9e8960ed56e8a9f4ad8adfc24e09bfbdf2eb5d5db88bd3dc2, 0x13be6a2731ab503930c92c8943f81fd72b530797fe174d0bcf0b5a46eef94887a0a3f8afa14353cce689ce0ca000fac8bb07a9b, 0x5463fb4, 0x1d0fed5447b5733082cc8a7e9462ab5e877dd29e7e10a316d005),
  (0x2224590d22ef03e95939c596e698527f408f516c53b98697b2c208f1ce7d2c31aac66c201aef16d42cfe7188c32692bf, 0x356a97a517b5ddfae80ce0d048713df709e76fe78153a99d2cefe6d67ef6524578a4be5c1cd019c0e484b897447a4688, 0x2f8ceafe, 0x1b6c06b39aaf39c022c5475af96cb85deaba32080619215bb),
  (0x1361bb3b7f4e242fcdd95df4eb22334f8e193d9a7c1cbac5dbff7b418622b6455d01e2bb37b651f6b352e5814, 0x123a6851b743e2a17e6cdac429a77ee2d7f2bbf5f7f682f292c88b0ccdf4777744b009af78124d0995744e1a0, 1080, 0x1da501939c5c974db532113ba545f5c826f79626d4243),
  (0x335bc630d460defe1f4eb467c6c3a0c2a777850e8d1c60adafb5d1bd3c32bfe00bfe37a941860380611bf4, 0x3c7d8d288202224eb17dbab752784c0fd8081596abf3a6215f2dbf8c68d84adad80f2dce79d62d485dd900, 36, 0x2facbf9d5c5f6313e5aa32a6e89138be3263bdd40c53),
  (0x107880ccbc58f364e076b729779d6e99c7c8eb150fb6f101f25643f4de1b85f95adfa57229523434a942f, 0x136b24a6ec74a2149fb9e1ea8ceb595fc9da91419e699d93f50762199ba6d18a6bf73e4c4b81fa9381c56, 0x4b4880, 0x6fb9da668ef7d168482fe4218a25997687a60dc064f),
  (0x1c6110c447295c1d6663502f65f8336f98c63140568b20b3ccc9e4af1b07e4f90090594d214e2f2, 0x7757b10a6287f79846dbd84c485df286b408c4304dd5ea6fe50e0cb7b6db2353bf9d0ca04e3ff06, 0xbdd1d0, 0x605eaa75de634c4333bd11b12c80c8fcc79c5837),
  (0x65ac2e4be773d2ff123706a77b880472500760f033a1d226f6583c6183444060ac776cee5, 0x1dec835f2a224e79cb73d606491254464016d1e88c18e97f3a87d6f4b98f992efbc544219, 100, 0x43f03b4ef686b37472a4aa065c42d8557e53b)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xd9bc981dae4080b0354003caa1d1576ad17c420166b1b42e2ef9b24e584f4b4e396afbace6978d2ec27d2e29f20b7b880c5c6e8decb34f66ac9d110710aa0e5cc8e989 := Ecpp.seg_prime b1
      [(0x85e71cb9468b16e6e7cd426e10d5c3db5a6d29eb76616aeef2a8a5e16dd255ee4b6a9adfa605b3d8929aa38318286333f92881cba2a6673ccf99664529c89a223d60a3, 0xa1e4d6bcfae49ed506797716a0b1cf6b616d183c0ef44ba3b851e4308af3f0fd8762262af931de8dc8c64c948a0a6eb45171bb7be34a40665b186c95ddb963f82b1737, 0x15180b, 0x37fe4d3c3a6127f3e4f5c14b6537babee6b8fb9a9844981d965ece3f36345d570a7c),
  (0x9660498c3a1f590971f32114bf2f613e1e6905b85db0b6c17d7615cf0b18d26d31078278fe7a964dc32d8b895d9ae63aa969c6295e09a67e3c3a39e30dbbe7990, 0x14a97f8847b93f4b1b1074cd6a22a66c65802bd5275052cab7dea90632f2f07ddf136d1b116548016175c9baad6d27f7e31e9560cada225c6b2164c6b60bb6dc1, 169083, 0x1cc6dadc2b2914259ccf5a916437848ee4cfe286faefbbed3acf30d9855f53bcc),
  (0x60ead85671247ce8656b096c5ede0051e46dbef6d0173e619d5669d9c1edd6a2c5c3d92894a98576949a6a3369acb3b20af9899e57799175a86210a5a4fa, 0x32cfbb2dda4740c01c1ea6a0e3ae450c2ce2b7fb8dc82cc2ee6ad1b90a610257d18b6cf08dcc1053ef8d57d7c93386312915ca0629984d3b76acdb64eec9c, 8824, 0x495a191831a62f9603b3207d1b91e1eae6565287f3dcbe72ae4e994d8c3aef7),
  (0, 0x7a89133756a2585b8ee773ef138ed11026f6ded4af54f534c3a8714229ca3dd3dcc943fd390fc9a01f6f35561140a84aaeeb36759877ddd4d270104d, 0x1cbb973, 0x13a215faa36d54413c9f33925bfe4bd4922591c095fb9f9181b73f6f82ed94),
  (0x3bae7297fdab330277337872ded04c3eec84bddcb40de2079a5d30becda73eef2416d99a8377bbeb1348e4362466c442ce383b22eee537f2f81, 0x5fdbea248c13fb2bd95069da19dc5b49241aef8fd6483ea2a0cf9b65bcbf65440a7aa06239ca76c8b99259ba27433982ddbb6a38bd6c2521474, 10, 0xad68002e83fdb250c2ef269dfa3e1abafb487e5d66873733f19e2da53b),
  (0, 0x9b68409d0a58ca88e9232c6b309f62d7e3679f0d641b0c7719917c30dc666fbdd591760a82f6e47843ebe6d2d3966a89ff6c17aa4bbb219e66, 31, 0x5d3d7cf739040076ed6a6b864bb5826512cbe21d9cc09ad0f83cf26936),
  (0, 0x79afeda4908b2e087aee5be8d6ac58cc6332422c5eb38aa5e7970e82149434e7e7e3c78d01dff01bf57df1fb8f9e3c4a9316a3211e905edf8, 7, 0xebe23c516fcbe411bf89d49dc3a780387f5c33df216da975b853e81ce),
  (0x1dc6445643171c782791751c0cdb99aa7e62ab47e3ab0919b67c7a8157527d3cb151deff38a0a21c83fe8a46efdfe5d92fd2b0f36859b2f7e, 0x19ed5f68907f7e69db3a6cac5ad7e01a79e5623d74f07c39d826844e6b6587bb11a0968537864dfe8f51cbcd3158792091c74d126bbb560e2, 220071, 0x367a7e5907d635ec00fa2b174acda68252f9041b1220d3d103ff3610c)] _ (by decide +kernel)
    exact row_ok 66 136 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x22fd541d47137dc8f33792427ef5baac64c944c2980c303505cbfc8e75b45cb42cad39947fba4b703de9 := Ecpp.chain_prime
      [(0x6c32e62eaa965be9c2f813ec7720188f1fdeda2f6325657751533b08c5bedc2bb48d30261b06c296716, 0x17a9a21955a9c5294bf697152e131e72e2b20ef9d9c4b9a856193648270bd64d1c5d551ca3dc18035c5f, 290, 0xb7c80bb20529da2ee76f91bee3766f12ab4e080511),
  (0, 0x1e27702e3d405f20eaaaeda13b890411a5b2c28782ab6e405cc97a9cb8b53400bb4f08df42d6f4f7ba, 0xfc1c32c, 0x1b03fd95f6431dbe2017132a59694e9209ef7a919f),
  (0, 0x14b672699224c1f8e0bf99aaf1b1696022d4f44c07c69f189eb0c0bb7dc492d8c3d94311054, 0x2d2a4db3d3d, 0x5ad1ad4bb23e77159677012a3c88d169d9033e),
  (0, 0x141ffb2b2e6ec40424afb04d921902c5043cc920bfea1b0e6cc7437e461cf3b, 0xa76c0182c, 0xf026420ce247eade37c1ccf3a9defb61),
  (0, 0x1f3977a4b4f700b7806949dcf2b97070503902003a38ca207a477c3, 0x75cfc613cef, 0xb324e54f1398d75a8c714b7fc38e),
  (0, 0xc5ac05f6708c1bf10edc4910e341115e600dd844abb, 0x128e687aae04, 0x26f285d98e4ce8ea0c9686d),
  (0, 0x1c50438964a36aa2ea91e109cf934d3f96, 0x1354e7c0, 0xd8b1bde08190f6377),
  (0, 0xb5064f7fd0cd9d8289adf40919, 0x654628b, 0x1c91ed6b8c0fa2),
  (0, 0x3dacb93960139ca44f7f, 0x18ea7db, 0x1985cd70fee),
  (0x84341e7a46569, 0xd274cc813983b, 0x16110bc, 0x411c6bf),
  (0xaa11799, 0xbe857f8, 3716, 44239),
  (80071, 93417, 66, 1547),
  (1175, 328, 20, 179)] _ (by decide +kernel)
    exact row_ok 5 136 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0xbd3df52bef1f := Ecpp.chain_prime
      [(0x5bcdf7f59a94, 0x64cf3091bb8e, 0x326abd, 0x89983c),
  (0x2987192, 0x19327d7, 2052, 16269),
  (12538, 12178, 6, 849),
  (2617, 1192, 14, 307)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x388715ea726c63b811be0757e3f41c9801e813ffcadc28dab6c7b354df428741828c75bb69959ab97ca85a4d78ef2b07c34fec8fad := Ecpp.seg_prime b1
      [(0, 0x14887c262f154e322bbc59af131f9b3bb92727ea2696977c0f6c3f32ea6cdd1457e86f581538752d00aca2f4ba14b15cbaddc9c6a4, 7, 0x1f06adcadeb0a777e4a968b98bbb157e4404d836a332f37e0a4192),
  (0x21494910cbefce8f6f7feab4aeccb7133087b89a0cb78a77c266856e0f834afd4f6a2a03a98c6c0d08486c5c7ffee3ab4f9e67146, 0x117bda463f866db65651770a36f9806da15dfec952289f18a63aa2cf2d76b0c4c72a36759abaa4017aac8a0df2b061e51a357b2ce, 63828, 0x3b8a221a4be4ca5c4e9be8d086d29186da037521960610063516b),
  (0, 0x513c080efdbad1a6537955cef4a1a242667aa0968b21b29f09bbaf0fbeabeb5d7f660939a94d046d5a38bc14a645804a00c77, 0xc37e899fb9, 0xa611985b316eabc4a989e1fbd9949a69792e64d58f736cf773c),
  (0, 0x14f1ffd2ef19dc0c4889c6b26ccb0b83774e9884f391ba96d0c471f97c28c443849889c89864a87b8f7e06ee0d3, 400, 0x251fab43e1f951212c33aa504084c6ed91b2bd20a150e3),
  (0, 0x5883256bdcc2cae9b21e7e2f025e5b6a8dba870fa7f61adc516b6316946c908551ea2451a551b46181885d38c, 0x12f20e2815618b1295, 0xc8b376fce4d2257f0fd6aaf2ff95c741f1d768b2b225c),
  (0, 0x5d1b90e465ba5fbb957371866915082605e42103832db7df169d2c57a1089ca736ae6e83, 0x1e5f85, 0x1cc833a95cf80762bde3ea9eca23bed4ded48),
  (0, 0x603176f67223b822a56615486cc38cfbe203e2e9b8817df5d07ed73951f5f07f33, 0x750b746bc, 0x77fa06f3b31c9eb26e6346db4e1249d829),
  (0, 0x41a337335f8692f44f4ff3bb4360de407dcab791f401ea509a65745303, 0x3ba9174421, 0x2aef7ef9e897bc965e251db70f3310),
  (0, 0x33cb8fe239c11ab9be6bf3266756c59c3a56e9403d657247, 0x1e6fc19, 0x31c308f5c32f888b70f8120c4),
  (0, 0x16a142d4bb739146cb9cfb153f9b9214f7af74e8c5, 4837, 0x1b64a669c1bb41364aea7e),
  (0, 0xa446368255cb442d18bcd45cf7a69c25126824d, 0xe5f2f021, 0xd74a9bf50c5e4fb92a82),
  (0x750f272a375b61a9e98c295548c48d4, 0xde103ca165faa888976cad9b43e5e93, 0x1134b2c2, 0xb4ad9df2b1bfc363),
  (0x1894bc828bda466264530db6, 0xcac68d8c627db0a0673eced8, 2088, 0x116fa967cd1cd),
  (0, 0x13b68c3efa862fdb4e4770, 0x237b89ae84, 0x1128dd3f7307)] _ (by decide +kernel)
    exact row_ok 31 137 b0 (by decide +kernel)
  · have b3 : Nat.Prime 0x9ae51973d0e9009e8cb9aeafba83f26680f6b64d88e3e3bf6625a739900a162fc9c1eefd91861b4f9d := Ecpp.chain_prime
      [(0x2427801a7f5b134751322e980452607684042e016728db92d4955935f8e60c5d763313ee9fe34c57fd, 0x6eac7ec546a8c69d4ac90259452422a02e1c779a38bffff0af3b10b4e84155c522fb8e3d601a716dfe, 50, 0x17e04c6b831ce1827056cdf20f7b318be5598f44e5),
  (0, 0x10e7aaa423823be51dc2abde53f8e72bdfaff803daa15af299817dff22d6324870e5706b93c0bd359, 0x42a237, 0x75f9a3e5781f4348e913685de1689eb2d98b94b8a),
  (0, 0x2fd8c421869a9167af63a651cc34c44388891cd96c872babef87e5ee33297e5a057bdcbfcf7, 80976, 0xc05adada3e91de4b373e5185448cea567d9b8b),
  (0, 0x558de3b8694457eb382249a5dffe975a2e1ed93837428771fd76b1d686644792a624730, 0xa93e93, 0x638c7dff6ba4d73b31fa338b737b27329f16),
  (0x8c8c339ecd2432afda34034fd42a64b03034b4e7ccec1de090782e9260b111e38, 0xb46f2885de8f19e1b6057ad07b48264aed78356904d800adcc0901c2f0ada4330, 8, 0xd60994dc8ff427372e1d78b214df10911),
  (0x6fbee6284e996c61c6ecca47988d161188e2885880a8226933d53697873ce358, 0x19e01953cfdecb066b09fb1d0df7336cd89110b01bb0fdd186d23927b9c44534d, 0x60c32d4, 0x206f749a9873e0297737f8fa306497fd7),
  (0x3690d79307992325ec6dc54b3df5586589b03273bb1c826a6adef9ef79, 0x34fea5200292260de9d2465b37d5a8900c1cc7a3a74a7b550c59dc2fdb, 11308, 0x1172093aa363b7aaf858120e6c445b),
  (0xca991d140ddfbe6f8d5b8c07f97d0e982cecfa40f6db79381dd4ca, 0xa00c1e0922da780db4983b722e14d37734c758c89b657a0c13bce, 1062, 0x312df578f2c2bfc0f710f688eab3),
  (0x11c506c842e23971e96cecc5b5e7069123837d9d792dccef534b, 0x301c87e745886aba7c7ed1ec1ead1557cc846c5a7db125c485d, 0x381085a, 0xea60a8f30be591073bf16ba2f1),
  (0, 0x1732b52ad086b29e14043ca8e638016a88c4a90b18c094, 0x1ef5c4c9, 0x12583b08e901b151a7e6e7a8),
  (0, 0x6d31cae4b836245b721b8976aa7a9d37e2b18d, 0x12f621, 0x3312fb9793eaff0b6266),
  (0, 0x1df36e23f945e6438ed072d4ef1de385c, 0x35986f, 0xabfe24d636a6bc2a8),
  (0, 0x293a557a67db9f1d76bf9cb2ac2d, 0x46c7fdb5, 0x11c7b752e73eddc),
  (0, 0xb786db5ffc3b8b92709, 0x2b534d2b, 0x3b5c28aeaa0),
  (0x4959ddabdb81c, 0x4e0aaaf7b8345, 0x26447e, 0x8a2788b),
  (0x1898e688, 0x734ed30, 10910, 62697),
  (14288, 11788, 54, 663)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x218d6337e4955ea777f12b72093ad72d3fc1829bacf01d2ba2d5250558163278b63b12ac01256840d88ea3e06da3748ecbf71d8ed1c24f3ce2f2c01e4f9c5 := Ecpp.seg_prime b3
      [(0x1be0ab69dba7c71be2d02e4a7cb81d8e5f6aeae2d769026507cc43457e3c572d0338e5f21498608b0ee9993a156979a3d13ddf9213689bf1b3e2a7825975c, 0x1ae7e5a53e99bf13a99a78d28e1788436906a85ad79f4059ca502c781fd3695655ee08acc09f41b8dc46c28b3bec8e28b10fc9a42f1f4b666b0097dc5cbad, 0x1a0d498, 0x36863bb78bfd6e445f5875687aa82cc511751539bfd718652654c01456c6673),
  (0x91e233372dbe7caeef40d571e85897e25fb272f832f752c8708d18925139a1ac009146f36eca0e1c1524369a20c8353d19028b3330384e86bbf6ae, 0xe9bd8ec0a13215eeee13e909566fd662de333b456b06f07a1eada32cdfd4d459f13dfdc64afe31c5bf0c6c128186a67a6c94d41a2ab06c301d7ecf, 0x8326e2, 0x63ceb692fe6fdc917e68c4887f5d95308c37958db0a4ccc8989b84cfc6b5),
  (0x5cde031a2f1ae5e3cf740550a0b454be49a5a76289209cf184292e9f5bdc56ecf69061c29c788ba84725217ef3abd4eeb217f6d906752f0c, 0x10f763f5dffc8bfaa53487921b3c37b9042b1d9ff8cdab9867e0c035fd56e627d266ce34ac5e89598de9bbf2f04398c406f6a4313e48597f5, 947389, 0x722b24079361ec0a5dba421b285b96348cb0d64ee3786a69b2220292a),
  (0, 0x17cf7675e22a3c3c525fd757f111d5ce4a5f54bb66a3566e95a3f37a161c3bab62adb156e5b96f0b5ed869a14c8747c47394af7dd0a, 31, 0xc8dccb5305ebdc1bb7009659e3866a117a6ac1294295ae66dcfc9e),
  (0, 0x3b3c2425e789446cd3de49fb563f3636738c333dc6ac74ef5880e43c4800922d62ea69a0048b2cb44f115415aebe95faef88a3bbfd, 0x14f26cd4, 0x63097fff5ac2eeaed3beed215e02e776749620262fd221fdd1de51),
  (0, 0x100a36fbe51e42f318e5e64d8bb8d705c53b71f5f36ef8dd7decf2a2a1a24d94ab4a04b6a0e2c42cb8b28214c5438f8ddd60, 372976, 0xcc0cf68636a93b7cdec34056790aca4747f54145366a1e98fb),
  (0, 0x25ae9e7f8a9aaa2b9ed2e1dfe46800c5a1358ef059afd83e070c717d79db7b6b38f627bcb991b41b2e4563d9a5a44f, 16213, 0x70c8b3e2cc1b8a5d7c8abb43e793467da7989a9524ac76ee),
  (0x338eddde6c73b06cbfa9e7a32aab15fca0b53f5a125213d1b8f0cad4bd30322b6812ed24d87bfdd6f26bb50d2f0, 0x6a07b51a92c52be8248c511ab26cf9458b58daec01f4c35b539aab9dcba2d15c52027623eff25efd8c560bb0333, 558, 0x7a03916b2d7607dfbc82aee9009bd659d2a853f1355d89),
  (0x42b7c03f096eeb7ddb406aed694f9c46efe4b5adece4b554bf7b66f0be4045a900f0435ce2dff154439ba17c0, 0x45c992a490e107e9ff93145f24e9de0face156eaf666746fc7325d7eaad665905d51a803e24cce61178bf716d, 0x973b248, 0xaa69a1a87906c35aaaf6e467af1eeb09fed44e395164b)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x3e94bae91dada536bb85b9f28834d9eaec8ddb33a84247173776ec10f7f30d1dba18af5d2e5137a1231bc97edce88007c8447fbba5d347d3eda2e27567739bd39ba7b90bea1a4fab1501 := Ecpp.seg_prime b2
      [(0x2780b6b20eb8425b65d43ec14539ec2c22a474b0fde7dcdb0ea77bac80d4b421378d02284f2635d2c671687d4f1b5bc1e70000b42ba1b52d1c0aa282c35583d651734bcbada6975566fb, 0x37e677f31cd7100d1cdd300144ee238c41aabb796ca5722427195b2d4e1f189bb28ff07eb23b5730d6a0076cd68ef031f9348da4bbef661bba1153db03bfdfe6e3e6c655e174ffe9033d, 0x4c2bba, 0x1ebb99d48aed4dce1a886764675abe10e4e174376258a9b9eeaefe7edc08b518763e8819b41),
  (0xbfd25da3cd6613e343a004a582bc03ef5c7724a7ff603b73b3a3dcf92f8007b80288046208251cb85b64685ee89b31f01f8e14416c20796bd65d0aa8e0978b08f984bf10d116d3, 0xc0b796d9fde7b73a6ccb1097cfbd2a32c0d3d331b496c290c88cdfc64de3264acfe3fe4989a7488d94f4d4e98e650ce8a82dc58d5d339a84440b491d050992443d0f02a73f22e1, 0xa87efc84, 0x28570f6a008e4e1a6e031a46e824711118e999345238d4a07b6d60cb3b69fa42031f8207),
  (0x9ae74e1e832642bb4497704e71d43968846373a53a5a57afd330bfd865de174acb426465846ba87f9516ab57074b6e50f0814fe6876af41958ff2ee49296a61fe53528, 0x9f2c4d4912c6b3992c575f4162ef32e5f6afe9421803db12b8da8bda7c9e75edb09a816067d923e91e81aaac57b9f35661c7a1daefa62e4e4feffeb9204bea214a50ab, 643, 0x28d2fde014fcba5f942448fa177f8dfc0dc6d814217a35dea4bbe0cd52c34ed2626a),
  (0, 0x113d6973fc4abdfe697cdcf64a11a3445a3be15b2a826b79203ab5dad2631b5b68d95d4f19dcb1303d0d3f815288295c3da2888bdab60c9d837a63275709d45bf5b, 12, 0x17fc5a56178cc0ca94f9531e0acfe6a0f64fff1b142ab89266727f64c944e0ce109),
  (0x971e81a548fe2b74f53a19bf0cf4c3920aba350236e0f2f5ee41aead3334544c74dcdc1b7332edc8f4069b364b150eb152fcf8099895ea72a4866a3b860a53c4c76, 0x8766e0f7bf0d845e860aa962b9c039e5a39e85d095f2c3a3c6291552785adc59a85a5e9249018cc33e5c559f53ff325668ee7ca3ac75877e9f5f700954d270dd00f, 25, 0x22aaaa507fe8332dbfd696e22f19e92d3079b2300dd1927945f9dfcd09b448e818),
  (0, 0x40fafaedb12f9ed72de7e73c063dade24162812b70f221f7f9da7a350dd10c51400a081561fcc535fcb8301f254f37bd249dba06562fe18d49b1a40b1d19af6782, 19, 0x34c804ed163444c2a28a28b4e6645fccec58df831756978799abb5af92b2140814),
  (0, 0x542cc77140ec83c66f8d2397bfc02f77a2b44f0d848d62ddcada2fef7fa98e4a745e32a493ebc0afd121b7296711b72f4d0c0f31e40c0fc1dc28e38143d8d0180, 178573, 0x37bdab2472473022cbbe1fe3c377fa39b80283bc8e8973d0d4d2c5ae7afdaf044)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x2c6662c9867911f4f1be2d872fd7b7ca75553951cd731ba6c819edebfa67214b8236999d061886fd7557bbed245bf0f3e0b33bc33db19ef05305c4e6c8ce072225247b046dfab8bdf409f660a2eb54e21ce923535247cfec8fad := Ecpp.seg_prime b1
      [(0xc8f97f61bc7b28ba06c01b5ade4ca12cd24bc38d0cf145b8d5e41e90902b1f38a8eab2f3c43ec43a68c78c982ac8405a9183acb51480b3065f8c0e1d6851564dd78ac82fc7cef7de54bdf9930b672d5f6b6874a5cb618593b37, 0x245503490aafaf9cccaa3b69e1a62bf04da41841be68405f4d2e9f2bfa11173f275fb3d918d2b6b40da1c2d7e72068a213f33e869f1c52123910d1f8590e231a82cb992a4400f456a3e8c411fd1f8a0209801834f6be6132fa6a, 998624, 0xca7080e4b0ff939eb8f35782e41352246cfbb2ea54d5a81a6f6d4a0782ce8b51109b95a3d4f35d674049e2d233),
  (0x30b7092610af37baef8d7ce85810e0df4d38efe8a761a5b37ec25ebea91386957b46920c7565b2c613c8c8d0fe2632130ab08fd95f9cd0a7a84641db27890906d986a7cc5340458f6fedaf3c046c36d6449fdb34b80806, 0x2a9e8a5b4b9e8ab1447b95b7de0dac89589584521015d89e5f8f1294615363d94cc4ac9c92922612ac057897ace8d4cb1276cf410ec20eaae6b265edc56955cbe88450c257c6a23331b6cf01d303c07c5cc4aa8c49507ca, 20, 0x5a2adb31edf67286fa28cfa15e85540b2cca91dd2bb06e72b015b8cf5d5badb73e18b2961dac5ab6ee9f79db),
  (0, 0x11720e2a1fff23724000d018ddd10462b9250041a73e37080a48f0937b795141d0bb6b41d3fe46894ab3a3ae34aa3f92ac7af583d8d3b537934bad769876ba2a75666278b527ddd62ad3c07558c433765be2121ac3f34d, 0x13566297, 0x121cbb955ea6105fc01324a5eda9e4a6b5a693afec841aaa571308f1a09b617992a1c8fd23172216d258c004),
  (0x122bc89decdb724b92c7bfd1bdd6398b84979977299a8fddfb57a67c44846024015199e9d7b246da9922feb9cb7fa60461936dd45ebd5aee447c0b3766f1e8d611894aaba55d4abbc426897b752d082a1972406, 0x5bb98f0565182f5f1f58ef108b3aeeb1015d3e75d6aab0a4eb50d8447f0c618d2f0864488e6f1fb80ee464fd3b063524381486065cc4aab37bf2f4fbba9dc3d63cb89d3531ba788846a71b850e1eafcd596db1, 26, 0x1606ac0f5e503eca2b2ad3f8f28127b88e23319ab7261aa0ab3c7e418f71f7ed4a33eab32ce27b192cb3),
  (0xf03ae4c8b267d17e196d06e62f51e49a03562244215f9548cbecb05318c0b678c40164cb789a628606267255313b0625cf277f35faf3960828e4e48f59bd6ab15e2102f5dcdf91a607e26e73e9a25004b3dda, 0x98624857e2b89ac4863b0199d0557a5df063a62743cf6664bc9cb5454b8d7aafb0976855743423a906244254c86ec1593f6ca202af6b8cd8cb2a0bb8cf4a9ddab9c4296504120863894f751946ac7f9a1d18e, 0x1694283, 0x17ae5b8c799df005ecd66c94b9a232c9e47763bc4726d481fa087b184b849287a68e75ac82e063689716),
  (0xcfc9c4f34951b0e467bf88d26042a349f9760749ae09657b49aad0602431dcd64618d6e70f739df7e3468983964a53d05c24fd94b763e713e048f2a31e24c867c84e1f287fd12382036e57077ee3559, 0x288b3220498f687100afaa8a5fe6c912569990163645eec412e972e91674b070f1e42ce9d2aa069d7bbe30d9d2b37d910c373b7ae4769061f9020260be64aced1234d857fa4654dfc332c33b9fcef7, 0x370cc0b7a694, 0x4f11840ea94ab73078bcf27519e8168e3344c9abad8c564618e4f399184ac7301753b82f232248b9)] _ (by decide +kernel)
    exact row_ok 120 137 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x46eae4943756eab836c5297231ea09f334cc5912d01be2e4f4d5324561ba3029f8dd7f818cad935fcf9b7b74f := Ecpp.chain_prime
      [(0x40491b6c11173a66ea4cf2d570eed9cd2a5a7f834cb6e80ff331a3d6aa42cf7e8ad2be3f1e69fdfe404f32f48, 0xcbcad239e9a81d31c2bf9e73b83f0109be925000f5080808e84fabd23b2386936230cc36c5e408280343a02a, 0xeddb1a028, 0xbf455ecd7a9ed0b3277f575987ca5e1c24e1bc53ee0f9),
  (0x77fb7ee18623b31916cfd4738da7ff9162cfb1fd695dc5110d376ca527e1ea081aed79889aa1882, 0x18ba8d43963f55ff5acc91c2dfb417c392ff9a6f8a3f11cf444d90634eaa09f4cf083febdf961165, 240, 0x152ac6eb6ffb8a53a3213ce87f2dd725daf3482db),
  (0x2a3c7a1a3a189b80d1ae89029e2ac5f56dca2cf30ecffa1e51eeba351470cb69e447471d214c9a, 0x1a8554c39ec6ba0dbc4098f92b4415e2b88985259b5c35e3a2bfa629b749595af5b1aea0630847, 3, 0x11f4cf91f38bc70f5a6476b7c85ff46e1cafde1c),
  (0x138c92ad50ef2ef53d75f2d64b630c7d2335baae03732a9e3264bb5f291ce202990fa074c418a7, 0x27f644123be35c025c81c09374ebd173857360f838e00c5bcbd0d3a12b814a70cf0cdcd44022f, 0x16590fff4, 0x85bfb7b6c16fcde23ef02cbd8d3cb9e2f81308b),
  (0x7d614a699a1cbc958a4721eb313b193d731905afd8da9f9a1175808da5538e2ba90f1, 0x10c2ad37d4ab03216b4af914e6ca1de963f1bb662678f5f5a959a4c575f465e2257fbf, 0xda052060, 0x18acbb839eb1faa3fbbf354bb7aa2c7c766f),
  (0, 0x9671ee47799a16492e8967c25319de76eefb978f4c9ac97526376c90c4571, 21, 0x72ca000fcd1347b6c549aa9f3227220),
  (0xf9e5c3fa029dd11af4ccf8fffe7cdc4b78976c07906230d445fe0215c5cd, 0x10bb2939d05608f9f0e4e4d56f9565642268f71b2f9dc7ab12562512ae2bf, 1220, 0x49554d49b7e9d12476c70e5887ece17),
  (0, 0xff3105e22fb3cd24e01597e1f76c88c6bbf1c5adadf25dd1a9c718ae5, 0x23536b9, 0x1bfb1c1812a2c11c55bfc1dfeb813a),
  (0, 0xa99ae2f2a353b53d6e18cf3492d92e4c6c6e06cd89e576db52c, 0x252f04, 0x70cc3f338ed4bef7743811af5d),
  (0x17289b46efc0c7fb0b4fbeb5a36182097c14c5ee7f33df, 0x7de439151d81b2c76123988704e2730d044135d535f438, 0xd51860, 0x1ddaa3efb520fc47f452e795),
  (0xa030de2d2912816afc09e5f68d9fa15d1115112a, 0x4c1a4839b542fbdeb27d62dbfe155c5b3d646503, 0x66a36563c, 0x29cf130e0d13e43227309),
  (0, 0x1bfd05e224caf74b5fba256cd2a62001, 0x6ac2d36ad4410, 0x1a3dfd47bf0aa7313),
  (0, 0x2a0f576e6a921637d7a, 0xd1306f1c, 0x388ed81e91),
  (0x2373833174b, 0x1e7f84cd7bf, 634210, 0x4fda1b),
  (0x811145, 0x2ad2e4, 610, 6091),
  (6490, 16659, 66, 505)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x69660f0eb91ec0a6f781c59bfb8c975e6937a5c05c9b28f8514b3925a6a34086492615ea3c6154159af48d1109d334e988430a4e587d1f30a457a423 := Ecpp.seg_prime b2
      [(0, 0x1dfa4ad1e3d921097bf66a9bb6b39f022816facddda02228f788d3d01987bf0bb67917ecef680dd55948348febad36b767fe52ad290d95b188d93cd6, 3, 0x1c686a81b78b8f82cffcb8f085f4cb7e98537f23c222ce37be367d1c7fe2e),
  (0, 0x147160969e6694473ad3961045eaf69791993196f4b4a6434312ae82dabd925a2fcb9c0bff131aaa67aa06be06bef95b1752ecf1e66acbebe4149b3, 948, 0x85e3862328b7e32ca7779c171dff1ca07a395f6547b07899ed72e23f2691),
  (0x8a7c643be2e2def64e6774ae66d381df2d4ac3d7317a654847c9b9c55ef55a7a61b1a36dc0bdb8e0703de1477c73a80883d1ab5f9e3bac719b204, 0x324702a4ba5fcafa4d9719c55a69284d48b90df1a7d4600cb7321566dec10fb1bfe0188714c7b25c43529399e4d2472bd4804276f4bd89089430c, 2, 0xa30d862c382ea816ee74e0c94f3a6382a7e36f0b8e48c060c143a8ffa13),
  (0x26f5de0a4a33d09bffe8f0c62110eaa310340b2ee6ab90201242fc1a6beff614525b53412218ea67369c96e0975d26df5ce5e7062faa6bd2aa93e, 0x19bc6b9236e0fce695312ea08ea196713760a128675fe6ee9923906a97d8d32525b9dfb786e268f494d3071daeef3684d4360406562baeb735681, 444, 0x6b3bf03fd95874703ef9f8ab2fe002aea80a45575a345b88e109a3bd6b7),
  (0xf08e2d3fd0567d33033f8e7bf6e9108c5a57b5d75207676e12903c25cfb6b0d87390217310a22e5fd587b3d4c44ddd2ac66ff045472ba69232, 0xe08006caf48ab9c557cfa57810c40ccd792fbf04bec8e9b711987521a2db37a7061f451beddd192a1caeb8d230095831ecfac84e53a8a3915d, 0x1db9123, 0x1b9379b33d201aa9650be633facd96e240be47f521392318cc5557d2e0),
  (0x79de3f3be342aba65a2d003dd57148c83c9ad420967a5935872c4f3c047d46bcfd98ea7ed61d05e652cea92b5a93090cc17c58d60235, 0xaecf04dc787a5c0df1a114f75ea6a745457e1615820686a55950b223d8655c2135c470ee6c5c50d171873efe087b41c8b909c0370578, 4820, 0x20989a23dddd65e9103c509114fd41e7b8b5972723d4e73b56d6691),
  (0, 0x12f43b5d0f14942bdee15b0ae54717b623269d14ee0ed10f2ea34393db0c3b365d70ea8387cbedd65f82d1d19dbb1d3c44efa4472a, 0x363fb9e0c, 0x18c2f0e5bd374d7a49e64901586c60693b8efd103debe79f4c8f9d),
  (0, 0x3652328fb4e55058f59b2a84cedbef79f4a1a4c69ef93731c26b574d98550e905eee64fb7d6d361491248471cb74b952, 0x15502e20d, 0xc6c8079f6e4e75b8c9ef20994bc23d251956691f67ff85c3e)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x182c72f8cf442e1aaf9a196db55705c5bf29e04073fbbce0f51dfc4668e15cff44687b85a4ff7c293e3fec8f07a3fedd0ec2cc8f300365f08255d270b61cd751ce923535247cfec8fad := Ecpp.seg_prime b1
      [(0xa68aebb4a17f0c0d103c33f6d74e6f25a2bbb28222939805c71094782c3ed1ea55230de4fdced2ff841224bf22d71909c5fbd67cc0179171045c0feb2c1caf2fa52047aef256e1c4b7, 0x324ebe3fb6659a6192340ffa1610e4f02df0bf3e23c0f322af4bf94b00c9a35c58e986a808136dcf8b4b051cfc445fe177d178730d5f0f235f20aa8d53e24ddca15345bed907616146, 4, 0x4f128732355500b00331d61cb5003cc1df4dcf0dd35b7e8c74e2300a6ef99acc75afb1c557),
  (0, 0x511e936c04bcd27d748982e87e5ed093449af222741da79181f10dd02f86a52a2259c06556ad2f200e2442534259cbd32ad370a0bd94a0e68c383219a35b95d05460d267636e356a22, 95479, 0x13052f11753f00dc33db43b49281fefa5aacd189e6b34909253c309ee1280da78728edbdfc),
  (0x29ceaada2ff1ca2ae7e6f3fb0a54084f186a659b3a9c0c29b6c14f0752490d0fcca7eaa5fa9c6bf5e28294e32e0e0406111f9b4275da65025fadfe0a9fec3e5fa35a83115d6d7c, 0x2a6d10bf58aa7ae130b782cc7016926efeee01d24f0a9479e4aa9113e05568689947787d20105b4b0b60e367fabff9f80784996d9355dc795aeffa378b47b99a7455b21b3b2fb1, 502, 0x24ac5aa30b41ce37ed022867259409f7e619f27bd31c5bbec718c0c1a1287da311ec07db),
  (0x12387ca5e17f53d4de94552da5e3f64ff1bc00db42bd408537ba6b050b1ee88751d5df5e6d120d09836e67920140e0e2d544e28cfb352d49f736bb6eabe6471dce79fa4fbae, 0x151a70065264674aeee09b6e7542e62f3865bc71302d4f91eeb52cd5ddf541ee72e02d312e484fd339e1c6f9fed5b8be00f00fa0c87cb7846243df513da6e91d306c3531d60b, 0x4161cc, 0x18dbb9de2c19042468276a24258be106ee633657083bf49756d48015b4bfdc3a3e67023),
  (0x68d0204464643898e4be817601f7ca693692b3c1857ffb689bcbb54f31eb89bb77111c7e60f3a6a6b4aaaf772f4d2f8f9ce0888240934c161f8757e18bd72e6998be6e, 0x130922a812df136add9aa6e1d2959bdb66da90a82941aa5b683f9fd1e9f5b18c96abd0324beaad6d4e998c185aa199edf3f25fead581441c7e1b46b04ac118bbe74c12, 0x488c8a, 0x2929506ed0b2c699823fc65a2a211aa140ef7c46c19a03b543ab7f1f53291f85c1fd),
  (0x11e50c24be0d6f3fb136a99e309218458639457a0388aea913f5e83fa28aecf37ccf4897e3ec3320e4ca63cd52aa26d6bd80db7a463892695e7016d15444c76f2, 0xa9f64804d2897c347b58eaf566035be43e05d748a45e298909192b76cd4af6a46fc7e7489ca3e678fc702a1d591a0fe28d3cbe9a1b54c5cd338ba7d58319a91a, 16, 0x1c9fc069df3ea3d0da11ceaf44d375587b257d1013b31336d6cd524ea95d534a7),
  (0x35930d9239e8a5f282094beae62c2954ecba8423d78feb86addc78ac760f19594c6affedfc570830eb5a5188d3e912db9e507a8e495ad08edb54fee6c7bcc44, 0x16afa56855f90df57da24c65e46a74af6738c913332193a4de6d70e3481ffe49fb5e6e61b10cfa020f05971015201bb4c56211e475d80506b61f11f79c20fcc, 0x46fcf19c, 0x120270f44015dd1edb9bba916ed8472b1073decff0f9f282d5a9ff7f255fd2351)] _ (by decide +kernel)
    exact row_ok 80 137 b0 (by decide +kernel)
  · have b3 : Nat.Prime 0x2b3459923c50018773470817618baccfdd1dae71c35c1d709f693f5e7519bba55c28fcaedda7 := Ecpp.chain_prime
      [(0, 0xf9a5b27d0bcd28a62c5431384f2e0beacb1fad63b0d806d83e520ad5d92cb87ec9a101ee012, 876, 0xc95301d7894325d665fa7c8397eda5e37b7055),
  (0, 0x3453e6d2f54655ecc16aec658211a852fe52f883ffc3ccb7284360bce0efaa9a2bda716a1, 10621, 0x27c75c0ace668b4449034465d9cf361b172d0),
  (0, 0x1d27a5ae29cb4dcb9b0289b6e1694ff97f6313a411c748096b63105cf81075d801fef3, 43, 0x18c25e37196835d23ad27afdbca987cd4e2a),
  (0x15575401408bdfdeb5501d9963a50782bbd430ebe52d8b87822760a8adb32eca720b, 0x1057b8e5e81b1a12bbe595d2bfc0e8c4ad51f04cc157560c13d4b932bb0d37088cdbc, 0x855e6a, 0x6a6c7cba7642d08f996d14b392503894f21),
  (0, 0xe2eb00ec98051672bbe6dd0e3e33572d32d70057f851166cc8cbb0f4194789, 0x3ab7d9f337, 0x1a7615f45fc3a266eea8994f8d348a18),
  (0, 0x12c60282539417ba378c7024d255611f21a9a1707a4bc96077946, 0x1b380495ed80d5, 0x7bf463d5c072caace5a3fad8dfa),
  (0, 0x6614c34b511d0e6901547aafec5cbff86d6f868b, 48, 0x34d85b5b711d3a4ec3be7),
  (0, 0x1352f8ebf1613ea0a359a6f2e15bb0152c6297a, 0x4245a81fc, 0x2513f1925dd80bd8db2d),
  (0, 0x1fb47ed3d1ca1aa264d15d95e6e009, 0x5f05024c, 0x2c6e37b54d2caa59),
  (0, 0x1bf042d8205e45a535ab607, 0x504244, 0x46ef2ce55b8d),
  (0, 0x4e9807717c962ae1e, 939303, 0x98f65f468),
  (0xcaa649e4c59, 0x5e0e06833955, 0x1159af, 0x1de2248),
  (0x21afbe6, 0x45e2717, 2608, 13903),
  (35547, 12586, 92, 455)] _ (by decide +kernel)
    have b2 : Nat.Prime 0xef9cbf925eee9197d2e0bbe59b7f80392c3e0374e5e8d9f8caf721100effdd4ff8903f4c509b257632600eee1c66aa65840b73331bd7423d16d6ef2ddb79a58535 := Ecpp.seg_prime b3
      [(0x894361e6312a1255aba07adc0164d55cd8b34d37f9b48268cdecf769c039a91592146f51ee5e42911b1038e44b50d000186c0a25ce460bfc4ce78613679c92eea, 0x201817141a9f200e6ef26bf18662242070fa5d9e9576820bae91dc500e73996d366161f9781b9b8aa6696222970459be6d9c37b393c8e5d68bd2db9397b298b954, 0x787ff60bb48, 0x1c85ae95bba4d03ba295d3c628af3043c4088ebed1d5cb6190be1e140739867a3),
  (0xa8940998563f22e1655d1a30380d989851e5e120574c3dd9632c359a32e829fcbb579f948ef598323f438d7b35740cb4e433c196830b0b9d9b0cbfd, 0x14656bd93d0005015ee9f3b68260f2b7c2679cd5cbb7abbefe90e4603ebd944e876ab861817da09e6a582bcba52f4128cc989d6906461136f6b072f, 5530, 0x135f75fdcdcf28c0398e28d1ba8f53abd9a211f037bbe1f4e81f0367ac633),
  (0xae00d2ae35803683f11f5afd8bc844ce33e50fe1426531f3f6623187f40b6a2fa0b271a381a0c4e309a2f117636de68227f87e7b3f44664e1e7e, 0x170efb565717e28c6286c6413bbd2bd1133e2ec39f3bd546b8c9054da998c03fa4576a22413b116f9f558c666e5e44f22912e1fedc62f0e20a3a, 0xbb63819580b3f, 0x64099fa2fb3a7b86f4d29936b4c1efb747ff099bcb1d76c95d4ae622f0a),
  (0, 0x17d219bd013980bb4cf7f0acea45118ec21c8b89ec703a5950f896e6ebd44da26b56306d7f7e9e9f73bff832020b882ae86de151, 2223, 0x13dab95ea4331e13ecbc3b82460444a27118f1606a1f259aaa12a),
  (0, 0x841d6193518f4c4a1e5e7a3489b5a88911fe9d4dfafd26d971b7b3ac3bbc9d4e8183c09a28404db7f4d6ff413aaa1d8fb6d0, 0xf46b573, 0x3db1971e1bb9648af580a38562b47b789cf9ec4c1c2110d5d8),
  (0, 0x1c0aaa7faf6ecdb82d11a3f78e9a953fa78761f45177635f4b528e3779eee84e37e9214dbd47b64aeb8dfc5c29ddda, 51687, 0x1e30be815ee400cc783072282a2c58ef44412a19c7eb9606),
  (0x3303487b7f879da8f95cdd904591d7d9fbc077ed7ec8633af5164adc19dd7ed031909a71b9a917f56021b55a85, 0x3b6bc1ce2104948a95e1bb9e5f4e241bd6497b3ea18a171b54e81cd8334d5b8f54e8ab606f1c27174df33916a8, 0x4deb3f6, 0x25def4bd70642f8383fd31c3ec0d33927f9868867b8341),
  (0, 0xbc99e7a6225f1ac29b3539bce2a3384512d7e444bb900cb5de24177577be6eecc496d8b35aef9e4d4a8, 70579, 0x16f7f2a4fd2e17218720a9ff7bb5b974918683ce53a),
  (0x464b6c6fd6ad8e28fa05fce1922cc1632f1134b386ba9a738304c5083f5d9838ca18909fd52c9fd, 0x869d36b53e0cb0306e63311ab6c55665dcc34f434a6a9d08763abf4312406afae740edaaaddfb48, 22784, 0x30886de4aac11cc52bbfcc9770436c3ebed6cf63)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x3236fff1f32182af8f21104c29fc3e361e714a07cc2925f6e4258b2feb069f8a71501a2e2059642849a3b5c7d07452885f18ee9bec970f70bb983ca7af9c06197b97294c71d7b642201e046fe3046a4ed10fc65bd9 := Ecpp.seg_prime b2
      [(0x1b726360b345babb46de45b52318c8f065634f2f6e50b1e1ebb6eeec231e51239c98dcee5b2610c744fd4ef76a8184fcec15b6536e02b2d884f71ac67dc4e20b9673e33abd04eeaa8b8967963623bde6f061b5dd31, 0x165dbd647b4f86f2c64f56f82792fde6828cd1c02d58b62481e09c9327558773935faea70712362fb7a378b8bbdc6dfc06db4b44cf67e2a9a7085f41f5a62842cbd778d1adc20c443e7499242259325b2f6937bd28, 0x1a1bb74, 0x191eadce17bb1b5c91825ed30181eae244dacd23728219c1fa084dd6ee90987b4bef57f6c8f5c2e072b3eb),
  (0xaabbd3091ccb7f06a9e1a983c8f8554c962238ed2d9137a0ebdc3c088a68df6d1ba823c90dc596ba87be06e650fa0cb114a462f36df83519bfe505afe820f146d77de6e6fb2536661f6e1b4735767af7ea3, 0x40f08887fb179c73f0a940044e044cffbd98b58e5b690f20ec8b4238d137bd127fea61eecb71b25f28e8c63d487200fa39574f23871dfee8f981ddeeacf2b8c113357b2e9fc6c4ae04d73df56c264fcd8f, 0x111247c4, 0x8e1957280874633c244c7b91a6e5da037425f052ca1adc53cb66027e43132d31da2436d8e20a7dccb7),
  (0x1f97586abbbfd78e8b176af3d0597b016399acc54e4d9c3c0efbbccbb19af5f8ef5bf358ec6410048eb84eb2a63e68f4649f3f7b7f7a2d4a465dd45ba80c0f62b3679b8c42cde79c980ab63155ec, 0xf717468a95bcd8d1171877bf9976d5485ffee368a07353952cba76fda39d0ddd8f2e4f583fc34f3ae188c95359eda4c24a248e347521674cbc0442fedbddc150cb10d883c682b0df52a0e7be38fc, 0x1c709fd59, 0x1e95263c8e3f7acf6078097f5d579996b085426d892d32717025a0cbc4c03812bb5961425309dd8),
  (0x6d86bdd0770691c566d63232d69ad0c184da476a7f714b701f791bc2f530deb12c955e08e4d25e57a85ba1b4c244764082d4e3fc89f6db1d18bb04a85d557c63dd5c7995e2b7ee980afe, 0x9e0b5d107986f3225157a2aa58365663cd04952ab39035e545ead0a77a4c111a89cae78f50a1f42fdf8298bd5add01db7c19f76de605dbb19f7b1b101a15d712a31bc2c645f234f6dd68, 1316, 0x22de4771a18829faee7af803c6c6198c54f7a68ab33f686f30a4afb8b9ca1b9563a472dcc95),
  (0x3202ddc84d495188e41e5c35ed2dc14d3e6d7b569d0d7f5f2d20de9afec0fcb0d8ea73b6e795e7bc77d7b59c1d13e530f5e63673812ddebc0d45aa32c5d6e1e4659a05d00849e5ed7d, 0x253e5700ae9f83219a2c0734f91e83898499903213b3ad48b7d4a9e225a2e6c74d97134edc3de960f1609bf288d34399c2942122f849951a59f773dbac299f1a6612f4725bf11825af, 0xaca9e5eb6b5f338, 0x1d7d4292678587820898474093a7df2235417ed3a3ee6163ef58489c2533af93dd40ee45d5),
  (0x17431c6bfac1e0fa6966e1caacdf0b9a9c6dbee82e9e67d5041eeff096ca2bc3f41be88156d7b531a9cc8d2ef5cf250826b44db6a10a2f0f2d3f75b7e61a47f130, 0x30df1e1eafb049f8c861480f8e65121ec868a7fd5a5432bd567a21225eb4b47a6251f4acfe379e95832daa54507348e7477d23b4769e8e278eeea71a15541c76c86, 5, 0x9b9220a4a5b30f6b676ede9a5c650e716bc1dab50af3bcbf6cf9a775a912d0f2e6)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x7858a6930ed69be721514eeb001e9ea4433881043ae1e14d5adebe71b1eb344e7f90138fb095450c486a9be09a7d62919d419987c42f73e084eb7dd32c56b554c0f788c07890eed42b85c3fe754059584b5850e32e98a86a908db0a09b670f9ece61 := Ecpp.seg_prime b1
      [(0x5fa3bd7a9da76a2998bf3f260fa238b00ad6b506f2323a0b22f141ade16650a6535adee1450223af54671bd3ec594e29c1bda0676a65738fc7445f85d4014ba30885a7ea110b9bb3576f4faec963c0cc2a7e8965fe52a565d6a862e44c0a54d31221, 0x556263ed7509dbb1971ec5d395818dcb2e4fc057ac2b1ff6e4d60bd0a5aeca46a4416cb169de641bff5999b6653a621e8d9c1fcca1864286ef7492e914b5f388860df6ae7bffcbf6814576648ed683b4156b62e89a5da7dff1d0a645bfc64603f095, 0x8059a3ed4, 0x34e6eed1cd10698042c6b4e9974aa640f2a5a0e7df857075d38a6012b90e753d0de6196ceb2b4c357f3923329acd6fd14bb),
  (0xa88c100a16e4c7eab419674409bba9a08c34fd069a30954a8ae7a45df3f07add29adf7e8d41e0b0d62f194d85e581b2002887d34c05032882f480d613a4aab2592cb17eb39e764ea50010f5d33675c70a7b2f32fc4476e61b03c6c92f41, 0x3e2bf0beb94d019696fcc5306c1d22a7b5f671653f4e746aa1e32aebd4cb3d6bdb08e82bed63a88862272777a7f4612aa8ceca4e89dba726a75decd617eda94bf5b96c40762087837c105b60fae07cb562e09439d00bcc092006198f70b, 286, 0x68a8d98f4f1e0ae8d9e37cbc3b3d9e2362bb7c152dfe486186d2bbece4b8aa5b645f0d4d8f257e40840af5fce2c2db),
  (0x2b6934a0ad1c029c2bc0fa192ee31993e77cc1948fb8a800a12132339dab605e6724db95273e4f7c978a3ad1105da41ad3934441e5e0aa5938b425cbe29891da3d3232f96b3505313bc8e1c2e4c1d16b24288bbc572376c20328600f, 0x52922ca3b6b1ee0e4c831badeb61c0aaa1f1296c9f155575861b09cfe18b4d523a52aef29b49edc771c64fba77e3b1b2aa718b0de7caebe95fe94c121399226a2fb776da242c5da44e4ca6e04bbf410b60a496510d4dd0f7f914c234d, 0x1f346ba, 0x7fe1e8a4021ff74f38a223ad3f58c0c24c42fa2075777bbb70ab4bfbbc5f5f0ae81700fd39926752a09751e101805),
  (0x4fe7072c3ed8e4361a3c6eed97b7827bf00693e43d7efec34ed791462b3078988eaced027703aac3e9d25176fbf08c2f5f551579466d8cf03c9baf387a3169871dbd57e43789c3dfe6d898e201d38a39b56dcccd6876c2733ff, 0x321733bb3f18ee3f9a3721a6e387028abc6dcc2f0be4d961e91beacc8562a5f398f9549d4da4b505f1fe65968350cdcffe477a20fd137cb60eb808769bcb165376fecd74aa453c7a35692f107ede14f3b5c8243d9a5d69aa9c2, 0x772d4c, 0x2ecb074458cf19075d97e3ed50dcaf004cb84c63052e76ddd2b18cc10588ef48ba319f9ae7b585e977f1c6e6d7),
  (0, 0xe19c29b0a924b13e20c9fcb7c7444c8318c006214b500a91f9bbfd31e409b6022ff69ac7ebf95023bdb5040fdbe41e911fd537f96bb5397808062875db9b53e9d333768c6cd3b933dc0c95eaacf9ee17c3ac6dd849d79, 19303, 0xf159b28aed3912634a9d4f48080f2ea42320f5557f6a2e08df6ae0e4668da564b4e02ff04bda12d39d9f26a)] _ (by decide +kernel)
    exact row_ok 139 138 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x1f13903e098a417a5b91ff56bda0444805f9e9d8a3f9dd0224d68f8a6fe7842554295d9ade1822d66c8aa4ea2abace61 := Ecpp.chain_prime
      [(0x1f0fd87bb0d6a30126afcbf463d47a374c99ba82c3fd7bd235df785ee4b33bf11ac5ba9f3e4dcdcd2e247e590e601134, 0x91588ddbd3f58024b2aa2e8fd4886895e6ccb116e492d6df2206972c6d4e11432fbeb3cf1154053359398428205086b, 0x90024b700, 0x106c4bc1343eb80115edcdd539b35ef2f89dd783ebbac629f),
  (0xd06da3e3d596e962a2305624cb70dbd8b7b5a0a12750cf1e28e8c00c2d19075d31b438e1ce62954c4070bb, 0x5c4f04968060a3e43d2fa216646ac1c0defcb166cb7ea1635e23c16d0770aa6d75b4217e2fb58d9315a75b, 559547, 0x7ad0a4463d6da891173809a03a9c9f1271cb2a28a25c),
  (0x1df243c6da91e24251ed1ae31ac4a557d730593113079e3c9c60a2720749f015b1fb295c7ef1c3fc28, 0x4bcc02313d22d62bb3dbc1b989d2b269ce13fd5f9a5c0977a614d1863730de887769ddeec070726ca1, 842850, 0x21a8074a38a02bee4830bdac90f0569d423bd39601),
  (0x43d0a22041df0ba1939b7a9a4fb68b788b2434680a6fab383d678675ffb2a68435d4c3459f5bb, 0x3a1932fc58f0bc848aa1efc5c8301cc47adfe59431ad80f7d8e5c61b036c9a886c9f2f55eb12b, 0x48e234, 0x3e71cd08a6e4bbec861284f35b7fa878905a4ff),
  (0xed6e576a201f9e8ad5d5087902e3db91526f8cb7fcf6e12b7e23f8d50c75388a755bff6, 0x110749749f584d72bfe00e796ea9dddc18ab4f39286618af7c961f7c2fb70d6ea177d06, 0x1b7820aa, 0xd7978114716ed3f3a7a2928cd4acba30fe15),
  (0, 0xa5095224b9229656d214882ff8a57c51faf39bbd63cc16c9224d9f2f9c3b7ac2, 0x136fd71, 0x4563bd96193f23e9685a8c3831c497b60),
  (0, 0xd5ec34fe306ba0b77a4291e797f9795c079f0da489ad6c47bae0b192e0, 0x7b6212a95d0, 0x36368e5ba3d3ce09bbbe9f31b7499f),
  (0, 0x5ad24fbe26452a4947fae643c2c996c16f766b611ded15a, 0xab2e81afef43674, 0xb7aed4c02c3e3b0260457a6d),
  (0, 0x106cbb0a74813413faae1091fa8d576db, 0x1c6a014, 0x2d933b57383bd545d),
  (0, 0x11dc6b44912bd51b1f1881a2f2b, 0x2ccb11, 0x1d8d3543c52132),
  (0, 0x57a1fede95cb6c0f748af, 0x34d64c, 0xb62a0c1dc09),
  (0x1d2b377e2a894b25, 0x266d79f43628f84f, 0x2482f2bb, 0x48df0acc),
  (0x90e1d72f, 0x1185a285, 7485, 347612),
  (132337, 328976, 63, 3352),
  (2752, 5177, 35, 264)] _ (by decide +kernel)
    exact row_ok 18 138 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x2096034d31174fb3c7bb157283b07026b41e489cbcc803550dbc7462eee0989d7456c3d07e7fca28e41ca33be61 := Ecpp.chain_prime
      [(0xf11a7782dee5802ac5d5fb2c6289aab582dc9f6f9af10d4b5a0758335427cdf3c8bc514199aa5d2bd50ebe4641, 0x106a2baf9b5162b089b0c5ec3a3d18531569a98977490150a6a8a65658e75f84856e64339253482e47f213f7cc4, 9, 0x1f889836f427153509af95a717b5c30d149c8aca08f0f0),
  (0x119b61982465b50ee5a810f7fd687b74fb8c49992a047cc12c51d2aec9897e4efa86f55c9dd1c1fbd1ec6ae025, 0x32b6857d62e24d85fd3029e4724bc579859710bb54afb9be46b92d86dd372afd49171045f6a97b83e03d69f8cb, 0xd654b20, 0x2a00c7a05743257d1d40a588b971f1834c6bf02cd9317),
  (0x2b79903b15c888748596940877450850de625961864fa49d3f5246ca7599d88767c42c7a20412612d51, 0x1536d652623a1a00aec0418c08a8139a8d20215717c379ba7b4d1195f566a231e24f0a9af94d621adbe, 0x1aabc2, 0x7a37c79d0b8815dba031d8dc1fb896b2a805078789),
  (0xa639f792c3f8e90ab9fbfbf2337390c6a3718ef65f6f55b6ab191a97f4952b7772086ec0e0505, 0xbc5b0145ca2a2438c2f3056649071d791d58851f5bd462b94cd2e4b6e038f9e99937aa12ef6eb, 332, 0x3f38ef09857bf2c221dba6790ff2ce5d490ef43),
  (0x174b6f554476f01f22b96a3d95876e65c35c059e49e0555389d068e3bc4a094aaf4b9501551d, 0x191d348bb96edc840ea4b3084758e60ca4463ad8a83eb3119f398731e78dd619b2ec5c29cc68, 0xdeaa316, 0x1b1311a7f84dc1a3f3d30a2f342634a624cd9fb),
  (0, 0x2144555152a99b2d901c39cf31235a5b67d905d18388e573a77389cf16960ea65ccf2, 0xf7f598590, 0x1de33083e046cdc8108398b61a7a53427bf),
  (0, 0x1187ab8546a4d0783e4e690f34762ff89201fdece657ab3d238434ac559c, 0x30b14ec, 0x9370ddcf610992a74f6b47169a23f1),
  (0x217adefa8bd6dbb3bd6a3caa6030a6581c679f26156c24045166b, 0x28dfe310cf3885d65e9a1f5c0d8e5348148396ea5f149df8effa7, 0x91a91d840, 0x3737cd1c34f6f5df7e876048f6f),
  (0, 0x157088c2900340c7455149db43770372495a0bd4de0d6, 253857, 0x550c5b124c0ffc8a196f392),
  (0, 0x4ee75c83308eac367f0e2d5e6d8bc029a50c06c0, 0xe1d0b9, 0x32cd995f1c5bf5ceaca78),
  (0, 0x11d83fcd8a9c7783cd43f5b2b2c04a637f, 0x20d3df710f720f, 0x2335bcedce5f49ad4e),
  (0, 0x10c6c6c97a22adac8faa1, 0x685e29b5, 0x45a4db7dfb0),
  (0x5d516df824404, 0x74ad9f9026b4c, 0x1089d20, 0x74ec89d),
  (0x698ccd3, 0x39cfefb, 4253, 29882),
  (26262, 3026, 70, 685)] _ (by decide +kernel)
    exact row_ok 12 138 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x11e728a84e81f2de36a5800135e92fdefdc844018b48652d83f4d7 := Ecpp.chain_prime
      [(0, 0x148cfb75bf09caac8f5e1a51f909f3376807f1aa3a4056bb4f3c1, 0x4f6671, 0x14962c5a6cef4dac0a09125d77ea),
  (0x3454ee670daf046b6fdc0d4387d0089a9b514d9c7fc3014c, 0x1819a10308b9a596131afde61d9fa9549ce6ef2846a521ad, 26406, 0x1a949fcab2ffbf4762d99b8f5),
  (0, 0x625c4fd95575e26cbce9c34941881e05e6ab072be2b3, 0x7d3d1f0, 0x8554c059131ebfb62fd27f),
  (0, 0xc9c48add93258c2856fbb5561582bae51cc76, 0x2f5c11, 0x14d18084befc3b2fc4d2),
  (0, 0x1e5ff4433703003f8aee37e609421429, 0x41229e651a85, 0xe84dfe5c5fe6b24a),
  (0, 0xd78dd3689306adc92c58, 97012, 0x53b74b1a3cf),
  (0, 0x44142372093be332, 0x1d10cc, 0x5e7dd14d5),
  (0x39bcb53c212, 0x3cd966a7b37, 66562, 0x547a09),
  (0x8101eb5, 0x7cefe64, 3745, 15714),
  (36029, 33914, 66, 321)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x34a53fab3acb39e3be02d80678fe218c9350da974774a517dc6285d00a9480a09082b316a7679c27b4e4dce52164806202922a5c34e1a07e5 := Ecpp.seg_prime b1
      [(0x92c0097c5c6d4d3ea94d5b3b64061010ee040d796d17b9aed892cab63db53b9a6bd6f33e5e31cbb7c70c0588b9b38cd249f04f78585c3132, 0x287c7af70073162e321faa4cd6e95f24a3c5db5906d92323490838c2551865be09d0ead374fc026406c43a4b312f5994fa09f4ad51d491f09, 0xaa1b3c0caf, 0x321d6072df1f4a043056f7b68ddcc2b2ecd5d24ff8b11c0a0ca9fbf2c),
  (0x43620774c377f9c91a62b1129869db8151a8f123a85e5aa677ad3d37e34c22cc85e9eedd95ae6c965c0a5f86af82c8761a31414, 0x1fe853299491c93ce818f819b3d3f7bf0be826427d95aefea1adb12e30b125677c472637300c5bd3245bcb767b352a977446723, 0x2a8165, 0x85cb40e97b5418b7c1ae0105ef123036f680ab240b092f6b55aa),
  (0, 0xe036d9555f13a847e2e1d39345aedd8f290543dffb646f9d455793c66eeac9cb84c8d1955c5722442746383072c04f5c8, 0x6b488c, 0xe08a086b6ac92ef29353c8ad075446194d1d174b2a6634d07),
  (0, 0x1fb6e03298f128c551605919026e04ac53a90340b92f8e1ccc1ac682a411b65b568e52c6470170c60fc134e1f8ba, 372, 0x1c2c482be62822bc2d9d779f4dcac8bfe7f7464ce773bd7),
  (0x13185a1c1c382a8d5ce8a62a3b706ef7678822107ef0e5c6ebd019a9aa1c4c8e615acc42e7dd842ba7d886170a, 0x16024e2da2d1fe30f6d6f5b34c50c01b8713c03ce0bd770c4900fb34d3d402037d1b66bc53a6316b6cb0806839, 0x41a8e0, 0x7d6ebab389fa446877ebdd70807494a705667834f6b25),
  (0x8f36cee27912067dbef5f8b655fa69720e7996ab00a188798cf4e88a10d1bfa68e44f0eda609fe62cef2, 0x3bcc8549a37c06ae9120fef6d896253f4bb4bf661849da28d92658d805d61aedeee572390e9b5ec139b2, 0x17f1472d6c, 0x35977e671f0aab654f9a22e379f8aca5c0eeaebe7d7),
  (0x778696c1e7c9d8370c6aa958df04b204ed5537900094eb6e272ae57223a5aba277e78213ab3, 0x6638ee779ad5f56a3b4c151b42dda576a0c76ae806d4dec212ce63bb58bcbf0bf7393c0a57a, 0x1f78a0, 0x894a304608b7eb28b97300230f792c42aca9f7),
  (0x36df9978ef1f0a826af6c9b52e462fb67c3d6bba786bca7d770b7454da517081c4bc7b, 0x22e0aeb4da40c6dbcb78e4f7ce9bbd3ba69555aec37c7cf9f12bad719d004f05bbef01, 0x1221baa4390, 0x2a7dfd8a172bc3302fda692bf8c1031807f5),
  (0xcca9ea5d442e781fc7ad2057c78ae53a46ca32c5bdd1ee3c1b2136b631b, 0x1f93725cfccde8b478cd2f362aba4d9b18a1eae37f8b3fd9c11867a7ec23, 3579, 0x62678c5c1d243d958b66a141f53eec),
  (0, 0x24441d15127bd4ccf7da98e5170578915ad6eac3604e35d56c87d3cd2, 13, 0x3fc8121e84dc7b461eb4830b30144),
  (0, 0x360870ccabb2f57e2958a4a3fbb553ca0f04cc52a26fd4d75204a21e, 1153, 0x22ba4d35dd8a06e6be25eaf2d39ae)] _ (by decide +kernel)
    exact row_ok 38 139 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x25441b895d85587a9f1bbd24c926aecd253163a5152663ea84e364ec75f238a41 := Ecpp.chain_prime
      [(0x348ae73d8e4a54ac7e8621f311414b90040bf1fdbaaa7e0a5123b9e73ee4feba, 0x14198ff944a52678933af8c3884f5045fbcbdb934336ce936fff2721a68d01320, 131671, 0x127405a186d2b358e30acfe6a1b7a0dea),
  (0x62dd71f759d7ea09768b20a6ab30945e9bd16048decd2db5746aa6f03c59, 0x33db3ca6f5f71051ab66c3c4438da490ab4c8258aed73205db493c070539, 256918, 0x22410bc93098489d5038088b60d4421),
  (0, 0x341757e1506e3febcbbc4742e905046b09ab0856c08d61b40667afb5, 0x5f7d820ef, 0x109eb5b63cb6c04c47169f789c542),
  (0xb0cd7ebd01e56d8795f268632850ca350bdf0f62385c9ff, 0xa500dc2d90fea779b4c2cde55284fbd0cc62eb7f43f6e28, 432, 0x3434ff2b24f8b6da3d2354c7),
  (0x36df1ca41310c5226bf667f3806cfc5f206626004d266, 0x200c568cdbd25575f27929eeb56ad8bc9c89004eb9796, 10, 0x97c2dca56157732d212c771),
  (0x2b804e0291349414ea8d20f509a091f89f90a027f8f4, 0x7b9177a7181bfe59d9a6176c6da1b1d28b821a6c49f0, 3920, 0x2f92e187e4ed77c2c2c76ff),
  (0, 0xa0a05df756ab68c6919443857372e06eacdfae918, 0x13d6a4, 0x2dcfbaf117cf0a065d34f),
  (0, 0x2df1f316977f4b99548a5e350c3612b3420, 0x2859e56e6b95bd, 0x340c3f2a715a9ce06a2),
  (0, 0xa9b485ceec4d5100c23dd, 0x2b770caf, 0x52d89e67aabc),
  (0x9b5d935e3c9a1d2, 0x507bd6abd0f76f4, 0xac9940f, 0x8cc33d70),
  (0x1734243fe, 0x1d8ce041c, 10368, 284195),
  (312878, 255921, 113, 3078),
  (409, 3169, 41, 280)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x3234e7ec281df7c135216e4c8c3b3bb721fcf0b2875c2aa5fd4fc63565f0ecad23b56c1db3c8d6475d4713b11f96538c7ef89808b3b9034e1a07e5 := Ecpp.seg_prime b1
      [(0x1d5eba281436c56f1de7923a0ddcab1faa0c7a020ce7dbc6710960682ad4aa7696b8e2e02ad150f5dde3d8b8b29ae1564fd46528349329913b49c8, 0x219a96ea69f3c6fbc9a400ab5f9485a56aeeb8eb623cfad9fb4cd6775fbb1c9ceff0332d91c5804e1c2f9985d0f640c1820aa39389387a024faf34, 0xc69f5995f, 0x1fe89adb27984a2f5cdb62a752095eb3bc061f52f70b52ac8e60c18b8c6),
  (0x37f569dd3952ef0dcc8900309d0f34a2555217df176a337e68349336fd9caef3c92ce1019d8300baee5de009be23a65ec0db5d6b8cef3, 0x9099633c577ec80dac9fc54d6bc198f2f45ab4a935105e394a11aa5103a4cc6b7eae96268507eb0d8e915ff8a288488a9f0e5d160f9e, 0x1de9572e14e189aba, 0x7be284788441995c1e07f1b034831dc7294880a25cd938135ee53ad),
  (0x144bf8cb575c1c65ac71816226262e88507c12ba9c15e6dc06d0be98f2ac3d701f33fcaba268f0b438606005b1c50, 0x11ae20b98211139b2f78a034b29c72a0fc7dc1405ab0a839ab07e6c62790aee1f284ae924d7c71da4214c03717c43, 40, 0x158a348e617e6106754f17c40fb48660f64f5b5c18c0723),
  (0x4bfc9423b9179d9d4b609166dc051c73942308fdef051883ec711e20eabf6cb7b9a46c3a6fbfa805ff54d57d986, 0x94770d9cb64326323589bec536b89d2ba82cbb8e8acc077d88191d28ed7fa3cb5d61b341a3dd3d60a045894c767, 0x226af6, 0x3a641296f623cbcb9818f32b661d4bfd3afd5cdefb9f59),
  (0x1191575496bc4ee3d4e30a85c6096f1dbc5065e9669e38cc58f1fbc109a05bdaf48461bf3dc7de0a048da8, 0x6524d50d8b7ae5e353cd2b61497e0c288e1a322ddf6798fc7c72cc1c79d21b94b84c661e33602a46535352, 1463, 0x1e8ec7387500396800bde8f37e51be133718f66b9faa),
  (0xe720db69297ad8e19a97a4b4ff1091ef1cdfa7c194cff93fbfb216a1033c28f8170c5452c838ad8904b, 0x11c7fbdcb6fd4d19b92c44abbc22b18c0a9dc7e122dead2c08f52fe1c32e4e259527c8a9332b40efe5d6, 55, 0xe6f7e5541745f4c865c6cc578dc62590eec1ec14ec),
  (0x3820f1aef3b7591d918949ab0ce57384ef7fac64bd1a480f417769475cc4e5dcbc5895de3b7d53a7db, 0x13ed4c3e3309ba485439abdf1124c45429edb917c746328dd6765d5ea37ef4abd5aafde3b1d8491934, 332406, 0x2b8c3194c942f1ef873b8fe57a07032c0e01e3989b),
  (0x9f7cd67525d2231d5d48c8cd9500965cb623bb0e37d2d571b1ffc718add73285c4533d8cb0734, 0x27e6cc166886c7cd9c59c32a109de2f08daafeb5128b996bcfcd0a777a217b8da162c0df66a58, 8720, 0x18006c5a647b2f8f6d016db13fc59290c9a69867),
  (0x7375b62c32dc9ce7f8149c3af5ada252c45f1da809c0432b6f16bcae1aae3c621b5b19b05d, 0x59ccf6f5c2d8ef6e73344c96d652788e734b0f1e73b22caee3be611194ea8b2d16a48af89b, 0x69149ed0, 0x35031759ce737c55a568542f5255b086fe5163),
  (0x8d8ee0f59ea53e11d7ac38526819ebcc920be6666062775c013aca8fe4643b5e2f, 0x44f1f74ef7d31fbbf13830e08b20c6928dcb23aa91a294a40817c91f8a3ae7b5bb, 130, 0x48cac0df6fba87b63a2d9abc7df1d6ca2d)] _ (by decide +kernel)
    exact row_ok 44 139 b0 (by decide +kernel)
  · have b5 : Nat.Prime 0xea35baeeb303382c77b7d0f0b4ce1fac83a496cf9de2301bfa7d7fa9dbb0745df40b := Ecpp.chain_prime
      [(0, 0x2e3d89a0711ad5b4c269fe6dd18de2fd8aab493dadc6f99c426b2b8bd16abe44bf44, 3, 0x1bb1413643858b4d87bf9aebe7ca92ef0c),
  (0, 0x4a5640b855180ea8d9a3ca1a0263f303d040f9330e23d75095fed9b633d6d6b70e62, 9, 0x1d60f2d5120daec60496dfa27309aa7fb2a),
  (0x44f6eed9495ff2137a6ba51dd26f2a962fbc70b68660d71f6c633c564760accb2bb, 0x4996e97b2b1c343b78b3a82d4d9a81c809c8befef923c763fd1a58b7d86fc5032f4, 0xf30c4e, 0xd18799cb9ccfe16060175e892cc17d7bcb),
  (0x62a077479f4807f9887abc940e273767dc568de2a94969587420b5bc17d33, 0x3be71dee1307ddbe357de868e0d67ec2fc58ca20fef7ab1fde54524139e4a, 1540, 0xca2deff1b00ac4d6e56661624285a29),
  (0, 0x89e7959b9180bbc72bc9816fdb694e9214cbadfa331b3c965ac6d0fe2c, 0x47f6892dc, 0x1a50ffcd22ed267ac9eb85d07788cf),
  (0x26cd52bb99338db764cf054ac017551acf4ea78b6e4621d50b, 0x40fe5908e2bfcb0fbebfc20cb935588b8bf81405b72ba98f90, 0xaf7c5d48, 0x2622f7b086d42bdd7498eb9f9b),
  (0x400bad1f68cde277328cf4b127d5979fac1264a619, 0x43c1165554a57f55010f2a74fea1df300de4e86e52, 16, 0x2cde0a1f87514ef467911f),
  (0x737d8dedd79d15da8eee17fbad0bf84a97e489c70, 0x1c8c7bd41ae29246e58cbb9e12f62bc32121246ce, 0x36abc760713cae732fa, 0xbbdce40b4301f3c20ec93),
  (0, 0x10973e4c020631d2f2a83e5, 0x459efd8a7, 0x7052281c72c0),
  (0x31ea87e3c0ef3, 0x8307707007a4ad, 0x1297a9, 0x1747ef7e),
  (0x9ead2ff9, 0x4fa9a33b5, 8773, 429794),
  (374269, 0x2feb78, 864, 1509),
  (410, 3959, 21, 176)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x121ecfe493c77b7d7dc60151e1ae28962bd1a6796c1a98f7f8c6f0ab3432bf10bdfc3b097eb086862b9f7f75d6de67aa926a2adfc5720b := Ecpp.seg_prime b5
      [(0x2df777bb0ca4405996ac3fd30bb814a6a22d49d0aaa7b3da21cec31b04d177c47cd47fbed7151a33eb128e80f7b41ab4f871fff59eefc, 0xaf5d6226e8248eb988ec25c488bb603d46b2df2c3eef56e686b271fa84321f63a0248880b5d76d86afed752f5d37e0a67bb09e7b3e52e, 157, 0x157e6e8ce299672617cd6031e75f476033f23d061d6de33aa2c1da4a),
  (0x13bc576bf27a057fe3934ebfa425081e04a39bb37d7d00ee3bb71925b41a445e24a2bc9067f2842b0cf5cc77cccc851868d8f0befaf0, 0xce60430f8697d272c06441216510bd6951a71ae9ca5ca10c8d4074ccdea3369cca1d0c11bbd5a746b26197e3250631f3322a643715f, 0x7cf65fc, 0x15ba363b7e47d21849758225424d311787d87475dc950f884ed7c5b),
  (0x3c65f45dd4b835c4849051fe1389ae478efacfebfac876fdfb73edae14f6eec15a5f149fcc3cf2c864b9035fffbc2de3be976, 0x245513e1283c6a55efca3ab3a436de2d467154726fe340c7bc1b398fcf5b7055309b57041b793ac417998c336539afeaf1092, 383272, 0x425bb60ff02d5912b2e2e24a4aed5a65bd6bc68a4ffc3f6b55),
  (0x1b900770b31d56b53ed550a7fd117848acaa7c7d80725e90967115a1c3470c0b688a981b911f4f9affd924eefc25ad1, 0x324151d65c8251ad9828aeea14e57e01b1f0d0254f604790d64e9acdcff51cecbdb9cb92a140c4db8d234b304b43b925, 0x33541e2, 0x3009436477614a84be2bd4e689a577ee592e4ff9a9c8155c7),
  (0x75e8f50d8ad7aad21638075fe80a77106b61e7f0860ca6ef12235aadc0da35be35df5ba3f664cd410467fa762, 0x2e5bdb3f14b70b8b3987b89170dd7c89340043377b0525186a6b577de9e07c24839b00159f656010f310e8f57a, 4, 0x14fab6a03befbc3efea2ac51dd4407948535417d53adff),
  (0xae324e4f25c9c126163d08d1fb210d056f35d69bc2ff3b9bfcb04f7dd915ea770a1b2631ccbe41717e444b93e, 0x2ca38fbb19b816c98c86687e8e8df35d16034fab3198b120c0f093eb90f290551846fef28d46bf083fcb4c662, 0x3ce98ea, 0xa7d5b501df7de1f7f515628eea203ca429aa0bea9d701),
  (0xfde31b8a74ab308680bd138593a0c347d2430be70aaa887a5c76100e253f6fd994e4cc29d2b4b8bbec, 0x2092ca7bd387cbfbe093b1f97e3f23ec12f1c8cf937bd5135cf90de0d0aba9b5bbb8c5fba6924673825, 82, 0x13617e4a4816c43b53727d5fdd9ae11334c47605e5),
  (0, 0x19297e5b35ddb51a6945cb85040cc699e321b7c3b8983a3f5abbefd55b720913e9736fd5ef399a6ce, 51771, 0xe46383a906eaf1b217b06daf7b689c7b983c51c10),
  (0xb7c1c71e6fc60dc6f602345e74d37494971e8aef6be490a035f7d0cac00443f89d683279ad2bd, 0x12adb23fe574abb12d86cec891f56470978428aa104daeff78ffe2c20c6fb3c6b5cc8480d4062, 25, 0x77cc79e58b10db045510e2e0359f1818c02d21a),
  (0x84f2e81688486a05340c9a537940c01affb5f83d44798ecf31f2802c0ae389bc635588ba7d1e, 0x2afb1c10c31f8e33661d3aa6c5fa9e9c989fa6aaaa9d8397dedb379d8071531797a4667d181d, 0x95f1c33c, 0xc0ba252fd20eaaa4c4b5ed76fe02c9d9c7235b)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x15a42dc07f3ec0248a869c5c7f36076d980ddf6d47b255beba6269bea3f5c6b11ca13f4acf1ea116bc13525c9d706bb7a4f07209cf10b8bf9f3981c16e8b9126b4ecec7a5c1fb9 := Ecpp.seg_prime b4
      [(0, 0x10bc128fd005a8c98730ece57361ee69c6a80ed8f1a8c3d59f8e9c9a2ab21e1ecb895124993ab5c69cb3068518d082ebd35c0ec154275f459160572cceac7326f6f38916d48f5f, 0x6a2cfc0, 0xf27d487d140db4c04e24a7185a409085b4f20a0884e7885eedab9f2a2f2bfb00e287f07),
  (0x2858260b77c2a322caf1056dfeb30d260adc3a454b2f65524c318913c9445f1d80d71f8600a794ef420165d46147bd558fe9e591fb2828cb355167b51c04dd50e3b7488, 0x1e74230a7fb4de2dd28cf34a9360bb26d82fcaa84d9bd5398261fd627314e16184090c83871601a5c5149e4e18631fde69445ca3b3d67f6a4941c59a5da7ec2b5a14eac, 5, 0x79c9bb105a404604bd7de92a826c986b00535c5f2af51fb54aad6e499807bd0034dc),
  (0x60613381e571568d7ad75811944729b767656b4798331fedee85b9f4ec131e8ed40d5e769d61341fedddee99906f2b6e57c3a6330393cce6008bce8d64b0858c6340dc, 0x39f4a4ec131cc6e0239ade00f39137975524da3bfead1ea4a956f1948eeaa1c8bceafe4d635bbb28f2cdf6b9620fd1b10a1f221b1fa36a27d06695f8a998d380b0b8ae, 16, 0x3864e9cf8650d6c7dd9d6dfb696fb079520234f582a9c9af5546cee14a12a0ea9be3),
  (0, 0xfee2b4fde9d58fe381c06d148d231eba9a4237adef67bf785f5e6ad667e335a6d387fd8d76f21b04d8fab7ab5b18e9a1aa6205df4f11158e7e68d912ecc0eda86f20, 9423, 0x8cb83d556f1ccb59ab45105d96516f595bd13cabd985f541b519b7dd4d8de6523de),
  (0x385801789031691d3336138d23fd191d4845f2f37f50bbc09c941002cb32a5cc5641056c1714fea214cc6aa6a7f5760d1dc0525599140c58768c051f6b59348802, 0x25282163438b95f2811a41c1b7ba5af36e9991b633e87ba70db12aada4828553bfaeccede1855ae13f54db9c516eb8819df6c253eb4840e3dd9083d3b85c04ed5d, 3650, 0x1ac828724192b07c6b2b38f33a706d9c1024f46cf5002cd26367e6e51c258a04f5),
  (0x511fe2daadf3f4cd639fc3ce7c5fbe9cffc8811823e3055338d38eb2006762ffa7397a5cbc2a82aac36eaba12e115af6ce6adb384c80b6d672096edf323cf76, 0x2f0d87f7c97912fc754ffd5467ef47c85b1fa2fd7723b7ee0c7fe07b786085316091ed120e62723acfde2169b6b3ac3593a5560e3035def343e350a682dc041, 0x4f2fff1171b2d94, 0xbdca0d423650d181446f561be97a414f70fcb5ce569ea7252c798313ea55965f),
  (0x8bd5073494f45bbb3382634461abbc1cdc0c403870ce0b378feaeb26285ce9dd8574c563c8ffcaa7349cf2a1af9c122285002a16d13288fa, 0x866fd54817d632105372452079f819a6a6e306b344a5408cb6d67c904bd6c23eb30b0596e6ec7507fd64bd8024a3339c39021446405e0264, 3720, 0x5ea6e750b770acf245f329d2997bb5c9a87d1f777dd1f670d9973dd05)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x77a3dc0fe133ca68945b123617852d697eab3624e91b47f23d265f3ad29377980a344dbb7170f33126a595f75ddbff89844f7ac53e9e05036c5c62374f28c41e7c158bda21b133f643f3c0da3f1e135339aad5ab91b3bc927f3 := Ecpp.seg_prime b3
      [(0x10c834dc059a9de38d9e4354a48af8115c8750a5bd06138cfd68b82e32bc7192b410cf617f6fd810cf3f98a8419959a7e1ca9754fb17d342b031d6d29ba74c818ac84765f0cf526a2096d373bd5eda24021af3df515a5db2878, 0x30b973f64e6d8c2b34ada9245eca1983f48ef3ba7b9efcff79c3a3c693c967a1b5d2bcf7e2dd3a70afc2fd589c97d685754dcc4e376391fa4ba8f0bf181666570c13b2e6c16464e5efc71941d34658ac0c772d95df465dc56d6, 7926, 0xd6bea8c6eab15b3d604640ba0d211b99dc44009676fcedfb877c85b6029e5fabe618f470cd3027358ef4d1d4f3),
  (0x2d0f30164209ba1f55bc19161c6184db43e26987716608688d95037fab980549a998091e8f55b54a4dd9a82a1667b453c5d58eb776757aa763d3aa5a0ff72ce5eb24a53b9bedba9108595e196365cf402d03f747f14c4460, 0x248e4dfb925c118be0563c2358ec9a966c2c9498e2410eddfd953e7cd057a10328a04a4d7abd8d98cc16d7ec5bc6a80bec16d731f54c43fd39156e0880bf6c4ba71faa3ef2e7727a895fc09de6f59794b52a90c5dfe875e9, 0x186bc680eff, 0x1b0a5bdf3cc0a575a21493474c97308d7fe6337645d976fa6b45fe24dcc79faf4ba022d82fbdef7696710b004),
  (0xadb81492c90c3307cb8cb0612da47d713c9c9a8ef21b63d7d9a0e1b9a3a1c100a48b3107931b0480ce4c67ef458322db9d2afeb47cb03cb9f00c34a15b75868a2af40d88c837ee7a70af1fefd7635f8e26f0f, 0xbb5ef2c5f68dc158a6927f054eed983a0367e6b19888f1378363f57356c727de110bfbe745210045d9fc9268470905516e578793200a2d21c76cf03cdc98334f8f87184a6c23dfa5f160512b187716ea4d563, 146, 0x190ba6a3d28c74ae02284ed027ae18b476d024dbb6817e62921731458b2d978a56d8be38ef2f209362ef),
  (0xb5206f9242343eb731b1ebb1ff666715e100b19ace910095cb1d452dfa88b482eaa3132afcff2aea44d946f1dbb818d191eb57d243c28c8e104f00a0587a38001acce07ccf55eb003fa754d2f82633784f8, 0x1747f00312026a7b38ae2255a5c423685b34fe92ddaedab38f3c7e320799939539526284476421e35fd7f49bc4e7307776194fa133928fbc0dffe8468263f3af0b9dbab264508b1226fa13df63046b809af8, 4, 0x1bda6c95b4a262cd0a2ed3a39536c442983b970ae0d7a0a17e71b0082e11828ac23989fad48c37f118b),
  (0xe0e2bc439994464dd9bbb30558a9499784d5630f1a3a66c5eab010c2361e0b01e8ca79d3ed3e3ce3b015e6fe5e478de0064481b74755acfcf756ee141d455b705b592eb338995465489219e804572bcb1ce, 0x10f918336ba1dfa4d848946c1bf1e8b350a8c70e3e04fd02e86e5a6994cc42083d6b2ec286bd99b7b371daa2035947cfc00ffdf22f689e849421ea426d24fce410576ac3c7720f7f6bcd67c10ba5a41159, 0x18b072a6a2d0, 0x1155cc53d9bb0da59d22e607799fc7fe5d5923bc61f15ece7d82ec863dc92f679038d717b7343468f1f),
  (0x3489568f3fe1ea792fbd5b2eeb69ebc9d6e3d0a27d96acb9144aa12e818cecd61fe8c3f321be3316f6d529ba4e81efd6c79df874f7a07e2b32ad2274ecee9d9461b10e48db5cda9bd9626cd9, 0x1e998bc985327144d530beccc0a05b9bcbb21c04b52e478dfc0d82d85b24f5a4fa7d5111e079c28a92a0b7e9ac6b040e010e43fd568d0d1d48b2c90d6251a64ac71400f6c7ecf4117bac04e, 0x881fba8f654, 0x5dda2f8431986d4d32f78d9795aa296a6b06e26fbfc0cf2eb7ba030447044c9f38f6196bcdd7)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x43357edd88ccddef42ea1f5324d8c2f76c878310f86688a5d18948e1264f65ed8392cb83802e28807653fa8051286c9ddf877030151f7fb1eb950e255982e43e6d854bef5ac07635dcaec53ffcf1dc6a576270c7ae585eef4e605eba5d1657e5f1bc1c96f5eeac7adbed2af56c8f7 := Ecpp.seg_prime b2
      [(0x25e70607c626c0299f81ac887d929e400c87776796a2eb962b426fba7f7704c5874995f3e1c61fdf18ab44b67e85879a372fd7f9a5fb41de2ee502725d898218c106cabbf15de24da5ffd76db4900dc378aea6fbf9103cef16215aa73d994161c06237e71ba975d177378f4209a0e, 0x1709c1794dd682278ff39f207b48d7c3d4239ac2a6d7b43fafacf0dc867732ef3d6119ce325cf42741b03f602d5cf4eff0ae9fde6949c686b42c98e86db153f97d7c67e28b0b678dc6b258e78660b51ee25be1fe23f80222754fadf44d0b1f32e1093473758dc8afa5edf026d55cd, 756, 0x625501024101e43e2f67085e44fb63db0c935148e40b108544148811c40add7090ea7af5783d6d9c8f3e235bf7c8211164bceb58fbbc55d),
  (0xde828f0fa70a83851ccdf20fe0b8d8451275ae6810b3e1a574d15834a79695e78c6f77de4d77392cf00f813959e4eaca08d2d98a82e7fed4a08105ec48e717d31f37739f8962a9cfed2810b385191d85697a457c40d8f4cba2ef99541cfaa954ca064da43ab35526ec6ca32d40, 0x8313fc5961bdc283ff54a8ddd6c6407be4f31f9e847115aea713a3ae6d4dccc78c890e288bd4b18d8409da2a94524f502b324aac451a0f83eae0bb5783c93e5aba04e95d376ca2bb5b51416668c62a8a451c37bec84877703a5b621f0667238e7455db71a7f3375cc7bbb6e603, 0x1f80fe0a238c, 0x1c7bfbce5f9aec74551d05c774f995c8c9e2120e69ddf9a1a7a402d6c8d31deb4e61053fb9ea67910ad8c2ee706bf1b23108b40b761573),
  (0xa39c9414f628992f49433630477086326c251792d537faa8bcd7e4ef64c0df1812d8ddcf7e9e60d56b8c78771b4871c76b4cea0602f13d33462631a3140ca5fb8149bbb92857e85d3dd79242d92415f881b58f5f9624a199de50550e6cca83ed4379a6ff018b5c1, 0xb8b274f595a901b1279392d25153609aff6dc677861df0d9e28e4cf8990d6987fe1e6144f36ed4b7fa075f3180097d479d07411f419e9a99d63dc4a47d0cf816c22f75cec6484b00e9916075dcc71afd2ce79a807d1ec3a8504e25709a077fca2ea415bcea8b9c, 707715, 0xa58067c738eb3e03f2ab646822f19acc4f3425d743507ae823adce1db5ef2922ccd304c68ada9b39dee5dc6af3a5f23d8faa3a26),
  (0x394e941f28f283fc1830cc6781e7e21d1ae027600fcf32782cbf17417a3e41a047fc0e5710de513d070fde27b850df81d41f13cd28e1037abce09c8e15437c3841990aa854d5cd3bd05e18a293791d7bc59a1157a69b9496e311b6a439ef33201364296f17, 0x4a27e05db99b254882445705332b84ab5d58c1eda516c7a19113d85e4195caef14e183bb44fa1b88c7f0240cd337178be1562a840cc1edf43c2e5f771266d1777b44c222ad281cbadb2496597069fc1fb8c543cfe7231fc6fac74791a19a0215e59b7b8ea9, 0x27451e2f, 0x296f6952174934e9276fc88415076b896fa25f0fd147c18e104f0257a5aa14c70750d58c87103caaf35633ef3f4ca48043dec6),
  (0xb7723cb9bdcbdea4f52ffdcb49da578a4d966397412d38928d433d4d154efd76818b7937aa04bcd566ecbceb7977e1e18e282bb66b844413bbc5b6b17ec02fd0ddcfd374f7de4a10b2f170450972cce422442675d6d5c342282aaa2b21bc3eb428, 0x4dfb0ed2a26a09cdd0b9512814106db9646e4491da4882dbdea8f5eacf3f30825deb5b33dcaaea66fc19b25c468a736f5b993e431cec49bf3a933e2c7e3241553324bc765d31bae9f3f1855ead5e3a202a87a578143645e09987000296b5963fa06, 0xeee20f57e93ff5d0, 0xac87fe06c5df39ff3914308805f57a76311e02da8461ff86b07a7105193872c6d279d0c772a4901c675a900641f6ab6dfb)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x19bb8abce0c64c2b3dea937da4ab5ddc104234cee7a0a9970525c49a117bbc291b5f9ea2f0076bf8da8f97d316ea65f48f4b10249e883ad70b1d03814d2c62d23b6e30dc31ed2577422115ecfc6f3aca9ba1a43fff49c574a7151b43264f8c4cdee54805f00b9946fe8fb4a14d2c4732309034e1a07e5 := Ecpp.seg_prime b1
      [(0x4d0dde0c3748d0e1ac1ea9e348fcf55b7caaa247aca5ade46bc5f347e9ee68d5066ff980e3a805e38a79c704d2f4401b34812d868ffddee9f00dd12adebde536fb5a5e0d6a5c6e8d92463c54068b254601a22ec9fbc962e41fbd2d34a74c638493fe94ffcf3ca36d0a13a6cfbd2a47381ac92fe29854, 0x16b85b25ebf6700c3575f85881139812950e070b8e0353e40b8484c8e5d06b7640d7a590e4107dbf5968bbbcb15028c054690bfbb9b96bc3a379aa60eb21cf9b4030c16f966b532ff78916a6562f01276ff66cda8cbca8b3375b6930470289fee013fd7e2e0a87d25e05b3102aaa2862898425c1e976b, 0x3156c45b, 0x46f32af59090bb2f6d1ee78911e929ef0506fa675116a15f363dd5f81c7f56a2bc2d6bb0f0b0b3a82bcc4738c236e9429a3732c166867b266ce1f54),
  (0x752802deef417762622d5f657b17ce8df1ab7d9e1cb03d925692b470074ecca58ba340ba4c9ca33aba93868feb7c04f3c584b429f596aaa6f5728742c90124b7ca80614a6ef0e635df1c755d7eb76035acf7d7457f68372a9ee90b993228fde68e043272fb796145b51a0ee7dde16b5b74841, 0x22b30699c65cb26ae161422ac961f0dca3f849f7250ae4ef11f0df04362d8db0f76d217709819decfd4e9ba59a077ee211eea375ab6335dcca9f68687d1f7298c666924b2b3420d1bb515fa9b24041654e1f0b81041cc98d335a15bf157e76ebf4687605f7aa8207042de96477c9b495510cb, 124, 0xdc62c0018be83a3c0181c5e878a573d294b59796364b660d60e13bd9c341d35d8be8c601575b32cd2ef0b3b3eaf4f510af2fccd9e30c9be9a91),
  (0xfe0dcae4ab191f17ded5293bc97d811c307c06fd03c4062aa06f4aa16556575dd4ba280ffc2707145be7feecb5a8864629edf73d34263535bae9d203fd2d63bb535976b992ff6e1d41d9cf9e66ba83e61b857ef293da6f19663a7dd6496f1524522b990c0960bb1cd78a96d4ee9f5a8a1d9, 0xf770319aef2daabbe7a40c96f337e6ca6903da5a59315edf1b6d0fbef80e825070ca8e8a687cabe0f5737db64cb6496b2844594d42139847d15fdeec485d0973420ae3f5b3dfb399735b16f10693cc95e6ac1889ac8e9f0f0c114e4aec19e7d17f41b6c3b208c6f62b93ab31ebbc3808f47, 22516, 0x877171a54f5ef46a8ead328510651d230358bc6dd6bf1d8c853e92a4c355aa347da30af1fa90abbb6d9f6c2b53ba9f59564a13a553c31697d7),
  (0x22b27e673c1a864bb59fa2fcdee30d64c0ec0e2530c41eee2b52cde64ddf4ecf6172456a31c582c653261b43a10d197978868a369b89edd7f331ad0815292cf8cfd510260203e60f88094abb2b9d2760a1b96051321284c869e8001a06ad10af225a57788afcf1ff3ea0455ebaa9ba09, 0x280d62edb918ea4a38434c6a46d87da4df4be53335ec89cd59ee0c675401918b1c10035bb11a2aa3736654e9988b98dc787774b9b07727f121d83e79c0b8728b525bae9f12bbed7ea1024f6b97f77315fe487ea0d598413c41eaa320993ab8ae04d1391d19eefb616f60f55d2d31d45a, 3056, 0x1ba4b38b009b508a845a4e2c05282cda31fef138ddc26136ad104479dcef62849c5664273e1aa042ffb3bdbcc58a50dd59b47d08bf9bc0727)] _ (by decide +kernel)
    exact row_ok 187 139 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0xe4fffcacb8385cd758de657d982401c10472b78ad44a9255 := Ecpp.chain_prime
      [(0x60547e65ade84f18270c4b3465e197039592c967ab5974f9, 0x3b655e7f2bf6ad5949632fdc5e69b852a36c2f6c74c2feac, 0xc92d4650a982, 0x169675cdc4d66841a9c71284d),
  (0x994deef690b6a838585ce42b1e1c1228248b, 0x109dec7b4af7c66874dd62ecbbc5f8f6b7eff, 0x3162cf17893671a, 0x5d912f1049fa7bb5921),
  (0x54a342967882726bbbe65c, 0x3144e152f4ff011505dab5, 0x115d1a, 0x1788be0a9dcd),
  (0, 0xa18d956e024083d0, 0x2ca98d3, 0x8c5499998),
  (0x12b137a79f9, 0x14053274358, 135910, 0x58a5df),
  (0xa59305, 0x8db9ca, 1230, 5319),
  (3596, 9409, 53, 114)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x34a53fab3acb39e3be02d80678fe218e5350da974774a517dc6285d00a9480a09082b316a7679c27b4e4dce52164806202922a5c34e1a07e5 := Ecpp.seg_prime b1
      [(0x179081cd1cb58eec7b37eb92077de5fcbf37a0230ca035f33d819e3e497153725d7e6efc952badc20d3733b909d96b78a42a9d108cbdbe0ed, 0x94003a5b39e6cf1119aa7b1769bd7df14533ffbddf521c4a7f81e5ce3eaa79837383c7cbacadf84481ce61dc9d2138c35f69292bd0aa8bfe, 0x18436ee357, 0x6ae6706e2587057a902ce686768f6ee2756e7ed4432be55d850eeeb58),
  (0x9a5e755ee21c30ba6fa836decf7bfc5626858ec0e6b5d2f1bdcde13cc7b9f584c400df910259ec475b1c1331bbfe83006923537, 0x188b44207ba50f643ab92e60133f5308a6fb0ce8e7dfb317951a2e508ce0d2065809fab2cf34efff7331be1d7ae0e9b0600139ea, 932446, 0x1bc8b61b4a85a6e0c0291a66bc2996ea9ef56d53229fa98af1423),
  (0x5ef6e7a278b3db309eb52e6ce0df6b31a6584ac4158caabcbe7d495cb28aee6a18f704ec252021415cbc2a8b5be2a623e5, 0x147f26a5a594ed43f941a0c9821708e29db3661a052d8c74c5525bfc364fccd3b74fdc50f536d611e0a0419f6b64960bbf4, 36, 0x6b6de283a11eb1a62cd637d521c39e57cbea64b1f6656c0af3),
  (0, 0x4bc3781ba362bd85998c79381446338d2e2046020fa117017977f729189b157fd557867cdcdb1ec5426ce21a2addd5c11, 599151, 0x12fc1e96c4e9c470a510652c96b6a7c3efc626666355c1c478),
  (0, 0xe738728809cc98a4fb33021b10d49cd65155678a0a56bbe2f7eebf13576c61a63d69e3c623c3922c598f4e83571, 0x173e0202e30, 0x4fdc2568c9de81a5c6808910142967e7d246658cd8f0533),
  (0x143fee8a50cb9921fdf3fbe7016fc93906a930f2d211aef8cee2473b994a6928084f3b9092e5d381cbd, 0x9cad3678db9a823161683fbf6602c10594ddf4f0c109c473ee0bc69d1fdfb1150afe667cfd98344f86, 0x309adf52936f, 0x6334eb8b823cb9c7850760a51f23e7c6449280289e),
  (0, 0x6d8b3f7d2662548f09962fa9c137a68fd6ac98050b18a72c956f51b18cb8916bf81643d, 501571, 0xd3403a39cffc70affce83e0381cdacbabac4),
  (0xb75f438489bd94e325219e277afb8ccaab24c906e598fb5450338ae9d712d43b47, 0x638ecf8515356c2fb445b5a2eb26dc00cde059816ce26ab6f1ec68783f0e062aad, 759464, 0x3d41950e818fe55fb84eb19331eafe4e53),
  (0x8a00a57512dfc42f1a7e373e12ce4314adc6f1f16da92c50a381a929dfe45, 0x85467aa5eda5da98127d8540095b09c45d281776f1dedc63dff135aee5705, 0x3240bc, 0x11d16d913e5c35561b2eae2ee9fd8f1d),
  (0x22ef3639a2f7ae38bdd85261fc2943c1347c442bc80acae20651d692, 0x1fc4acddd106256878ab03f5c555e29f6a66b340cfce0d0e3aaf7a70, 0x139af0, 0xbe1dd01160c330d06bd743ea8ee3),
  (0, 0x6a4f2b3d0e4afea5dbc0c2bd1e75454d1c85266e9950fbbed9, 1477, 0x385fc11296e484f82bc912040e)] _ (by decide +kernel)
    exact row_ok 38 139 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x139bd3b6f3fe0a2ebe8d6374c6ba107a731896eeb3e6ea014a8b := Ecpp.chain_prime
      [(0x77af911c07ff98333e3336e8ffc56301857a4c4ea41d66048dd, 0xcd4b747bd1d015752ffefd5742157570e095cf9449b1c3fb744, 0x57035f17304, 0x186a8984b789d20fe01e33ff659),
  (0x1ddb87b3d392436f4151ce766396f7860e4cb0c8e, 0x36e099a83fc7f55dcfa08e9bbfc5cd93adc4e8ee9, 0x18952788d00, 0x7ce510bb77806080a587),
  (0x17dd56786d7c0ae501927b67bb8a14, 0x77c448c3acd536f1c2b5596562f141, 0x1239d2, 0x70f340a20b9b7bcb),
  (0, 0xcabdc845904b83be42819129f, 0xb658ee95, 0x98b5a28b3a040),
  (0, 0x26ac00d0c79ab6ac1a, 0x327427a4, 0x16b7ac4b55),
  (0x3edb79a38b, 0xd22cd39c97, 240799, 0x2aaca0),
  (0x32bb86, 0x115b7f, 404, 5045),
  (5183, 6426, 44, 403)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xb5db26d6d4d2b155ea0023f24ee1ec0375d541ca1b1ad95dc0208c5832c8f50e25841d7527ef2e737ee52a5e3eea254a43b24b4dc8dfb6003329325 := Ecpp.seg_prime b2
      [(0, 0x795159ded311417e377016d96b980d102d6262150a8996f7decf9bead8cfafaa1c3f6f01bde3f646f29737823dfeeb5e8c258787cb2da599d1f1d61, 125328, 0xb25e4bdabf0038ebb514d646d2714e36db1716bc9b3e1f2d53a30f8dce4b),
  (0x46bc870d615df673efbd2e35bb3bb87a2e142a6d48f22efe0b1d65ed95984042be81c09dae90d6457ac0a79ac0ed7f94311b866f06a5d76bb9a, 0x4878d4d6f44c9d141a3d6d01972ac24fd398ce34f3a47362b2fd3196842f7e0c2e0a12f2502ab2e6c524877c7635258e707297937657e1233c6, 0x3f8441, 0xca84417de1304d6edcb08e44dbd350aea69bf98030507e5d1ca2dbaa22),
  (0xc9dba8109747612954e1c650735a80d83da260669fb9b7242d97024341f7e734f7a9de8b5f14b1444994607bab0ab88d1a1b715071622, 0x5383b8e68a520b236854b1bc8ceaff0ea03c5cc231bb92c6bf66df3c41d785f0d08e42c9854ad40a0c820ae3adeae06208babaaefb013, 441748, 0xa178a7fb2d9d029a4c25d0bbc4c4bd1274eab83fab511cda991ccd3),
  (0x1e67741aa8796b9fdc459fe6aa5687b4f2768cbcdf6770745deb963000fd962c431db2fe7e6d3e7f694778dae469e465ff8f024e2, 0x37d1d9ad525728dea043312e67b5a89df1b9e9da2c1658c38a2c894fc5082fd3ad20699a3f6cff5769ef941ee8e89dad9991c774, 0x23dd22490d5c3728, 0x42480f67216a16a096e75d64074f1ec13b7eab8db16f3facf603),
  (0x1d5cfb811d81852a51d64e9551883ec078123cecd166b5a32b5a483820741c8db1c2889f30545f713677cff0b, 0x10d3691339f31ff01014834f57a32fb9d7e2119783dcd9b00a99cb9a916020fb588cd95315f1a5fb9007f75591, 0xdfd6a4, 0x16dcd87d3b9579529623ca6bdc99885435d344aa20741f),
  (0xa85a1d5fdc023e4db60d6e941fed5fee1d21af352643567bde91a890eaee1d659b137a1e0d75b7d49e2, 0x782ed37ba40d123ec8026d7386b74351de782c75caa0f9a4dba87916e2e09651069fc07f6c091e897e4, 0x276049480, 0x8f0da03ae4d649aa957f720695d8c4bf952f0f73bf),
  (0, 0xa9473bbde030d5882a5baa44324a34bfc0ad6094e040abcca8d55f4afaae7b0a1340143a3d8, 564471, 0xc03092b48bb1d66a8937508221e2017a2b51d2),
  (0, 0x4de655d63dd930f2be8f79373014fbfd5992443b65a08b0b49665c7bdcf7386c8de6a4, 0x163183, 0x5e3de6e3cb1cdccda533bb1a7d963de17250),
  (0x3e148325af79c35aea8c3895de706567fe7409826f44cd86a7ca71cfcf4feff85, 0xcbaf6b6348a3e437c2bde23959cb18f06635cf00904b8e2034b49d62dcef7c90f, 0x49565be, 0xcd8230c29425436ccc36fa3f69829bd43),
  (0x1483dc8c7ea572a12eea7b2f4e019b80c6d625dbf2fff00a6cdb6cb71a2, 0xd4ca34b08af9e01967a45114f1f13fd90a99b3d18e04fc5983943df56c, 0x2cf814d2, 0x934494e7b2f757972d5e2c5c8b2f3)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1202c0fea6ebea322fb0a9fd5c5578dbe1d22f15c172118d22bc61e5451515a1ebd51bf2d7c326cf1b7becf69f8cb3ea87152daee64d0183e530abf125ba1195d78c81dd63faf2d1086822779 := Ecpp.seg_prime b1
      [(0x9f07f821c47e8ac5bcf6f2a421759c0d762512f7b952703a65a3d74eb54a21331e373b505cb090fc3d92467c7bb3edacfb8d0a69ee9abab69285ba04965ce1875a5c06c9843c01c1883c38da, 0xbcf0aacb517888097ce3a2df2c6cdebafc0ece9600ad4767c87eeb6fc0455d41cd17feb7295b74b8d44d03d3961ddbb9978f3da7f6fbc040072742b9a59ee45c9846818d0acda9f97fba9a0d, 106, 0x1ede12b2993cf197ae799af281e04209b4fb920e24729f0b5079eb5aa7d352eea784f82690499),
  (0x23437c971399af1c9cd0524ad5385ce61d71a8c3fd462d6b13c7af680f51f9fbeebd79e9d8cd2f71d54dcc5ce1ffa7a0f1a0fb25812f8a2a0ba2ce2b25c4b2e5cf2f1738f516be9f2408858, 0x17eb0631441fe0e17a7ac849d14480fb7628b7896bfca01f31c94ed57e56dcc8dac3fa12bb41e165b5a5dfd3d6ae00f17f656048ad493b88fe3ff76b795fde9f90d49a5f15dbf296ecd644d, 4032, 0xfb707aa8c1f02434bb4d9c8633f0028d4db02ea94a60b4097fc6aa2a5a5769fdfa0e424433b),
  (0x26096893321b358c8db06e7fe08860114835c11b398c21c654aa8a3f81745bc8f1e34959779686f65f83525773986554b1e7c54ac12953a208a2bd9710c8baadd39001e536ad60f654af, 0xe142ce1764bdb311f112486eaba6f3091906ac9e97f37a69befc0be077ef38699c765ff344bc7dbf72533ca392c3f160a98b4ef1c7d411209d43a155384aab4f1060eba27d5064c6250, 0x12d7c379a84, 0x444ae6f5b8b29956329e28ea44cfebdb3dcb8f89f6088a28f7cc46c3cca1b3b55d4a41c66d),
  (0, 0x22c18d5faea788bd5b33d8cffea5fa215823d437249f30a9e5296ce2fa698d595fa6c52b34c102f66e99f3c2b7cddefdfce85d654319c27dd7d127da03f11b2e71c1b7f631, 0x4e774c63, 0xa3f4096265adc995a390f21864aae43d0af57572bf64b20bac4193a00075fdd3f5f74),
  (0xc2c1b569445642657d4e05cc9fa09736f70db6c7bb48e5f1c75e058211e4ef80006560b9fdaaafca99bf8bc5e06ff841eb6c407ab5aaf63faa9be157fdaab5d8a, 0x6ccd7111d0aced76cb4643ce2189819467fffcc430921a9c8164b610b206eec986568fe0a4e3916bb5cd45f67c3830803a44a4bc14ce77a00fae392e2ee5f0dd26, 7200, 0x347e3c2b57c2fd212a6466b5b5f93c68c53d30b2cd845e2280286872d7278ffa97),
  (0x40ef42d888c8791320da5576e41a2772a3e7d3fd083524aea9d17be57d5ea2bfaca0070f08fda1efd03ef566cf5d2831d04cc79d775d0290749d778d9656a84, 0x421417b136de429e191659e1576a6fb56d805171bf9b9b98f1ac1159b4e88d4057baa760cfaf8a432bced21aa4e542d589cb214ab162c416cb242b3a2c8d7a2, 37726, 0x807a262686e4119d75c9be83eae43cc95ff9507912ee7ee10e0b03e075845999),
  (0x49154613e5edad3dc1c09c45ac7ad154c3f725adbbbb172815c619d35deda81f6ad8c0d8c67da1f8f03a94d8700fd25aa30047133997622be06ea841f70, 0x7052dcc49825bf3ad6ddbcbd4814cc28989f6412e6dc0c0165d08283aee7f317f4c640f79e873a6bb3d798156438ca6508ccb20fefdac65bb82fe4072e1, 43597, 0xc1a666447377216f96c4dea5666a0969c22025c828ad63b767801789b0dec0)] _ (by decide +kernel)
    exact row_ok 85 140 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x9d2d86e3531e1423195d39452641bfbc83 := Ecpp.chain_prime
      [(0, 0x297438568c39b57203aa2cef41f6e19bb6, 0x196b2b8d, 0x3758edc76b9e92157a),
  (0, 0x3d0fa356527e7e04fef1911ef1b, 0x271b51, 0x5eaa51e0714200),
  (0, 0x15849583a638d5c3a2133, 0x1176485d72f, 0x11fc471e1dea),
  (0x207d6cd914dd, 0x6d9a9f90ef2, 0x1919c2, 0xe9c3bd),
  (0xfb82a8, 0x61d086, 1137, 11174),
  (9653, 13723, 68, 269)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x2a1dcc88fbd5c7e964cf133860cb4e1270192c19a2822407edb9be866554008722fd849ace2926e995e10b932fd1139ad5958e8086822779 := Ecpp.seg_prime b1
      [(0x102c3bf04f9385eb8d2892ad2a649757e01d4b1dab56452b32fc01b2310c96c173f54eb5b36fd288a30b9b9da571a6ec75c4f755c43b199e, 0x1e80698be25a9081a2826be758786147582fe04d35197e448d0e2ce3b73e97a3676c85097df445346f4ef661fba4884fe6d80f4503ba8e77, 0x1386cbd0ac8733700, 0x1b515f6af2357efc012f4a2b94be06ed6b6c0b8242e4ebb2130129387),
  (0, 0x228011d9be79ec307b7ce0ae59b1e0c5a095e9caa8b3ec8451710bb396b81f264d3b7a04040ce4e1e077183354bb9e30, 64579, 0x459dcd9b4d92d369f0c50895f9a8025e61b29516a1a4e248),
  (0, 0x9bd468b4d86538826d258e48de899169ae21384f76dc1b81f9410865c43d5b513b5354b8f3fc8de633911970817, 0x1115ec896dee1c, 0x198a46056afe6b1566635ecda1d0a44c48106cc97cf1aa5),
  (0, 0x3eb5424deadfd5d545b676de0cb66f880d777dda064372c69bbbba2847caa40c7d01e15a5a68f6, 0x1fb28f, 0x33bfca05fb822ca54f08423c141ae3f89856f10e),
  (0xa00d95c8d6be952632169b6ec5d30331b6748fc7a6e6cf8880a93aecb09b141a6ba2d476e, 0x64a239ad971f2083440d70a5434a9e70eccb46ee4608a073f695e73cb5471e1d53af18bfe, 0x3f19610, 0xdb910e563f2adbd69d5b3e76072c6e14c41ff),
  (0, 0x1d3cfbdaef7b0fb34aa0d0abd7ecdca69532e2a42128ac5b2e386f7b9cbcd90a824, 243, 0x606973e92ccf1da2c91f7ff07637dbf8f0),
  (0, 0x217807761623ac06a52d2b8bd87a53ff04900175b4241c63690b9939145f6c303, 4, 0x8167e3beb1c930c0260cc0efbe2016b99),
  (0, 0x37130ba68a7ce01c13bc068b3d90ec6e3a39a5c550075eebd8798e51ff9f95ef, 532, 0x228411825999944253d65b74392e0223d),
  (0x520ed59f58bb8d0c686807251124b12c3d49d9843635d820fbf3bac510681c, 0x6fcb1b41037e4dbba4b50541650ec963c68be55a6455c306f0e2df8298b42b, 0x1b3313bed5a, 0xba85ddf106ad7b7d5a55ba0054e0cb9),
  (0, 0x407f0aaf47bbaf88cef321fe9fa67b94f1ab25a28f776aa0643d, 160869, 0x1ed7bc01bad6c8a1d7768ee9312),
  (0, 0xbde2927da80a398d9d798e4d35dc56c2b78cf48102a77c8, 129, 0x19f4a426b954d5c9769d2bdc6),
  (0x87fcbdc019db7f1ad542370d7ef190541642e041714be, 0x396ff363c712551baf25236883b0edf0e99bb29a1e5014, 4, 0x2fedc9efa0559594c2ecc58f),
  (0, 0xb1c22e681b4d9b1dfb7a5a6442ce33a55271db51b2f96, 0x1a5f86917791, 0x14b020b8be1c0f5db3317f42)] _ (by decide +kernel)
    exact row_ok 36 140 b0 (by decide +kernel)
  · have b7 : Nat.Prime 0x154633fbd214a2c14dd3e435c04305c845060fc96078f5bbe73 := Ecpp.chain_prime
      [(0x881f896da184455d363ad2705d1a10d5554c3921059afa7cd7, 0x432e88b249039a93ea59dd3f683ab4b439c13a313d3b7e8a2a, 92, 0x2ee33927b30d03402be851efb9),
  (0x3b28221f919cda502dba97d18d277b2bf5d1a879a14a26211, 0xc3fd03202e452dd26b5e9db1b925e6ea50844018fa167680, 0xe3041f97eb8da, 0x3a2634058910231e406098d85),
  (0x2b6bd720996fef62cf385a0f382114308087, 0x3da64d60e8986a774af23f9c8f238961e340, 0x207d7ee4a975339, 0x1e8b21bdc444f48fd18),
  (0, 0x165b07c0f82daa1009ff27, 0xb6c43e994, 0x1ad81228432f),
  (0x1322466bd57d3, 0x897c82cc4f9d, 0xbb88cf, 0x3840bc0),
  (0x13f9855, 0x24699f6, 3230, 19865),
  (11410, 17435, 66, 763)] _ (by decide +kernel)
    have b6 : Nat.Prime 0x26dc7671d59b2cf063b5440a1ec6e4d01f94c0ef10db14af9fc9e1fd3cb0129d5b5ef64da861691971975ec727375a57cbf := Ecpp.seg_prime b7
      [(0x25a893f6bc34af7896f8a320f797f5a0c418b8007b17ec6dfcc92421657e44e5549db5897e6621a25db596a39f5fd33a64f, 0x254ae943e3aa35dceb4e0f27d162b8ebf9f307ddd9ae536f73cd208811d2ad06ae9cef8538ec94f12b18d5b933f38e7dd49, 1996, 0xf3e075fc70d17bb117d79e195e2e2a3a70ad0f6f954d8af75),
  (0x4b1d8a8fd1c167ff895ebaad577dac6607d7d001f477229f4b2754935f373a5c7238abb1100cf703a1ef1c000b689047, 0x47ecb75ae24f8e4cab3ceb3766a1388bdee0e3bccac0c8fb6bd9717170c2912b2e5ca2bc4d012d725c8ff2ab7b654c6d, 0x547700, 0x27d60af3ca542df88bfaa20cb6185ea5266db36ad63311001),
  (0x8eec48075d7825e8ff7167a5776da74c92e43d2ed03db0bf21b804f5e4a8820927150cd2d98308e84083be925b, 0x861288d444ed5bc7c3ffe37c1f34762ba38c031a0e2f3e50b91f0c37969c9d4b68ef96dd526b30f540ef5824b2, 1067, 0xdaa1f995afbe643b0fbbcb331c7ad9c4df8ddf3ce428a),
  (0x2cb1dcc6fe7540a5a9819664b1bdf87035ca4378d358b575f39786db712e7e2ccef54db92690072d5f707274, 0x11f2c9fd85fb2d54baf9c48e345023155022b57c768f3bfeb81b91a2562696e265af154c4be92049c3d500bc, 3016, 0x1e15e077ed450a856fb27e4e8a9fcedda6ba8c9b823bf),
  (0x19a907b289ac08c283e06b98199908dcf6ae5d7c27c65c265ff54bf24bf894ba037b614ebf813946f9b21, 0x3d97d7b531c4b72862e3b9130af344621cbad7bb16728423aee527136b9fb346fb45bccf7252d5dcb1139, 1990, 0x64f9fe181583f1da58066b2f18b6da6499a990d0723),
  (0x640cbe86a81bafe1831cf995690afbf77ed718e43efcd8ab5b056100dd07d42f6fedf80823fd9cfb78, 0x95603b5723d2a3f2a56d3532812f0c233f55d944e2bcfba075a37ae80972bcd1455d6e29f1925a521b, 0xa87d54b8c, 0x377977e153a1ff0d015568139ff48bb8cf163eb2db),
  (0x525074353e7055d460326cb975ba4f5f36341c1c2e0cd61167c09735565f49852fbe10133, 0x8b11cf319be2d8ab808afef8eef4b9105c2937b23d17db88a188ad786d18c89aab6c29fcf, 0x923774, 0x5b3b58ea89901c3ba57f344e43b485fc85bf1),
  (0x88d00cb390ca8aa60911cc9311045f02e897a287398398120fd6ff5ade1668bed00, 0xe3f15728acff178db722ba228914ff77dc2223ef8b8489c22302632f8ff6d01183e, 4, 0x10f3093717e65b972cbfcc3e5ed6c3871d5),
  (0x240c8bb21c92ab9b687d79e9bb6c5e1c396637a7650bf01972022f931afde9c96d4, 0x319d78c44033cd1aeb04048be3315e8b7765fa79e228f69b2f06f94d8a955d014f3, 21823, 0x5b7f541518ca4442c0b4756b0aa43d7c94),
  (0, 0xfcefbe5d2aa318cc07e0014b7436c252e1c2214e382593b5623b4ad7014303d, 3, 0xbcd13a6e1691abff405254e61ae4c468),
  (0, 0x1c68fa380c0df1e59adcc17b96d8eec4a85fcc8c53d5f6308ec2e9b84ac456e, 0x16590c19, 0xc97fbe6fe1c9d1d659362304cc8a8ba2),
  (0, 0x49f4bba2bdc47b4677fbbc8ca71e8a2a2b086ec8e3a6dfd2b8f39c43, 0x3a1ba1, 0x2bb185532b715d0f343c1fbe131e2)] _ (by decide +kernel)
    have b5 : Nat.Prime 0xc858ce973a00f53bc0bc8e64fd496b4bb862ad5061cac0282f75ca0372ab097297dab747212b1789396a4ef952b33b566c7d561efe6c5ec89d16aa299e6a8f := Ecpp.seg_prime b6
      [(0x6c111f71891e9059725c4d7eb703e87ce1f3de0faa60375fe95da9560b1277cb605e9c0fc0c649766f654b9b009d767754d832476f74964b76f07b61d45c66, 0x3ef496db06d7731d8c2d13ccae89705e2e62cc632450f9b76f341f23c4268b486c7fd23c78e099e9f6ca8ba6ef99ecdc193dc75ca5dee465528f873899a0f0, 641, 0x3c0d2088a00171a4881fac4cf864b9823e07560ac8007267b703eaf941bebd64),
  (0x1b75529c638add32bfeac863fc8d0b6708b72ac2421ffbeeb24a41e8f4cd5328de6378a69ad866e54b50cb1c206e473bd408e26f6063a1449b89d6c49770, 0x4512824bef84da0a36b4dda23bb2dbb4dd63fbca4f234c8b010ac407939d4fdc08ca69a96f8210d933b9d7e3bfa0575af8a444fb4b0dba8a9acddd92744d, 84, 0x188c3b123afb8f36b95a8aba7cc29e9e903f076f4c8e14806fa17a4d6458d99),
  (0x4b60586f99d2d87f5fdd50537ede0a568135db40a26379f3e3d2f79bdaa5e8eb18b026cf04c12d7c74974d485a1c9b1437a39dd6903c927998bb935f0a, 0x4bae35c33391619bfcab423f5d1ee6eb7a7b230e77f9e5411a8d2da0694c54b4ba5d35847bbd4eb946d9123104b9f8fcae5c60fb14a7758e6cdd460430, 5219, 0x26f6d74b3e5fe12a3c91a22dcab6130e017b57a11c253ac3e9fc0ef7b26a68),
  (0x44fdf2b6362019ce966113e05289fd670456d58c1d8371429e6950386d0774a389bd0287db79d2d031cc5e7ad401843ad14115234325d887255a4df, 0x7b1637a330c90b39960e134c3ae7fe4e04b73559e8d913ebeb378cf73c7a61f311b58fbb7dafbc1d5d1551858991a8f255f09d2b2b186eae507aaaa, 32, 0x58b1798214d17d24980c6d276543210e15b1fc2a3fbea70afdb989c23c8b),
  (0x5c07fe32bd44398c22f3b99f9f7566e4db889cf64bd934ee3fe5a0166b9008203d3296c7cd42d5f71dd094042ba185aa1d91ee93f94cd699264b5d, 0x6d88d6b9f799f74d9bd8979a62378c79eb409ab9c7ce9b8279d9964b314bf016cf37799a6aa18e5da58af9b309e24c42b8571cc8c8a3a79b3a1e4, 2, 0xc99096bb943c47b69bb140ad83565a355d4a57472a9fc2ab015c83739f9),
  (0x26569316dad13ba9ac6f4fdad3024240aff1131aa7400ab3f7e44e1ec97f55044f10632c1b0b704228ffd944f98e6de32c16140a4230dee24e1d71, 0x17b9afcd28aa317cb1fc7e190d7a70f533c37f799391b41c35a5c8b60ad34f017b01d8b5100352de93f9640735a919529510d8799821576554ffc3, 0x303da0a5b3c9a4, 0xa5898dfcb7a10ec6426bd3ac9ab2c5a9a5e2a3e056a8517924ea537b093),
  (0x6c3753899e9ae59e1cfb4d8fb5aed6c91c3ff6028b010bedce3f5123f630f3c55770e0fa985e075fe8262143bdf6a7525dda886, 0xfd868b5715c203205b078d86638bbdade2f9a401a89193b48f06412b4ee1320332e19a1e2779500e70f6da2bd79df1f461194415, 23462, 0x3e59ef07d34b9265037c18053ad34920fcbd3e01eefb87fd1313b),
  (0x286e520cbe701b77859d08bd8d93c2644b637fe944f523e1e3d93515f8cf3ddcf3d8d9a2c825322923c9c1cb99f8063191f6f, 0x17b41147e65ccc95fc7702531dcd28f8e6b4908ef95b3e62b19412206df2d7601c155266cd979525e6244a363c81071bae00b, 292, 0xec6efee271329f8d01398817a61dbed455939a59bbd9e0af49)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x4c269978d3d606723fd295553060b28f3ff4f185c61bb106b0a2505eeea2e8e7eaeb7a9b9d61f5d755e7cb718348f52bc15db948e0b1c6edaf4e09c0c4d53529e5b158c558a9e65122ade43a823139baa0f2af2c130b53786bb := Ecpp.seg_prime b5
      [(0, 0x8a85e902a83375ac8be2edc089e38561761a54ce439395fb4dda49ad850ddf3bb4218823005e84b2dbde65d553f6f8ba7b0ce8b884367bdacf89364e29eadcd4da311845112b2c026011917939b44d1d333ca74d5e15a9aeb7, 0x3a0e77fe77dbf, 0x8637d105df0453861d69b74dd2f1767ce2b0a9fa7df2036783f259ebdc2f07ca3c3b99f9652c5183ed39d4c996),
  (0x8feb7ec1696032fe7991cbbce1202ab2674e3ea34a4a8299cc71714795af0b4477868a431491e5e3cc7abf55d1f8162412b28a86f6dd88eaf3fc421826ab0d41e774ee09fcce4009bba9c29d28e33069e1f4f4, 0x1200a54f26c0eda5a5996215662d74fb2f78930aac73505941e5a5ceb2c5a6e7b204bc3f3d904b775c014e17f1d7c57feee8dd6b9b8a162041f39c5bf77691cc2d3d8037a6a9bc6092956e2cfe65d23400d7e69, 0x1cefb40ed17f, 0x43ec60e951e0f25b5d56fafa8d407d8313285c182d6a2124a5bd94f4f15e6bfbc499d83e15609b0531de),
  (0x34f4cf6f39d679afeb3835e0ff48e1e7541eaa3038daa7ff98065a0afd95b1223721ef939756a929360d70d8af8d1639a8c855177ad85cee4462c1ddc3ca24d2ca4f0b72c6aabddf7caafafde40, 0x9e288284c17294ecd799b449cc9d60e2434d92e404b38191aadc9d904adc0de91ebb3a0d1e093e1b16ccad35e7626aa2657b6c614d2818c12e6150aab05d1c8f4592b2d84bbe398e7e824ab06c, 0xf5b0cf52, 0xea920a658c940a606c69dd39447cd2d2a2c0e352c23c14335692a43321446a935a66ad91a1774b),
  (0x8a4b158f39b80210e5eda8cb077085efc7e602af10b28bac4aeeddbac701b81827d7e6d8aa214e3b963c63ca507b66813b15d5f80579cec680afea82827857e64bc144e187711fb46d0, 0x903e14e808158ca991229f056a75ec17ede7bbbad5e911ed9bc666e99126f80aa3897fdeed79d76078c3b9204b088cff8ec7ddedaa66f4966c7fd159d182418b8b11695ac84195238c7, 10775, 0x84f24d9cf0ceebc554355366ea16fa48aa36e78e0b6cb4a2d623e3d4ef11cf237176c268d6),
  (0x430ad90625e94a6720d803a9095a47b43e963a2888ac9f4c7d243508e8c9972409160b54ea7142b84a23200b8510ba665fbc06cf343308d7fb8ce81872af28d44799a0445c5b08ea, 0xe60208b354f7a084a94ee49b7fa4c29692fa2a89c133b2d5a8d573ddc6769b454d6144e638004286992e020cd64090e55c41b0494100dd488edc8df535db349075edd23985f7b7e, 0xbcf2b2, 0x14ef4268f762443d8c0fbcbb9d9596efa48121748a4888b42103e6c68daeda550bfaa486f),
  (0, 0x336387dc6357477c05012e465e95edb307b882b16341ec2b827b3c2afeee31ca23c1637886d5674eaf216a9ffeea0e4ba951d6e32ce9cc426286a2eeaff744222a91f0808e, 0x7f51516dfa69, 0x33dfaf44d265b9a652a86af6b6dcfd4d8e367b0533a004e059c5563bb369e04e1ef2c2)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x8349acc1cf94417ad948415e513c77c279b60f7c278d0b7a10cb2bdd2bd87c6d44fb8200e6886754bbc5d0a8f2eff87ba6064c60a2a58d523a7598c6e7dcc8e1e50444a7f44a369e05b4ccb77eabe0bb4d67eb26da6b7e998a2771957074e1246d829 := Ecpp.seg_prime b4
      [(0x30d4e120095dd9d0c02fcd584ef46bc60f46b06e3b58404c381562d4d58c5de82796ef28b5ec33e2133278fa6778fb9588795f0759b029c23b6e6f9bff5829c82f2d5106910f841d3b3ebfa3b0ee9ad028bb8b3731639ab19fba12a3984dc0d9ac20c, 0x719a9e5f190c9b2a2da5b5cdfbaaee1912cd37b9c47eaf5c716c445e9176bc6f3e6f6f3f5f4eae3cc1b29290222115710ee6c24703ceda544a73f7ace2cd2ac25139c8158732f6b8d70c34bc2e0ce46c7f7c829db767a042aeba69cf03fb9cf242159, 0x3779c34a, 0x7dda1a81fcd4999152d3bec2059cab328a839a0d35e925a666c3f13fa7b340dec8d5727a3a980e027d23d559b6190729b41),
  (0xc8fad93159c47cde1f694f3b51686f978d5fc260f900a7b758f8ebb5091f1258314d7083ce8861d1cae7edab9b635964545796505325579b030e2db03affae4ac30b0b2fe90b2e77aead0113a2374315bc56926492cfcc34e7c58c09c7cc4, 0x23bc17aaf7b9697b5a1c5cd6b3273874af81f5cdef0e6837232c3dab063a276838da06d4caad3244b4597f16297a0e5a94578043edab586109269f55502d228f08de929040ebd8395fe8bb72e7c2c2c300eadd96457d62edd1e3fc05d3852f, 197690, 0x3c86af8f6e925b5ecd389f0f86e0f4a24491e9ea3630a498f6c54e176c9a1da8cb619733d1853a083fbad605b160689),
  (0, 0x377b896e99bf513e65ef9509367aa1155bd4ab8c88d74b66099b14ead2c16d7ce0fa0182b2bfef60ff219aa5149b01feefca248ae2c91c0e58a6806f2dbd20adbab054c841b27b684953b7dc9fd861b0c731cabbbab518e8460a3925d, 40521, 0x445569b61d0e7d40b1e8922171172b3640ad6765dc80a1edf5905a12cf3923bfa43a33a0462190989c00edb464628),
  (0, 0xe9738133d695c01a166ca5282ee0e81dd56894a5cfe71910d64c40cf65c7238bf07703d7d26ce1fe9383aa0b530add40902242587c76249f7db8db52c59f6fec175bc5aa7ad8407e6a5274e41dadad72d6fa3d129e38af165aabe, 52, 0x1145a1b233c661721a91d795c4ba38d6bfe96bef6ffb1d01aa863e53defa7d47bb8b4c9b7a4c66c375e66a5cea83),
  (0, 0x61d9bf008395bcc752cb6799fb5145492e4d2166b541dfe3c82b5ab86cead66aae946bf54f6ecb4169807acd90a22c8e13385a7f0e1000ac15def9cf61cbbc874e087ceeef054ddab3c9d5a10d73c0805300df44f8881a293c29, 21, 0xfc790c0a554da9cc1954f09d74fa7b3bf6a1f5c50854d3246c27794d3a985b4dbc11ad6b4d1a888b9466a3c6b6)] _ (by decide +kernel)
    have b2 : Nat.Prime 0xabc96e2a4afc0bd05a46dabed13053676b29a7152de8f1e11084b8513fee184924b79604cca0c44f1d1196fb098086e4462f51bf3fb6411014c12309fddc4ab256ffd4ad6fc2064a3c5fe67c18c634d8d52ae200420b15a50d1e2973fda91aabf8d97930ba24280484e225a197d5b7bfb677077f3ac692dbb := Ecpp.seg_prime b3
      [(0x621288535c83ecc9bb3fa69417494c1a4e0f7945d9600601bbc913b7fed626b2bc405e5a90e1695b33f8f5ad2e8af421790966b9591f803008439e4a87dadefd32cbf2ac32f457b6194aa55434fe07ba0071678d45453155d5545a4cfc2191aaad471c0f502cdbdd96f14813c24a7a5c7d109fba87a2763eb, 0x5395892c1b4458403b2e80eb9f01452245d864a7a06ac6281388bf0371b742d03f943309c0ad8df35889b3e97bf27597facab9dd10671c1665219e8e9a65f1ae26de56ff76472c37be3ae2f46563dab40b9a8e6e91dc2496aef8f8980c4fcc8ac21e69f7e1d286eb287d182d0b8f2e9ebf8178641f78a9836, 293248, 0x30390fad6c5cb2bced416306d47da9bcd69cca06a4d6aa83fbd19ddf20ca2490778463a92aba0a0a641dfca0c9680781254d22522cae462bf13c46cc5),
  (0x1f31a091d5e41fa687d61ab8e9c3785b80922fa5477665a9f83f57928f16004fd4f7fa7166534b2d67ea7deac88dcdc70f906dc855adc60eed9dfe83e3caaed2103e384f4552c87731e58b9286619480c62e85290c9b2fb8a7eaa6b9dd4f2486692d6f7a479e549dc84772c3e0c24000af3bfbdb45c70, 0x7ca98c6bf419fb88b71d13a37ebb7b41e9377feccf9f9427e10cfd7d7e664d072daedd8f5080bdb9fdc9b65e7be7da9e53c4db0c4c725bf9219894768f618a48374984d75378ddab4b8d48c765bf933d12ba43cb84f8e02a32424783c7509c5066b69c8e2c4180a30ee5136edc2b008a84c311187e75, 38096, 0x6717804bb27b98a09c6047bbda59d376b69d36c95af4144a0025f0539c17e0dc6a5cc78f685edb52f24f87d2977f0e88744063423aabc7056854db9),
  (0, 0x31f7da2dfdb3e660e1b307be8011d073ab55629bac7a20943f4873d3ab7dc95c9b34906d0565f2a0609526cb00c561a9d11c92a3c69361cbfccfab6b4d5bf44e442b9927bcc4f1a815008d836b6456875f0fdafa72c1df27ccd844dc6e420b269a8e269edfb309592f1c2a9d4ef5eab0b92597732, 0x224a521accb38d194, 0x80b5a9bd4d372567c46f1187c393bf2c3361877945190cf769ab734661c93431290279b3a52fd455ae933c1d1469d7413e4642a3f870ff810d8f1),
  (0x1a294e5fa0d33a0e700fa3b6e6af633e3b9448d9da9b8702d90791d6bb23bdeed7b644174e619df60b82597a3d5edf32587d50016ddd8122a52ca3b5d2ff83f3a0024bbaac85db0c2667e45888aa5f39443387dc35ba3461d8ac731917d07b63390f9f266bb3bac4829891247, 0xb33258ceaca50f5d66c6fd06b5cad27955ced64c57f6384b71fe37682ad4edeb7d08d22e8e554aaf51afe373d27e1f49ae0bd02dc69cfa1a37d5393d3d732d969c2ae4fb262f9f82429172b3dab4808e59c68b09c6c086d4ccd01887beca195452f59fa1c56a222aec60483c, 0x3c16f11afeafd7400a23, 0x6bf1d2bb8a419c68544c68691ba1137ce587251ce74145b92b63341673465b33c23480b9b029a6474a7d3a77d7859e31c12de3e6946d0)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x27993ed5195a65a82a8964366c742fc184a926800a6059675e23030f2669ad85987c62c41000977683bce1d014f8007bab754761483a72a6417a0f3c6ee5a4a2fda6ae23bbfd6b9a6187ecce5c138f558af85d5d5f6f80bb2be9c7e0b3876bc00cb5ea3265686a9262f7457f11f9d5336f4f9ff2beb01da5d7eac5dcedf14c447a9dcc192aaf588dcb := Ecpp.seg_prime b2
      [(0x183a053cc1f5d7481574a104a1d256d14ba8d0953211e8821b0ecae1a9f261e8565997bcc861381586fd12a6f2c0f1c86af28042a8374b2140b44f1f36438d3a1eed39632d350921a87004c87393b802552f9a796e1aa6c97db31cbba6318409583ad7bf2c238403f295609527b451dca5ad791e631a9072a2d83028e9fb416b2108dcd9d63e3d8b73, 0x195aa2f70c63bd1a4cc6f5ae12aca568558b222dd3a7b3d5f46b8a347d54df498e1433f5964efb3bd8775cf4859581c26a078579a215013a663dbe8885f55a240140e67bc4c3a7842a6eb0fc160eb01e5223e819abac3cad15ab08764c606df3a77caa5b0a44d5676bb64f558246d85ccbfb8f762f046e1fd514d6c8cfed9b876961b4fc6b90c9fd4b, 0xcc4cddd0aeb186bb8, 0x8c7a261d512f030bab99da2eb338d01d1c3f2fcdf41cfb3cfe227b290dab8dea584f9a90aec860ea7b826a4cbc24230927735fabb1ed76703010b4944719288748920ae3d),
  (0xba638c794440e9b2ba4d980e39b5e9d17afcbd2974d4a14f6be48c49aed729bc834b33d7ed086f648261c957a44eaa4f02d83b8a4c988356312b2fb263cc35510bf5608acc22d85b07f09b2ef1f4289ace2e9bcb11e7c76aee73f75e6848de9d0640cfbdf578c040a22e15020efaa266f9c124f544e0fbc5b3fac7a38690a7a6, 0xda6c07d465308cdd0b7bbf1a805370dc507524ecaffa8d286dcd319efa2fbf2504b645ff6e561961d0f20224b98502216a38a9fbbc923153e1d4a486156593a999230ddc8e22d3d74ff387cffd2287860e9bed38874b7270ac1839d9077e1b22fddafd701193e0726ab172bf0f3620a2bf806ec53e5478ce96e3c165d2e8e30a, 184128, 0xa02c25601345b112728ffda1c54de5ea985532088130ec7d03d5d27f2bb16b271231818cb7f6246cf29040bb71914530e98394f8dcc40c9af5b28691a0bbd6f9),
  (0xc34b40f4931db1eb8e5da03cc4d9ad21fd79b90182b8fbfb48029328e516bb0473e9351e65eb50f9452e8443209d85b42372c0149a53af247b2998837d6f5dfc1f69361332e9dafb03e63bdd3bed5b6ac6bbdfa3b4bb4a1052d56855fbd8acb63017dbf95890eba009ac695568d13803910f3ef5fedc53a0b7a18221e1f8, 0x1e684ae6c5c45659cfa4641f2287891969be8d2da30e820d37e5be074f1ef5e60bfeceda18dc3ceddf7ed1f5daedf3bf01047c88bf20969d39f727fe6103abd5cb2296235339d1f93973c37fd84edbbb6dabc68614e6b8a5318db38e8a19d07c123aac6ce3b8720f4fb442c685078db6199582cfce9c50662457b984607a, 288, 0x1e7045489d5f48a7f71d3235f74b2df0593a4fb9e89173197f17501541363596a46628ca9cb1ace76ed7530a8a3e39aa42434d88e9bed7482551b7f1da29d55),
  (0x60e9d5764a1b1af2e37896d95800fba5dcd138ada1b9a25c0d2df1070bf1433991d2bdcaf5989f14471af9a28c65b4608353a99be9c33d47ad7e5505a21f45c92af14ae42119e38df81073a95dceaee7ad726ab2edca8dff1bc9cbb463d8d81cbc37a5df661538e9935bbbbff613d6a38070b7727da9d1a902a497b65c, 0x97da12eff5bd23ba820d8b9a44e5f22f4f8ca9febf5ed41a0532e0efd8fb2381a287c31a617b52819be87c9a8116543f99af7138bbad367639f3ee9ed0a3b4db022dcf2ff642f0a67250a66391279ae44b7b8ac080abea48b3fc5078cd80490ab4f91b1d7c84ac6a63060ef96c31480d7af720594bf2bb2036d0c34208, 0x1764ec0cd8, 0x2f0c1da183ac3741988212e1c10a4232667b748160eb8d124e0646ce3fe5bf0d47fd1b07ba87ee5b2c6fe39b3e20d446e3c444c9ad15bc947f8185e93e477d)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x2fb9468a666d62a2ec826eeaf9785e8aa1ced2b3100b87bc9e2a46969a778372ef103c7dcc5ce077efdfacd09a65e55bec357a2c403140c72aadee1b6b2584e84cdb3c27e55f40745d5bf4a144ed8928e8a949d9e90c1c8e8725cdb00d5b67b391be7ac680233370cb99b2fb74f786a2ca73846712d87b84ea0598005a7a681db039fe62f8ce872681dd63faf2d1086822779 := Ecpp.seg_prime b1
      [(0x16fd7a7b22b501338a834e6c5698e03cc69ddf7a6b917bd81586462a7751d1c09da66cf712eda56614ea3859df2ed0942ff16fa002847d74b033d77d179c07fb363560a4c57244de182769081abc9c91b5be5be6d3e6da4678f2ff77e30f2d63e7526db67155a94c4c7319aa6f64f23247c3b11f2861fab7b5dac399fd381a14635e0438a7649a563ae49878acf7aa29cbda5, 0xfbd1a0ca6f5a284620c45b628c1739498d9ec9711fe9d394067ba8f01706d5f5d9700755b61fc412eacadd44297ee0fc3b6eadcd81a7252fee9d66c77a588600d738e29722205c76daae855192be023ebf8c38056af63493a77285dd0443b5c320a490136179b4d59b730e47d99e59ab47110ef6689c9df875b1cc84c29751e05578a747e2688f77383ed66155e063b3251, 48, 0x6ea644dd5f97a83f5fa0173613b75bb2f95c293c3e49f7a403e51b01d5f459ba728148f27cd868a57a4c38378f4c1fb94845445de9e89c552a936d1ba0b85ac5e085495ba9533bf4797),
  (0x5dc21b5c86b4b72876ea90051728406f0db4e7595dbdb20491929e26592f3e6f15a63f48a1e7e48fd78f41ba038b70108d7271b7fe3c0eab3545e1e9aad5d6f00bea71777dcc19b9c981bca4fd33efca29171e3feba76c554cd40a2550d4c4eeb2636ef348626125ea90fe07353a690ea6f529619dd92ecd5ae67fb09f5cf710f230f21fe05d85b0bd217d36342d0f5f55b, 0x4ff5ddee8ce703579750e6df470676dfa9465ee043cb02bdc0083e9eb26c7266e22b116f367e7b84963b1e84c75d861345eb2bafee27c762116d3130622f92aa2f89832bae6beb0aaf3dfceccd21f3c0eb120fbed439bd84f7b4c4a68a6d570a81748cc4771e4fd558d52922b2d3dc7eb130a2ebc67fec9d2f8132ae9e0981bb5adcae86db296d1336b091282e865b98e93, 2835, 0xc911300b0876612fc3bbd87991e76a26cf21fc44e3fa79cfeace524ee74d13591123fa5a17a968ade00532925e1525d53b85c6fb5d0c94e625099004a3ea4c133c629a6496021b1b76),
  (0x4a703213ffe7516dc0a13981ea6e2659f4b1e537893e9aa4fb97bce77af5ca64c566326b95fa67922f015b039f68bf9e3a296c4d176d8b458dd02665a1ad4489333f805e9811cab14bfa3da5e4ef77e8193a609e08a13d7644a51a6c12f3189ef16ea8fa39f48e22445fe8cc537239bdf38eaf73ec4a1a216d5bdbbfc16f38c51f85b75bc776ed12ec62bcd220fb60d1, 0xb3a8956a12106c0d701047c7e2d29e4e620526cab3ca5a13b996389a4bcee4994fb78349102dc7e214640230a3eb966638ffb5a5ae25ecee24b74a40e71b4e19779843ff61bfda744528235086264a4b2dbdbb8e045e0469b315eaea3a3bda04f286dfb39285156b0d9cbbf77df1ea72655fe04621bbc6a033006562c470cfafcdbdd146cd4d0d249ec002b6a112d042, 121833, 0x5e56662b05afe5a002f022ae529893cf1caa6ab82250b8dc6c847e48263d72c0e4215f5455be26f18f5c0f614c310387b7976b5a2bbd41ae77ccf4d662f409ebf9619a339b9d4697c),
  (0x64af66cf6d60332fa37bb4ce57381770380279fee528a4d4c3a7c7ae58ecdb81c138728ba394ed21d24a76ef5759ee74332575a5ec6c749d3afb36676ddf3416a774ec3756c583b7b3f13c4cc2b44f8b611d6967fa0e52e0460ad0ccecbef7a86913331f5dec8ea4e43ea1ddb50873735e6a9089ea597ebbfcc4479d27cc71052607a46ba4a769b4810091b6e2ca, 0xad55dfb344ffaad371c2091c1a5f7a86477b865cbae1363f181ee59e85d4b456deaf06653ee1b11a0fa2a6ee0b6524c5243debe09a713e029d4e68cd6ab694c502161e74d7e9668f796f4e26322c9d94c3eab7538b4c553b648f8555c19d6f8daf0da43ab0a96e7f9c2a85ce285a08f735c5acbbece6a6c6d6e2be70cbc2ca112d28fd0e7adcf9380ca4f9e6dd3, 0x4fed61c173b, 0x3c0875b8ddd928a4600a28e6d0f68993a1c05aab7ce5254d16ce93af38e8f40dbb8c9e2edf9b58f87edd78c3cc13396c556d6e41610f5c3bbf86563921e058032c1c13a89218efa)] _ (by decide +kernel)
    exact row_ok 254 140 b0 (by decide +kernel)
  · have b4 : Nat.Prime 0x199f5cccc09ea6ceb0232c871bd29572cb78b3dbfb24fcf9d9c3da9285aed8740d := Ecpp.chain_prime
      [(0, 0x185338e0ba2e16350eaba1800b062a8dafeb677995fb8e3e9d9ad79206ed7da20c, 0x2f2314bc7, 0x16a324f6d5e3408a88ec617175c713dbe0),
  (0xfc65f4f81e1b39565c53429d75b8f21b4a38d376a0f7739734592aee, 0x66baea1e5e19cce8ffd341969f20b86a39dc7c24f78fcd29f8f915991, 0x4d1670, 0x7dcdf5d65d1ed3a0000cc8c281965),
  (0x1253fb149edddb80a1e4d184c2c27ba3c810aa5473ab77899a2c, 0xd546fc9755c00d06fa8c48f2d5ed784eb684fccccb9b85b752c, 38, 0xcf79a15011d4e7b445bc503813),
  (0xa607b712638dfc0909c0593166e0769ecc23b4894122adf9fb, 0x1e16d1ea9c7162ba3944b0815726897c12110787b59a1bb3fa, 0x29dcaade68, 0x861b64aec41ed7223ea61ea41),
  (0, 0x34aea4a642e6e7bfbeb6758570f2da53a51049b55, 0x3f8484ac, 0x5986c96abd98fc6eee12d),
  (0, 0x6b116a0fbf7248c25418a3a288cd11344, 0x6cef7b1, 0x17fb8b104039978c6e),
  (0, 0x52598d10ec2d35a5af977d096c, 380212, 0xb8938f5d6807d),
  (0, 0xf046fa60026897110a0b4, 0x11d50ebcc, 0xec42c64127f),
  (0x35d1ab197bc2e3, 0x5fe1dddfcbff1a, 0x42920a, 0x1cba78f9),
  (0x1549ab7, 0x142705570, 37356, 331275),
  (187757, 57830, 166, 291),
  (109, 185, 7, 140)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x2475be4d8e932bc88b8d18480ebe684701bb8f0e5ff16244bf0dd9e19a89a15050c176da6ef95c6945a25fb1c931e36d6bf96822eac7f7611 := Ecpp.seg_prime b4
      [(0x233cae2742c30d6dad74858dca919f1726cbdb0f7eba85c16b5639fe09288d2424ffdd90ad0dbdf1e30a08aedc77789c19ce670690a6d8311, 0x1a980b0fc07139976411c9a2ab1024177178a558d9989dc07dea04374fe16d7e377eb9b6bf97203776e77b95cf5833cc9b6a11776fce98840, 0x3b06bc, 0x25cecdb153c3bec54b072afd1940858a774f61731ec292a6f6738c563),
  (0x122d10f72de1cdecaddff4725bef12489037109cd1fc2e956e8c009fafe3b9097b2cbfdf918a7f958867cd78e06b6f927a188635977, 0x7c872757f2296b17a587a73b3e8984f5df35062c1b46be4e4e5f10b84c418a1816e99bc87f145394cbc8e821fa8335b3e5b7d78a057, 60197, 0x263350f776314b1637d78a521bc7588b212e9d2a7ade843c8b4aee),
  (0x9e07796f204608480a3fcd9243c39a481bdfc65b87d2b762322404fe608b888d11ebcefb3e67d3a0cd55c83c60ac4465aeb407f, 0x7c82ddeb4c08b7c69383afa7fccf89d92bf8b3a2f775500ee44dd9ad7a1868721b842348c3819a2a110e6d648888c30203fe82f, 435811, 0x29f0ad59185a442b1c71e8d18bac6670f7428de042f211d3473e),
  (0x343a35e55511ad1cca48ec4cdf32a1b0d222b4450ec0ae139397cbeae233c84d1ad203a13ee8749ace5e460944abb9ef6a, 0xb7de16f7fbbbba38ad23df5ecbe61884f4ba49f1b3403873029684f9e0ac935d30840c89011267199b7af5cb020f8fe3ac, 3281, 0x2b1b8a58abf37686cc5ce6dcae0eaff74f1673d87d80ab0558),
  (0x13331de0e3be9ad11b1adb71c00cf322d93c354908cb961de72c13879f2e04756e583011d278d22564d0237454b66856, 0x1907551514cbe5083d353504e07ef49c053bdc78fe3f333c1e7151395b9cb286d41207847ffb160d242474a0da344467, 0x2cca26, 0xc705ca88de6688affa9278576d3cf0f91de2f1d1a5e2db5d),
  (0x90d3b0ab3595e0ead7f7de6ae362de0477ea62a3af7ab854d5de44e8e0c863712deb0aed2552a725be941625a7, 0x61be464c3887782ac7c79b2516617fce87b57fd6d753a75e837954e7c2d0f429994c799d76417a3211e1d5f702, 0x216750, 0x363e3330df003f580492afe6b8f8dc5e0e7edb7700abfb),
  (0x250d9da9c86ababffcb46878518e755fd9a3a8db3a7b5d4a10f74db61ea45fe88e4729ad2f17a3135a81e, 0x35a5edc9cf7f729606f7aec0a6cfb9238f301202ef9ceaaa4cdc966dda4c41a88abc61c54804a07721e73, 0x136bbf, 0xba06f68328156383ee0c5f6121e0f9c8fc7bb52a1f4),
  (0x3e89fcb8def0ad2b0233f106c68fff929d8ce6e61fee525d4e28bdb1ebcd6f43f3c962d75a1cba21, 0x16f507c5904caa08ba9b3a9987f4a1af907af33a8f41b8cca69aa600af1c8325288fdb911d694994, 0x3c87997, 0x1ecada1fbdee46cf7704605cce0f081b23a5fb10c),
  (0x386e9db8126344c559eec10c8ebf8a0553eb06693e6ad9216d81b3374ad7d3fb3350d0731, 0xbfee759aec9bd0f8d6f36071972189d42863dc2e9cf462e71ce8f2e39c0c83a471d5d6376, 0x3609f4, 0x17fe77437c1ae9d7c702d57a1cd490b01f34d3),
  (0, 0x338dec99bb2f4cd6a20cc78b3e7c2b681ffa8c6d4abc49d1b73dd74d04a62023870, 912, 0x3237e9ef8cd8cf5de56a56f1956db31a823)] _ (by decide +kernel)
    have b2 : Nat.Prime 0xf8dcc19df79f59b70da68d451bb01010e03da4944ba23eeef2a7287d77adf042efd0a49b563944e2e1d66de689b7a9abb86d8449cc92f22b8f759bb841b7dae37a4d016ec1e398859331 := Ecpp.seg_prime b3
      [(0xb68c36204afb6463a37e20b466ce6c296820d615be50c1e2ee499c59096f906d33c163ae2e28c55fc55d41b98989825bb8c5ea78e11c72d88571bbb3ce505243cda84c3dc0be38489d37, 0x2954eb22c974344a2d5e6a25be9bbe5d4ab38d0bf0f6ae21af3b6b1fc6f6b4ce9a613cbff7e4eb4afeaf3dfda4ce4d87bf06c7d95b1dc58485f1483ce7e2e5623933c6096a97ee7afc8f, 9993, 0x36167e690f28ad2557d0c7118ddf68b2c0cd636e5cc09ff33d8de0d04b98bb9b8ccc86cd460),
  (0x3efe95a6a71515234f756ac2018558488f32749103ffbb0c6f76546407f06ae781381d41debfdda66182f9d83bb3424b86f3acfc26f8eec63a4a630e5c91e6b231cfac6c2bbf9f1c, 0x58725129b68512b0218f3d8a30a53a017f9d1243786c6d46aef3862f0a46911d5923203f1350a5b9570ecb8d888adc304b6cb483d658dd5409144ed9eddcf1c2b96b440f83c3c255a, 0x21c4f0, 0xc8e1abecb40d30112fa1cfc8d5b385ed1634e4d04128b39b184457797dbe5964c255a6b87),
  (0x1a9155d13ce33eb1f4aa30cde1961ff497a430680f6f69f59952eb8f4531fa9ca1fc312b4464f3f70a905b6757559a440276bf46149c4bf474c71a009d02669ec0e6bffc01c, 0xc64cf579b195683c90106b95adf0c7760dd0bf1f219143bfbf5a3cf31c92d8a884cc9a1da0cbb58c241fc4e0ab0de2dbee2fcab001cddb0c5908bce3dc3a8346077aee1e5a6, 16106, 0x1631d90e6797e01d3456e706a882971743b653c9243585747a2b2bedab98230308d0833),
  (0x33928cc59c4816b020cf1f664491e22984126cf341b6588215b00360c2b9610610b4ffa42c540c3c3a69497388c6d0c37db2ab6f82d7f2be85081fd611a93976507583b3, 0x40c6e9ce2d08564d536b5da872eeb3d838ab23ec16733205c45997d9f45b19e77dd4f2b962189b8709aebff07110969401760dad26cd77d6538fc64955954e1b380c1370, 0xaec2fe3cc, 0x4e175079e67e1ed6a5387b17a8b759b6424b2a4dda9ca5131cb0c973a08926d79f5d),
  (0xb693c9ffb2fcf7164464061aa1272d2bc57f41cc8d9524d595cd31d4cb2693799efa5b3b0d71c4872ed0ec32a480c52ef8172fac754b48d2ec9f1aca15aec3e, 0x6c291fb58902a57b81ad607b995f26853eb04ac37b3c8df8b00d63f85b2641bda430372b0d50fe385a8406b49bf8e045f45b6d08235e4cda4ea8631f5e150a8, 0x6f23f6d, 0x899f8cc741698f9a8f60fc6a614022bf2972c92ed60f9bc5a6a316431745ad3e),
  (0x2316b8096b05dbea9e298c1d8d373f7ca0f6065c65acffc25a60e14e13f80ae98a3e3a900abaea36e92524559ff34369b5413c59ee727be3650738590, 0xa62e7c084aa1014b3906a36d0ec10ee7fed448d8098a1d0b3fb7782f6fc657f772019bc7eae008fbf2d6ce6efa52bcc1271ee986cf5fe501a095fe21, 196, 0x3c46d5d658e9771460db296f9635d1c467c49aab3de5e1d14e499f4af43a3),
  (0x339ad67b0739632a20d2427672f9acdc0120493a63b4b8dc105f7c08ece71b4dd14680fafd1eee339682cb82c5234457f730898ba6e6b3ae2beca4a, 0x2da09f1fd8cfc363a880024157e0323f3fa144a52403c897e872352759509a8efae64d2007e14c6be0defaebb9b4c8bbe26929172c8767847338d67, 0x17c5502, 0x704faaf9058aae157666f953f965073dc2d2ecfe750c64702a673c226251)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x64f2c80a0ee631df1f25db1ecb51e38f624146bffaaccf82b0fd8ac051337e9e6a5f67d7461bbad179a870e1cc57521a81c4cc7176f6db303d4ba41fa2aa276b03b422d6613a7cbc713a1fd64fa43d4cd2aba5ab9ca506d := Ecpp.seg_prime b2
      [(0, 0x315b4a1e3f1b566b1d9500d84b44fe4e4d7d12b7288b28ed6c0a1c2b2eead4de528ecdebf0fe9aaa87d4565c930a522e77585b5fb8d66ad7bd2ab324ea770c4ba5d26f3b89eeb7c76f3ec7b4922e7c487ec387925822884, 0x69847bff, 0x9126ce7896701d600094e7a77fb1b6cd61e22ae0a3b32fd996a97d7b28a627b2af846b6a799ac12cb8a8eeca),
  (0x56bdd2ad67ede334af42fa000fc840e1b4f1b386d7031f890153f62394b96dea98fc11b9168c6599023bfd1267bfad4f33b65edd40a9d2affc9dc360ab04859192f2e62aa0f577d74315ed8a246095fc508861a, 0x81e90af1bce1ecc053af0a6f79f064a0519897e55dd472d6c95b3dd28ef6e9da0b5d734a4268abbfee5a994927e275147f61e974e7d0bf84dd48344527581c3ac55b9088204b28892beaa2bdf09f9b41e1dc070, 482540, 0xe5fc216526c68833ac107d1fa532050f983edf67daeecc34aa7acc044df857be66a41bc9e3652d56c77b),
  (0xd4f0b51cf53c4e76e04a6654d340c540530240b2109f19c98438d9df57d5d76070b3b3868fa778ff8f8d1e317162113ffae16731cfede343828f52ccabc7e578f718cefe878eb55af89f0d59ab8d7499a9, 0x53930c0ede3ab8b3617cb66feb99ec813e09248bae374ac5f2272e52d4d95feb48e970ff06742541c9d780d46a6ab2e45c939ec9a5a7dda9f1efc9652895b58a9f894be4292ee5332eca6493776fa22053, 2, 0x5b049887dc9d08ae7855ceeffddfe178f9857e73ec8afb9614bd0f847a1b4afe279e3c4080622ff89f),
  (0, 0xe24d8a093aa477ff006827ca5b6752befd60c9c5c8ba3d8a6c2878170e6226c60f4e5e2874ca4c539276c51f1754e4cea9ea51ccfbab738de9ab55c3e17cb38234710eebc200005ab6df283c97d446fbe3, 0x34bad10, 0x1fcd488d6aa16502556171b2c8c1805168669a38769ee8fa8e47f69b73fa03db90839aecffd2f8cc8f),
  (0x1944e4e6268bbf11f0473a4f59fe196ed6b8e60edbd6b161bcd39f8cc2d456635c1723fc633085f1a10b1395b51458868c8abcf25f6cd4511d782fcf118bbbc2827cda704af7c4510451c6a934cc, 0x3f8279376161eea9157e945b8defb9d8c0471513f5c0f9c8ace7be2f16e8ccd315609e2951dddb293bf01b1e4e1f5670b333ee28151833bf97fa059d1ea66079a6c9dd2eb943d91111d75ddc3ddb, 647551, 0x2212fbc573f68cdea88690e6db433e0cec5e5ae9e94f7bba39a57881410d6ced91e2c5f945e1264),
  (0x67a3965bba5200516e564ca1075d35abfe287becfdffda4322d5bf47c00dc3350cce49a5c31b076d6c01b6358fc2efef6ea7d2e6910074b6a1883b26cf01796e9b18c4f29006b8f917cc458, 0x1b2cf8657f9dbc42f7b5e0af2a98dcf907d621c1a432966c92e501c8f0ae5aab47debccdea9dcd730fa23e35a00ac93227bb34aff8ee6c15656e5141064270ba97525d99fb50172b17f7499, 2152, 0x878e69a1a41feff266e3c045a4acf71d719bb04c76969bb8fb5d9b732008fcb57e4fd716df4b)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x21671e4b45465e0ac24ee131fdffd47153021f2b04ce7b9982743fdb05e888a8a02f5a4b24f98b19a4e721e779b8941ab17866ddce0b1781416e67b714f6f82892cb7507c3e4767dda85957178cf447598c1dbdc20c47121f7eedc08a3c08952f3e6be152a08ac55d := Ecpp.seg_prime b1
      [(0x1fe52ea26aad79e0c65741385e7b6f872a5f250271ca2ccd50a31bc5986924b47d5aee68e1bfc27493f3f4a87df96314a9818ccc19c4e3783b2635a598dd4bb974716931c739923ba908148d26b838b8eee0d03a02aaa672bdb1d041d90f04d2923c8278948365ac2, 0xd5943a3e633ca658f1d856625df3136bd71d7e2784848663775e2c6db28f8e344341d4ae6d51ed043a0012b1522ad8dff9c279c2bed884953f1936b0f770087849fd0e703e5d018932716e071cd82481b86df53dd84619927886e2681661ae495c42f036cd544023, 0x64285da83da45, 0x6802208b574cadc815d6385d16dcfb2a9832a908b3e704ffae7e7bd823664336363dc49676ec97b91a9fb6d7dabbd25826c47dc2c),
  (0x326354950384439e8ef44ec3f395a02eb21fd70fabb7c3eb48f15087398e870b16f799db221711da6f1f01944a50ee88ef5bb62aa03d1956a6f633beec328eecf733991ccbe99c01eea06f8d3b691f86b1253f41aa858ced98260b1b5c10b637eb62, 0x33082a2a331b713e8722efce912983d6ed79d89bddb6a9192e7327609fce89da789c91cc0b6bd049cefd563853cbded134a086e2643469ffc4540ba772a5e6f78305e7366768ed52b8ab30d9cd9eb65de6f2e173155a2040b8ab932a1832ecc519ed, 0x1fe40f2df, 0x15c6df2a35af1568e0e3eea02a3e03f34e113c7c7a2de842ce914bf1eebeae6130d33193e60928b9d87d88e957f09a61382),
  (0x2226c5a814f5eca7bfb512646bdb0e886d3786b06c4b6b75a12d5a5f03ca6c12cb2e6786fd142c75ffe138ca27621539f2f105858855baf7db07769ac219216d9268d1e28b6ab0333fdfc51a9510404a6cc5e8ff18f5ac140dcd839144c0, 0x7cb22b890aa8978f82d57e913d9012ac76636081d844b406899cb03861dc16637f1b7158204e414c59164d8360ac2eaa0666fb824e6c348d582c9641d8edfeb349c07d33ed25f254e6d188116ffd76cf0337108ba5b16dc378844f6ea5b, 2013, 0x14bacf23f4fa091c214748078ac72c17213a022811406d4a744e7878bb3c3942ae2b4cf2ef477f83e8c09098c9fb318),
  (0x28aa9ceadaa9649d5668159c3f79dfe1e23350d4bf6d1f5036e0a16adc415a4a02cb05f46c2b412366d53b4b872e1010a747fb2347c79b1caadc55b91b806d212b50bd23a340fc15fb49a97a56be2226ba501d9b8fc2e8e6ff38a1901, 0x4ccd2034412254f71fafc5bfd1f214ff824c4ec2ec2cb7404be2ce5c41862388a9650cc093f9588f819bc8ea0d3484baa1ebd171f3af0333d679fafa2064ffa194d92e84d3c25a6cc17042691a340cdf62de7ce1de58f11d99788501e, 315628, 0xacb4380864d1a175eba71d09070f5c0e40c614a4cf9f664a20f7641b36f79667a6b2edf42682cb2be82bed061185f),
  (0xde599ea0ed6db575ebf40df8073518245d8ae673194e9755b1152d79d9924a0c5129a77872838f04d8afb86cfca43a99f83adaef20ef9d340a3af84d621167c136c1acbc4a3cc63a72d7b52e1b1c38f2264e84df15b0f45f7a8, 0xf468fba3a789a0af6fc426538796fc0dd551fce957d73928086481ace5e42b4722b30998336c4695f75d84547a7bcae322cd85422ef22d3b8fea300f47e77db76ee84a934b6f1282375f73efc04ee20632c4f41b57cab0bdab31, 0x2de4ce, 0x29ee3f559f05f7afcd36ad49071c1984515e2214a4a96904cf25be60ed80fa2f6d29faffb118983e379031de4a7)] _ (by decide +kernel)
    exact row_ok 152 141 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x28bb84207bbb5747dbdac651211fbd9a7722dfe3ee10d2b6fbe22470c9aa5be136230cfaa601d6e50e409c4f15d := Ecpp.chain_prime
      [(0x1947528c90c02c40284a4c6376712bb883c69de28e5aa59b752b07dd531090ba208d97c2d84b78565a130813983, 0x6d069b1482f16dde7bc2700d66d3367de211502f82e6006fcfa02e3f86efff0aa789ecdb719c68826e46bb6f61, 0x44cdef69756fb, 0x538869a11aa675727514f2bd899a8818be2f49e8e2e6a0),
  (0, 0xe5df3d517e1b655aee71ad94cb6b74d7a2864f5ad6555fd8621f29793aebdfa3c852c09c611d, 0x184dec471, 0x2f8117cf88477f459abb03dd51de1a8c4d8d6aa6),
  (0, 0x137fe461e8449ed534fcda6387c00725c6fc3815a5a6ebb33337a31259735d4b3088e9, 13, 0xc29d589894a158dec7602865747ac68fab6),
  (0, 0x604ecfa411cd3ce2654120f40d029ee6e012238486a145a185fd8203180a7e110d057, 0x5f5e86c4, 0xd2ee0e3b481e37419cb41a895df93aadc3d),
  (0, 0xd23a46a6aed04abb9fbe55b6138aba98007882c4fa95f4058168213e13138, 0x9c0e1f, 0xc5ca58654193d7604e175c7ccdbb1fc),
  (0, 0x1351fda828f66a6a58daa91e2dfbacac23a6bcae9c61a56cace504e0, 7609, 0x1601b1942009b98119f0a8867d27a),
  (0, 0xb742fdf9b1b17dd59cf6409ae08a850bbf5f55714f3976c266f5, 0x70a6ec, 0x5853eeb40e6a292cec8ebaa0c25),
  (0x1f73e6260b2039a016c27fcdead70fb9192b8ae749e7373, 0xfc68d92650ad316af9a94e4ae43fa60823b5e38fdf7819, 0x2ad5d7, 0xd519ae811064330a05ae9a0),
  (0x95774ce34f1ea78832ec27a1b97974cd79b938bf1, 0x9d830f6d8055c30b5dcbb75ef58b06363a3642683, 0x29731f6d705f63d309a, 0x2508b563dc5030f2151b1),
  (0, 0x50eab5539ff76976238eab0, 0x1aeb82f0, 0xb8c034fcb2a7),
  (0x436ed9914878235, 0x2ce26dde32942337, 0x1b8760e8, 0xc82a3c8d),
  (0xf8ad2320, 0x1c84464f0, 27720, 197165),
  (148365, 102798, 228, 1983),
  (1187, 859, 18, 151)] _ (by decide +kernel)
    exact row_ok 10 141 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x68dfaebc12755141c5421e83dea7aeb0c588e6a10eb8ab59a84c964cd8f4d4282901526f3e9616b2626c53f5c99 := Ecpp.chain_prime
      [(0x303d71397c7cac22e0cba585a4ff045e1c91f81355ef6ae06d0b8abeb63c9f051acbe94d287c63921d2fb486d79, 0x5f401b157a426d0f56ebe4dd1fa37cfda21f0c9da05a55ef3f462e5d729fa95466365281a6921ef1d77da54235e, 0x1fc7ee736ea10, 0x304725189b21b2cd3bd979e3cc14cc69a2ca886db60977),
  (0x27b9ab93f13d140f1ed1d2ecff4453fabde577c4db01442733486f4418f9b7349166347dedef283, 0x3182fc7e11b1801f3f16e1e39e5a8e0f1cf5d019e6e2f8b3c527b076ddd52a4235044443a5bbe92, 0xc4823c, 0x84cc90c09375429f8fdb747fa5fc2cbc804c513),
  (0x839d4f22e630be12dc31c3be70adea73f2f1212ebc3bf3ace79e6d420a10932a99cf19f6, 0x34de2f11612d88e14d85808bbbfd805d6efe4d37ec4ed676ba61f778e9db5b6f4379bc6a1, 0xd3bafd016, 0x525be4b3ea79792fb2bd45af8f07c7f7b9dab),
  (0x3bbb625bfde4f08a95f8e6684600b80a173610b903dc8a6938f715658fe732e7, 0x3e9fc2c0a8aca095acfea0b6dd8cee578b08f617ffd704047ebd1b18ca784b6b, 0x6a75b74, 0x122e92c2580fe8cc1436fe26df5fe704b),
  (0x6ab2446fb492ed3aec98af1d1383a322e51f113fc6e0c4e602c82c96, 0x88622397affb008b28a13a98cf7b07c78993b30fca1593081ff067d9d, 0xb407a8, 0xdeab13b4071168d017f98c6820c0b),
  (0x65a350c895eb7a660ce47dffaad254ad7eefaffcdb9577423fa, 0xde1af38ea032925985ec586e66e85721efa946c5bd3d64de17e, 0x125f363ba68, 0x186ca64727d78579f52f83fd26b),
  (0, 0x6c8bfc2e9177c6be2d2cc34bc2f68813580ab1285, 0xdce5154, 0x6bcb019cd10935d5fa9b7),
  (0, 0x403ca77e524eb80964d3731a4124edb479, 0x106df44, 0x36078c3b478554e399),
  (0x249d1093e79337df44feae5cf429, 0x8c9c05f497cec11de1b4d87adf7b, 0x14454a, 0x29555a018229021),
  (0, 0x575e18500ec5db9e90d22db, 0x310438500, 0x2d1585df7e5f),
  (0x28830f2fbfe7e05, 0x3629b6782f7dffd, 0xb325ef9, 0x68f2e2cc),
  (0x535da5f, 0x31dcac1d, 2706, 147285),
  (377220, 555449, 259, 2954),
  (2166, 47, 5, 176)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1bdecbca748322e7735c2972003b904f3570293779b058996c9516ccdf1eae6a8e228466eb84b3bd7e83544fddb81d6ce739d07c3ead8598cc86a6be152a08ac55d := Ecpp.seg_prime b1
      [(0x3ce015295b62c12bb4f02ef1f9213605b2600505e0c240eb49eefab42ebfb131aaecd02b7f1ee2c328c2db35e154160a7aab475727a0bd896924418f1cd965eb77, 0x16a8ffb128cf6c3788e1e83b38127014956886bfcbe95895e827c235156853fa5d77310ae5e9396c289957e50d9a7806c36623e121dc2788b15c4e14e2147c8b331, 0x1f79e1, 0x1a2f5738c299b7139659cd25ea1e07d87bd417612af15055625cfc697a2054766a),
  (0x951dfd70ea4cab9364f12327d04b12e28fb9f311ec7f3a646a22af42d7ce0789282e68ea8715b106fed8b05956b1358fc933e57e19d066a51811a70d29155, 0x363c000947983802135a3a67c97368989925f86a4820db04f784cf5defe5175333b300c927daaa16d20e013c23ac6bb5bee94c72855e3cc33d09d6a9b936f, 1157, 0x4b5659996879c038f998f1e35aa69f3ed9bb87a7859b56b7724893e4d96c55c),
  (0x301bfa94f34cec74307a24ea106cba6fdd5ea6ccfabe0884ec53a69c67cae3a8ca4f935f0aa3126e966f2a59d5b0f5271ce22b85097537e5dacad416e6b, 0xbfab404680112f2f5d378f18b3d23efe7b4f0acf203f82a7b04cb2e7ed359e5ef4f5abe0260f1924490101efd7412284d798a8c17ed5d5c340f99b3bd5, 8, 0x3c0f6628c7579665412332747e18eb88f845bf1b5686ffd9b165cb1f1862b1),
  (0x198dc6fa8ba391f76efbf4acd2c8450d7d91adcd5d6fb32b753585444eabf601652cf29ef0bd386d4aa67945778b38e93e13e213adfbf37632e503cb53, 0x1db026a67692bfbbaf7e303ebf111a4a60d2c7a4a0631a88af19d6642339e72a32fadf28f14901546f15e09f1d5b34c46afea86ec6bdc268373988cbdc, 824742, 0xe211245c0f81a759ba6046fd96e99c12d1276441ea608b1b17e908a2a502f),
  (0x3278dac6be07199546d68021108a573048ea6d11a1c2dffd21a7cc02131caab8a78c1fd02c680bcf7c833c44f8d4c85607ffc173830c5b8d37e0b, 0x6b68d8e50788e029aa6fbff9ed73dc2bba48e0abd70b22f19c6e19bcf5abfebaeaa1bfbf13d0968c69aa59aa09f3ffcb745af5b6d32cf5b206fe4, 0x991f8ec8afd, 0x262acb44b23220b29ce76f0107b2999d5b53ef600bde1435f1dea595454),
  (0x3dc65c22a089739c909ed6f493f2e4768fabc371c551fa56167438f4a2b20ad41bfacf76783f9f4c7852a3b9de0ec149dc5bf2c9d8, 0x7e447ad2cac610bcdc7f9082a23d12dac6b847fc0b651c517e255bbf788dd253066e00c7230d5855c188ba0c2c90eaef9eaac32dab, 23, 0x3a1fc10f8c8eff61441fa6d1639050a5bcc257f17402d7604fcf36),
  (0x80ecd7e5e964412888a7fe4f341ff103d350b679c11cf5c313090169b4eb2ce31f6e43e627ac1b0426f6a7134e1ccc4f06f02cd74, 0x48e7b6ce4b7b8b25eedd6c0e830dc32a5fabdefe9a575ca0a7214395bf90c738e8d907cedd7fe8e46358a8c3fccf400f7869a7c35, 0x8b41cf5, 0xdf3343e9af029c1a754f12bee822b647be16af309e21d6d54c9c2),
  (0x1f149271736b1a75c70e620e81688ff15f226e36e261c7322d7e2a8f71184ad0d7ffdcbb4468ac5db3868c64071dcd6918, 0x41fc92bd70a954f64a512419ea1d4faff354a69a8ae0908f2e62e0a6cc677b068a1601426845d70fc2c2e1217b7b2d95b9, 0x29996b5a, 0x22aca3b9da63ccedfb7da82d94d3f63dd83092960280993f65)] _ (by decide +kernel)
    exact row_ok 58 141 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x2034fb5c5ddc5e8d2def11 := Ecpp.chain_prime
      [(0, 0x1a9439b8c882b19d49ffe8, 0xb3178f64, 0x4ac3a91b9d3),
  (0x16d175eb1c90a0, 0x283da533ac7959, 0x2521abf, 0x9590794),
  (0x63f91ca, 0x27bf667, 2088, 78189),
  (70259, 99457, 152, 1069),
  (376, 874, 12, 75)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x797e73e45c55603093099ada8da497f5e406c20313344608dbe3930f78bd0dabc49b7761e2d7925ddb1e5d829ce6d := Ecpp.seg_prime b2
      [(0x5e49e2ce3cac6422fc121ce7d065911120f80a4eb9f5672ffea1ffcd87494d91b01e9ce39af1dc2e3bec0aed82279, 0x3fcb4c6dad55794e78b0f708195c516b6d532cb7baadfa804aecea53618f9b377f386c16ef993cb28010fd71081a6, 0x6798532, 0x5a78ec330a0b7ebaa77852d91e12ef18ea5afba82dde09d),
  (0x40b9d87e445b8133126a9210f57adb7c8ffc8912fcae3d449eea42c646722cb53bd61fc216678542b36659, 0x10c942b3e0817d95f7d4615bd9e3fdd110766d152138228d2c32e8e5acd2bbbaa76e6091b14528c9a0951ed, 589789, 0x3fe3168b90bba71d734eb04e400d09bef214c42ab0ea),
  (0xc8ed0de09211fce4934af868510262fa665d689b6f1df97a85b77dfd1ec2d414daf2ef47cb3a73857, 0x123e5c856b7700b24d801e57efb892e1f73449e10e6a050f57dc094a6247748d53b725ae659f987e5a, 371077, 0xcef17de9fdf8fadc3f06095a5c7ddf3c05482978a),
  (0x3389b8bf6630b1955272bc99c46e08deea4db221bf37900b826679e7e61fd136656c3f9105541, 0x4a167494993f133e96edcd5df78ec03ba6d7a30a28c59bd30903d7f5bc3b5621d36de285d8505, 3, 0xc1ddac537a85e7c24121445bf52831f0b18b60c),
  (0, 0xbf501dc99c02aee707bf9ae8625a64ef1fe0beb4cc2fb84c44c6e9257fc7cc99a407540e7c38, 0x3440343c, 0x168f67c37db2151c87843b1fd732a922d80a705),
  (0x4b7c082bad3267c2bef23624db25872d4ce0c3f894c9099f5fdc884ebdaa51a9a33c3, 0x94915f2c192470248005c6ab44d6c8670504dfed0b1e4c68bb1d350fa2f192b0ef118, 0x3914c68, 0xd2813a0a4df5c36b52602b516a078cf5edb),
  (0x1aacd1e7fbcac461b1fd89cbc3f7d2466cf2f72a75f94406338ff207290db8f, 0x1f096c3f9b2791aed65b95d32ddac79dd5bc45849bcf8707b687bab9cfbe61e, 3314, 0xb8a3e19c296baeb3255761078cdd795),
  (0x2ac0e65e9d6f702601eef819d730c4770174946aadc0de8bfa055f729ede, 0x27ffdbdcacb5786c46dff5273274436cd18f21a7ef9ceea46f33e3fc8f7f, 67600, 0xadc664722a14d7b00b614396b2a4ff),
  (0x31e3013441ed454689842787e9370a1b98811b8647ba0a3c5f8cca54, 0x17dc4bf9c22d70467459dc78a45df47b688ccf15a9191d8ec55fec7c, 13452, 0x114711e451d0ff87f81c569956b2b),
  (0xdafbf45c2f647739d3e2d79c29341a97fa24aa4fb38050ed6646, 0xd1d8114496392bbacf7c29bfb67d0faf81bd5eb3191b942471d3, 20003, 0x105d451747ec8840964058f7ca4),
  (0, 0x113f0e98cfbb8d0865d56959ee1290979bc2bbef5fe97a0c2, 100, 0x69fa1a8155147d2ee32af8a5),
  (0, 0xadb3f913d6811cc57a15cb1032e0d803a0dc610d8be096, 0x33ada9105, 0x24329c40221ba61e49eab278),
  (0, 0xc2089b7d39331ff54f4db093c782b06eaaa915, 0x85f9ede3, 0x192cea13df687082d2de),
  (0, 0x2aacae28cf862deb93e893c3441bd32, 0x26cfbbe49f, 0x394ab62847bd5592)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x164bd63b9068e8b92916878e66960d0c2ac020f92e26ad4406e769ab61c88a8dc11b0e4601e229cb72bccf6870d46a8a6e7c260fab33fbc31a471b669d22b5dad1 := Ecpp.seg_prime b1
      [(0x6898c940bd6e9f006ca449a6df65343de116815e8dfb0ce4da30d622eb3bcfe04a7d8801426c68e50be3916e111941fca7e3b104d3e5ea1e53fc37afc3ff0382, 0xd5ddbceffbdaee37d41cdd8260cd2f7b426185fde392437aaa018be6ce50078c8fe334e3d3c62987277fe574021dac89b651740406d98aa88c396bbbf9fba6ad, 863762, 0x7d5165979d700ecd38cc17830b5ee6166a81fe8c9a8a5f9ae09562abeb331dc09),
  (0xe4e1c6d812b644fd895db1e551410ea87a781039212c78d57b22ec3144fea456560d708eefbe8a9def2542879f754f654e6af4e6c5d651fdf40a436dadd3, 0x6457d0c6e6539e98385d69a02d1ccd355e94afd738fc96c24263fcf86f65ca3dc4201d84236a8dec4da0ff408659889a5925682cc652bb6113e0ddd97125, 0x1a7125618a4, 0x697a3d1b3837a1a8ac76fa8b48185e7a642e8ea7057c0128cb48f8eaf010917),
  (0xb705d4d2ca9bdfeb732f24c8f38638930f856d6b3e4b3f5efc35581642cfbbdc324ce6db21c29e140c70067c6166eaaade37d15e086b04f6cf, 0xb1d3132bedb1501e7930d3c8a00c990cfe9186d8a5726385288e5cc50a302aa9d07ff7f298e73ddc707a76432daab42ab895c87282e154f7e2, 2, 0x211a63f6c57bb048eec9b28345e0de9dcb3b6eb85dc52cb42205b0ce87),
  (0x32a80d48c55817b7d17ebfa0191e6ced3229b34d0416f3d9ca584888742de5e9814002f13cb34040ef2b65f0cc149a2ba076de220843eaca3f, 0x38cc171feb33f93c5c0d853ffdf60b53b7845d5d5ea03b91bc4a9559b7d2da2098d899cd7d2752a1e8124323e09cc369c3365e1623648b9590, 54000, 0x3643403955b32c6467d68170b618bf22fd6fca3aa291925e01be39014d),
  (0x8f037cac2f3b2597c6613601ee35815eda0aeb99b565e8a003a423792b01e120a41d3a47fc798cf9eba3d85cd0d8b67815f87aeb15ea10, 0x446c32c9fbc17f0db86b1f48c4279e97dc89db90446d3dc121164a6fda6a5a9f140cc0d3a283eda392a0da61c6f786c73b7eac058f09d0, 15971, 0x1a44a942136444555f02ff7ae669a1f8e04fc8efb36843eec551a0c6),
  (0x18354e098d8c8eb928c8a3af03e446b7f73f4e563a69ef03e28d6aa9e6eac80e8230f78b73d41ff91181918754df192a94b7f8a979f, 0xedaf32b647940937b382837f63da53158874e7bb531de60929b94800aae06c237eb63bc674d85de68a1d95da2a0122e59109a151bf, 0x1ca24143b8, 0xe76aa06c4c04b2a34d10c0901d25f1b60b64f353d645bc356d329),
  (0, 0x1085f2887dcdeb2ef8b0f41f87d74e6074a76d59e4b6386a277c40fcad96a6f786f99042129d877cdf9b0f0807328146e0, 13, 0x172dd363f324f7436fceb57066531df7912ae717d9ebaa2698),
  (0x6fc3be61484fc611f6ad8f64bb0232dbc51aa60f4482229896314a863b401cd7038c5db7dfb0b6dd07a5b72e7352990, 0x7063a0d889504832e9c777a5c73a2b5451669e278fdc143dc019101cc84a1a77ecc05b6faf1663031789aab88e334f9e, 15129, 0x2126ebc5ff10b3fe505af092ac91ebf46eb4924104e067596)] _ (by decide +kernel)
    exact row_ok 56 142 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x24e1110f0eb4154b5cf992d286fa652236008455882cb5585038dafd4dc4c7 := Ecpp.chain_prime
      [(0, 0x5f7f9ad924cc3e9cbb9d80768978bf9c09a8c104d10af249316a9ca1dd425, 0x22b0da0e5, 0x14c69cc9487f119f85b42090fda3dc34),
  (0x1383228349b5e5bfd73df5deacbc54e2981f9aab9a7c350bf84d6, 0x91b61087ee27cead931bc1981a8475d16a37d35b7cee8c9594b83, 9676, 0x11e13116e8a2fd30bad4810c65a5),
  (0x1c8030cdedbaed1629fe6d00c18f5bcc5681b719ed8b35b5c7, 0x43582840f4b58b0324718f68a18964e69ab9d8db9ffecd20ab, 0x3deb0d8c82, 0x33a2dcb7411445926710426217),
  (0x12b47a8f708fdcdffd803b13bf42e04bf6b7704f9, 0x5d3a968237e1fab3b397d7d8f7af9a6d978aa716, 0xa434a0, 0x2ab0bca580d2ae2794537),
  (0x2a99b34aa79cc4b830d13034c1ab674b6fb, 0x1173e34dc8a3c4ac3b05eac326a3167e7b0, 0x258eb0, 0x6afef091738992063f),
  (0, 0x5aeadb62a934dd80fa07afbb2d842, 0xdd2fa443, 0x111f52d3ad08ade6),
  (0, 0x6ac78244cbb26e115b81b, 0x2913f7f0, 0x1915dab1cdab),
  (0x64984002c3475c, 0x37f93a31d36914, 0x2763eac, 0x18814f1b),
  (0x31ed309f, 0x16a286d2, 9988, 48091),
  (63462, 24590, 150, 771)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x1da3043b69d11dda0d7039bfa876ac002ccf41d42f9e55a0de20f8504b56f6161e90d5517a2c2800cf41b615b2e3a2a5dad1 := Ecpp.seg_prime b1
      [(0, 0x123fdf7fe3d262bf00b48a082081fd2224e8ad2a3a8a909e178277378df5a99e737249e5325fd29e4d37aac7a26c674bb3a4, 6759, 0x1389f18d054dea145ed06b8a6c5a863f3f0e5001dc4c8d7afd4),
  (0, 0x47a78ad46e4188f74b09563a4c4e6c18b3ab33677307be495357645e03c46d18c8600fcde946f6c08d6f21c8365b90e8, 73297, 0x2b69b33549e9bbcf960a202f7697a35f171feaabc155f7816),
  (0xd3a2b6200e9151b00926e459f948b53994edf6354ed30883aaf0109d1eca5437bdc8160136401eff753683c044d0, 0x801e9bc9389d6f8f67fbe64c2f49227110f3761ed28ada2c9f6b80f571944eea02fdaac10e66f6fffb499ef19369, 1360, 0x45aaf24eaaf5cfc7569760f7568f9470731c55bb47ca977),
  (0x13e39b3ab4e4af006b412d6f1a98ff2e491886a8a26b43da1a13a268f463bf25c1f1ffa4a928d3dab422f858a4, 0x71346f18d2e8393ce81ea5a44b9ba5d52ffcf96f1bbd40c990187dafa084f98a26f657a331ea02b8329514bfb, 216, 0xd9ed27b2baccccc8024aef5458f2dfa1930fe596d288f),
  (0x39d2cadec09ecaa029a02299fac02065bb86c561956d2287eab2cb95ae3c80f20e8392ab05c207539feffc3, 0xb468000f30abff4a11cf770f0e110784861e0be9d7a45984b5b27cd36bdfe0c244415dfc2c23e88ebf3dafc, 72128, 0x2bcaa55dcec00c11aa2aba4dba28997c8d54c4dd671d),
  (0x26628eb7f83f865188b9c39415e781ba445a5128661729e79cdee1327baa0243f3b0c8ff7c9bfbaa2e0, 0x2d3a56106549266cbda802dd0d5e6e736a9656f8f166b6abdba611079d2b08900cda29c5ed5e5c7fbd59, 12641, 0x10a22fdfc92eb76c6fe815973d7349bb20cbbe40898),
  (0x7f7d636b4a05f7c2619d2f099b737776c9ff1f164438b4779291186084f7d31eb299303a9453e70f, 0xb52cdd04c1c85e5c0c21d1922530de3c5f362ccda8de6b20cc2b5a995311063ca4ea8acd6a07349e, 0x7120510, 0x21010e7527b1e1985465f727d25fa5037d9cb0031),
  (0, 0x395a1da267df4ee2e271dfc8828c8b9beebc8ceb9475150e35ef1b5dc5bd7918f5987904, 195292, 0x8ae5cfcb9b37792275d2337061319026cec31),
  (0x610edc5f25a113630ab64653af7de18613474d9c0ec490d669645b50f7d319318fb04, 0x4b38097f5a5401acdd5bd8ca41cd16081cd3d26ea236ff1c8280d3fad79cadfdd946f, 9, 0x104374e59a1752e7b4b42e18a0771a93712),
  (0, 0x10a6c75d7d607986de0dd8290112da92d0eb351098b9b7539175afb911a2acb82110c, 57, 0x56c1904c1eb8ad6f5020ba0d498e353da42),
  (0, 0x2d92f75e14bafca67af0aeb77cd7f2f31696f55435e6db6b8437d9f4b3f685c0d47, 0x2c64b1, 0xa87896635847bc000df7bee69179fabfc4)] _ (by decide +kernel)
    exact row_ok 20 142 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x2b643c673f65f70832b6e5ed3f36598f0ee25a055e9656c3 := Ecpp.chain_prime
      [(0, 0x115ed8f0c3cf20ed3944eecd1ce9ec4506fabe9d7dbc8aad, 0x2319db4, 0x1227752a81d7330de83bcf1f9),
  (0x427c3a1ed747d457d692e8c609a274dd198b3fce0, 0x121dc15e1a2a9aaea30524e6b0ecdb731ff3accf57, 473958, 0x13c98ead70b9404d31aef7),
  (0x2544ab79442834fc1d73f1087dd4db364e101, 0x279eadf8172090c2bf495a9520a1f71896f6, 0x341442, 0x6a8e75977507f46e5d7),
  (0x7f27910e46e8aff1f891a5904b01730, 0x96744c0db627ad371d37a079522c159, 102314, 0x360856bac88e23f1),
  (0x805631df75ba763253f9f0e46e8, 0x25549c39b6bc938f86329b1bae6, 0x1b2a74, 0x8d6477b40bcafb),
  (0, 0x2ddd850932a03fad0830eb, 125023, 0x2f4b1961814c),
  (0, 0x174db67a233c4bbdd8, 0x97e34bf, 0x1cb8ece6ae),
  (0x94ce1408be, 0x432312ef3eb, 39166, 0x90ecdb),
  (0x3891e7d, 0x69b61ef, 2993, 13208),
  (4994, 23495, 64, 281)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xa8773223ef571fa5933c4ce1832d60b0c2a85b5b23927eafadf9680aaef00c8e94b567fc176e36fe691225ddb85275d5d94fef922b5dad1 := Ecpp.seg_prime b1
      [(0xa500d2dd66321dee4d0e9862469de59939b742510a26a38dbcee7f25e3fccec92d92b6f721c1ecbda94b44b03c8bb6cd45c4d11bdb9bc61, 0x9ce5ba809a5c8237bb39ac32f36d3d674a06db506cb8a1931696f46f0b6a4e64e248483d5fe6c8c3a5b4d1bcaf31f027ddcb00d6230dece, 0x250be9b2, 0xe2699f0714f6cfdb71d9d7cbc0db38334928cbc6a44ffed7d8a0cf71),
  (0x153b1e8a753eb40e53b2fc619f5747c3ba97f790f254b6484da281eb9f11f6c99a8fd709c3eb037e52c5d72438a010ce3b3c71d3, 0x3be1e6bee9924f2dad32f47b372ba6fbc1369139af7af42bf484ab542366351cbe945394a61ab6933da989711f8f9131aead8e40, 0x86d152, 0x2172d76c5117d385b0c58aa357ae59e6b828badfb462bd6ddcbb1),
  (0, 0x58f5114da3e389651ba278aa093568315ac753267deb5f8e470442170a58f08570ab186960086a97f3e7b2b8b97eadaae6, 0x126381, 0x12718d52dcd3173ee9ee4f6dda73f1071ba4053232f88c1560),
  (0, 0x1c3c140a3f8233a23bee5c98b740c96b9160773a2dbd15900ce05c797efe2cc908ad11ac80e95847de72ab56250b3, 0x11c213ac, 0xae86964fc8df47b207252bc46c08a6e5071f3bfa78d01c7),
  (0, 0x311ff6f6195e447e207a942e72f14c2a4adcc44bce1ffce5f42d76258aaa98c37a6cc1f9cf6f91bfb7c545, 19, 0xc463366092aef68de004f33e1f177446f8214c387ea),
  (0, 0x359b8608dd20e26451e355b3ad4cbeb492b19ff4e021d96a062cffcafb88c246d3ca03010433e55bcdb44, 0x2805f2ac7, 0xcc22716e0977d5557673d06077f50b24b28b4cf50be),
  (0, 0xe5fafd7c4b876af0062dead336cf9f5220a81e86012ece135899847259a119c1a66b1e1901bd, 58357, 0x36a6db458405018d3ef7ba2465de32bb4c6f7b6),
  (0, 0x124485220e665839601889173c3e3bfe507603dda2aaf24d53ed808e477b9558f691b3250, 0xaab0e4c, 0x6b0f47c52f006841ff61a2f6534b90b9abcf5),
  (0, 0x164640b3aedd5f401525992904d8ed74b28ffac15cae3b3409608bdeda4d0bf3d6, 0x878bf5, 0x425ae6b45f7a1a098f8d5fe39b8d0c782),
  (0, 0x4f7fb0a5c73b92ffff35ee06e3d505c1e47947927202f92c81f00dcf9aa5, 0x663c33d, 0x2c2f56a92e6d4332de8feeb448a5eae),
  (0x3b18e5bc4a2c9f42558c03f7f36238a510534ad0fcb1015071138, 0x4869fe5b350ecfafe1a2e276c7a1229694bcaa11890ce7a83354a, 0x6b1813, 0x81aea4e75de86edec82b1218f58)] _ (by decide +kernel)
    exact row_ok 34 142 b0 (by decide +kernel)
  · have b4 : Nat.Prime 0x16802f3fcce458006f9a23adf12b83557fb := Ecpp.chain_prime
      [(0, 0x13211e98b009c9115ee924ed2c23ad8432f, 0x454b083d, 0x4777fdc94c299d8af0),
  (0, 0x90a61cea0d8ca0d498752e84f3, 0x1a3e470f, 0x38b3c92a0ee680),
  (0, 0x31896456ad58db7b1ee0, 0x3e24b0, 0x7e61a74147),
  (0x101f50e42b7c33, 0x92ed24c49a3d6e, 0x613d940, 0x1a16a11d),
  (0xf186c03, 0xddfe638, 3459, 50328),
  (37281, 135911, 190, 1035)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x1560a8ddcc56001f26031907132147bd47aa52d139ad735ce46f64642d4593fda57cda7a9cbc290f2fe769a34cf9a64a3 := Ecpp.seg_prime b4
      [(0xce198c4db390a641a10be4aa731795b44ae5069ef37ca6b5de7607a83d8ee3edc95e0a803c204deb1b46f33eaa235398, 0x35781b4460ce4026a42105cbd46a4c1c4d11bcd1cdbb7b16dd2c324ff6ea148120c6393d01fb4ab17b3645a5812cc3e0, 0xd78a4a5, 0x645514be238c6aa06ca119c108107d978f131864fd2cf3362),
  (0xa36c320912fc327a7dba25fab381888b968034073c043503817f023c43757505bb485aa8be4a6e98e48eff3b1, 0x36eee60ae5305cb1959469f2b6a3e526d407ffc77e0a18f1d128e945cf813209c56e7d5cd658e00cab7bad48, 5906, 0x164e424ce61905c2607312f2b812e6ad28f636b73b41f9),
  (0, 0x32b41aea72fdd3b042e5c020832f5648699e950cf27de2d70ef1b935ec42c553d9fe08ae4466d4360ac3d2, 0xfee0213, 0x5fe5afca770b36f4fde4199769659db4c38233b6d31a),
  (0x599d87d05b2035483e62be3285356e2585a5877099b9dae56e52c4e676d62ada9bc9e9a51bc6214, 0xd17019f7f3c0f4d999579d3c04b9a002e682fe3150968d99ec71d3968d10adfa72b9d11e1e7fd41, 49, 0x135bae2632d42951a9d79e248b0fac6be2fe5b62c),
  (0x4b29d8ec93d0fe3907d75b096665fcc9b7c37c8be145796eb7e2f5031428fbd92e7878b31a6032, 0x15f1d65162a47631aa6d9da788a57defce2fa163a06a9ab69b0762de0ff05a7c0a0e42ed62709c, 882648, 0x317535b7ab52205749dc062539e1b276188efab7),
  (0x2a4a39e38f929269826f321142061ae132382783f66462d2e937b483b83baacf70d11955b, 0x3aba128f718ea10c54ba9bf89134a67b36672ca7540e85030ec7ae86b647c0d341ece1cd5, 40, 0x953773224d782a53a3fcfdfa5273290befe73),
  (0xf7d657ca0f1553d630779eeb8b2937469eec81d95f51700903d053188b6ed60e72f4b09, 0x29adb81c01503bb19a4c0bafa2c1b8eb924283d52074853da947f30fbc520952306ceaa, 0x6e0b49283, 0x1be0ebfc6577d93aded0adfe56b498fc315ea),
  (0, 0xe683fb1de2f28647041e2f5af43720489f0b2e2480700653ed325fbba6b54a, 16, 0x93293f7c6e482790cf62abd567d4fddb),
  (0, 0x30b255011b86c9974b97a3eb56412a22d1051baab2e287f89d2c81f1e5adef, 935175, 0x2e9ca5f1ef3d8c2b0a8cbc8b507e90a8),
  (0, 0x33ff7b1d79784de1534d25d7672f1718ce9b04fc44e901bc75cabf9cb, 907644, 0x2a66763de2c831ac79dfb12ce8e35),
  (0, 0x6a5e0a9e3f195e8ccde6f1fcb9c6768ec478fb7bbea9d741a717, 0x11366a4128b4, 0xc7741f00dbd1c23772c787e685),
  (0, 0x1cdd75e1eda252f4e3149f786b07c2696ea7172f7, 0x42a393, 0x473cb66098e8670a95a8c),
  (0, 0x92ad44cf12bd5d4a95c27138861800546fb, 21, 0x53b10634e5522698de)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x1a4b4e644d3a36dff9f64aa6d244292fd7bf0b40ad531cb1637575acd40f2f276cdc527c37cd5d5862c1cfa891b6a6cf6b78dafa52c6fe862098960e702c2aaf49f01d80e186ba38cad5340e7 := Ecpp.seg_prime b3
      [(0xbb41e9b2fde4c7d94a58a2e60652f070ad997f5b607789bcd5448d820e4026411ae60646257d327fedc6a475c3ecf2467d78e539b0f3eba8440ca7b6d3e538450631f0ec3cdae47495919674, 0x166d93edbca10aa869dc281ce48ce7334c39eba964e6c4332b79bbc9e20c3592e65590645b6f206279714a2117849883fc6db5639edb0ec31dbbe5915f719ac3a081cfbba060e03f14d96e1aa, 0x79a7e5a747, 0x625c3af9b76e20aaec75636f03e87ee0afc0a0c8086658e95ec8281adcc562163063b3ff0456c),
  (0x2797639f316872ff55f1086dba95460705bc55a66ddad49e76d6dab7b1fb7a8cbd8c663d841c1beb1ce6f312aa47f06c9fca0e4ca96e871ce9c1318c4e357ae272a575dbed653a6, 0x14279ab231c425966ff366ae42f337446d680f4bd6ccbc5c17454883fc686356415d593d81e4cc95e09b2eae93b8492863bda53af31fcc5d9a2d62a01ef8778e396193491bd8601, 43279, 0x2819b1bc27ed5c7823f448d899d2ba2e4d7256adcc311a3afe73dce3cca0aeb53aa30a0e),
  (0, 0xb8fca1b05e559bc1f6b64f12c2983ee0de33624a2ebc41018bd24f69c1ebce3b61ba1aa1aac526f43cca9530c3b16b4a87195eab99b5dcbdf3c36c51a11e9c03ec012e9049, 0x9c3c9cc6c1, 0x44c68e1de4f629d08de5262953de964a3f9e5044263d6b341910004316158ee9488c90),
  (0, 0x39dc5c9f50e8ab477ca61504830a4e0797a27f5e3f655cdaa7d505bf751a2a5552943c4f95738c7eb34449145e32863189f6ca1d2c45eac5df33243038a0327f8, 0x2937ccd, 0xdc08b12ff4dd963691afce2384b9096227e74fc93efa20bd80f3d3b35fafa7d24),
  (0, 0xe0ec162ec3bd7b70edf824f3280798ab542632e0ed82fc4f3e7cb1a6943d08958f9c3c4ee18b47165ee7d42bfc87cae25b2cc59d7998b6650825109bf8, 172497, 0x16d3a3e187b469d8121d0c638c2c5934a4d93e627de9c350a163c7ac9e127a),
  (0xf74a568d82a15a5e03038524a1b2c6b398cfbbd287a59e6ec3c8ff194957b41de109c20c8078502c46c9eb9a81422db50914379b66a54c203cfc5, 0x83f67bada26fecc3b7ddf8d0793e99b0063bc887ff71ece00be09ff81ec6504cd17d7378815d6b3e14fdc2448c411386099878399e52a59269543e, 0x5ed92c02f899b13, 0x416f909f239f724bf485df1752bcc6d0a5efc231d2b99bee8cab70c3e7de),
  (0, 0xd8c8051e24ff8adcb9b7c07da57e2857c85854c1635c6bc3e10ef8c378520c17dcdce4e7f311406f56ba68be26df0aec840dbe8, 0x28e68bcc, 0x16ace403d4696a6f746557e4b50be9b5b9900ba6cd7c6f201cc45)] _ (by decide +kernel)
    have b1 : Nat.Prime 0xe6ce62c9a8af6f75b6fe9671aa2bd859a79faf8939fb538c5dbc517b50f902277cf9878a387e6a12d2fe84b0015051c0eb5f7b3de67e41043f870aa6bba838f6eaee5ec96700ff16c87434dc53651897db9f6b034c317eb1334868f09d := Ecpp.seg_prime b2
      [(0xb6b279c2ce01d8052f296b50cf93f918afebb6f1d4e14521f1599f16b493dc076e18d2d44337d523e635390ccd5c8accec4beda3a3658363b7632a7e1b7a6ad8b412b93f01c3cc67c2a17659c3ffbd658ff43aebf8bc16c32cf054adf4, 0x3b6e6029fcf14d81d1b2aed797544c4bd80db8226d9405e9e8604136233c501a93c791c4798911a361f3ca1e65cb63cd316b46fde3598678f275edb2b5ad759a6705b730a486d9b7023ad77577f486ee35046e5e14bd7b24f5cf6b6779, 0x3ad96a4c, 0xdd281e12cc1f7872998824f6254b0ae2036cfc18782c8cccf39f48a769d9befe1e1e6a407d9c9b1b7b4a97406226f),
  (0x31c480de26d976160ea372673f0cb857e1557403eee0390b7bea6c0b0d3339cbcc2402328c527e10047bf255a1270674f18e7b5096540c6e8f3f9adbace1aaf5d167ef14f9bc5d43fdadb9084b0a66068f33be26060da0effbf, 0x11430067b0b25c6284f50536fa46b9b561d901915599eb3cac1908fbec408b5e440d63aa03c786c33e13c03dc6c8acff304bf987a4c26b789a492075d85b38141991834c893849c2406cbe29f1787a2320b841db42609c9aec6, 25920, 0x4366810037458e6c9591ec282e2d0cd4ec08b5980c4392d8b9f8f589550750c1e0847621d9eff5b0508d1e832f),
  (0x76d996703f87cbeb9a64e87ba2c1ef368070b83ac53efc2ae37873d67d2211292d9ffa7887dbbabc14a9365150d6dac47c478ff104dd257e44053b7d7542413ea293300d95a4bb6bc3b1f786ebcda5d5080713dc128911a, 0x6e03090641378b70ea220173390ff27bf30281478ab38e296fa0d5c49d6f10600a5ae7c74dfaebfad47f14fba159f82bd1e7971d65d89b2675b5cd978ebc1418536a4f2fe96faf3233d1772149148f49b29483a529aefa3, 5013, 0xadafd031d5f9bcadc80b099a576c63be36c4f9651dbe183362c9b7536cbe7b44e82cc70e75bf503320850db2),
  (0x242f6709c97f5b2e3c1f201343c552229306479558538d92d9a71875f35a46fbd59f6f58deecd5693adbb3237ba3612b22be4ca867fa218701bd0a7cc2788df4511d39f1d7208aa54dd7f98429b376d6c766ae7df207, 0x3c442a631014916bc27f22265931a84b7681d5c072565c7ec7bb1ea94a58af137b9bd0423708e081ee61d292499f071369e9edc0713f6d75d901350355771310543ee70ae62decc2b30fe1625726f2048892df6efad9, 0x5a3d19aa1, 0xd9b07ca28783192adf04a143394c6988d5e2409d3995add1737b97a28c39b531368cdafb2a6046280719a0),
  (0x10991f2b9890f1c81e0d0b03b1ad2170b0aa9bc69cecd643a2544bcf5cd7a796766e565828de62cc69e2f21fbda299ac98347a46b3c77a5490a6491304d32f6d46068ef8025473720169d3885e4fcdf169bb, 0x72e53b0ec76e9a4beaf2aa2b1d33ac0fa1f6931632a8a4566c26bcc721cd987510da48082436d57f86c816b2bdad9040afc4289d977b8f6b19abe30069903f6ebe1e18c18311beb68220fbdf0b4a6c1466a, 0x10cf7fb435, 0x17463598116bc8e4f5dbcbfd627d1ecb93d90e6403dec321b26e71bc95b6bcf1e03f6a9e95b82ba0548),
  (0xd9f32ff61560a3c3b5def3bc835b82ddde222a89befcc94ca103a8a615cd71ba59c270d5c43b5a72219ccdb44c0da9ab33da339b7c3f1ad01629affd0d120717ee72c4167036fba3ff31b3a912, 0x731ee2a6d5d1482c1ad3494f0c1fb1ab021e99183997c0678495872a2aa48916624e9dc3c26b8c0f8ced8160e674b733460496dccbf3414cc9206f327104efe897e85c968c676342c8f768dc2f, 213, 0x4e188b31552f4191cb520aa4a68212f08afd7e398cb746a9b3e792281be29460596b266c7d636c)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x197bfc4ccd4a3f9f955ece2f74193ec4b5a48e67821ac8ac8e5750f7c9f1f8c326b6209374a5a2f0009f970dea0da27e9d862bfb1942d65ecd3b8b80de2eac3bb38ad463c7ea04110cc02ad108ef7aecdc0065f0a5e849e635a9d7aa4c2b32c2ae9ec381b669d22b5dad1 := Ecpp.seg_prime b1
      [(0x576e92b88c091854c8c5d22bfbef0bb7113721e882e81d8b7233cd31c0a3155b08dc3becefea93bfcd7081a3a99dbe7a035b0231ce654c69ab337e6277db8310f1c98abd0f1af8c0d169a42f7444203c6ef343fd38642333074f7fb359733b57d351509dea9757d1911e, 0x181327cdcb3843e3f723505d7fe394b839658c9a4954bf2bfe774767196ed59c2e0f7175165d307a899a39a9b9d800e65c4d4a7baaa47c4c0df869cfa1aac4775e16e090b14404299498c200d6f9314fce97a861799005ea8eb31cbe613516068cf71eded43ce86e2adff, 0x4f295387, 0x3f99b1d5b3c8e9af699943a513ec2cec6089d5bf877df1207d5adc6a0fc7a8f6dc775ad14b03be8a7f9421b579c18cbd095f091bd92),
  (0, 0x63a138c2daa4d669d6d9a2a508f0a91ad53c1530e3b139d90cab74458f2e890e635b3abd3b3f0943e4bd72e54fb1dbfb41689b028ffbada8c6e4d313ee4cf8d302b0099f5d85b9fc69bdcb4e812956a49a82c3e93956a2df6c643ca33dc452d1d933836276c9, 181, 0xc8116b81d53d7f1e6a0002799bf8b26b89738eaa55d6f8af9f821acdd44633b0aa60e49df414835a255ac5fc178ba5cde2d42ae),
  (0, 0x2451469f14b803b4012470573da04758e157a1072da3d0be4e1e60bf1a51eb1d7cfb7c6b25ba15406638d8bd10e628fdd938f71ec26f0903f09dbbf22c4578f479076d4699e855a86e33cdf3eb648beaf9274a0e5ee49c19825f49e41b8c426a7840e145851, 848559, 0x5f6382b3b937352abacff85f6353ead7f4a4e400287bb6db7fc65a44b49e07364c2e7acf3d6e5bfe2aed299e00465109143458),
  (0x6d7104a7ca509f2a8408bb9aea8332ab87691d2825b90e34505627a728b964918f0a420557f8d99acfa4cd9f61e32e3fc0dc35c115e9dda45bb9229529a0d1340bb591fc7f1e94612cda9f329b6d2cf0f042acec3b9844ff6fe620e7735b1a7cd8b882, 0x8cda39449f7cff0b36a3e4491608bf2ce8fe3277e52eedd9e6268f72028140974a7fad06fa218e2a47cc033bd771d0c1531ddc0c51dc8218fd81025e0314e496bab6a0b1b6e0043f2e3d7a1ed650e57f799ff3fcccfc783d13ecbdc3f0c5606864a247, 6092, 0x8047081f19a6e633090dc08681d9057880528458d49623edcd78c626a458cee2baea24c150638f77629ae5da9039be481e3),
  (0x3fa001fb2119ba3154fd3fa24d2c28ff9c9535c83d6a74bcc98e72fd5a33f61e66a760588129298cff1b983e9328d218358282f029351db3bc01d94c7f0216697b6baf841d643eca97d9a964637773de79788f21c767594f9088f23b9331cc49032, 0x122ecd44ea7383167af5c50ee2dbc39ff7c892f4318b4973361cd7dd856a00ad49e7cc36966b7cebcebc2a5d15894c59ea8ff6cae09e87750fed3ed7047ef77ea6336947b744bcc8c0ea15ea633d52b0f93db522249d6ec88cef63d81fbf59ed2c9, 0x6b6aa293c, 0x71af4cfdaf3eadaedc8ba69e320e1a83f7473f5e732268a003fcc573709d16339105f0a094a5f110ef64c5892cc8b4904d)] _ (by decide +kernel)
    exact row_ok 156 142 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x359b771431bc8ceaf := Ecpp.chain_prime
      [(0, 0x345a5ebc672da64b6, 0x1db0d347, 0x185152e88),
  (0x7a502dcd6, 0x166768d74a, 19780, 0x122233),
  (0x5b28bf, 612751, 476, 12467),
  (8872, 7689, 48, 77)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x17b59cfc54a74b14235cd31edd8c5618330f3b39189a916db2baf2634e805201bac5cf3a3791ca1437af86f1e7b9a594615 := Ecpp.seg_prime b1
      [(0x16f519cd16e7226fb6db7eccdd258504a2eb35139d7bf00dc9b6ce1485a78d1651beb8b2534ee281be3d49519e33e87aed6, 0x37be333c2a918f1f66834ac22073f6cb1e651b09fa6c2bef9492cee7a80fcc35c1d8b9317186c90cf8a8c49455f66fed14, 0x45482cd89, 0x661dd17a869c8a7729c4f96e611cb8d387de61ca6a7397a852),
  (0x27d36ea95842af62018776981d28ce3539ecb99df9f88a2e30963c501342ab087ce23b4d18da385f861ab59450, 0x111b57a59674762aa42362557eaaba2c6ded6f245e1f8502886bb92c155628097a7a1034b6ad69106a9262efde, 46, 0x1afa2f9ae6e8d3bfd5b65cf4ff1d2e1c23f8a61b1ee3f7),
  (0x16ba815010b67b9d29599125215be650ba92be917f914a3e7e817b6b910209a11fc6bf1ac19695e8311bee75, 0x1c21ee25863dd764d7f627e725086a17c5f9e799b45cf22ee159472fa304835aec11c1d4cf3f70c93a62edaa8, 0xa9cd3242, 0x5e7283c0a3655a704a855396bca950d7ac468836a7f2d),
  (0x2cc88f29390bc00296bf44a47a2bbfe0dcaa8b4db18351b2a42a2ded95e2293b83e54a4c23b7f8343, 0x2ce0bd9a0bc05fd3e7face0caaea8c2eb0d10c4500059a2766e277408ff52d234ffc2d555e9e36d1f, 4, 0xfe5bd693bb3983a2f389fe2a0eeb325086201dcb),
  (0x3074691ecbcbb1cc9464b9c850082b3303ec2ec57a7e8fed1e07ba3ee1716a86cdc3d0f43db7cead, 0x5eac64b792c4f595c58447839e28ff3df68b4215fa593b540f69e7be3e9a7b73421352dd5dd7e1fc, 0x6cf7e04, 0x3a8f037ec8ade1ba4812447f501aea4393d4df80b),
  (0, 0xbf7400e0d4f0a3a776dd6aabdaba4c5f23a0e8f2c9fcc67e7000cb12fd30a476237c9378a, 0x68a684f, 0x1a6115632f63643e0dcb473afa5523d662ed12),
  (0x11fb89600b139d04b25439e5a3ce7e28071843212be70b6b7f2d96627306f1846e0, 0x2946f6607be9a40df3c9480c85eaa9d59571d0dfc79b3c307a80b5e8b0190aa81d6, 0x46e4cb0c40, 0xc0ee571be80004e54cd57463e32a05133b),
  (0, 0xe7046c64a0e65eb3f5328b4883483abbda1a0c4681325bea549b9e712, 108309, 0x77b271fe13b03cec65eb6882fec44),
  (0x524b4ea901b361c621b593c99a99545d24a377b3914e93abd2bfc, 0x84c820573504209f6eb2942cba4dca27fab8a96a1e738dc258446, 8, 0xc731626765d3d43f031e23d5573),
  (0, 0x505c5e4dc096e0b9e71b6e85b30ae59cd467b16acd46ec67421c, 54532, 0x3e8e2d028159d9a236afcd0d7a3),
  (0, 0x2bacbd9970a373f223ab4c175ae3911f33247d775525cf61, 0x845c8c, 0x21f9f0fcaef9f09b6af0ac6cf),
  (0, 0x5c9ac121f576627a5f4d6dfa7533cdaa0a46fe4de5, 0xb5a66f655, 0x7333790700c5d59853da34),
  (0, 0x22eee97fad204c9effb6709ee04f6d6997, 0x274ee19b2bd5, 0x1ef99cf3ee0f4d1cbc),
  (0, 0xa6f42dd7d3a8b84d6ca2f4, 0x72ca23, 0x2e51476d704c)] _ (by decide +kernel)
    exact row_ok 18 143 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0xfd02d5278f9bdccefa88bc610ecbd26318888b32ae23afa7f9e78fce47016716ea229abab0b756a3ec7db := Ecpp.chain_prime
      [(0x15e052ded8cb3b92f709223ad4d78272f013d8e4b16ce6aefa840c7c2ad0e4b0cf5901c04c92fbd8a639c, 0xdd2a5740d0d4aba208e286c88ecc3ec8bfb1c307beff05582504b9d164c6ac3a9f1215efb885062fb31fc, 0x819633, 0x6586cf79a17bc4abfb09f32217c6cde2cc396006f0),
  (0x19ce0a8bd26913859afa74cf65705e1b7d2ed22bb123df7853c106dd56d88bef22b7cebfd4e0a39f, 0x1dd2e872a354962293b7b50b08288ff7a0b2cf331671db4ba744629a5e429904e7bf6d0a0fcee72d, 0x421491bfa, 0x1081e9925b673a25829ddf592ae155326daacf151),
  (0x28ac35af9b10d73d78838faefd0f7f97f01b457cdce5b749634bc086ff17ac9fba9de8f, 0x101ee987255d636b402d1a2151808248d94426e4de0730acfe0f2711dfa15a8708a43a5, 2, 0x2c06ba7d2be0eae2866255471e61773bd659),
  (0, 0xa1fa156f206dfb60604c190fd9ed8c785e680631c5568b6359efad8e66b122ae3d1ddb, 592, 0x1e03695eac890392a028db1536bb274674eb),
  (0, 0x42d64fade8fcc8f43eb0630e409d330fbf5ee86efdf643bcf0e9d47417b9fdedba88, 0x98d262b1, 0x4590ed89575a9a6c6f63866709895335832),
  (0, 0x1f8136b0c388c04a1d4b33ea045a9c6e7b2e0795874aa2709365e73d0a36e, 0x1de5006034, 0x3c4fa7560256714f7ad1282c7f400fd),
  (0xb67bbec033e48f1c33dbd3b4d6cd2da4eb098ead337bd47d3f5, 0x3ad8938222cc507583a3122f0f8a0f8d252234e5e80139e4c1a, 0x12bdb4, 0xa2b670227310667b1f28536a5b),
  (0x6a831806586594c243fe3095247f85d55e0aedfb6a7ceb, 0x11989fbe31c28db34cdb265f85ae8f40f52d15d7af80fcf, 15688, 0x6119c383a1dee32a78a822c3),
  (0, 0x34a420b956cedaabf9f9d31a58bccdd269a9ac037c4, 271, 0x4752529eaccc55da02aab4),
  (0, 0x124d2efeda140ea40d1c97b4d4c220ad1c57caf64, 0x5e91df, 0x54b4afa85f908348976d6),
  (0, 0xcca3f3860f1e1b6e0ab991ebceabeaab769, 1764, 0xe8fe23d00a439cf665),
  (0, 0x115fafe1456988ccc28436240918296a2, 127197, 0x26cda50d7367898d4),
  (0, 0xf200bbaf6c7ad6dc1b98ed224329, 0x21cfe7, 0x3dacfa29e7e9b0a),
  (0, 0x3dab82f81a7e42dc0fa35b, 0x9a93b5d, 0xbf52a29516c4),
  (0x987cea776d608fd5, 0x9f3786ddb0624054, 0x197c9bf, 0x3240910e6),
  (0x56b5d48638, 0x2a47d98e65, 176706, 0x1eb8a1),
  (652556, 0x2d1d44, 696, 3461),
  (706, 2672, 32, 243)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x8993be3581e475949b02bf4169a792ac8b6fc5892d8e2c8b514b62cea15c4a04f1c6224543e848f1feeff465d068b744f6d7d1401e57123cdcd27542fe1 := Ecpp.seg_prime b2
      [(0x605b5f1ea712ab87dea6450396c7d9df8850fdfc1c70e3f8b6d0e09b4f391f409f814bd46441bb51656b1a634fae9576d04efce79498216c23660c36060, 0x2496b678b154459a9af4680311ba191844d283bd28fc6a110df467a2b64f83c01551bae98b2b06c9030cd64398d788a7d9d489318eecdeeed41dc2ba54c, 532, 0xdc31ab2922487b7cdec9ecebb20177c5125473dfa427e8506f42ce472501d3),
  (0x15877cab0f4765bcaa8e016d0f25b9caff19c40414508eb81299cff75514884c7191256df0f61c49d3e6632e1f4a5c615fe8964a979fd8a0247c898d6, 0x152bb1c6d8c9f9dee9a2adfcfa86a98eda281573b0213873dbf8a599382757240ecb6ff4c1f263f4c2b344e8f7913fac32c364aec2130c44153c3aaee, 0x2e8c82, 0x411c6ec91075ea2d28190b65feb5640c65a6df67a6e0cbda2948b3670bd29),
  (0x1b697cf3e44249cf7feacae449a28e959c75e61e465090cc54421278f886699ca24204984e1b9967d422ae4524d7d047ab0731ee1d656d0f581, 0x11fa625f7e6fa1d933eebe40652c5605bf5042a439fe0b20e3b716515de04c6de17a075a1d026cfe2b9a35c2fa9688938f497b75228abdc3776, 0x26296523, 0x13f92d805829a2fa8567caf8d53fb126128f3a5df7e6a0ab999dba10986),
  (0, 0x28ba05325ccc416272a21f050704c1befc6c5bad4a0a3c34a61462921ddf195fa53d1f59194d032dbc015316559fd6a5625a05451953, 51547, 0x8f1fa209a31b1776f0c4342b10f72bc18e20f18620ac416cc3581e),
  (0x4492d8c76056dcf802256e73db40bace2fdd957ec98ca0b420eaf2a092fd1cf7245ac0e02dfc17cdbaf712b7e6dd15a1017c92e1, 0x192f7b994db9128808a47822d650537b248cabb15ec3c5fde7a89bec3ed0c1f171b1716a0c68544e0dd073681254dece444530fb, 0x1d49a0, 0x3bc8287fa986aed70435f92b0a4d87909404b7559d81abd36e437),
  (0x8802a3f76862587dc7f8afb5a1df9307d8afa56986d6da3e987af9bd6f91f37c0682e3a95e41a897e57d13f2ea8dfce486, 0x13d090b21bc01e8fd37ea88f99d24458fc47662d1938917228145a5dc513cdc3b196536b66aa0b56078879423f9f181ea68, 332, 0xcb02674e0b1c334d7ab11d8f10ca0211798a067b32bade2d4b),
  (0x21fef1bbd17329116137583bab3ab5c108a87bb1d56f64ca203f448edb15343f70a4a41f555f4f3291b59242eecec70b1, 0x171ab6e0688f9fb9c3e8e5e2b7b2965ab55f9dd76a48d621c7456370ffacae893d5076025c61d95949642ec8328ee37c5, 0x51d75ebc, 0x7a9b860ab3e58db457cf3e82beffbbbc9d893a18a131109a9),
  (0xe278ec77b6c784a3b3357a5559a4ad137f41da61bcd33e74a1483c6f6ffe6c3e82c00db9ab7ad04b7ea8a7997, 0xc89240914eac64e8226c4d18ac402e4dfccac588a408dde36566e99f43036ff6ffe97111511e54e6e6f3d90e, 22080, 0x4313561c8d382a0735d403e7ef97411b26a224652ca67),
  (0x23d19240f4d4fcad051ef2f1e77dbe7fd68c0161026bcc2a906bb64ac710ddf2a9bc3557c137aeaacc4cbc, 0x2cc84dfdf71d688666971726a5d998de7642662d5fb2b4885a7d8b72b3fb21b374580b63979fc63e7dd6cc, 3, 0x17ab7aab3829f140356b7b9c5698aea8da4ec6a4dc72)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x5c370f554228861fac7e47a09111c6f5280b2e83de70fdb3e50c32aa577631518447c8b3003ad9131486b9d65d9587ea249ef974f797f68e4830829415b4652101919d18890111ad8d4615 := Ecpp.seg_prime b1
      [(0x2db1928283ecb97584739f9a8cdc1e804f4804c6b9c6674a501880f1b24fb0ffcec1e16ef0711c842491e4b8c79b76c2ef264befd09660966493960c5bc4712b43cd63725be37a8dfd6b10, 0x206acb5874ee67fbed055e5ffacdb14dc4683ddeb2d5768aac04ae5f9cb2bfd1f23c187d746e3659e6d4e05626f918dce5531fcedb7f6fc7d1e9841d90bead8536d746eddab93df3168aa9, 105, 0x315bf337ad4c1af44d2cd200401ea6b50f2e1cdef936b3d66b33c989444b957babd32b605a7a),
  (0x95cbdd36c65d440c195c6170f9314ad57e74affd420223a4d1dd284c795a34a4e77affb3b2ff7d9afd231117a1b57e53ca0e49bb39bf2ffdc34b5777b5e8b1b635d8f36ce6c64ff3acab, 0x46ce585664fb2da38c036c5f0e465a456398e529d3facca83f603a9f6ba6b3619158ad0f0e6ecd4785e79ceb1a4854d48315c549f8ee0c51557446ae23c420cb44a8d5229384fc8f6f7e, 30204, 0x179217ff1d1eea0cea64bc5836fe64b776280f175c63010ee9b477613e72a41fbd08a3d8245),
  (0x37beaf920b9b47eeb061b614256903299176af2342e47b5beeccb781eb62e42c12d87120bd940d99b5f9dfdad8620ca4f0a840c90b3e07ed04aa42e2bad459ca7a1bcfb2a42d44c5, 0x7da3d16e0eaddddf6a15e8e5fbbf6c8460cee685c7e8b31b663a9847b6901515ccea5b504537c503bd1d5470e3834f00c98e70cdf7abccac28dfe54fef3411be6871cecdc6ee447e, 60112, 0x13e374dc7b3ad9f008de95bd43597be358244d60fd08eaed8e7f743e0f680054e3d547fef),
  (0x1ae0237bdbd3c14fc48c5e7c57b386d5988ccb51e856c0143fc27a185a35be68f013bb842ec56c7857478d5de0a7fdd9e50354c2e8f3d1c36803feabe89f16fb77098c8f8ce5f, 0x772f46374aba81d9a560f3b7f52f284a850072ad11aaf29f39a258f74c5cb84bc0292b2eaa8827b40f4b6981d703aed79603afd44619bbf67030827ec9905be2fc28dabc7ca, 0x3f987fcc, 0x55092e4a99f1d05390e27f1f873bd15e517ddfdc3525b6edc10dc06f0c96fe1dc075613),
  (0x6b3b284a0d9da959473b131d691be5df8ae27123697f830d4664319c414c4f0a689b6e12d86bcbd2e45b12c2dfdbcf6f5136d3ccdb87b2dca552cd057ee19dd870dc1, 0x6a2ecd47f8fb04490421e37ead4e57abf2a2f9244c98787334b2f7e4ac46b3e5fdccdabbfc5b08073c364c2e1fb123fba91a97112b1988bbb1df0df786125496baa9a, 1680, 0xce1159e441871f3ceb7b45e17aa3001b80485cd95d7fc80b00dc7de4bed2c5c79e7),
  (0x3d7102acd5127e65956b29c56468fba22ce8fbddcf118ebd2cf8fc276102fc79c33ea07dd6ca1a5690757e76a7e46b237a522312e8da8e94fe4e06c08283bafd5a, 0x12b7580ab5e44f15f07b70f2fe7e2e9a5c77111a864a150e312603fc9c138e306fab0954427662177e23bd3f57ae6f574c1dbe7b2d76c5ccb3b1603451dcb0846e6, 72039, 0x1c5ed675665f79e23b43f3feb2f604f2d274af2406a94cc97e4d07b016719e6b98),
  (0x11e086b53fdd2c726dbfe7a785014f37b95e7ccaece1e638078469597c1705c89aa89ce4b5b389a90a0d5bee5c0be451d0c5945388e653d947ef1e588070691, 0xc11a5b55560a1d65b916fed0fc2c75ffceea3ebf90631e704689f85228682f04d59f26c51d29ab6556ab654f187022d76446d1d17fba5ae4a54e0467b800d7, 8836, 0x2e84a500394714b83b101eb2666dd495563402ee7e8f5529de037891634ea903)] _ (by decide +kernel)
    exact row_ok 80 143 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x17d81168a61be1d144a1466cc6b66cd8473388b2d9e87c4e011331af7 := Ecpp.chain_prime
      [(0x1552bc4ec4f1a1049dfb5aa0848317adcf0cda4c784a873c275044191, 0x6c9b3a788b47ab140cfa218d85de913581d8288c4710cb3a24a1e423, 0x873fb499ff50, 0x51a216e7f4c46677e997cfc1662f9),
  (0, 0x752c8f0616686cc0fc41df4ee7fb79bae4383967ae0, 0x62e75cac38f, 0x72e3b0508d12a0525b40012),
  (0x578dbd207472afa079b46941ed5a0587ea, 0x2794aa9709d0fb90c26e6655dae87af699, 9, 0x357e654b827f9a88e6),
  (0, 0x277d24bb3a195f5dc5f5def856104fcc5, 6301, 0xd23b804c69b4e87ca),
  (0, 0x61660216b3b05ba092bd12f2c7ac8f, 5007, 0x28d8a35a82d80a42),
  (0, 0x33416cfc0f39ea284478cf09ae6, 0x1e2857, 0xd3fa61803dc3da),
  (0, 0x20b493b55ed0155e72047, 0x2828ebc354, 0xdc490fa725d),
  (0x108973a67a65c, 0x56290be415a7, 0x8f0321, 0x4415fe4),
  (0x24d6105, 0xcc7d85, 524, 10621),
  (12171, 28880, 72, 1151),
  (338, 482, 7, 134)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x5054a646a696593521cf16e0e05ec5f1f4a5563392a5d6c4974906117cb7e73e5731d5aab277d12f28b72898e69536da6ea66b11e891ad8d4615 := Ecpp.seg_prime b1
      [(0x4292e703d9096bdacf50510729778a915c0e4c27e104dad645f28140524bde5490c2d4e8c38bab982abf0350f8b1308a69e07c8134aed732128, 0x2e1528d9dd6ec58b2cb64253d81d43f69b3d8da07664a4b76a4ed6831199af0145305fc5fa308e2727605009c8c78cc2e137d61b381fbda137f, 28, 0x16115124b4ffc6b301e24e9f555278120ca8ff4b6d47462fb712c573a8f),
  (0x2caae29edc1c3915f57708abd3ad968d59d0e98ccc125728afaa78dde8be6d1834ee0d2a939bef487ce740ca5f3dfc2fd129460c7b575a5e90b, 0x17c29fcc9b9ea7b822d5c0eb0fbd05affaead70fd9d913d21775417c1fedae15a61a52927eee5c5a91715b6b0e56d7b55e9b895b47a066036c2, 0x37c46864, 0xaa812f770e536783499fd1e21260ae981bd4c68f504e4ea2fda459535),
  (0, 0xf02c203b02bdd170e5a0a2d1e943374e106289acc150c1e7c752dee38272e14717e514059771bf10ec5e35a82fc585ea80a1ca06c7, 0x3667c71b2b7be1f, 0x485ccc0e9073c14307466aa6aa5e86dbd22e3da21fdf290a564536),
  (0, 0xd4af61190a765acde2ee71f3030d3321dfc09f917fba4996d7268bc76f38936e37a0beba0e3fac5867d597af6ee6, 13, 0x512acc3ec82f21a4f197cbd445c76f4ed97999c2e8e1a34),
  (0x33c27147d527c60ade77b2d9b33ca63d766741066b4f3c89f35c9c5546256805e8bcd5c4227b79f9ea40a80f7d78, 0x1b1fc0d2d588a4e52b695bf4cad33452d32f5f3b497ccb90e66e40126770ab6bc4f38650f01383a47d511ef9a71a, 450, 0x1273b1697830510cb26a0778fcb8efb695e0284f89cbea9),
  (0, 0x4cb4c3c92233e90128001d508378f567958ba2484d6c064d51a3b53577d0acf2be8c94663f96a59d5c64fc8a1, 20629, 0x8b410d2b131d24e8815402f43cb35b3769db9aa83bbac),
  (0x5713c87bd0594f2475795ec4692456e8abfe49ef3f59f3b36b02f60e950c4e36359de7a3df4b70fb523579, 0x4bdcfd83249a911b501f550708a010dd0b0d3561b039c4b6533e7bc3933ab4037a2b2434f9370178c18896, 0x83f8a1a290, 0x2e5006e0591abf00be9ae93b735624068194f90fabaf),
  (0, 0x4c17bc1f977786dd11ff255da1e548b68b429fc11f304311ea8aae74e0ac254994717f683192, 57168, 0x27a58ae99578ca9358fd1946f652e64f32016cb),
  (0, 0xf97564ab39767b65958c098911622bd3da8ec24b96696103068053a3831593cd287bf98c, 0x1d1d5447, 0x3445cab4aadbb6ef3ba4d3310fe1cc39f031c),
  (0, 0xa17ee09bde406e6a8e9319ffb091ccdfcff3b65fb6dfddde707efd2c5f4ae5dcb, 0x7109d7101, 0xd4623da1b0ac186a558f4bf004f05ec5a)] _ (by decide +kernel)
    exact row_ok 39 143 b0 (by decide +kernel)
  · exact absurd (by decide) h3
  · have b1 : Nat.Prime 0x8ed16ca16b5102ff41d456b70c8cef3761351778a357b60bb80cbb731 := Ecpp.chain_prime
      [(0, 0x4f85fbc06d11ab7bbefc782018dd02fac41ee69f144ceeb54a0a25ef5, 0x2f31ab0, 0x965848fb7421cc35585ce1fa65cff),
  (0, 0x16cf0329bfd7f5f0d60aed677a0d10f69df3b993b51eb64b83a, 0x148fc47e04cc, 0x751c832c515c479aa3a980b9fb),
  (0x17e94bfd224bc1615c04c94a2a06a71f8252164, 0xbbdc028b1540c64f979816a0610462ca89f739d, 0xd46125fe42, 0x6a9ee7e7ab748a7c9c7b),
  (0x42986b47fd8e217fb14a84e0303c8, 0xe487ab81bb772e3f543304f32e1d6, 66, 0xe87020518615f23),
  (0x2743fe822ac5ff19f8d130899239, 0x11629e36c39d67dd7a284b574e23, 0x6da7bedeb4, 0x72081c16afde21),
  (0xe41c1173e64ed1337c, 0xa4b6739284d539738a, 2, 0x6177736c15),
  (0, 0x4205665b78489d0472, 730992, 0x3cac6dd253),
  (0xb2454e07328a2, 0xe4d1b799e55d, 0x1f38265, 0x80bb674),
  (0x2686523, 0x3caf81f, 3290, 27937),
  (22306, 4615, 72, 789)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x4a178a94888acaa11c96850ae689f0d2e8b58c4101c24ed57ffa39359bb5baf2c3415cc6ce2dc5c79567359ec408a39a5e69 := Ecpp.seg_prime b1
      [(0x15c5055cba684dfd524b8a80a0ac279d150e991efa981fb01cc5e59f9f8cbf172c2e6832e1bb1f33e6a614700ebea1d30f92, 0x28315c2bf1fdc401f4b4d85144d1b08704a434788beb48ab78ef7845ba34ede79536ddc0ddef599ec88ca33641406ed976c2, 5444, 0x2f67a9d6ba7068228e2eb0c6b2aeabbd57075c89aa21044b94b),
  (0x105db91ff5a45705663b5ad48fe0d519fdc911acca3c7ffd72438654195928f9bf32b1b46cc9685d613f8bc678b93c0c2, 0x227326e81a41d2fae529cc41715168299e4508c44d952ebc1fbd3b479a65a2d16c513b0f53db8bc8702f1261ebb73f891, 292252, 0x571e66a0855529d24242190832e84657e61c005d633f0e5f),
  (0x79f7931901c7abad303050800462aadc68cdc65c6b04f63ba7dcdc48a3e0d8da217095495cee4431b3740ab90e8e, 0xaa8bb0e48cc1cf2cc96fbe8a574dfbee905c6d4793993049e0e1c5811da798941101530797a24eff3ba1cf53c164, 1132, 0x2b25b3e880e8da4d0c855ddbb2a19dc803edfe47b2b7f23),
  (0x17a3f5a32377fd4ddf7c8e1ac99e3058112a61405ae57f5d70a2f5cbb2e37550a8fe444ff09a95b13b367052ce, 0x25145c9fd1f0c8e19ef78bb7d06440f003743aa136377ec6daf6c7cb1a6496aab51d4615b6aef3b39582cd6a26, 20, 0x16598ae5e62f89b7f6564fed4b0c4ce97aed3ec3058097),
  (0, 0x208e74c940f1bdc1097a9ae7ed8f6dd6a31382501b8856ca42644621c86138babac84f209cf75e6a014fe31f3, 0x604b4726c0, 0x4ba83c245497f213fca9ea1a843ed0f2addf5a584155f),
  (0, 0x5bdfdfc9aeca9a8171edeb89c823c03abaf609f471092d7c5ac029f6afb6f195e07bd293a6a6cc6, 1029, 0x6f613fe14cc5d65acf72ee2e561990e0733f19f8),
  (0x69e9d8ea26993a23f51b5622e670c11c2ee70f6af21841f2a1a84ca61918ed91b5c749ba45d7, 0x1271ecae45dbfd175aa5c069ed4432c6bacb4b454b94873ff307945035452149fef0d385fcb5b, 50, 0x37531a3770305cfd4abd775565ec2025dd064d9),
  (0x485d2b19c90ea11ac8d3d7905d4e6c20ff311715f19fa90b2ae81c9b7e76f8777f153cade36, 0x29d63542f0655cc8f8c2b49fcf4204e2597cf9f08b5a6924b634ae560e3def9d92746d86146, 118733, 0x6f76191af9e398279338690162b8c8437c67ec),
  (0, 0x3bed7f0cf61ae9fbb10eaacaf3cb99c01cb7365f85214241b4445ce92ba6f3adafb8d4f, 0xb36430db, 0x7c2b0916306acbde89def4c918c71184e014),
  (0, 0x2021f69b9ad8407d8115b0dddf9162aafa6bbce828f3edc5daefcc2e5172804, 539931, 0xb3c3585f0990b21084959e23200a6a2c),
  (0, 0xa044fb37dd717116afa0443f6212f926eef4beb281c21080ed094d7c2c, 21, 0x3b408c77df7f82e6e6c10d03497838)] _ (by decide +kernel)
    exact row_ok 19 144 b0 (by decide +kernel)
  · have b8 : Nat.Prime 0x29231346718cd6924ebe4e855ac85f87f546eae5e0c823967d6bf6778fe5391004636c89883 := Ecpp.chain_prime
      [(0x1b3dbb6a71b125cd6e7fbcc99a2ce7cda21bd9f5802f740ebdb4ec788b701945ab3bd1bdb5d, 0x291ae54cb02c9733545a09cb8de01443624f27391f2bac017247cfabbfa0e951be0570dfd35, 0x16edeb0, 0x370eabf02c25a46e45fb812623e8611ee7ce2d),
  (0, 0x42c33f906b12b7d4d4ac5b19eac84f78f846090652cf817e7818174ba74f9b2731b7, 0x12dab4d0f, 0x6a33c0a8110a0aba8d66bd95e8ae7a1c12a),
  (0, 0x467b5392a2f8ac8cbbd75d8cf4d2717f9c34261eb9cdd56d4875e1e917f, 0x237582271fcac7, 0x352a3cafcfeb347a9b8547427ae5180),
  (0x558efe2f3834f5fa523a3de6849fccbb4a00202a374e3ca, 0x749b1b2d5d5959954a5ed155263a1b869ae4580aa51c589, 0x2c269c, 0x7da2fdc00f8cdfde19b50f49),
  (0x8a522c89838e7f8f0a1a3f7654f1de4f2b932263f, 0x268db5ac3868db4dbbc77e4f758d260a7e8168b5ab, 0x8ff5b61b62, 0x3f9ca661cb9b1502f0799),
  (0x2ad82eed28c9a24f5df1c56551ff9727, 0x441055768144db548d16b66937a8fa0f, 0xbf49277f10, 0x34c50336739308adf),
  (0, 0x1fa6f98fa2dac535e13d3, 0x59c7d83, 0xb8991f5d6f2),
  (0x44a11e70b69a4ef, 0x9d6e2a6f3b86c82, 0x43c7d9a, 0x6d32b80d),
  (0x578ce5ef0, 0x29f0f7c8, 42678, 365499),
  (401104, 49324, 229, 1344),
  (364, 2222, 16, 223)] _ (by decide +kernel)
    have b7 : Nat.Prime 0x15335a0b50bc93e926017222281c8f3bb3d9c01164896c5006c601acf6028f7bdb6999d2d08aa75e56db6d0df656c44d17479b3f9f42cf2f9d978d984f1cd4ea1 := Ecpp.seg_prime b8
      [(0, 0xc457125d22d92d3f9dff18468913b24ce021084c1f8fe9f4c75ebe1d94212bc8ffecc56af45fd31661bdedcc3495c2415bb8d9a1cc0bf87380d0686b1530d59, 0x9cfe91c7f6c9c0, 0x319cfb9bf13c7dacae354a1e84b67ed92666b0e58a65d1b24c306b558a95adb1f),
  (0, 0x1b411a8b4705271bbd92431c6d550e9e155bec11473a30665bcd39c3578392a3dc07606ae32dfd81e686f6b439821fdf8c94e3c551108ed7119, 162225, 0x6a385a713caea8d84607131a6024e66638790bf531d5bf3878655050ba),
  (0, 0x511dc3c30b27b3d355dc1d57a9bcc4a10dc3efb465e1e09c2f1bc4e41e4655ae18c647a52310b09e3cfdd63902051ee7c0b62f0b5e0a4, 2539, 0x1352928315960520a50a873460465ad94a48dad2e71706a139e52c2e),
  (0, 0x39a2c7beab637182494b5e1d196ef68ce907c3813a5ff5b1e87f7b5a64bd700b1c842fcf9478cdcfbf81b394d390b6e59dc8c5a3bcb, 0x74943ef7, 0x71c32ccb89e67fbcf60623cd5fa97bb6bbc722db1cea4fe7394150),
  (0, 0x1cbbd0cc15d6e9d66e81feef8acd03da50b7eb1944b3eb5f6e4e36bd2e188b75cace0f80088d39fde54f432038c9dbe5609, 289, 0x1baa202900447f2ff845b7df52f64fa452857367391e3e97c60),
  (0x2254c879f156de8d10d0ef87c43093ee20597cbf55cc94182d2f227f36efa06ec0ef4c096effbf1450a81e2ce91e6f489f, 0x2469334864cdc1882d038cc7863af956fa42f854b3f2e4677ca28a91efebae2e3178bd09507b8aa8e1c3bab407aceee7e9, 0x5cfe7350, 0x1a481860d7ebd5c48ddd114236bfa761638730e9be2b474e73),
  (0x436a4b4524e316027858ff553139a1160207624acbaec4eec07211873495bdb743113553657c08ada479140182, 0x6a3a3d7493803c35f1fdcbf28d5b96c5061e247686308668b42c67e084c6fdb21ea69d82eef8733dbbd6db07c8, 0xe0d3299, 0x3310e2faedc9e095cfbba2c83c4252c42e628c9c8db68e),
  (0x27ccdebb7041a5c0dc2758809b9b90f86c365b29614eb5f0926a0975960c373e5dde2a42b99247ecb6f, 0x6d35423b2acae6e8d9bc55aa42d3c13a173f324d948c8fc6a4fe0998b69770ae1d79a32f45765b38c3b, 580, 0xc8ff9321328d7f5d4669bed5c4e345d5b81f4efb27),
  (0xedfd742d5ef85752cbd32b290aa0b92b33a3bdf631a99f3e985035fda92c11ccb18fb54c78825ec1, 0x8b194af39c95f7dd5021393d26e568063c6bdb3e6ea05b880d31649525fa3f06a35d558baba94a4f, 0x179553c, 0x65a57ada6b8f1e242e516a5cfe1e53b9e1882701d)] _ (by decide +kernel)
    have b6 : Nat.Prime 0x3a5fb9cf03455e3a1b50627a3e746ed6d5d46d5d99e48c75c5774686065152710487c4eeee4ff9e4589e1a14775cd11ca0925e3141c1077f5d6ce4d6049ea96995afa662a9ec5563e153329a49 := Ecpp.seg_prime b7
      [(0x29e8f38df07ec618db88f40903fa438dde8bc8f9df9fea4a0a282c46229659a3059ab76bfdf7931d37884334732191bd2cfad31fd0a284df42ff6f6117cf0673f0ceae3e8fb49f439e34e6c9db, 0x26da71297d64c78b18250ce3be51d1261b712a381dc7df7302121eae72735331be93534ebda391be4bc6fb6772cfe08398959cb2176f507036333f20de824889821d264abe23ad818853000672, 274, 0x8c45bcd162dabcebc2967867fa70d741e1d5d380f88ef0acb9cb614a3e95fbd80613394441669),
  (0x32282127ba4988d56d39a0e384d95d6cdee60d33ca61eb35d5519f28f1e32775e316e72b6ceb092c439ef5a1cc80558921261e0d10b466bcaf140ea73fad28fbb3b52e68bf24bd78eb12e66d, 0x929e3325deea9a470291b08bd25443c4b489a08329eeedc47b63f3a9571269a10afa055dc940a3a0f6116f3ed22cca7f6ab37998cac7258a678a8f0d8f583025765e052abf5d399b5c839a4, 0x120fb41, 0x1a1ae661423ffc04fd50ef3a0219f563b67993bba1e959d0bf54e7f34cbbbb97f0ba03176ab2),
  (0x32c9cdefc4e7d759f1daf516e46437662cfe89bb4ce3232f6341d115f58a1b21b9a64c584dd395913f365f696e0d4772418dc0a1a44abb77472f2fb753971cadc5f72ff8f007101e8, 0x9ad91a03de706461c211a411e54fd3aa49557d150b4757dedb432f01a14310ce5a92cce435494960067df92c94a03fb8142d0c81bf55cbe0036c8234550ef5cd1d9465ada33e2f6b3, 5337, 0x23059dfe9956bb7e7587a7554541d2784ad38c7043e835acfec6793522cf2d98762fa82d4),
  (0xa6fd054dc735b5d6f7095f8631b13d85f80cb811cbc70933d2f5fa08ba6268fa11e6aae2d0a63c261547888f0468dfac9ca2388b1a04018684ba8e741448c5f56c3b745da7eec9, 0x13c7426832f68054e4a67f9feb1a7894e18ab201404e614687527f4110c404fd6c8814ceb1d78d937660256f4f1b7d93fda4b3ec2d7bc12e729ebbfe9d2a584459d8ebbf456e15f, 0x27d91becf, 0x4561b560633f31685079af552659e7add09033376c9963a23bf4a403c44a108863012b2c),
  (0xe0ade7804648c453ce891dfcfbf1e0e7468dd399a60edc7b42ff74a0514198a91beaaa3dd4cc197d71e2737e20f4054dc507799da1f5f6d11b21cf4c577e0e969cdff0, 0xc3905f3c4971b7799045cecb69226291bc5f83dba20f91de0e61739c7b11f5f00086b139d7e133d76731ce9500806d543632f5772f46a2cf60b9f5afe4f272db8192d, 394, 0x47976c38d13d76d350b592640d3e82944cd3ba17a0b339c0d5ddf896d2d647e6e0d),
  (0, 0x31333fcb1c58c603ae1a7f4b4c0f2051cb3673150699d53493778bcd122a7c20ba9fb5d557fd03f866d786878514af49676896a01a8b675a8235853be98872f4fde2, 336, 0x14118630761a794a644a58f8aefdf9f2bc68638eea73adb3cec66cecc5aa4b64963),
  (0x23de09d6683f78fc960ecb03b5ac4ede96dfb306b7aef5ec719bfc18dbf0c177cd3c075fa59878e5890b42f4fdb7e80776c23b6a0da3bf923182f1cd5c28b37b8c, 0x2303c05b36a9278cb492914a188179f679e5699ca23b5f55f4d94db2e35c5e8c19a0e2313b7dcb8604f70a9eeaed67c92cf665b65c59d3f856fa2bef779bc34d42, 89, 0xf27d01264a81478f48df4e44fcdcee371824e94b4314764ffcc5a032570050d7a)] _ (by decide +kernel)
    have b5 : Nat.Prime 0x7890a6405da439d7dae03bcded78193c97be1e7baea279639d65bb63925b4217eb5853aa7b236a9589f7ae71d16ae9f87c90451f3730f2bc25bc3d8fab0709021ee31192fb5aa74770be46769dba9f8cdfc5a54babb410f13e12a6aa55c3f := Ecpp.seg_prime b6
      [(0x12a6bed56207a9024f0b6607cbf3c054647ff5195f2ac0199fa9618e78ff3744657e10ce42f27bdd7490f8c887cd6db51cf98b680608cf837c9e7198fcc5ca6606b36d4ff848a440f6f704925991b7cef2b4fab45ebf54b63229273fca7c0, 0x9c36d6c67c2a57ff0088787b2c6e666064ee26b0fc298d87b9a4ae473ed888a6abb052fe3a82be65ec8f3f01c412a5e5533801ce1bea23f78800601525d280ccad62b3048d4eb74e5484d3d6fad03fd0bb912f72d7f5a52cae09db849549, 0x140c84390f, 0xd42b16ee9b88911d88c4beae575c569f5d85c7fc52fd10d6d97a453cf7187c83877089b7f15b0e6e5893d4f4f6990fc),
  (0x11e423f232b5aa6ebe92b6d27f335db744acbd81b2516db97103d2cc6d0a3496c7b819f1e21dfec9605bc90ce99ada0c1a7674d8be5bcbf0117014b1357605a0155444cacbd164adccd69fe405585f29dbaee083420972db1c26, 0x361e3fef39e3d7e5ea94843f204c44cc6ac4be41179a97093a1641077c35b768b50828177c94eccda95bf8cf5b08b66b65e4ee1edc0bdcd6b74b8e93e9011e80f1fc8746284c98c5d6ddbca020db0ae531dbfad64b0d70ef215, 0x1dccea8, 0x184a54e2c3bf1b5afb0289862ad2bf512c917f139afefe612015f460b6b7ec60124ce424bbd5cb459df6004d2f3),
  (0x2d6b18b28ea3a4561a972332ece0ca40534e7220c07662c05668dc60f4a4f63a251fb336c6e61fc0ea661b81c1c044ff549d69c6a634bffa8e1d0393ab354e52a7142235f0860adcb28dda3f2d42b7c9adc6efe44f520b, 0x32d67feb46b2e8ef72bb3ca820dbe6b9bc7fc8083da701e1b835086225a01bd599394a9d3de3d2646a0285dbde457b9d6a53f6e727ac35b40be17a43c33b04fb80d672b634019c48aa1bd0569ad3219d22a30aab7526e1, 1522, 0x1680a2b276043381776a970900c59d622815c83803413f44e153e67749b8537d06ca1c93c649b0301b1ef21d),
  (0x1f0ec45e9259cb1549a8393fdc7d0b84a7bf01565980fd8d7d8e29dca9facc6869c047050c05d4e3329e727e6720c69db0dea526cfd32a90e19319640f7c6d19f1d286eb661d79f9a13891bbbab3ea700ef1aad14c2, 0x687f342bb4576f496815c2408cf44327c014dd825ac6044103fde8bdc33b93f47c5ed23f1249579294d2034b63ee31de643729b73d4c9fbb2bdc13a21a939d7eb49dbb655a736b3c7cdc2cb1d3d250fcc7f6b600cd8, 0xafc2af4a9646, 0xdd692ea2b92e1e2547084b51e6dd2315cc9ec6c3017d33029cb2a8477ae170d5dab148b9aa4fdd9a01fe0d),
  (0, 0x9084ace27147f5ac86873f385922e2a308488fce3e766bf4272c27f0121a8a875bfb7972f8a7f5c5ca0c17efe47c1da6268d1e1c44b5a2d1fbd96f9ad37b1c611d09facd684c63bf4a2bc7087e6a965, 519631, 0x5c8e4f1b104cfb048e1e7d30e2715f273a4bf7b6d80b2786a518abb4c8e56b4f98b07849ba1b90b0),
  (0, 0x273e8bae92bb9824e30f5a0361615fa56a250fc96740130b4b0f44ebfb6698850933776f2ed728fc67b7e681a52e11d7dac8c083321b5529505f563e5e715c264abedb9188978c71c13bfcf045, 7, 0x491f3c067874f00f551a807d6638302c8c4954d0fc9004a039e3168b0028b03bbe2e14ae130c4a)] _ (by decide +kernel)
    have b4 : Nat.Prime 0x57b8b10f2766e9801b45666909dff673cdab4e142cb2434d01443270e598bb3aa628d3db6a001b139df6e5b2db35c0917fe23a1297644cc9647efbf96552a967200ad114b6316810d262db9e7465dbb61d6bd1f0465a60551ddefc8d59f178f109fde013376f7fe2191f11829a1 := Ecpp.seg_prime b5
      [(0x18fb637e682169a646ef0fb61b4dad938ab8957e86ae4dbdee6a33efb3138cba61ee75202f2d9eeaa2325192147ef1f60bda20bfd58b49a6300e7759e7d0afd3cc035825f32be73bb3ef457d6f105563973e56225f737d31fd5ccc539b1633454c74c69916a043dc678b8101226, 0x2656201929ac8ad5adac6a7eab885b2d0ae713e93fa8803273cf409e34d0cc646a5a2a7d7ce32ef4a580e2f032cecb3f72125c52281e2f8214ca290fe84d84339d769340bb789d6244477d40d4847e8571112e50f17b309166f4f004f8c5ec9eb762bd92b54801def6e39eae498, 67813, 0x439adcfbe81912b6ac1f50afcfb5fdc8c1090fa67746adfee031abefbc58089776f2cd4824a3223844cb552c8184bb7a0e6bda5a9fdcf2),
  (0x2c701e0f129c9d05ff2c2bcfa4ed797dbcb6891acc74da05025ea2f0dfd24860fa678393e9a08c0b6e2eb9588c24455cf39bae822edf37e982aec772177038105825849713008683fd228f5fc3a5166646524b73a62783ee8fcf47ae4bd70a0cbb040f6643b51f0e54b2168, 0xa80cb565067509ad21c9a0a5b9a216b433552a6b005cb5b89079d81b4dad8d119f6a848674af70e830f4a62f411757a360db9e1eea41dc6ebf8179825cc0ff27fac1815f840d6a37bef630436530b9a3079dfe952f78166fe8cea49df060c32a7f58a58a4d150981b5ca88, 17339, 0x3bb3d4d55615307b23028f42437043a8b8d5e8f274070f3fdc7e1ad546454e8253e79413926e65db426f51d392d4a1373a0c6b34ec16),
  (0, 0x23c4129cfdf3f7fc6cc1f1abd3a1acf8dbbc813c97dc30e63d196c4ab128cd59f5f602683327d4d4df4c860f11212ef4da1555653ae6d5baba9ed377b5bda0458e8db495988f562602708f20f64c424551dd7228ab954f8b5f0f4e4fc23de146f212a4df63b74db559, 3276, 0x1875c2e6dddae2349874e1d224de30da75f54391881108c96a5a8f984d21070c5f047c435fbfce533dc25c52974c328c47a1d08b635),
  (0, 0xf140e76c14ee02515e47c440249752d7dd3de2356297ad8459a723a36c27ec44135cf8579b98eb9c51d4434adb1db3e6e4852e68f80f69f9fe76d64ecc5ff6a11943d75ffa4e0c9b9bf55f81a107472c40a08e5d7713908bc72d2c341345445b3c1d3c212100a4e4, 0x22dcdf, 0x192651ad3824a424ee21eea4fd52622d9186302f31e5e0a21346ad8aa9db8248d091dc91f06c3fcd5c8dbacb36e47614b43e0ce5a),
  (0xaf86ab7b8f1e03a0ece56f56b5bc4f80508b14c41eae8daaa8027d8b8f0f81b5e72169b791ad432e1164693da51e0bff302bf0341dd0987af0b4a9a526aee5787e34b64dd0c38b5a91505ce21456f825822ca29f1b7c3321f9a3006939515ea773169a1f6b1, 0x1842f1d951ebbe24f09b93c0075260f0b9c7df6c192b674a3ecb57119317cbd0cf95a71558bb970aa985f3c7c01ead9a970b7f20a5468326b36dc76ee8a724e54cbb0d73714ad6d0d2099bce818737c3003c5329dd9a932d445d803e8dfda7a05644c6a4f05, 0x186690b620a9af4, 0x42a004788dde97c025a93ac449e396f53e28f641fb355419da5754852a6f28a66050ae0a6a70fa322f3c9cfbfba6476adca13f)] _ (by decide +kernel)
    have b3 : Nat.Prime 0xc72fddf788ef5f4a51125f5d3e34e66cd54b3a6f5e226d7c2c9415f1a08f45f5ff34450b249a9d3343da36051f43e3b492811c380227e49fbd84da7a19ddb153529cf069eb425868b1466e78821b122c8f56d6d01f3590bef5cc7dece0d6350e4fe8d3982e5be124458b22b340431279d26d53f7f := Ecpp.seg_prime b4
      [(0x49b2944010a0a71d39e9c666563c3cc389cf317a2b26358a3fbdf04c1e5fb074bce3d07a4d7a04d3ad319c0e0444920b88060a5c0432986dd4ab904fdc8d67b256146f56c466bcca89e9646ea416602287643dd2e27de745719284bcdf797cb008778ccbcc8f2f2e6517882a6b0ac0b8e1d3638ea, 0x2d22946524ae988145cb6506570a9f2f740e2f4e7a47a1acd291ca83edb4679106fd5a481f70807e09cb8075006f3da447dd18a55ec0c4b5a8a4ff9af8f424e473bf0c7b5a63cd0dd5c541f233290d24d9f92f51d2c1056520b1484c4909eef8d0a805fb8678be8f96358a6393b58681512fa0908, 1439, 0x8c652ed403d83e16453951c0e37e118a977fc78698571928bc29fff0450f5d0c1362796ca96e0bc6d1265c549c3fc484500018a3f1cb6601845be),
  (0x1011054796ba7a379de58e15d488aeb29714ed13b67828eb7ca81a55eeeb1041ab7f5829f3597a9bbfe0cfb504ff12106fe79f0a8757fcf1c137d74cd5c99bc35c071483fb98dd36b08c39d44a355834d8dd455ebf08cce944be51c24750e395d34579a820d949382c1447aed67fb66a8b811c4, 0x15e63afa82f60cbbd8739935e589f7a8f582dd51cc19ef22cfadbc73ddebb112ae51bb9b5b3c26437ed04541d16100049eeb0780993fea560bf0f66b0787b204f5a8d967fb955776baaaac31b42e3c8f546771b37712ba494522114ab723a8e8bee3f104fd33a0bf575c7f0bfe2004e77d17207, 26534, 0x6ba1d19ba2306ffd2c58f23f5f40fe193b9eba82f199fc09b4dd0bb8e2851e6a235199e00dfa04d73b056f1cfd1355035ac2970850d4e86cf42f),
  (0x25e9da1323df3512e0315778fba968755cdb9babb31099cff71fb7caa4d8183eb6652f70365ec19df704170042529456ad906db81e0ddd58bc59ed3ef41052740f0a733d44df503765d884d5dde61c46e3a8bfa5def0932201993969b50fe80c183bf7042557f9d00dd4b16e57cf094192d, 0x7a07bb405a5eec90081bb2bad1e52436bf34cdbe384ba3d2317aca0748149882d56c3886d83b0f4d74e6f7498751314713bea904072e45b299c1c45830a80714e61d45296a3b748c278b5e3a339204ca9edf9512a12f7b04e237facfe4d3fdbd06c1553e7303a30ebb279acc36435c357d, 308, 0x36d23c9ada108d648e4abde4726ca16bf389679ab965485c4e87c351b9c85ccf391673f4dd9d9b8a391fbec36f20b7e8b6183594333dfe7951),
  (0x133b12408946e2e9a1a314f6f72d35712f100b56beaef2b6765526e1371b5deb77d18439c922dda684a0005796a559da231e95e18281a8b863dc39a24cc75f1612e01c816322dd671ddc457266d5bbf79d97e7cc215bbef651ce5f7342c31e951274fec98f1504a888d2885c8e0a7fd9c, 0x25599ec1383a8c6d47f1b302eee2b5fa9b7525ba2d39b72146e705801c95b0c70556862cbe3769c21cd1e6d1d8fe3474c3ddeabb41e8a09badcad05e61256c56704a14f8930a472539d68725d8ebb75cbc7f1fa2e8470dfb2f679ea281c48945a70c2c7e9e9f6b13cd097871f99059a65, 0xd44ba4, 0xc3b2df46776fece1b10e7195898c5fc02f90a81cd5422cbab93f350555f1e2c7661fe02b0c683e0576935b1254f5ffb47c86eb614bb8c59b7)] _ (by decide +kernel)
    have b2 : Nat.Prime 0xcf16568ea0cf98e1d267b9863d78980507cb53643fabe640dc910e82f23462771f25df935358a4fddf50f84b35d16f32e60818b1c8e0774e9c0c6d47e74dc97d61ccb097bb33af86ce9c80c6f4abeb5cd62112a0fc487b04297c1e94522081932593ce45ab1ce14a7e21e7d9fc3df25014c4bc8cd18890cb963b14cbbfc3477e1dcaa71511 := Ecpp.seg_prime b3
      [(0x790c895688ca2bb5e9e580a4b1e5159dbe0e81ea1c27c2b31981c57831acccc080ae6f82d9e61489c8be47256c5d059e5204ef226e29159ae892cd3238f3e8918c2ea37bef0ee90c3e01ee15e6ab50c4ffa7bae476cadf0f9dab9b3c7e7b78de2ad1ba4b554ffec98adbb8127d49cf8727777c3964a44a6f33db9d88b7015a8d3851fb6bf9, 0xa542c9157caecc84448e56555a54d0e28a58e5275d138ce6ee06e1decb559d2f5085399242dab8ec0a2d37044efcb44681f78f84bdeccc1dc1d0ad7bdcefd5781ac62c3bc2e99746caed54ff4d76f44e2d64c34a7e92fd269fed7a28735b9ea76951d1c306cdead23325c42d27e1d07468b4fb927ea4d015e08e73fd320111622e16a84b0c, 0xa1b5ac7c8, 0x2d27a548686a4e554b82411c004f0eb8ce3adc9636d2e39a100abd6727c843aed31f40912ae3d44531bcafbf269e7cb4003c5644bd22a4febb18fc4ff38a158cf80807),
  (0x4900b85a7d85be9c52ba301fe9da26cb0e8ee3fd9eb3039b471df1e02813868def3d279b4b5fed787a1d6f1a389887eb7f65f360395954a2694ba0d51623a14c138a114f2187b007114aae7548de9f5fe04933b5b45617f7cc2fbd56ba27b4c2790929abd145532ff3e7839e2a841a8a8e18b174294938a05a7961c3e69e2c54, 0x12135d5267f86fe159a70b7b051a17d84b926bbc7a4133bb3fa7be9188f364570879f9b17aeade35ebcba4bfd2dc44c1b8d0dd75b57b8d3f145f59365f2af7f23ac53c4d89fbc705ebf5ead9c61244acb09c6ef5782be62def054e59cd715fa2d19eea0320496904f9b002b09dfbb585fce4ad5eeb2c522626245925060dec51af, 0x25d06a6e2, 0x18ce0967b2e1b3113858d158fae28a0cf00f292fd93f9b6ef7dfd3c970a2e1cdda359d6279dccdf40535ebff6b3ae54bdf6368cfaba9fd921b03846aeeff3d8243),
  (0x35b824ee0f2720c8d616e0dd807946852b24049c87a249be3501128cf7aecf59f61b70d957e53b2c577d43a210a9fc8a9fa1652452089b89e07790446c37a7ed911b2e335659d75b5e238d7cdb2b20fb35e49d96bee72419a20926cfbc43b14373a0fef525246a148a084cac114a22daa537a8391bd82f0699d9d348e, 0x69478b6823a5396b2410ae41c4217fdeb55a81d12227ccf4f6e471590d9f159a433b2c5ecf533ba84a7f7b57169a8b4f3704b211459efbb495e7ee1aaff1de8498d67ddac3afa1eca18cffcdba13190651313bebd10e38bd075ec0e6c54ccbcc7e3a19a7fbead42cde1240b382c5cc78eecd292c035ed4a051bbe5be, 10329, 0x21d60be3b8aee24a3c31fb5337cfb7bfb02d2c6843d5d3d77f91ad6a7db3e0f7879d9f9c2761a17e6638d52be21f4cd7be71ffb665a3ea1a8a8cc9b62e1a4),
  (0x2b7a3c62123230f57cd6092ed1a70f8a24e1bf74458c5ac39352266a62bc9103f22d390406ef81260965b99f31b2f8fb30f87c2f9245b1f5da42538117ce12beda4d3eefb08bd4ca1f8d22f4e64ded6e43e5b09fc940240ca8f2af8ae67f88a871242a7ef94d565e59f84ef65a56191818abe2aa7c0bf42afc6b79, 0xea738c34f049a60c3a3de13458222163ed267719f4da0c235773b194e69069cfe0fca312ae068d851a673899413cfff0ace7073b16b4d13488d0719769f826480b385f4911717d0e662ccec64728f34e848abdcceb15936e2dd844c3389c588108dbf374eacea8246b669eba78170622585a297e843af3646f184, 0x46b28eb98f867, 0x13daba0a55e92517c63357c4467aea9c4481e8c4cf10ea3ad85d4deea721647b2bdee8739c2f09375f3b2f4760997b0bb0e7ec57ee34e271752bffbf96e)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x8809b5714611c5ec00c26557591391b02a3b1ab808ed6f2ec0c2c2908daaf05b2a99cd77d4897c687ecbbcfbd1d47f74b0b09f126132c558983969a853371b0544c6c71c7c3bf557a1dec5e4c05efbcdd51d89e3daee71eebbc9e5d0ccee7c6e20c92c098ff2506a54bac096200c3940eee37a4aaee68adbf2a589eb2de75f2a9cda020f5122cd93754241d4bb45a12f := Ecpp.seg_prime b2
      [(0x6d026c9c372b42a2f02ff2015855159b45cdf9c33d22d1983d5ba560f39df2edf9405f41bb347c08940ae8872a1c63db62031402945fffcd7d307ea109083c5080216df95691909e2c2b219d79ae738d2fd1c485750edfbf57233211a118dff9a6405e940ca98f62abb5cd231e4bc1ad9a197199deed356f0a89ada624cb034ce562735230cf7d833a64536b9b9fb9bc, 0x60327351c5818b036cf0990319617c2769c920bd91fc433f98afc1ee389f5da7369b2e0a5e8cd716899cce4fcfab7c4ee658b031cc82893a213eb435c5f66ffdb970cba3d2472233e8699e2fb75454dbbff62c9841a7fde9d5a827f6f4f41debe48b7fb9a0f8be9a2d41053ff640331d7a40b86e027fbaab4bde1abc9af1372af1e27a2170264f3b24952d1cceefb917, 107, 0x18df7bd7a6542646cc2f57fdcc9e16ddb333105a6898c719a9b7e993c0c0dce9009f8c0e2bf4e866bfc74a0ebd3f3e31a36bf4b085055b0ee526c91f1dbe1a304c236e7ec8a3365ba),
  (0xd19b4f50a887211646db99efa9f4a71f7c063a741ab1929f890039ccc91d1940540fa5bd4b4e4deb1d5ed24db27cf9d2f6788490e2e534507a90c1d3b89fca2ebfcdf7d30b6927d438e1bee8e09f4f9dfa1b1714d0009a489fa2507b4708acfb3c608b3a5ba30ab53939c164f872dfab255512ef6751744fdb46ef4d56375e626d1403e08a51c6c6afadcb41e2e285, 0x6d275c7fcf14eaa5e7cc3ed3aa16a0ab12c8fd15cb822b774ab582d7b8a41c4d454c61c65590753ac8dda383cb0c789bdc9dd908cee98e6ca2cb7330ad8cbfafacafa48e4ec8819a83534f74bd087a0dfdad92e67a669c5815336fc35bb09da8c36bf75e2a825add71c76df7d27501bdb5f94971af34db16f9c0a530366d8f53d59fdfbdc3e471c759dfc6223d8da6, 0x44decfac87f7, 0x580fb3eb016071a98f347c16b36e3e9e5d192bbc8f779f049f6f953c885ab09c8010bc238d9fc81ee41230293e6700822d1dcaa5f705cdcc386979c4cb2a2577d159d1b45c9d1e82),
  (0x2a226c749f98594524062139d03d08aa64a51f2a42d8d6a5ca614827a475a24d07fa5f413ff1da7c7b033849f255e66ec379a0052d9f34eae3a97d723633114d7d208d2761b172784c934ba1cdcd9b05059c685527adb239e4465d8165c30bbecf42291680558b0523b0722f639a2d0a741a865cc7721cbacac591fd8564989ada2433ffc57a086eefa, 0x37c3ec2a32bca25158f5b58ab8404e659de32ca8f69954ba01716ef6ca3fda476438b8404e240e10e6ea6044c940394249f673375af5d11fc45b5dd3dda56bacb77f39e6c4d585e0b46460e21b7c3872c4e6409ee7f272007110b218fbcfdb3c90810c515dfa081f3179395d3baec905d57e6bd36a003b3e683b1607572489cb7b11f3fe80e7b0ce46, 0x12b1dd475, 0x4814f8843352c326726c124d5aa2042764fa29c8edff5c688fee42027cf82137e6318ed8601fad21a6113057bbcb7613b0a8fa33a943b606b14d90dcf4d0f9921f45e845b2),
  (0x21ddc76147717655d7fe85db443d055c326e10db43c27a1483cb9832131a107da30810aa3b7a0434ab4551e496a7b692d556a467aa90b84ea78c4ca876d125c3cf23a063a2febd64b53a501d9d3414d5094ba17f8301c98cafc93d990a87ea9511526de13db47780d350905d5212dedc5cfce9b90c2c6dfb6692daa5d662e4eca061cf818c, 0x34af34dd10a7d045fb479d895012248bc7d65f7c66b7b9c6b39ef0f1ffe11835eb28f8ee5bee74e8f9eca1c4c585d7f5345a3112a431666af650eb10ac80285fd18f6f7ec096bf1b3a2bc958ac47c34e863d18124fad2459800b8e0d607fece765317eab999f213b5095029c411a905169916960d0d044782f017d3627409fe8bf68b902665, 5, 0x92d2e17ad24e93367fc1ad19c3856b3cca78776016aa3e4060ec446f6d12c6be966ec0d107f2772e8c1d4bd122fc2608b864b28387a28167ecc49e11df6a8b58ee498c)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x10f472bcfc04448027b2e3e37cf745cba21e1d35a5cb97ad49a25aa71f5c42bae9ee5641528a62ebe18f0456a7a7b19f20ca899f6abe9b2b3da04a95a82290a1167f43fc87f62e76540abfb13bc3960396a1aafb653b9b69829f1eb489774a60a811cd94945a8acc5faa0fc89590c5d5b53265b47dc13d183a502858f7f57a818dce4d8307b3d960fa17037f5030d8117aad055863c25e69 := Ecpp.seg_prime b1
      [(0x1299f8c22a27bdb530ebd0a2ab2b789ae7f1cdd28762cb3264df30f63981cdf241b1b91cae7dff740239ec2912737b9e423b514b8d6dc376b3317eb9e8ff93a432baa039e78e28bdc43da30b49da6edf949af031aa7720379c5783653d8b384b069e628ca83ef37fc6a84646e34cd111bcf30841590fdceb094e092a969b4d16fa0b75a2bb9c4f7a5a2404db1804b2a05e661706868789b, 0x187bcf25884d9ac047a3786b127849b5564963b49ffc8098ed8ae4da56775a47851ebeb4c2e16952835d99be5a59d238044d846d651835068b466e628801474353ef04169de929a110fcf5aad8fe2c1b666bcb33af90dd56612c0aec557e1e4627a4028a3ffc4276e136f4abd1a5a44b160a0c93d320226115ced094d671d23c15a1007392660e2a3733ce99365b4b227c3e67d88780e29, 331632, 0x9081fe71212834f82c18295f8753a702396acdde3a83905260aa6a64bc831d1393c72647351a7352c82be8ff0488c8e8600bab24f2e615cc1a5a4a3dfd8c6fa82a5cf37072c5fcfbcfbde4e7),
  (0x5f5ee569c6837baabd896850dc3ac87818ba42ecded2605dafbd319b8481945a15cd371f1e7e5025813e5ef1e20d879bbbb6df03443f4ece45548c9d773f2510af6b0687d5bf67697f04e0ccfd0b2e27f9b108c8467b04904678225cffbedf63ef18ee91d1a2804969add37c19f5c259be355fae86b69bbfb26ee93bfb11bc3974f699ba1e18d5a575659dfb2c36619e6e84b79d40, 0xbe3d71bc9df854e44d26adcd401e7234b25399fa0d5076f836e875e592505ea6863655f0ad51d6eb9bddb961bd308c2fbcdf691465f2f39d0cc792c877553949a38bc3ede8728f434efd88de69aea4a24caff461b8c48faa3d7d0941acd0eaf2d1ee4821f16bfdbbe579877fb9b9780e7685f2b37aa20914cf142208cbeb55d499c779c6961c28679c650f11eb75a757c65393483d, 5256, 0xd9d844402b3ebf01d621b92c2eff136f08074265002af934030d908807b06de3db9cda3135a98e20962beda7c47c5faad03430ce1be295bfb8b2207332fa615a0dd02cbbff7def273de25),
  (0x97f915238051331d244a946a486a9f25dd24f28b5fdf3fb742a114f3f8c70637bcf8cf8422483e472db3839dff662e1d62864d66721c3a5a3ce595b618b9752902c16408a338d3f10bca5b2b3326416ff3984726597aaa2cf57f4868089bea438a42fa7b352ca5972ec3b9571248ee79583d6ff5eb1b40946dc674711c9b3c3ef2d1f01f8da72592b7b4faf1f57f4534ce81f15, 0xcaece4152fc982688d970c66f93d18fcff4b4dc7a39d12dd05c003d49e659fe9c423b6e5e53c54d956ba621774bdb77ec1fcf66a1509110068683a90a92f1f2db2bca46420ea477c46cb504ed0cb3f6127bbc5e5f762c399a903c86bcdcdc5bbff5bec6a181d3168d3df819280bbea3cf6b5c6463d27eef5b797af5e758a6ca94c5fea7afe7c49f4686ffdef042d05caedb7c93, 0x4e9e3d1a, 0x46f3ab4aa4dea757627e62db1baffbcb665d9df54c667a574bbdd534c97d6c73b4e184302520bb7ea197407ed806ec160eb66b6e06df354a8725361ce48ac32f76e440b086d158c22e8b)] _ (by decide +kernel)
    exact row_ok 264 144 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x3ecbe869d45a79fd82329289e695074b62686bdd3fe89f211a8f7cf8a13db18785a22778d11585651 := Ecpp.chain_prime
      [(0x26c4a89921666972bf43d4d3b855bf1e16e0c71920933e640e8c8bfc830e7719279f9b511d6f23cc0, 0x3e48815c340d15c47e164700422add3fd027866e56f136add4b724778d1c4726da30aeecee5608cad, 944, 0xd4786edcd30cb5b3eb26a6b80a6fb9bc972a1e5f),
  (0x22b1004c993f996ebf3a4ef078ec3be824a094c2fb07bb540e61aeac988069b47c7ca3f90525c3, 0x6f525e50840ab2661c265d6985eac61cf7cd6cfddac3eb2f2de435a80cf1c87646c99d1b942f85, 9, 0x4bcc81b75e0d9741ec68d5f691b4011a58159328),
  (0xf5afad03f95a8eb8727282c72cba417fac0e6c3845ef72e534b394cab57d3427938b9a1ba830a, 0x12b67676aed4000aa441d511b01b31bd6dab0ff3c87829ba2aff0e172928329f54a1adff0bb330, 850, 0x1a4e0606f3784785cb163bcbdb09060212015b99),
  (0x4debd9ac3e2dfb23685d4db9084c503af47502280ef0ad2d31c70c04e1c25883fe0d827250a, 0x38dc09c9b3d64f5e33400cfe23497cfed32866eeaa4b2d8ff57fb531cba2366e9e607c7b155, 0x12bda28c3f8, 0x43d2476b66e2796f8959b65b560bdeb44e60eb),
  (0x61f7ca94300436d1c20060e3b32d114273c376046a33f9a17c7a32258c2a7057, 0x8ac3020e4b8f37a9cd0df06b05528e6ff449fa8d948398e06a692f6308a1b3db, 0x34b655519e5afb8a, 0xc77680d44ae1525d53bf9a6f84b325f45),
  (0x238ce09ba43e4a781662044756f2b184eecf24c954aef6fcec, 0x4ece48e32f50e30ead0f60a8898347f97084da1dcaaa95eb8, 0x29a4d62d68890, 0x86a293aab4210914f22a5440b),
  (0, 0xa123db41442905af435ede76e009af84b60f9, 0x192de6e4, 0x24d80ee20a786bcc463),
  (0, 0x4e0e50007c3d9829c0484acb5d0bdd, 0xfd742dd0f, 0x12f95f014dd0c770),
  (0, 0x500cc0aa72763d793be02, 0x19aff4, 0x1ff4832efa1),
  (0x3309495d6471150c, 0x5bdc11c912547ce5, 0x3740b538, 0x2a9a7dc75),
  (0x19dd6c133, 0x7f0fc558, 37454, 315235),
  (63554, 13725, 162, 1457),
  (71, 367, 12, 99)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x77b3b73a409d82e37a8656932d0e711d5d5eae699b83a84184e608c4a96dd390205eb2de02e87f9158ff8ab2ed934250c4d867af1cbd9efab9f2cbd80d := Ecpp.seg_prime b1
      [(0x4e2425cbb3f5d15c2e3dc076c4ceafcec81afb05c0c047c4ff74c74cd2ae23f92852d25c1c9a806c79c9e3b4d29ac5fd7db12252a75dd44579c43c3e47, 0x9631a4dda362f40eca73a721552d8e9364f60d9e590c73a51fa4a6e650cd7ea39c53d2d9b3830182fae502f1fb59879f458588c3f2c0866f2cd0cb49c, 0x7e8d3571e0, 0xc1b88f3d4f5882ddfcd7aaf6bd232ee43a2d01561b4f35870f3a5fdd6a013),
  (0x35f0c4eb6a96fdeba92f83aa97e76b82fd5a628aa9495e0dcd6313c61561bea61258d91b97078040505f95e24bdabd645010ee4067b552ef, 0x188b457a71274fcdfc450528be5a39b418493fa1285f121a826e7807dfa9da11bc9e5d7723c16c6d4df0cc0b51fdd7732f515707126f871b, 0x16b377da52, 0x406b3b0c51a7a8b2d6ce950ab7543e59fb8be045aeb1cdff703b6377),
  (0x7cd94080c6abf47290f1c1576e95ef9d1cc61bd4d4fbbbdc8bd91d49b63b97418bb81140259f9f9fed0f4a02adf9bdaa4b0c969, 0x8cc1ab7a0841d29adb3e155a53598b9b330a380db4d0a437ebc86dce9ecea877ce31a5b64d7dd7bf04defb3869c2e9c7424f728, 6, 0xb6d7ae064da73422f88f3180db18c142e385bd599a4589e98a9b),
  (0x10d9e4a90fea49081423778537d2d5e943f30a037413fe65bd58883064fc9df9b38ee616737a4722f054a5eeb62bb48730c88af, 0x1214aef5579a19d451327e4ed3398308ed0ab91180011cccfe057597f6ec80e1b2bc0d79d2dd918fa404b6ce1893976e13fd9ea, 1684, 0x4ef608454d0df4f96148cb7209f702aee1c6b6644e4fd6a5f8f3),
  (0, 0x339d5de75affe25a3023adb9dd38245ef7fcd457867377016275d1c3dbf85afb95cde58924c5f3fa51531c0cdb47e07475bd, 0x6535ba47, 0x2f52f80600d5c45832f358d8da5bb6ed7caac70e22e6f5c1c04),
  (0, 0x6c1a92320030cb47fa019fd01041b021919276ae7e38c78e94049f6050321ba4e8488e0224e9be7e5297b2e913ed, 769, 0x27e9f5b654cc17b5b662993564fb2d26461bf8306a80dda),
  (0, 0x2d0ee352e663e9f27a69219cf16ab8b26695c7f4eb6fcaa34f033a15ab3c8b44ac72b24c341140bf04901ea760, 3028, 0x13dd242d336dbb2f84c1a0c783a9a1ba842c02abc924b1),
  (0x1e1a9584694064c1f44fee879a935da21e2af795de63b6776a0ec1e744b0fedb75783b0a2497507dd0d9335, 0x107ab0cc3bf5e67309489cd42326bfa21ce931199c99908010d371ebbcf9c1cd32b083769e857b2d2f0d522, 108, 0x6fb0fec072c95624df6a3c9b2428bb5564fc158c9ff3),
  (0xb8166c8a9bd6c595ba01bf1ba3b771f66cda9cd7032d851350f3dc4fcff3d4c487a316cce8cde73cea14c, 0xaa3772207b7808aea093fe028d327a7f1220c7903cbae29f6bdf8d6b39c8f7d242ee2a94fca62e51648e3, 194944, 0x7a1f7e5c32d8b5f8a9413718940bdb9201e681596d5)] _ (by decide +kernel)
    exact row_ok 45 145 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x4bf405adeedbe5ed7bc84e5426a7b6062a76c94702857b76e3273e09 := Ecpp.chain_prime
      [(0x46b8f8ca0acce0bc677f6d0d4cda401aa3023f8fc777594b071e40, 0x12b123d96f18cd00e063217a7f766bb089b8dfd38593439395f18979, 0x23d3d4ee934, 0x2b843feca992eef953c42f160a8eb),
  (0xc62bea4e5639312613d171744a5a676bc330b4c475dfc, 0x3924d64d4088b5e73b56c21720edb5ebabda2ddcfbe2, 0x4e76440, 0x152e20a37d2ffd8d6bb08b0f),
  (0, 0x4a695f4b5d64df5170bf24fd9ef06aac605d676, 0x80ade94, 0xaa2f5c929e3cb6e190b3),
  (0, 0xb8b36c9b3982d68d05cae7d145fce2a5, 0x22648504, 0x3acf42defc40f5b47),
  (0, 0x449fc863c10c107a28da34a95, 129, 0x7d09facde13ea),
  (0, 0x44c35e9c6707456eb8da7d6, 0x1fe7b781c, 0xe776b138a2b),
  (0x50a9c0c0be5cf26, 0x47e1605fa2bed1f, 0x29435ba, 0x60aabac7),
  (0x85297eb7, 0xe7a4001, 11294, 132505),
  (876083, 549288, 165, 300),
  (3890, 4243, 36, 225)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x7c77abe7c176e04aa3a6f86b5012e66c9af5d4e87ef13973c348655220f9bb43b8351a1c35d3acd5af0c78d4de1b17a4ff71f328e14dacd26f839dba95db := Ecpp.seg_prime b2
      [(0x3aea1e0a66aa353c6b88aaf751c3d095f74b7f50e290aee575dbd88cb5801d801e935d68324f376e7057558d2d484afe95c768e2d6617c62b223ef0324ad, 0xadb127f8a71ebf2d5a2f84beddfb9faab6eb597de0ef44b28ac05dd3fefce50848c8834b3e86044e2df8f56ce768c5c3357fb3091d2b1def3c86dc16915, 236, 0xb60ca992785f97bf05fa43ce14e33d16a241aac66cc3cd9e8be5f1a8b4a6c1),
  (0x8ca0977dca338370c4f685b787c555894716c8b315035d12030b75d58571b99ebb182edce67dcae3128b43f85c9846c52e3a637e15320188d8b565fe5, 0x219fcb55cf381a7c2e408b4ad6ff5d505ea63f09f7638d541b3e1110acd1b917fa1ee964e0137958f8456d3db2548c2801f2b0b2ce2534d94f454e1f38, 770534, 0x326fe62bc353173f11ec8eaa8a799914c43b09bcd7d7ed823cab99863ff231),
  (0x7c15fb5afe35a15e06fe2c82c9f016cf3cb9d2253c93050e302b8fd329db7aa36531d975076e86df9a6cba70b8dd6e40ea1948f073f61b91d4de1, 0x300720bb2b9af73f401583b7c187d07b228472c6b1436ee7e11a1482138caa6eb842412290e7acb5820a5739c313606623f5bd2bcf514f40148e, 807216, 0xebfc890549634036e3706c4d75d63511d687e62fd922ec3bae4f060f637),
  (0x7a6eac6d8541eb89b24fdc632371e5fcc998a19af265c59b4ec209c05e005a12cad1a3c62771ee2e9fa1a191ad384c283e8ab8b1e4eecbee, 0x4decddd61871ea0e0f64a636052e33544108fc61564e61745c117c77c51b47a7ffadd3e1dc0e419f2aab707335392145b5530de6e219b665, 0x16f19c57, 0x107ad2d99e5cae54765bac687f42ba610f0840aefea6efa3c1dfe3692),
  (0x268410de4d1600583310ea191d9089784cd7010aed2b74e6eadfd7b949767a668ce394a9dd56dcd4fe0dcb393d44498190287b21c, 0x89a5e52bbbd8c8073f1f02ed026716bbcc462be4ff72fba1253eb31625745042104f605278a9243d6d26bae85680d65429d806f3b, 0x348bfedc, 0x89a6dfca6e4c297779281547f826c19dfa1c3f25a39a0884ce75b),
  (0, 0x1c06401ef5d435228b1f9fd74f9f6363e997438b1a5f369cc53f658d3eddb9e44b3891bd93277bf8dbda1b0013d6828b02, 0x3e6e51bc9354, 0x425155cb57e6a7bcc432ec43d8790f182c01469769b24771d),
  (0x201bdcefa08d765022ef4914868e7f2fe775ffb4b43036963b2c9279766c6fc0cd28aa4dfcdbe5f11f6eaf, 0x51443b8befda4ba3961cd02928811c6c0f08f798dcfafaa847ffa7771cf92f2b0fc213d70efc7cf5a04845, 0xa81aba2f, 0x6296caec5d03a6971e2d2b60a0035166dd96dc0cec4),
  (0x116d1eb594d0f237081882dd4e7f5dff6bbb0712b7589b8631a4f00cbfb7b732c13c31903dc0deb, 0x1cdf4acd4d9980d91f960dadd9aaf4d2d3cba40d9b17388e94b582dcca95a4eefd8aae5be23ecc, 0x155a54d982659, 0x42a4aaec105fb00f7bdc39d6fc89743a28a7cc3a),
  (0x22378f0dcfba40dcb64a9e4cf6d3d83e344c82f7466a8897bcb7d79807e249aa41, 0xd2a5f7009ed4a3aa52350dd7a53062985fd24f7e14be764f79bf0a9085e7fff6ce, 0x31f42f34c42, 0x1edb353eb723055f5d4eb265ab3c9faf11)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x71a9f2a7bea6945e93d2601265ff47250369887f7e9751071efab2fff1abda5ae6f22d1719d863d0888eade4341de66bcbf46729a71aa77654f6a093f116b699e7a668cb71cae0e8c21dd17c90f4385765611ab9f2cbd80d := Ecpp.seg_prime b1
      [(0x708b4feaa0a0291a8e072085ec5d97495c0a5c495a77c6a51e5a12a13e1f3a521a6b51334cfc2d896902812c753cf55e82ce4cafac339be37daf55d6ac713f53bda6b780ee000c04b61ffd9534d95371e7c3aac5e71a7f47, 0x3c10a46a7f82a23abfcd6fd856f15bd533e185de74a77f74ac5d1b31462cadd991790e78adc6623ed537d6bd64c2605ae2b4416203bed95907f40c86de2722c1faccccdb70fb53c6086b88121526d203f5f0adad18bea1e5, 0xc4889ec, 0x10c9763259cbd316653bf72cff0ec8f98fdc73fb5530be7dd701fc68a645eb428f140ecdb96346d62e51f1967),
  (0x8a314aae4cdfad6b9997356d7d595919fea23cf0d3954ce58253c67141429d4edf474596150290910df1088a94ea5275dc0f66baacbd6dee9678e857657320c74804455295f4fbd90a22494aef23af11649079c42, 0x25d78e6a33e4c5b901374d5e5cf2f26357e557b257ea87a5449ab8b7387e9abf68668ebe563cd78e93016ac5d08f278182c536c93caaa447e7c898473b5e9c35f4b02b47f377122b7079031a1859c60d5e4ef01bd, 0x272abb7e0c5, 0xe10fe0aec8ff82d1ad6005af762240de71ab31a307e469bdb36937efae163b936f44158560cedabbbf770),
  (0x21f372ee3f7d57dc539b5d26082a63bf1a570b39a0d6e7fd2dafb4e26c038eea10e2454c3adbfb0fd7269e101be9418d6fe5c6fa84c857282a4d8dd541b24cefb340c32f182c872e659a869bf25dabd, 0x11c761fbac4aa272d6a13fe8d5e132d89787514a9611b28e42444976b7c403ab91de4d617ff3dfb7bb88bea3d2c37a316b2433e4b7920a0aef9a12d1fed9d65173a047768ace0cbe5c6554ebc01d533, 0x603895e93d4, 0x10699092d51093f428e9b928c948942f681e46d6c7d352267cc27d9e14e18204724fad60a48603c9),
  (0x9a24ad67f2da9d926e7ff516f44ea73ddd5f88ea26bdec05324a6934d592a35a521caa9b0258eb1e68a46376baf53a23d67d9ec9fb55d5187e93a6d03be8221fffcc4c6674cc56723769, 0x38163a7aca21b6e8ba8b70b1e7ae2ac810f88cc2d304bb335bd2553f733dd25275f64a45516ad49ba5ddf14b92310c466d857e7c04e08247a991c3207792ecbf31f300cfd1b2c878c253, 8530, 0x13b6e6fe01394896fb3a9d8b6915d9a49fc225506512f8c57c884ad5e02e6e31afad2992459),
  (0x17c0b948cc574ddfd0de15fdd5bf69d0c16086dfd62263b116d0c7dc0c4c8e4fe2c65b7206269a371f4e88c34c7c4ef0096561f2e67515ba6cda2b50e95315b10d5c5650a5386428d, 0x2abeb46628cf7568a311045dfff7dd4ea236f1e39bbeb08d67c0ed4aab8480267c45c2ebe47542e1d48330e031fa80ee5c62380efd8f7de19a82a819c7e13fb7f81fed1a4f51b5f0a, 0x20ba496808, 0xb4f068e65a1a1b6ddf37452e716c328699af2c81e7929b89c04ea2828cf2e7f6ad3d274e3),
  (0x22023ac3d47ebd58fd5a23cd8a68dfd8b61412b69f3be8da4a1fd1fd8fe273c53a57c916e50f1efd070ab003df0645d085e4295b5e7d7a34f4947e7db0c00cdb55ee8452, 0x1399dd80a4c6703b92aefa817b823de33b6a4b010300612493d16507e842760a9a2a2783cf46ca9d89c5f21668aae273207192eed207064c2e5abe283c6a45b09c20917e, 0x4db2093d1330, 0x7e57fdb7b388dc39db864593989c540ced95053f18419d78891a6e240088a4836837)] _ (by decide +kernel)
    exact row_ok 110 145 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0xa769875e0bbd104959b53648afd8cbeb99dd := Ecpp.chain_prime
      [(0, 0x927fae2ba851e30cf8cdc44397cd811d8fb7, 100807, 0x287f428dd1f60f49174),
  (0, 0x12b28b81e393407165ce00162a101da6, 0xf6124f, 0x2db82fdb33bc3e424),
  (0, 0x41469a39294f3786726f4e4e80, 400963, 0x16bbcd6cfe0fcc),
  (0, 0xeaa108f4a65cb0c1eca82, 0x9ed79673d, 0x170e81aa5b62),
  (0x1b57a08be4583, 0x165162721548e, 0x3c311a, 0x660ce0d),
  (0x362ff80, 0x7db8afd, 5548, 40073),
  (2868, 22112, 31, 374)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x26d8744d8c021bce3390007034065ba1d365bdd580777b20eb50f0ca53fd934e6b48d28bd25c7c5140f637830ea080d := Ecpp.seg_prime b1
      [(0x1b85efbc65b486b0e036d4fe413a252fc5dc03f732af797e797ff8d4407bce3ff1efd2cb5d6b0877fb9aaa68e648d51, 0x3b0f93c27015db9f9ece244bd350b2fc3dfae10d9f2c70c58dee3c7f511178cb9ccf08bb5ef0fb288f5956ea874acb, 54, 0x680ebf9c92111989a146aa9ae6237e65416a8e84cd373911),
  (0x7618d00c6b1fd8de2f98a68d2a6c01c983f7c90d71979ca8b1d8a66c3e7224be67f1fdbcca82e346dfc69d2157832, 0x5872dfcc7e442ed677287cc80146ff4f62eee5a74abf7fb3e9cbd55c6591fcb8281966e051b51bf3b324f52d5360a, 809770, 0xa4cf0bd08a045671498d3bc2cc0d434320af0b1a57a34c5),
  (0xb06a028adcc58462f62466b27cc2e45482fbc61659923425e6ebccf053b0d5e37662a6c1e1355bbbce61bc41, 0x98f401d85733e7cbbc44138acbb8bf7e79b984f7f1affcbde065fe72f26e9e4b0f38edf5281ae326320638ce, 92, 0x331b144fccf327f2ff4229cc62b977b8dc2768a50615f),
  (0, 0x520059ed37939c3f63f4a6740061d4aa1cb32f6a3b340b76823850bfe3a0a1ac81fda7f25c14fd4f9b7013, 347143, 0x1b4697336a89f28a4727ddc799306ee26492a40d77fe),
  (0x7d252ceda076d2bc8c4a86f1b280dab880d612d86d3299a7f2f09f8ff7f4fa2455ad95e2a21a6d7179, 0x2f85297dfb306ec0d90d5a61afd076ec601359567aae9de307f91283678962ed83f762660e8594dd8d, 1450, 0x1197c16a5c1116d114daa006be85ef926cc7b5f18d),
  (0, 0x6446a5c03137c8d92ec112dc4b7298ec7cc3d96e24b70c7ee1f465025b24e196be87eab3eb82d5, 0x1964106fccc, 0x184c7614ab8aa65f9b4a11f337e92b74239cdcc2f),
  (0xd8a5f192baca897ef742803bdcac857da6ce73ebca48f40bb47fd41eed84a263ad1ff, 0xac4d2d45ca966dcd744c67085ff349a29035f91233f1615b231fa9024fb47870d39bd, 468, 0x836ab9ed04b7ff6f0879cf8c36145a14a4b),
  (0x2f09217477472300e4213ca5021988f9136ba90214f424d14a06f6ff7deefaebf24, 0x2c050f5fc9692b26af94a9beb168dbd7655e57c8bef9ce9a6924a8ba59213e1f768, 0x11598c12c4e2fa, 0x3c7b0f1b7b3376e3bf6f275d232ffb9179),
  (0x95c9821929cb45442bd729c3ab1e10c29fb6cb7b011c1a188d58e, 0x3b883f430b25c14c5a1efa2f857d5d32de75664cf7d93fe6f1db80, 0x332e8a, 0xc0b10eb36546def7a4b31122a91),
  (0x162a60f1af600ae334aa3cf2be85e1ffc58c926f4fd93680, 0x11945e0af5d19a64d0f4ffe1fef90f2dbe4bf34f8087eb3fc, 100, 0x6e61d4fe9c074ba63f5dded2f),
  (0, 0x19d9831f34fef9ef3e349e00933b817f6b17ba2999cac6d, 85831, 0x382cc3dd95fd21ec58d0920e),
  (0, 0xb7cd5a3dcb2254e69bd72a69d3b3edac1502fec99b, 0xd23757, 0x5fa0cedbf0e1283899ff9c),
  (0xe0fc715fa4f416ca4e526be7f24607b0efcd, 0x4662953ea9c47dc49ca62fd09d9dcc45561ef, 8, 0xab312c6e41d1b2aa2cd)] _ (by decide +kernel)
    exact row_ok 12 145 b0 (by decide +kernel)
  · exact absurd (by decide) h3
  · have b1 : Nat.Prime 0xbe791682a9a72889087a0a1d6d68f7ca804e5f50824927423b84db69fa4f7ce47bbf8dd17ede2303c2079abdf0dfd1fb5 := Ecpp.chain_prime
      [(0, 0x3f6ac76313403bc4275a4fba08131fd94dae0a7a678a8c69719e9938150fd52d8f0184b1062c1bc98505581b256362768, 741, 0xd81a2639ba027b3ceaf02561fdf1cd10d169edb7c4ec47d74),
  (0x14f00a80fec4fc1a75500fcd1f32e78e523ef6c49f99ddaf86de7ce5bdeb38a22da88d80a13ec95dda9243401beecb7, 0xbb01dc4ae6e9324de5f29379bf27134efaf0d7a89289884ab5af353181bb1a6862560fd278a3038d3a93071e33a31a, 0x805a18b6761, 0x8fdc2261daf9d9afed3f5c91f0f675b3c851dbeb9e59bb06),
  (0x1a4a4303a3b3b262d86349fb7c9838367c45fbfccb206de7699bdf3a72bd04ded5a67892f6107a7706bd, 0x6a6329ccefb58e6b8a1b0aa5e9edb47ceba8048cc2af8fb8b61a72411cb254d3472bb9ef75c4e2dd0a00, 0x3a0d570ba1, 0x33606bcd45e0ba67d93254f74a361dc9380e19c9c9e),
  (0x4f54813941ab7a781e0f29fced243a94affd28a84fc8eb5fa5c97f3842a1bb3a85ddf0ef4d, 0x2899e52dd50d0a327f14a89e340bc558ff32ad7a9d7983741a2af33058fedb0610fbed52ef, 0x15a770a, 0x108f3db6edff5de2a3ffb0ceb5164df81cad69),
  (0x18dc541cb77a6e5bef7f1bfc21873c80f033e52d222565882a4ef329033f0fd280f92, 0xba559f69bd9037721180b5e0be81d9feeb48dd86d1ca29df369ed4043d94ec8dec8d, 0x654c78b28, 0x2ac41ea31b0be25d3cba69d4679c8d6c74b),
  (0x205a28b3088dc900de56f0ac405d97b3863c1ef9378d0e9fcf9c14e103fe, 0x14b3a66673780f95d12e3006233f1c6d724c987d7cdc2b50c0adbe6da051, 6, 0x13b3ddda7a1fb20b1fc470dcab2f347),
  (0, 0x2f69301f124f21f953235d22fc941459f351f853645c7c4fb78496559ce, 37503, 0x152b6c640399d709eae5ed174fde32),
  (0, 0x844a6d75d9c7d8605d870e47131735a24931432c0bb38bd6ed156db, 0x2949b54e3, 0x72522dda6799ae3f73d5b8c8d1d8),
  (0x240d60de39014f4268e1f614b68a9c2a30602cceb71b02a, 0x6956af4afcd38c910613655b4aef9479d15d4fc4147e500, 141610, 0x349cce23dc4ff788eacc8649),
  (0x14c3e3ec5db6738266ab14eef3e630182a61e8d63b, 0x1ec5df5dfd3530fe5b88441ce21b3cb8fa9fde0cc04, 0x113ee2, 0x7a9114fefed53119fb90a5),
  (0, 0x23979047dd073cc43093689f8151901b889acd, 124, 0xff9b08cbf026b62232f),
  (0, 0x2abc0aba23a24dece8db2a98c30de39bb8a0, 78736, 0xc9a9b8b5d6f9bfe903),
  (0, 0x236186861cd606ac826c382cacb9b65a, 0x2fd3a07b2ef1, 0x11ed9adc3b1ed706e),
  (0, 0x1d4d003494ca8bc156943, 201796, 0x184df40975d),
  (0x1781d6e8ca35bf9, 0x54f693c46c54444f, 0x28fef20e, 0x107a4add7),
  (0x331fdc61a, 0x3837d8796, 198, 322401),
  (0x216ace9, 0x3b1bf5e, 3192, 22539),
  (22246, 16989, 77, 530)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x4b8ae74987b5101364c18f76d6aff209f562dcc96a72ae3efdfdb45c07c03d44d23750b02d4329ba35e62e3595e12bb068094b3565222e0c0e454817d5f851cfb4fae585a1bdfb3841 := Ecpp.seg_prime b1
      [(0x34093caefa9dbc28b1278969089709c5ee5cd0a775e1387fdc8c906ef9a8a1c333dd1654f187e2d232991386987ecd558e12e3a18dd5178c4a903046c1ebd27dba1b2cbb2ef1a7e6d3, 0x41427051e876bd5a2cd6d2b2dcf9acc6a30646c68cb040e02cf18cbe88acc997e3619f09fe052e1e502019fb574a2dda8ce8bef0076c10ad523fa98caf932d936329d6954668df1135, 10, 0x2eaba2f65fda42c2af152eca80921cf33988ea405dba0b6bf847eddeb5e2eb9d012f4cc439),
  (0x8c0de04d1e34c6ab436edec5d094b330cbb77a2e1e94833b4aea7460d12420e3b7bb8eecb78dae6c39d86012d605b92077d427b3f6c99b57c85259b6607ca15d0a61a284774888d3, 0x68d689409ba7d15552bcb5e2ea71ae1c6e9c23ef6c1cc8c728410431e465affcd323b4299ec7c46d0ffe82483957ee7d095d0273e60fba93f852f765bc8356603354c64c92d0e5273, 628388, 0x2aa996ef58a26f4b81854b2199a85ddcb7f948227377e94df5ce71ff0a47edf1319c7433b),
  (0x352134627f3877eb948addb8c33f751f49eb6b7e5343bd71dbaeed14634cbc05dbd0db46e339e51be17c7acb193bdf0518b946392ccf49bc857f5100abad6e2c8463dd75e47b, 0x5c97c8cf05c413e93f81b3788ef2fed6348774d3babdbc1b2c58383929868bfb362deefec1fd49f9aad07d73dd9ca1368c7a5a4119c10b1bc9cf36fa0fc6514d13ff58caa590, 131410, 0x2c07e2b48747e0982331c3a1aa4dbbe17b3d36da4a00ce2fdce9e634378c678f3d6de35),
  (0x5b5c5dd4983588cf0b4f3cd29c80a280e1a60e01ebc92344125f8d1467380cfd278c884cd830cca5b277e7c867633c6da270ed31be52e23aa84ad03166653699d76b7270, 0x5085077f5f236666842563df622a976cc0e5578dca926ee95ba0209d0429744fb987493c77ad83025f8e8e14cf9f70b43942353b079ba985b647b91eeb6c29c8aa3571a9, 0x244376c, 0x32a6dd8a3f08733775025d5e4170afab248ac4516735ad8fbdeb388f5d654beaa9023),
  (0x1ede7f1b3b5ddf6f9f6b8f82b48c13acb7a918c3f9a94796f1b8b7f19949db27d71a86a030414714fa2e484893a715aecc5d639d6315db58721a7352ee5ae89398, 0xcf2aa25a7dbb4e938bbcc978df4e971468f31686f850ed8d6f6dd20577b5ad62d210a4f3f9c38c2bf0477fb9fe0c4de007f49ae239c9ef036ff725298b3e88d64, 0x53def811928c0e360, 0x15b9bfbfaabab036b32448688a488c0d5356b6dc32c1a5c6e2aa3f237fcfa37591),
  (0xc45d276582699a14a7600eaae184e81b53f85f91e71ab2e14ddc32ba6dcba8ec31799792800f33ed900ab2a81cfc460d1506567e13b7236e, 0x7ec5c73de17a96efac01026b3ddc6742f9c529a888619877298d97532693cf3561f6a06e437644b4540fdf9c209779111187794afced82d9e, 0x3cfc50, 0x286592562e6d513a3c9e408e3f1e3e71058ef3b653da795b15edcf0df),
  (0x1463cceab205f55f8702abc37b60a34f8d8b8f56dc02ebd852fb659032e6691926fc55af904503b59991ba9987d878647eee89029960, 0x136dd41f4d6ddfdbc5ed9410fa84a0a639d4991d6612bed245c9713d6848f0d6748802a85607df996743beecd83beb580705af16a424, 0x2fc3ed20f20, 0x8ac1fc5bd81ffbf8df831e983aea02225ca07e6af10cdeef5b0291)] _ (by decide +kernel)
    exact row_ok 73 146 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x6e67d6cde77bb2c382a728fec6281fd148e776718ea5b9f7271621fde98115a72020dec07424d8cb82abcbd88dd506d416f3fb3841 := Ecpp.chain_prime
      [(0xf64201f3e7b3f519f84fb3fb37274dec463a203aaa0d2c08f50e398363e804a3bc851bcbaed6434217bfa81fe3c4b6c2a817622bc, 0x39614cc072790383cb7677eea2ee2ebfb70a04de728899a4ac12c764ed92236e548dec1a8d6dfdc4fc3e85616d58f9cbb1460073ff, 0x1c9b922ad2, 0x26949f9b37f22787f3d7e46b6cd8a26c087eb05ee3d53c445257a1),
  (0, 0x15beac7dc5d82c576bcf4986acc3a5d1e9dc75c0fbc1e23949228f77e510332ebcbed880dca657069081983f0a34504dd, 47677, 0x7e9e8302f973fbc64ad20104c17714d8225a1f7d51a5e6e7a),
  (0, 0x44bb44b740e45d0d4ccab2b753cde60a812b455d44a9520994ca2924fb8b8edf1a30694b25b774639b9a413441b3c, 714873, 0x98c90cdbf52d508098d1c84f5661b763662107ef60d22bc),
  (0x7645bdc237f2929829b028e11fec78b87ee119cdca30cded3c9d71964701f5b79da54df53f3dd9c7771c2deb, 0x17c8f8c2c48745601276ee6cc23fe4dbc47fc63de15b2a61d414956e98afeeb82d9dcad7d820a681120f8238, 0xbc5c50e1, 0x2c7aa6e801b6e9de654415e21bf3acd1215b1f1bec536),
  (0x16f9a0b4dad4284502b80263b39b34e3d86f82026ebc48c0ba3b16957d29c6a597c4ff6b5339be76, 0x19f9c360938b926bbf4607ca919ed19538619c283da29a13a619bcb15d355ac31d2d3975deb44644, 0x4bda611a, 0x1443607ecc9ffe055a9b09adca7479e60bcfae925),
  (0x2342f6ba1a5d9ef71f2146c1433bd7c90a9a5df59ec01aa2806aa9226b0c8dead628326ae, 0x16611d24f977a1630d641b3364e0fe53da0040b02454d0ddee31153a644f419b3a03eb51, 0x1a436ba650, 0x5ca01bd2ee717c1ec5b02c699d250f215638d),
  (0x140ca8c7d50d36b1b0d02b31ed81a96c12f0a3e6af096cd8f69cfcd705f84400, 0x7cbce962d859f98b66f967b460b6e0c2bf80f44534aaa1b954b4605bdfe82d3, 0x15359c, 0x7da621d631573385284a8b91ef5c763f),
  (0xbabf2893c630ece9d786db726a2a51c8ef38eadac1df3a6981319941d5, 0x3d4b16893661f87e2e80c4e9727ce2fb3aeb78f10b2cfe164b97471d6, 0x9289b668, 0x516e9938b2a6470eae3150220eccab),
  (0, 0x13a11929f9aadf25635e6181f0f57350ab4f5fc4c16cf39bf6c, 0x69ab4b0bbcc29cc, 0x29086c1934903cbba453735d09),
  (0, 0x1912ca5c2c5f098cbabc76c43b7ad06fe2b8, 0x147f469159, 0x10b4e464c03f236c26e),
  (0, 0x2f9e64ad7870c32870e204ae873, 0x223b0e7f87, 0x1042810d9ea178),
  (0, 0x15ff9e7a7bfb44274f, 0x6b3c378b, 0x16d91f117a),
  (0x2bf291671d, 0x131e0dedae, 32726, 0x125285),
  (0x105a55, 0x1d74b3, 1304, 12095),
  (997, 3010, 27, 296)] _ (by decide +kernel)
    exact row_ok 25 146 b0 (by decide +kernel)
  · have b2 : Nat.Prime 0x198cfe5641433b6f105fcd1773878bac05 := Ecpp.chain_prime
      [(0x9bdebd6055b55fe16e02bdee14ff19735, 0xd57c1beaae8b1cd4f349cb51ca369e21, 0x195be7b3f0988, 0x11367d07aa2ee18143),
  (0x16c4de4a659fcffdcad4b, 0x48d931a253dd7ff4ead24, 0x245de854, 0xf59cdb8addb),
  (0x507f091eff127, 0x67dee3fc6e5333, 0x49fe3f, 0x1579cff6),
  (0xb3ebf9dd, 0x12a740260, 36658, 125237),
  (55652, 78652, 136, 1809),
  (489, 181, 8, 137)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x450037708df6cdc02f1126852179c04ce26592f4d3ef31a40c7a86d892dcc7c9f9cdbd4e62f9cc1f82600f735f6288f5bf31bde257447f274d90c3147c5 := Ecpp.seg_prime b2
      [(0x32f0da85156eae89eeae0f1612bdc8c7162d4b0d3b3006959c4ff4ed7a8a2f3419db422466490b03b0e15aabd4ee62ccf87ebb00cb71b0fb38809e456bb, 0x11818e845c2f1e66ca740f6e144d9eda2df2159f50a18905c2a8b0e339a297317ff2794c96a707fd632ecde96d44fc5416f08c1aba6424e798a97c9607, 0x7f022e780, 0x5a62b971942f1a04488c07f98d540fdf4a33017b4e701f79fa3e24454bc3bb),
  (0x82dfe539e9fcb79ecc1e59efe4a8a53c8552868625f5447233c08e0a867f4019006be091aaa78d3b66976e02434625befebc482f651040f663, 0x8ad9864edaedf92f9718e28f7b0e79604ba1272134d901cea80b9e46c483f2a5b54333c76d4fc4176a7c84ea6bff107fef70895e02cad5eadf, 0x20f9fd74, 0x3698038e05e672e86353fd904342b702a27840119fb4131e831597419b),
  (0x3732cd5c39b41ed8cd139f94598517c09d0c28822553f0f338cbe38a790ad93931ccdbbed75dce3c6484d256a3b4199c97ad07112a5, 0x3453a5e452dbae03be05b3cf4fa929bbcf9e292b4fad4188f3cd62327c6b2c24be2d2e6e1c1dc1d99e2fac2edc60573ec3f6cf7c50f, 0x2bfa07ec, 0xa840375509ce25524665cf16caf800149a62abcbdeda20d322a0d3),
  (0x3d9a591db08fe12677ee54ae6b956a996999a1b43da9a1a1f73de2f96f504be764959088e69b4df1226f8c118e619f68a94, 0x168af59ea9251a38f85fffb1e809140311c417d0c884f45196dbaf8c36c0732f468e87073c23b575f36c5ecefa3bf0b729c5, 0x44289c, 0x11702a729b45cf40d529ab4d66e3b3b1d6a3083e74f84c8a69b),
  (0x226ea2ef173c509490ab0889296e14805c910679e216195d6c5131fe8ef4ef3e0546ae57dadc7e23a29bb4a0ca1dbd, 0x1600f5ac6e6087e6087ea96a012bbca798d098f35f244f1b3b387686209424679cc1f3fbacb971cc41330b1ea9ef78, 0x15ca57f6c, 0x2c9c01a805d1129660ab7eaab75b91f86bbf1d106d9ebcc1),
  (0, 0xa45cacfe14b5b2135bf0bbbf1eba22d8a4b8c751aa25b133fc59323fba50690f466baa65578095a9f8b36, 0xce45c8aff872ee2cb1b, 0x211e479feb5f8772d3a2badbbce554aeb306789faad8),
  (0, 0x4028294b17978ac801e8df8dd86f58b99b6c84197852f0748858d94936ba3973a7a, 0x1d3f5d8f, 0x3a113498a6accff5558bca3896ec9b7420),
  (0, 0x1ca8afe773f2483674e7171d76384f8fd1cdba03361ea2c9a5239dec3660, 2023, 0x470a8c1899e0723015abb2bd323840),
  (0, 0x44fcd8ce5c365513cd6c6305e3b229f771005e6aa07425eed06979585, 0x154b985, 0x4f0916cfe7b887ead4b6e48f72044),
  (0x2c23e620b206cf1bc49fb163d2798a9bd0be270253db179349f, 0x30134d0ae63904e4c7bdb2a1efa147ee12c822881b782bb5de1, 4780, 0x82c88d8a0f83f413e3f3906611),
  (0xa8f2c5745ad639864c610634262cd7feed3ea8416cdb0f6, 0x19ff082607f67258e4020d02900dfdc63e30f16d93a4a352, 0x2586846c89a8eb6, 0x1bf8d29b90c1557bd78d74317)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x2d06e27ca14dc97d7739a8f966d5ae25b48d75b6639d2be0d6d6f4bd2cb4b614cda76cff671cbbfe5105c8bdabb2035d53e19fce1ce53363793fafc24e9915611dc419b4fae585a1bdfb3841 := Ecpp.seg_prime b1
      [(0x29d6ff0eab0cb60fcc1f4c7eac18674267228b9e827e28410651e0d87894080b73667c98c716cae6f181f22890b002709cc233d484e820042e8f8bf811b06dfd188a64d167cf9a36ac2df9d7, 0x114cc8e9dd77cd15e6671b5dd4a0fd92cff70bacb108e3733350020d4ca822e43513b1629e07084ae43dae603c14d9517d31dd66a9c2f6be951f31fe477a6b8c0f5553bfa75e3e2fdbd567e3, 1756, 0x3ffb22e2ac4b8ce55ec2d27aa318989f5ccca6e0af51160b9302043a8b8e1aff3d251dce14a3),
  (0x983fbce032ab970a9aff51f3e7c6a6ddb89464d166aff3af7a945bfba99cb8d4ea4164f269262fcace7013f4206a63d75c9f7da4c60f526e8ba5083c69665cca5f658297ff6d1604a94c, 0x5e226664d54cc7be211f519fb77b13d859980986891b874ecacc8dcdb2cbf965de320431fd5032c6c33634af980a7d737538f1205f228c6d0475789abffd89870e62589ad0a23437b8838, 441, 0xcc4e7aa7a82377aa533cad2c5e726a6b7949be1ff664230e4e9537cabc59a40f5b77e357026),
  (0, 0x1ed1aec57da27b5d2cc11981b81d31db0a845685972fa236b4a0f65477376101720ab391280593162aa389d42c920be0d7d4be64872fefda68e14fdebc2e3b1556947548afc9b82c459, 34825, 0x7689a356f7eff40ead045e6d91e204844f20b97070a413df9661febf9a652581327b2ef5a0),
  (0, 0x4e61c9221d0cff6c3dd8d1de3fce922e10b8b1e1a0561a39dadb83af9879d37f281decf2c1af25aadd7597c891f3288b0e38041af8a72542d108f2ae65005a5ebf1c58568e3133b, 9, 0x2edcdceadb99372b1e6dcd80013163030bddd5544c505fb7633ba186534af29d5ff57efc),
  (0x23f626d095f63d2de66b97cda5dfb35195bd770512d13528b3d818b96b9928c78c29e3f5c1fc6394ae8122246002c7e08c53f1d6d98ea7c013f4c19c25b87229495d5f3b0bd4, 0x956fe8136de550be193fbb869cac2c671001ba335112dbb86777f90ebb7f96f41064152fde12d9f7c623f261c59622c5dfcbf9ecfb49b7e4d42b608dcdedef3b34069af8813ecc, 0x4e44b6589, 0x3c443ea0dea9c1c9c0001e1e73abb5c620ea77d767ab5fcbc6c2a129f78d948d4d685faa),
  (0x1d12243b7769c0c77f5e9ec6e0f003e387df64b18503dcc9b689432c15337cef55474034653a48ae40e68c6a56b7fb944121c8cd5e9def186483d0479f8dfa252e8988, 0x500f2ba97997d6f56f1d7057d27fdb2c0b3bdca4827b348af5dc633dc55269fbf8c468abf87fae8f0422dafc771be8eec11e04a678bcc0fdc3d0d8c3dfbf89ffac932, 0x1e773a27, 0x1c7908c386ed5d8b508c3447d5a197f1575485caa19c23fa20dd8db8248db8671006),
  (0xe283c6fb56bf3a1409053da47ef6bc80ec5681e38d7cc43fca4ce406089e0c4cc36bb7c907802aa5612d207d7a90d8ef5edbe79ae4d134b82c67fc65eb3b94, 0x1eb3d59394e3e0734bcdc6b536c159855c30e59091df5ad7745deee82ebf14d01db098dfbed42d288c4ef23c7729be7f8a91b6ab075be27e8c609aee965bfc, 20799, 0x25c652598cef88a890c23ff7ca0e8b91ae8feef3df3cbf046f8e8e422014e8c4)] _ (by decide +kernel)
    exact row_ok 80 146 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x9b61d1360cf6d6230e9dbf24dbeba4b78d17f932ebd60cd0273bda22804aee1e4d141532e5e46452272e58456fa545 := Ecpp.chain_prime
      [(0xe59756eb3170030952b946968f617a0402f9c23962a9e42ae0678178e771c513df77fd294b63c113dfeff172a0f5a, 0x183bc54a8612b2a2cbd3e0cd03a4df9898c5fe8ff005767a3797d6510ac6591e33439190ab37eadcf9e1d2a997f3f2, 0x64cf0218, 0x29b4fb7d15a8a768c6b90ca62aacacc06fe4b067123974a3),
  (0x1864da36a587d1c115b266fc45c890a64a4b331d2e84aef0b266d715a1e206c1ad882b5f792084d0c1a129, 0xa0a24139affa6e9366ba908c31f2b4a82c32f673ca923bc03b21bdbb153aa3239fd89b30db10b799baf1ae, 354425, 0x3cca82a4b6e831a49db216f8bdc4ab3f8cb38243b130),
  (0x38bb6398aaed73c06aca81b6bb88eb658e2c25efc0f85b2aa88483931d111aa0bfaeac3d1bf05a96b7, 0x1036e04415657715ec0c24635db09f77d80dd482719b38364261e5bf5d19a0f6b8665f916b3efd3a4d, 0xb3ca674, 0xeea99afb768eefb515d5ef5f5c162179d80a5d565),
  (0, 0x3b09a3642b82181e5b4a656e8bbdfea3972ad1df160ff94063ab874a74740044e26a5bb66c2, 0x6b54d4, 0xb26718d7ffab711e6a640525746e46c9dc2fe5),
  (0x913483b3399f360dc51c59aedf17d95fcac4f2cdd7bf8c628880493775e026b074d93, 0x89ec6de855ae2c0c7bb70d85dd6f09a0a8d2d6362f159318885e074907c66183cb067, 0x850d60c81484, 0x5de1fd53d9e0a72131edeed2d236df324b),
  (0, 0x861c24a801b1090ac67f1c42f9632f50fdd29f10d4a8b8186821de929, 1497, 0x1ab7bd30c2717542260f2f92cc86b2),
  (0x5169520cbf1de28de3e62ebdf282ea126edd87693ad62a50ebce2be, 0x1d6087c7eb21c4fa7dba782a62273d9a1888430862dd52a9c7b6e12, 0xd9e470, 0x558d0814d00a388058d94a8ad559),
  (0x4630d016e09743d0f3cd035ac2bb5ac67592d620ed9175626, 0x2ba2bb30ed9df426a28e467f0e187c1587a12619fae27d2, 4, 0xa3c4717a3a7533373c7474df3),
  (0, 0x17c3c6b684d63e412a02d9f216e8cae49c57f6ac3050f0bc8, 127453, 0x18e765fcb7bc0db73ff9aee96),
  (0, 0x76091b9da07dcfa09b728d7201220efa524ef9c3bebf, 75, 0x2425aeafced3565e2aa9baa),
  (0x298fe4b7645d6c76b804b7851831ae1409777c6c637, 0x1dd1967236ce1a83515739008ad1aada798f2e360b7, 1521, 0x6ef888a764c91d6431aeae),
  (0x29366470557aaf1a5fb5a64dff8d60c59743857, 0x67e5ed4b06a395e653a09db4b46333a720648b7a, 0x25fbc0d, 0x2a8e8c785055099080878),
  (0, 0x3984270109485836871e76058c85212a1, 12, 0x19fdf9d1089878e587),
  (0, 0x1afa64ccd7503850d0db762a1a2c5d9a, 0x5dd2adb89810, 0x6c079eb75b7c9236b),
  (0, 0x185f521182c8b38d5c0fd, 0xa061e25d1c, 0xa07cdfafbcb),
  (0x34cb04c93cd, 0xbe9c93f19d0, 582093, 0x16eaf68),
  (0x8e5db2, 0x17c5585, 700, 13853),
  (44150, 20490, 36, 513),
  (29, 497, 13, 170)] _ (by decide +kernel)
    exact row_ok 10 147 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x11369af4ac56c3f46e15df15dbbfc03cee0f8b36d206e3afdbd6dbb22ba5c83b81cdf0da87d3f4f57f9ba9ce3 := Ecpp.chain_prime
      [(0xd61323a1cb1e4ca16a1973386e9acca57146d23ece992ba4337935d42d0f5881eeb90fbc6231080197ee9fde, 0x538d5bcb87bd5bfe2aa22b30bb99ef26f4c7cabe8219b40175541b52b3e76861b740e26f53218e22c3a9faba, 71488, 0x5b09daa5d4551e1cbd49a5c68acd022afd308af4ffddd),
  (0xe620b5e9a25ec7a0541a2ca5e62e5215f784ea618bd06c5ddddebee6c9f3440b95c9cecab58cfc9d5149, 0x7923d39868f3bc2d3ce24ecaf88914ccbd77babb7cd84cf0214be7d69258aef0cfab3092c056cf536a3b, 1725, 0xb1b54555b2290ec79e84a3697434bf082e1a09d9f2),
  (0, 0x21c6c680a3290ad4921b76401fdf6d6a38360f7324b1e698bfb9186f191406cede9a0d27202505fa13, 0x4b46605, 0xdaed1f79ac8ee5ea366477bcd909b8c82a2921fb4),
  (0xcd67a1bd2505cc22905c688fbe9d68ec22bc37bedd7f1ca3d65575596483baa19767ace88b, 0x2c8986c6f5d38f8bdb5fcc5e364ec58cb56b164b18b73192f9e5cd3a3f65491559a3016144d, 0x18fe3a9944, 0x30ef2266c5c64b8cdecd875558731e1fdec207),
  (0, 0x1f1a44dce6781ab4fe699fd67e4100f63f4e13785ed1d0d3ec43efabf4c64c3cde, 624, 0x2f40cdc006a6c1da0d0334cbeb5ea4430b),
  (0, 0xbdb5f7ccd64df539b4ad723edc286e6b620bfeb61499062aa87b31a66f101a0, 0xa5f40913b384, 0x1b567ab9dd455e8e6e4580d714ceab281),
  (0x3082b2b822cea77c6c32116d0f86dadd63847a3720a0a9ebe65, 0xb986380d9aa3a77363ee32db9c4a1c6183602f34862c780bbce, 0x849deb01e95d52a4, 0x1c72cf016bb02d7ade552d4030d),
  (0, 0x410cc7fbc78c028cff51e87dbc0e55e8fedc, 139159, 0x2e236b2b0ec5cf7c89a),
  (0, 0x2a89cc34259d170dfde45f3022c845ed, 0x3d198bc, 0x116cca1e081f0e799),
  (0, 0x4bcdbc0cbd03ac00067a53528, 31, 0x96a4d3d43be74),
  (0, 0x539231f0abded1cae2e4f50d, 0x17eb9f8a723, 0x2cca863a4f76e),
  (0x2ce1185af5f5fc, 0xf4df62aef5cc, 0x33f7a58, 0x2c972887),
  (0x1ea785a, 0x1063a22e, 4480, 93945),
  (34717, 29371, 72, 1437),
  (953, 48, 11, 146)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x65643ca2521637e9d7a1a6ccfc5cf586c707e284272facea81907e8cb016937fa742181276df2948a4d34b6feee77a5af5c3c0b19661b1dee1165500c43e67b9c28b5e81945 := Ecpp.seg_prime b1
      [(0x2f52be6b5372772ca25b83de2a2acb517334bf07e5e44758c284af9da7c57d798b03e2f3ef0fc7ce2e63afb8914e5fc65efe4c4747dc6276516841656a2b6762484e1f17975, 0x53c7ab08effb61cdd8e20fdca3cc04c0d0fa85a228d795cfacf1f0fe5bdff726b2fa9c234a1dacb026dc19f023271ebfea88418b81f01a44bb41f1dede24b44dc8925c1532d, 0x3136ca6654279974, 0xc372295bbaa2479fc841c24e71eb339d20c55f5e855967a606de199e19aa737aeee1bf),
  (0x18131ed486e0c2d9845e8cccb07e55bb8681590c515994bbedfc8ff5a0b660996c890abb3da8a932c21d5ab8f7c9ef9a9a8a3f22d6aad0972c3bab2ff751, 0xe0f660bfa9b9b31cdf4657dc722a734398ad1166402f638b8dd35355ec1561fc76c6ba14c506f3941d8d15ff869f88c832fad6d5f854279cd58daaccc8a, 0xf1d04efd, 0x6bf8befca6b12112e013d9f4f653d345c53280185f5b9adf07732607ba01dc),
  (0x4519bb0f6905557dc9674292592f543ba41d2640e765d7865ac9d4507e9dc5988d69314dbecb72305420a5585085ffcf87df5f31fa09f3ec88b, 0x190921d3cc6402b5bab73b6698790eb19751f83e35c12589b472a117159375cb9e64f0c540c25dcfda302685142fa364731ac45208972aea7ae8, 0xa86cf4, 0x14fe0ca909d27c6c96c2b9db3dfc5e8eb703f829f1901adb270adf56abf),
  (0, 0x9dbaffe728d0c1673b72d3745190b1ab82132ea58f9fcba2a1871eb9c9bb991009fb0637026979d1893771d63f7c1fe5f31289e0be443, 0x1141d43, 0xc080b29bf19409f1c28672bd15e4e4350c405f3d414fea4214fc44e),
  (0, 0x1654888aea0f3ef5990cf0db029c205bd725e445e71aa0d2dcb862a255d7a54b7365836a99e4dd6f6b0e5afddb269888444e6fb9, 217408, 0x167442ffe21efed301038ed25a0c21d19bdce543a61125399c317),
  (0, 0x7de57dc2e46fda8c1b520ca44ef8568896027a5ca2321fd28887e3b7c75c7949ab8656e01b3bb31472684a1c81763999f03, 397, 0x79f400bf1ff589a90a5de919fae8c9d4420e49023d67b39b30),
  (0x766afa11dc429fcc5eb6423c2cd8320b4cb690700bdb3f8419e57a3b3975cd66ea7505f6dfb89a49d44ee3f8afb3a4540, 0x111f96aa8a681d34ca838b83a5f1bc345c48a950e9b28d40510d6f7738b42eecc026d8a19d2947c5ade7945e835e9720c, 122, 0x4f1a7e8e164a43a4b5172af02834f2472efdf4cbfcc2c729f),
  (0x10fe0b02628f4280d7d0aaf051017d945654b5f1da727114f5231a03dae22a3edaf9fd7fc03bdd00ff98abc0b5509c3e, 0x930b0202a5632a717278609ab7588201047ea8e8eae010ab9e65e33bb6727683b93bf28ed52750936d19634a070b416, 0x12a52509, 0x1415ce70d05f7c9513e4d174c21df6985c04b967598618176)] _ (by decide +kernel)
    exact row_ok 64 147 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0x40fc170419d4d18b060c5c3048481 := Ecpp.chain_prime
      [(0, 0x47f623ed0073e765e270504c576b, 0x485d00, 0xadf0a00d7a3ae7f),
  (0, 0x17e5fe9f279192316dc64c8, 28092, 0xcadf1e3064e5),
  (0, 0x1f33822a9b57868323de, 601023, 0x1b928278684),
  (0x1de0ce98667cfdf, 0x3763120d184d618, 0x3a741f, 0x4398a13e),
  (0xd90ebab27, 0x7c65aaf5a, 67066, 0x1205d5),
  (691649, 997639, 465, 1296),
  (935, 655, 16, 149)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x159047f4373628ea2f84a5ba62af2790a354ed70e5641c10f6a8a8e03c470aa0037592274f842b35610a272ac6e380fcef0d41e81945 := Ecpp.seg_prime b1
      [(0x7430d623bad3e3977439841a06b7f2dad9ac576eee4362ac0e3d1c6a397ad4f1c2a81293c6a7f8fbe7ab5d1a1cf2f5ab816e705688a, 0x5378130cc3df264f079409ed2a2e2a96129d74341f4a684823a326bd80605bc8d9abe80c0e7b54c059fe9ed2eb3ef043db77927a917, 164687, 0x12de4bc6af828a6912789833ef3d1f0cb510c3865ad498210d306d4),
  (0, 0x7f7f5ea3efe9e7806406cb0a483fdb03a07eb48cf1bca647ad61e48128d81520f933e838a7f5098e9bfb36c11ee7b2768141f19, 4, 0x23dcc46fb455163017c7891ba3d48d310573bbe02ae9fa0d9865),
  (0x1ddc2374872eb00684c7841741d544997a7bd40212fc5208ce85aabf1b522c639245299d09c47f439aaa1f54ec71b997b0d0916, 0x1f92169e3df644187fe519221014913b12a89a4b1036c75c126f3480b0c3183d155f56a6e1119ae07359ccd873050c459cd1532, 0x26d5843ff8, 0x1b2102eaf83e03c426f79567f3f5eb3a4da378a61708b5e73da9),
  (0, 0x51f49e91980ea44b1a7d9b6570f37b99d77abec72f6583aa68ff1edade5a5c7256c8ba2bccf56548e905876d89a8a, 0x6ad47b, 0x141354b8d4bf377973999cd360564bc208114c1527e5e64),
  (0, 0x1adb4d96b37d967e5536644a74dffea3419a5c1b99cb0a4070b706b31d0bbd3149dc5166ce53112b43f90fb2, 256, 0x852083122da09f4d3e67547d4dbeda1c31572fa51bcf),
  (0, 0x1f82f1256bb9aeddd9a1b7cf2044e6a92c74671fc1558092506018c892214347fbaf771bf631aadf3f15c2, 0xd5c2cbca7f, 0xc42df6e700ad07f808d55ddd269d139a5fa61b9917a),
  (0, 0x24fbda95345589791ad9b0971be0e6c93757702f4637385e6b000179b9ae8dc4ff3264d4ccc1, 0x294e751, 0xf55a647b94ab23a65e7765123f860951ee789c),
  (0x565aed02a4ef479e603fc03c1689892892f8437f3e6a0af3246fbe789512d9564bc05, 0xe6ed1a05db16ee76e8676335e89633cc25a92815fdfda8505c76c204f7bc34f246e75, 0x187a8a0, 0xf646f266e3e5463c52616b4dca975132fd3),
  (0, 0x4ef1a1ebf3859fd6825a8dd7c0ed449d20ffccba984375d678fdccbed33ab2d, 0xca47af2a24, 0xbbe27351c2174c75b479f75f96b77b05),
  (0, 0x88c2aee9d245da44052bcaaef3c216a702c907c35789194334e2f, 55633, 0xf3657bc1fbd8c1af9f24517ca74),
  (0, 0x504d886b46317135556fa861791a154958d1dd3da8262ecb, 0x3c5926e9d070357d9e524, 0x1a183bce6b6a28643179bd109)] _ (by decide +kernel)
    exact row_ok 26 147 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x12f7b0c9dd45c793af2d5036c9671abe0438adb13fba571f12e68592cb02d0ed4a628ece45b728b3acb8391afe245ee59 := Ecpp.chain_prime
      [(0x110f1539c28decc3dccfef91e404e32c77637f5d5035b8749827c0641eae856445f73fcb4e53e6a4f2f2bf2a2895ba52c, 0x24803be5f444d272b29aa2bac9b0fea162cc7cda98666ab64e0ec18588cc93518449e8ebac988d4fbe755f8abf578328, 0x446512243ac02, 0x316def183753659ca8ab0f20ac4ac9bce9d1bc855fee04a09),
  (0x25840238bdac6a26847675ed4092f36c21a563bf000112ea82c8fa4abc414a392047897eef035a721f96, 0x24348c557f5d7672ff72696ab1584ceef97c7a6f56213e04fa9f3da935ece3c29b097fafa261c55fd81d, 2632, 0x1a34010b26806c4f4930479e30d30c72c604fa50b47),
  (0, 0x1cd31f279a60b1134a3702dbf80ed43b5508cae959ac4a2d1621586c4c3d8aaf1d3e0342d1fa7b7fc, 0x2ba9d4, 0x308557b4917521ee47b1d24f85abb3c510c64cb05),
  (0x1dd755763f7e3727c2b50a8fb7d67efdd07fa658d93c79b6aa1b783f7cb52524df0c2cbc55d6, 0x22fe54bcd7c1ba8e8a85a7d269078326c8b8eadf6e4829d0e41265886e942cf7ddfdee616aa1, 0xe7eb6b, 0x35310367f6500fc56eb3517f1b7d0155516e9e),
  (0, 0x1c8d409abe75d4d3f679f2e58586d6b6116692c840e4e0baf7cf448ee6bc2c92d26b9d, 0xed5573b6bc, 0x1424fa3b18569f5b9a94e3df17499ebfcc61),
  (0, 0xec1403a25838ab77cbf5e91cd847a1ce3ac8203255386d31c1de04eccde, 2163, 0x1d4b6857dcbe7678ea0501fff71e0a6),
  (0x38ba0c83219a3f445f1b98f90e833f59b7b8343abf7a51371191129f3, 0x29fcfe0ccd4d77cadf973608cbaa825276fd675a9299d3c25bd2f513f, 0x2067ce, 0x34983f8566d5a8f423474fbd183d7),
  (0, 0x566a609f0fd1211921283af36f3f8431dd9bf8d30253f0dae93, 0x1da328605134e6bb419, 0x133209eb95b56321f7338b76f72),
  (0, 0x146750bc9068264c8bf0a60d2b9f55aa49, 0x24882ed, 0x194457e4711300ee56),
  (0, 0x6b08a74bac83afd6b37ddc5e6d0, 6517, 0xe09f390ed0633c),
  (0, 0x3947a665dcc826f8b0dcb5e7, 233868, 0x124355d21fe95),
  (0, 0xd5813c3d37956114b61, 269668, 0x1aecd4fe4d9),
  (0x3527e511051e756, 0x2974990512d5652, 165616, 0x9113d2eb),
  (0x29e2585bda5, 0x135f619ed9c, 426616, 0x24a263),
  (0x21ddc2, 0x5be29d, 533, 9536),
  (10433, 1708, 29, 412)] _ (by decide +kernel)
    exact row_ok 12 148 b0 (by decide +kernel)
  · have b1 : Nat.Prime 0xfa7c87dd25b9f653b432367ea6845ba7c147cadf712e31f0acae5856614a95111faa4a25740330dc3e49c11e698f := Ecpp.chain_prime
      [(0xea4e8b8d63e405f326c70c89e2f744d5e98f990a7ffcebee31fcd11212581652fcc1eaf03c16d87cb859be8da1d0, 0xc122c0ef323422fc74ac636266acc9781e25e7217d6c8cf628e8bf2ed6a9c7ee3b6279fdc901a5715e42b4c341dc, 0x35b15017769e24, 0x7eb4f16fa0b55644be47511cb52c5540a3b774223750d),
  (0x10694de50bc52f6ae34e499491a4a657533db5c7a0ffdf718699fe8f120c4b983c53227c3704476, 0x2810acb85cea42c17e3d6f547e47e42ae19a99ac1e01dc5ecffa9b93a95275ce85cb2718924200f, 0x1fc5b48d5fe, 0xa96418c82e476529d29151d671869616791da5e7),
  (0x194eb6a6e66b6bc5c13d5b3d68a64ba021bb67efe57af818376b6f7ee3a2d7c1c9a11, 0x1b7f8ec179a96c9760810d5c5cf7a0f8cec47eaafc0b36e3539309ed8768efb93e562, 10, 0x281c61ca5b42a0035cef58ad2b5873772e5),
  (0, 0x22084b0cccb3e59cb45a52055c285fe8729a37457864124790acaed7b0a38fba797a, 0x93aba12c, 0x653c8ea556b9ccc516757b2b7d3e7d95db),
  (0x28f2bfb0fc1d13359ea0ec7449ce571a856f522bbfb9d73231eac399f116, 0x2608e83181583615d26b19dda5c7499e5c5ad3d39ade367984c914170f60, 0x10f0c62, 0x2f26cc5e8ef45bd0824d6d011ad62c3),
  (0x6900f72a17cffb5158c4854a168e1485c1c25b936c734d760ecc5, 0x4f2a92daedfa0d60f0d55a10b0a427a06b95dca63da1c8e54afc0d, 36, 0x1a3b6bcc7560ca6095d11afe7821),
  (0x7461ee94d2439c1209cb96086d64b9787de22e37024553fc6562, 0x20c747707d2a959eaebfdccf000535de1a3b2bf0635838f848c93, 2, 0x749b2585015b43f85cc0c7d4dd7),
  (0x14787c9fb76f49a1777ee49c15574c54da1b8f8c8c2d2bc4570db, 0x1f41fad5422679ce32e10072ba2346a3cc3afc533a2c4c78baae, 0x208c770d, 0x43e97bc285233fb05c73eec253c),
  (0, 0x71101eed7cca01178315da77f11ed666c922873dc5cf1, 148197, 0x1c921a6b5da9d3c20b94faa),
  (0, 0x65470b2ea49fe1d5e2d7c81a85f3a19f02c65d2c, 0x1844abe81c537331d, 0xc0c4352cbdfda628676e8),
  (0, 0x157b4342cd1e9ba128fd8de1f, 76, 0x5d0926582932f),
  (0, 0x8c1f4955e3802c83b236e61, 0x23217f2a3d0, 0x8d68fd1971d7),
  (0x1eca69e768600, 0x464050c119dec, 0xf497cb, 0x7a5b878),
  (0x1d9ad1b, 0x150f11e, 2383, 49244),
  (8492, 6418, 72, 403)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x191a73f6140efbe09a90b726461d9d8de2c8304ec40372bf880babf2f5a9471439e2ae93afd30ef934e5bf3de1a97360b7bf6a34d5238d887e59 := Ecpp.seg_prime b1
      [(0, 0x4cbd2b8ca9c8a160a60da86b8846d16a7eabc2ce7069058ff46b056078384450337f493d21329f3095f1258245ddec068fcf837948f1fb01a36, 4, 0x123c920e6298ee387f5a5026ebe162c87dc97d6a519a78503fff9193e9b),
  (0x33ede2d418011c9d309bd50c1197f1afe87cc15191509c053ecc6a4028c91d33159b303735e650c138236b18572419e8ed09b8a36cde7f99dcd, 0x31b1fadf56c2f195a4739d39a47085a0d865c8f3c5018861d5e99e0d7e6e14532b4e0d88fa8d6cd5ab6f2aeeed564314b448a07c9a9ea7a2121, 115, 0x8de6dee8c960ec834dd4b28cb98a75d422840c9e92f2b8d2218eda7422),
  (0, 0x2fd94e32882e090d078a282ea31429140a61aa5e784ee17f977bfcf4f7011c4426495125875c8ae6a5773da8bb667d7c085b809bb1b4e10d8, 21, 0x8c5c6e1ee1b9206bf3653cd375a1bb0da39d48cce168c5169ad3da46),
  (0, 0x2ec3f5309dc6061c4c72410aa79aa1fb3af7302209edc6c578216cb0923dedb04d1ae697986312017d43ac64d2306d3c2aa719f2fe60726, 0xd32cc009, 0x6d80bdca4fca8badff7324e504102895243bf029abf33bd502b5c708),
  (0xca46b04885fe596b24c05dd745ac51ff52a525c780f7b341ed8ea1f9607c0664e5a0b4284cbd0b8d6f2dba4f19fb45ee48e9a035, 0x6a31dccae19989d74c788dfde1582abe98d8615d50705af847b8913657c98c9ef50dd0cfb597655db75526c3c883c412694dcf72, 94, 0x1cca3f5069fb6c93b90901e31258d822b55fffd5ff6d5d68549eb),
  (0x4cb97d8b2c3f5d0f8aa1197e1e1b24ac269544552eff6851db42738abe7258ee2c81c2b4a36724ae4b90c22e6a94f9d1cbb186, 0x1b8aafe1fc23ec0254477cec1303ca66344ff4d1ad98a60d5a4d975b7d3287498e67f5c753e5eb4eb9ae4abaae3794e7fcfe22c, 34, 0x3f479ebab5c0c4cbc149eb74b37cb7f94a128c62f96eb2e776b3),
  (0, 0x1a0479046a2a8ccb8d2733dabc2608de147c9f829b72ac8d3fa5c5e768d7c62b4f32e8fc8ce0d5c2277c8f0802807f21f2d69, 103, 0x7f096d707558858d7d0441f5b5aaf4202db4d7f5dd0009e9260),
  (0x2305eba8c69e8d613616c140f527795faad6521f587f0ccb598b3256c4416a059c4c938c926bebbd8feb42f2427cdf642665, 0x42c94a224ac0a88b6f65389e5af1113c4ae7763eb120520240524604641fc0680a9020eab41a5f149d5ca86e9f956d04585, 17, 0xffe737e2dc090ace4b704473919a345845b3075f76de817a72),
  (0x1984fdf8e913e4ad15e84447fc271af81d088744bbd5695b607667f94d93736716a3135c509ced1924185841ad5246ee783, 0x1cccecf50fb801241f34667447f61db28227bce557ba2cd0af105ea1997ee31aa6385e9d4d00e315b52eb1f146da4d35536, 0x2789437, 0x64da4a91fe8b3572a7004ce3ec8df014d3738a73f83b44abf2)] _ (by decide +kernel)
    exact row_ok 35 148 b0 (by decide +kernel)
  · have b4 : Nat.Prime 0x3403533285d13da1548c16fef := Ecpp.chain_prime
      [(0, 0xf836a6a253acce56fcfb7a90, 0x7e129c7c, 0x9d9d728c4a6d),
  (0, 0xaa54c4f01c5319cd, 0x770c55, 0xc332db88a),
  (0x929da6c699b, 0x1a0fec30105, 581617, 0x5f879c),
  (0x9243c6, 0x1132c1a, 1518, 21819),
  (17490, 14042, 47, 362)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x92f2da3e18bee4fdb0196439039f2003f09236cee44bf618f879c3148befed76dcb0090acea9630eb83f16ec5627dc505 := Ecpp.seg_prime b4
      [(0x4a2a23827a592c02a65d4b9fcea039ec82c6e7052f4b561803595c86ebf6d0c42defe53875429ec236eacffe531dda0e5, 0x4adcfb2f6d9a22960eee3932cfa830c459a8b8aac7fdf930799fdc36628f57f808c52b0de37ec46237898d86a8abce4f8, 0x1b4e2809c, 0x7ca7bac49d940e3f3bd663ee7fe0847f702a694d04e9fa6e7),
  (0x774c058d3d05829f324dd570082872575a2fa0eae5f4ccb267bd266df053fe4a8c30aac7876b1c4de6f8353f, 0x43da2cf25f113f0de1c64d326d5dd125a410b766be2be81a491390a953991f3d353acf0d33c50ec0c7ae5a834, 0x175b02, 0x5b76a3a687071e4eed9028ed43732a148bb2cca353f71),
  (0x2352bfe85d827d7591494ae6e7552eebc356d461eefb1af547f8168aadd856e036659648d3b5fa6cbc5a, 0x1acc46d92c403d18266577408c0d7127036505c6afdec1af6a36d98a53f3f7df094ebaf0a1e4862bf03a, 0x1b9247, 0x1e05db64eef7abb332a016a704249a0106742bfdd96),
  (0, 0x325856ae87ecacf2a7e22cfcbb1d809092cee37fd485d84eff9b0770409c5fadf1697df56d004c, 3, 0x6ecb3c9bdf663033053fb540a4805c6ec4876742),
  (0x9858db21ed650b09fc6c2c120ed59632ca861d3bf396c01e0e06cbd6d326fe86eb79721f9d943c, 0x62fcc984710fed4b1d2279567c9e7ec4e3f33a98a75fbbd7ac58747adf38b4a6c21e9e7abd463, 1629, 0x3a02587b60b4b8322a89ca2ae714a2e73e21c81e),
  (0x10a44b4fcdc524b0a5d984ed50c25f9fa2da8ca3f3bd1ecea0e19f563d2c774f20b66864ce7d, 0xa4ed2f0fa1b2eedaf539e19e58b523f4717665d2728e02e27157f327127e0512e715b606fa4, 9, 0xe17d9bb9185a6b9705ee2f935eef91b623a292),
  (0xb17f02256edb932f85dbfc595e7284114594f6519de09861dfc007f0940140f25a7fe212cf, 0x25766cfa522eb06a33b84c1fb7b189855c0576c710f29f8cee7b220270c9f9af420691b22fa, 0x42d25249, 0x4a2b76c24d373178535b45798b057a189ec9d0),
  (0, 0xb36c7851987b498f1402412f931fdc27003b49662bc9651f29780dcf4d22657e99a, 3, 0x5736ab7a788f69bbd64efa122170d979a8),
  (0, 0x7dacf55db359806c9af8787191ddef1336e7235ace33d921d899042f31b8815d06, 0x33756c7, 0x4d8c2467cafeb7861830e659ad26e038ac),
  (0xa837f3e90eadda377535d4b07974e3fce04640402ff146f6e796ba282970, 0xcaf0fb69f5f936f51015046bdbf045634e50d7f9483185712c42515a04aa, 0x8243be17e15, 0x63faa24ff069c36574b7b10a5f5aa76),
  (0x375643ee9c50c3d66409faf2812884983438bf3c16e29b14b, 0xdfd16134723ca696e65e6e143d00106bfb14c46de60b96ab7, 127586, 0x49ffc40b3337cfe72d10116ad),
  (0, 0x12f906182b3b7d1e7e8b63485fb01939b0b3dc954db13c, 75033, 0x182370d8b018e61c9960247c),
  (0, 0x85f5109dd8c82c190bae77f398f121bf728d887ea, 0x57e39fac66231df51, 0x14e256bf9d246ac670f43e)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x7ad8d76d189b435e115f6d373e90a3638bba270f9a0efa6f0c8bce0498da1599dfc5de7ab2bf4a257a4c23cad916adf23ef7c32d5f64b546eba54b064763c40825464ba94c861e4b := Ecpp.seg_prime b3
      [(0x5704d3f6b77020b97df1fa287b47a47b359280952f123bb303fa08d051ab9e3d0330f0b6c99c8670428dbaa036c8074c811aa83f31b04d1e354d2a1e2488fccd06ac795d3cb00888, 0x4bbf1a6b14c238d4c3d30f7e8b9d5325d39b335f98a30c4048800323e7e3710926869eb4c4c7f812606a473915e9ce37f6d9495c09e4d63f2937725bd89a75151561e5c9851dedfb, 86816, 0x3602b7d8048737f9c042be33825c72b9a13d168a6116940d20f9dbe7883cb29abbf643b55),
  (0x2658817dab92bc0c761c3c5116491c36b159f4e2192431b3128485ff94ba684cef9a3871ba34ac5b82c3f44930a1112747bc8b235e790229a5ea5cf7d74c3de0b70291791cc1, 0x41b0c02a07506e7932b46e670fc2d2143dc95e74df9fbc450276befdbf0b08ce4fed79407079f9174a05960ec203bcb1b7b77a6a33dc1b25851dadde3415be29134de4f00d6c, 0x308400a909a, 0xcbdaa02c27db7ed980037fa38a6a771d5d0fcbc35cfad129f73f4cacba68f050ed235d),
  (0x1828859caf2164cdd51a9851234304410b973507335bed79971e8103687032c9b9ddef2bcd128c0692ad96ba7228afe349a069cdfaa53aa7719081ee4e2a361824, 0x1901d692a6bc41b688c7a19a7b5071fb28e262bf013c18ef5208958379885573b91645c7985df38ed692fa8e9fc059aceedd01d70d793bde74ca4b4709c71d02c8, 0x2b1fdd5bb6f0, 0x742875bee3aa047afcc7380a0d135f542fbd36e6ec31f3537856b6b934088ee73),
  (0x6199149a97066b6314b96e18264ec2e408088f6e2c9090339c5aad8f8d6ae915e9d66aba6d75110509e1b34c3215da35ecdc6951a6fbb33da15756, 0x4a0fe87417d1913d08c6c3fa6eb5ad3433785d52f42cefba7b948b05fdb0dc9c5e168cc07e1ef016aba127980866c17d24c6bbe4c719f8d15a7049, 0x25865bc, 0x7fcaab93548cad4140503a72d5d47ed08435ceadcc92f5dcfd7502c626f),
  (0, 0x38c6743cfb26d5e057e64d5a6ed3780a5ae943912ea6e6c44f113bc5f548d070b4b8c58549eadcd68da55cdd2cc2cbe10c1e734942a31b02, 0x184069, 0x2e3a2d0aaf5bfe9adfa6846c1fadd6f95dc16624af84264be95cb042e),
  (0, 0xd11e5d717fb5b979fc7c7de23d8295eef62d390a594dfdf01df1d6bcaa018a496b344ed70a67b8532b7b646e02401c4a68da5c53ff, 357076, 0x1b40634c331d951d33655d952ef9b956f0dfb005bc36862b1d5e31),
  (0x837c42e41ff95278caf35d86c9f91f2ccd35f7adbc7981a0fedafe45ef864a1fef553a782f4d6cab4c433800d3d024fd87c5fb, 0x3c28b02486fdc7f82dada63b100186afd30669cbcfe1c672091535bb171d3a2e6ab870ae69cb6834bb29f703ac0bdfcef5663c, 267543, 0x34fb3e0c2e1d42b76140d65376eda7d44366bb8d13315e7ecfc2),
  (0x20a91d79f52d1919c9a5a750b439dd02431c1f32f43565541278f25a8bfc79f4942230304fcd21ca9864a377fea382f2aa, 0x26487344830c3b5c699cb0eb5d2cd7f666568fb1a9d8eec42b32c6d3b234af46d104d56d388be0a25c2e8f306c6114540, 4, 0x1bd0e000ee903183d59acaa9a59bcd185d6c5e2f33e4a02005)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x303b747148011a3b8bd4a48536c926c489981531e2046209bc8811d99ba475d8c243eef40c80b7bc98215f8ac7861e6bc93fb5915e70d7dc8fdedc683d73a57bfc01a81fd09228bbd82dba81e107b731531096e04d2f3 := Ecpp.seg_prime b2
      [(0x56a9e3f562c7a3dfdfbb9c08024c549a3c1e74efc95ac594bf5b2566d8aecc9db3b5173f7022f98a619431134af6d5d4f3e84c7fa5c916717bfc2cff635aacb37ba7dac3e373ced17a9b507bad49951ab8251b5dc37c, 0x2d3f6f2bac10d59510102154988c72a1a49cd1e144221f1bce4c00285e0d5ad00ed522e4a2e1e204159322e6dd5a83cc429c7f2ee86bd50c0a179b88d4e906cf19ca5274ce00e9cc915c6ea7a21a9c0da379ca296ca24, 0x13a006c4be, 0x17ce928e89e6bb173d960bc501b1c22f472b9c3f78903e127dace243d13ab49c85c4e49b46d6fb7cddef397),
  (0x218e97b4e4b1f5d2c6e4ffa7c42f8f9625d936096bb645fe96c9bf5b6f3c314dd747bb8e06dc2f2ea3e33fc268c2ed8a8435bab7b9b482cedd905608fe6c3e7e54746d3a5a91c06f16cd9c69fcfbdc484bbb, 0x20955729567312801f15dc904c8ee4164f80abc40746e47b671867a182e7e1e00a7a1443e55bb15ee8fc8afb25704a9c2ce5ed27ee1a78b77e947820c56724e14f45ea9a1b5f66d6efb317f7646773f5dc1b, 21264, 0x1c8a9e18d8a4bbadbd3b348bb4ea73cbb5dc8d21080202925da1d6ee94a0f896234bad15cf046f82015),
  (0x42a7008a2097b717b3c6777fd6104c5393900b5f658ea731c2baae5f46c489fc0702b59d392ea19e7d961d9b337d3704bc4b6b4bc245a5332642f138030169c1f99a4f4abe571f23051aa5521babd886, 0x2b9c0f2ac8f1cbf1f7433fdfd2d452a85a13e6a5ff54079c2ba646ca1f7645a850f0cdd8c56bc6feea3a9cfc531b9e5c90e0454d2ab8b568ec8b5b3765f4fb5b150bb0e792d6191e89fdc6c8671781ac, 0xe4c50a, 0x29778ba4d2954ee291dc49be4074c2ad185c180c46c8bda83230337fd0d9fa40503fb9bb807f65627),
  (0x47643ed3effe1ec7fe683dd9830f338bf2706924560dc8057c8f512e79cb9870c3cb11b38c4f915a0b520df75d8043c502d5b7cbc9f8b39e87aa578426ec30ad41e71b3bc43ffa5c78d2b64f69, 0x741a70981fa4dbfa1b7247609404c7e234fd97329ee08a70c8d6b6d293ddb35298cc58eca5ab91680cbc3acdc46b5918aea82b7abe7b879591c017873009d0d9b031d05759d41a4a17f3c58887, 73, 0x126bdd0254586dcae6b112c1d547590d26b55f1bf929878665de2c3bc330f35bc09258606f1e80),
  (0x1ac0d3c372416273e2085454eabd600ddd5002390540f7b069a8ec5b71e4bcff1717d5c6fea059213b92a28998c8fdfb0dc527e68103fde28f18c538671826fb96dd3e0f19590cc610633b235, 0xdaf999bb5e32db4abd79657547a3ec4c9b0704cc8fae72b5c8ac59b58402d2e2d932b4688334b4578f54e88ea5e7b1988a36ed110e8db9c4151c2347dad6c9921fe911284abf64d3de95e6f0, 0x11154d, 0x3fe9df049cea38a2149c6b33ad75f0ed61095d7d73a96cd849f6984b999e042dc722bad55bfc2),
  (0x1b23d9eab60ff12c5f5811a9d41a40eb2ea25fdfbdaeff3dbc0d37d6e434aae952908dfe9e860eb99ecebc6b11ea46dea202ba7d3c6d6f0c3fc1305e4f0646f9315ee84afaad34460ce1, 0x10c492d3ce59118f5ae6e4c4cb071a7d927ce9114d74e96717b6f4841844057cf7b2fe3b94839d1a2f56525e4d4e01ef65c2051356796eb6c507f54e6175068fcde48f59ea959748ab2b, 14852, 0x824ffa8b1643a8793d556ce97197dfc7f9b49830a8b70f52356fcd7663cfeed635cce405a7)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xb354778d1ba91e55b7e768e51110607c7cb3ab4de5ded4ea34d370902ab2df9425b8d88a0a0cd9e0f6cbae10fe2d2d1843f0bf8f6d0086bf54bd146b76b0744cc47b25db6115da8f44815ee8832930e53dcd7bc2922f89d2c73f82ac806a0ccb8d887e59 := Ecpp.seg_prime b1
      [(0xa0edae484fa951d6f4cce8f199d06d8c219c2562c8170b0067fecfee39521b61cd410f758c381a4ec6b0938cbd788f2477be044516792771f5f0e33f95891a15930e6f47c63f44063af01cc693ec97dc244106e30584dfb6e7e6f412d81fa15ed6f9ff97, 0x99d10efa20481ccf003c1608daac30620eac7e9f989eb9a321d1d7f089500db33e9fea46c29275188db75b86a8c4c800469822f9571ac9579049538086702105eaa20ab374e3a33f2e9c45a0d15ea766764fd9dabf3411a7bd778fb6dbf62d106e24448, 5450, 0x2381813d2d378bb27780f34b2c6f05aafca22a284c7be87803c84ee244335ec09a480fe37ed87aaec712a8a610918b9c25ae1),
  (0x3736d3b374539d66795778f920d08196c7656a7fef9e43d1c2f4f1ed89e1fdee556acd8fcdb2061d101941659e94f4e8dfd07f23683a079dfac4b4f5cebf9137dae4644d6b5d1bf95e9c025d923c04559830aaf7185d29a4dc4a2ec846ed96a055daf, 0x8422c1a9698aff10de7585f43dda4f4c50b6d2402232f99f97dc5db43bd6d5e6cb32c97c37557ad478218f14f7fe91aedff1f3acdc0674d7a8d89d4723bc89f5179916d5bf4ae7ebdd0c217e8bcbdcb8a7c681d3dc61a1667094483a3d13f3f32b4db, 0x1ad2a1a0, 0x81b2aa87c480b5e913dcc998ad840d8c9611f1f3582319103787f17392708f112fccb1399c597050ba7f489945501b94e87),
  (0x35fa1ec1184db537198493d8ce9d517fa4d4586be307299147cc03093bf6915eb9362f39e79ae4e735ce29d1ae7974daea64ca306a4d7b4d22531c99fa3e0c57988b88580309f4032548f81166a7e200e6c942306b9032d3b11fedb5e88fe5, 0x1a1df6d326815a2305946898c8f4524e3f53d1645954f425e79057c14db5f48439b1f29a7ad84584e5dbea33822cdc4c632640b8700b0d1ee16420760fe43f71702a66799440d257bdbd48e22f2a07e819bdb926a31664ac41b241196d314, 0x8f6e6a563, 0x24ba6a9d59532541ad6ad09f55f68c04da6203ea1aa4a2a6e7cbde5753606d63f677d56e954d0e02b87fa0ad0dbcb1e0),
  (0x23e46c1e3fb8f1fbec1ce83cbfd7580675853998574fc7ac0c488c53146a233c4a446762246dee5e57a954ec063cd0f0e65fd56641c520ca164b4af1b1542de38a2ab404912b2467337cf327362434b5d3379796e84da42a5978a, 0x48323c5755e2718bfd4005afd491ffa1b4f3218e70f20da910c9a27b5760a348189b27dde935ca7bbe70e64fb7acd2349f87dfa7bf97620ce86773d1105527b8d2cc11ca03dea1c5b1c86298eacc12eceaf920bbf51ebe4814cd, 0x119c027, 0xb2b70787d3de7a1329727116171c525e4e4bc44c2c378e96a7f3a27ab04c4fc3d6400aad148ce995e52352d85f6),
  (0x34c6511737a0441ad2e33ca5d6897d92bd7b0e7456ba9ef2dce74ce4625ba42a6a1d2d792abcd65486508697c593db8a1e017a3edd6927d343387f3c8cd9e5ef67f4e619b3b4acca4ab2963874540ea2d7508e942b1a657, 0x31f3ff42498f86e38c0a94590a0999a935d4fd37f734cf2faa01a767525f3f87053c50e9f9c4ff9068e9fb73085573e87fb5316ebc27b765baebd22caa8076f0e4798e69b493c98473c64adbdcd2f213c2a07d325c17dad, 692, 0xb16950a0064f58bd3fa30b4869b682088213c248e83bc4ad5313685f71e6290da16c79bbfc39c2e8ae82d9f9)] _ (by decide +kernel)
    exact row_ok 137 148 b0 (by decide +kernel)
  · have b4 : Nat.Prime 0x34963c29387ea18883b4bea0a1 := Ecpp.chain_prime
      [(0x317e409663322e04dc463a1c41, 0x2e3266fa3197e8c4d8cce0ad16, 0xacbf25f3124, 0x316210330dc53),
  (0x31d03a08cc49405, 0xa171cda5a0b6d2, 0x59abdd6, 0x99aa791d),
  (0x81315793, 0x3543c3e6, 7505, 131468),
  (437622, 313489, 30, 2907),
  (11440, 5213, 40, 665)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x5ffcf82a74f22026dae64ce2095af7d710b6545f5a7ece2c3c483eb6dfc8bd8ccfba288d0c8cb7db68e351c416d2eb9 := Ecpp.seg_prime b4
      [(0, 0x31d8834baf321043f579b01bbb23856a6939288b254bccc8a8fbf10f9d67cddb08be8eb3f4c36b8868096e40c124bfc, 0x291fe7f, 0x4c918958bd42f961fd97794d4e92c77916d826e5cb5b271e),
  (0, 0x1a69b5b8a5bc678bdad76fd2568cbca6e48f380487704ec696600c351b7c07dcf96f0f08ff3425f4ebd3c14e5, 0xc377d4, 0x2a12eb948553a8bfa1b4fab01b436638f420d3bfbc45b),
  (0, 0x3d1e1caa61a972e1cd60a42602eb7b4eef077f16674238ea675a03860409b06200259c32fc3086493e, 571116, 0x749db054879dd0cfbf420420f367b06524d9fc0f6f),
  (0x31ae2388f12f0e492420efa681dac94700f87121b4981b982f26fd3758238785f5c6e0b9dd8eb9, 0x51cb5fa661ca75a19d5e59917e959f39ac044715ac0596b7ee0cdee086b083a2df101aab7a0cf6, 32400, 0x29d9ac6d0e1bee050810e27a0f3832fe2a22b2f7),
  (0x95526344422bd76f44fb9e8c80406fbfa151b3a215da1056c879beae0e17429e62f2b3bb6f, 0x3df4c69d2dde26c95bb4723db8315c3c23982bc22bfcd25d516dda8549390d0d11d9ab7f0c, 18692, 0x11fd9eaedaddf7704f8cf6c9defa071f0e078b),
  (0x16a055c2aab3de12f714098b20961e047b80065cd6904b0d708cb61cfcb5dfe57c6b555, 0x270e47d80d178ba88eb64c4f3076a8aec00366fc213983a4e23d0984c8dd22c2f466a97, 43444, 0x71c38aee9db08c49cbfaa67cdde1a0db8bcb),
  (0x86552230a63255f383480576143a72342ea0e614adee5dd4c9fca62a0f5f7256cc, 0x1ff31e440e8235e18554ef25ffd4cb70d0e0570e31b8fa5cfa3d1401bddc99d2ad0, 32, 0x7ad4ee57659e8e5545c18429be115c71c3),
  (0x1b0bf7a4ea20752353b4451a60b11d3acd08d43bd30b879bbed81668861cf82f31, 0x1aec5b1ae248c82f507e66ad951e61efc7aa1e20b905f9b5c26ad22d0493f163c3, 262820, 0x1315e50ef8af2a04a59cae07df2edae67b),
  (0xa0de10cd0d53126d2d8b4337d305d82b1a0e7f36c537be5c0289df642c10, 0x4291b8b19ca93dfb66cdafc881f3a59f3d1d1a3f143a28867bca8ab9e6fbb, 87370, 0xba098a6d24379696aedddf2140c210d),
  (0, 0x5733d6db7a0b51fe217a70caaaa7b0c67084dade74b42a54115647a44, 0xd7d33e5db, 0xc6e63f4e5f0bd294014381a7c6d14),
  (0x61ae0eed22e4c90e3ec65d0f8f21f288285c680c644a3663, 0x11db5e2ce1b2c68dfe27ab383db51c860b7a6d7ec78335e2, 0xfa7098, 0x30ff806abceb48640b7d9c4c9),
  (0x3cc8b2c8f37719820745fa37eb2d5eb522577eb71c, 0x2004f68798d56888eb09f9e7f1d2c51cb18c4a147f, 338627, 0x254eaacfe7744e4160b70c),
  (0x1489fccf7e1bed8ebfdbdac38c27ab55725a76, 0x6f9afd0a70938d0eefca7fd78fc5df7a554b0, 148, 0xad1f1e88e7869c04f7b),
  (0xcb29e4a4b1df5f1f554e0e443153714071f, 0x7708915fe47a22fa82c1541c1a8cdf034, 0xb1873b5db4, 0x7486462f887d1746b3)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x1a58364244b006ca7b936d384cfb0632e167eb1a55cb455f474006c95037cf90495010ede7313011eea1b63ac55104203aed52ff31c3ab0c06faa5fe7dca978c2d3 := Ecpp.seg_prime b3
      [(0x977d67f2fae36c9725e5e9cd92a27d7cba412e8b9529a837abec548926c277d1f7323894f11612a5d51e20a985500fba5c94dee19dc33cc3fa66f9e38d0694f64d, 0xe10b285de0f23039beb78e8f2e33a1ffb7d555589289f30ab3bed112eca9b2ae15f230a7a30facb3fbbe5341f3bffd8d0839dcd408309b8a14991d14c6d7d0809b, 0x868a04f42, 0x2f847da6910be12547eb47e3e2d9cabac2bb761bb807f7e108c835a6155940e62b),
  (0x26d4cdfc1cb3edd8173bb048d7673e1cdd8a02dc766bcdedac00f4fc7acbc84b45ce3d9cd6055edfdaa73ed1c94f65692e3db91e318d0f7727bbb87668, 0x17507cc2d49b2f7669c1ce7a2ee66b542519e99c9448aa3a37003a85dbbdecd44a3411133d08f5085ca308b9f03cefcbb4e9c1076bd520a8d29e6d45c5, 15, 0x16257e123fa68025f9d986e4a4e67844efe060262a2ca663a86d36cb27d6f2),
  (0, 0x4c15faac39681497fbf3da34845c88d703a6c855daaa2003741333653eb6ae061a65a6c2498c89a46d6ff5636af9f372c0ac43ff8bd3dc753aba424a, 0x1c4b3b25, 0x1b416f40bff674422ac5dad2a66c68bbe82c7806d667513b1995dda35e452),
  (0x16eb0c0c336524500625518077fc854e19bf0b93c55212ccbfde09a6de01ae4c648e3e1f0cd3a3082305eb7f6ec5c10188ea734e999030806b, 0x1cf5e91de9b1f75d589add86598a716259750fb3374046bedcc0654ac35b6c27a232c5add2c34fd2e633c30afdf877ff3adb1e889663aeb047, 0x151232, 0x1a782e0f4eee98c829ccde09b5814061106b9ba7c7ebdcfdd192db8e2d),
  (0xc5cd72e4f0f8009f070c3c02b604b82d0898f76b8223648c7be79ec68ccc607a7d1ffa9ac67ad19fe3496e0c2f9285d305fe528a9ff2, 0x1645b3d814c4fef48d4e586255fcddcd65a3d70643b677ba09b5d1b370aefb71db5bb9c6a75f844d85b20529232fb87a69177022fad1d, 5960, 0x6655373e5a5ec3b4621e531f5a76a262a0b7ac7658d54c5be90d3bb),
  (0, 0x1b47debc2a1b0a01559acf555acd38156450d156f32935ecf4ba59a1c9fa1cfdd9fe901d4d20627ecb1324eb5027d18e5b6fc23b8, 3, 0x30b28b2a051d42de4cc8ef1604145ed3fcb8a1ff379a68f06b356),
  (0x4b09129bc233822b64c27bc3be7c2943394e970f1841c1457efe9b29603219aaaad1441d11c632f0d275f190eadf3a9fd04d7f153, 0x3cf1c5af6211032feaa1ae20890fd8a1244c1d2f45282af3e777558ddf6f4fd2317d9f5a2486d82b7d99c80b1bc2ca44b1689e554, 820935, 0xaac4c9acde789b8f6ec1cdda2c24de758ebfa0746f94f0ef536b8),
  (0, 0xa3e8499cc5b3db776d064332c6a27e6e12392a78bd30c1f33f517e68b5291b87a431c27e46b256d5961a058278f33611d6e, 0x11eae3, 0x2dd7b375db4b218d0bebbd2e21f731476b9bdb8e5860a4a260c)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x2220a428d20bdb75c931daa115fa483c3db36f7d3f32b906051e3d62327cbb44f4348114a40903109fadae3848adde29fb1072ee9748084422d67324d2d8908ad160d258e27c6ca22aa330084d3b508efaad049 := Ecpp.seg_prime b2
      [(0xd04e6acacb1bf6716daabe51a418369c9f7324fc8f4964a7a285d84bd438a88ca790ce20d22066dd763c58149c4a7bdd368b4d7b8496293ea75880ee31586c226530c58fa0d5cabf5455c92ee71e97223cb37f, 0x1f9b2fe6c8d6ce2c19ec0ba913cfd268d0c3be184f98fda7667e2463996f619675fd87dfb4563f5c3163147d43de0d948f248a5678456917032e0b7ed847060203f0b90150ae8fb5f10a2c91a6a1b44377cb141, 0x21534a, 0x25bef326074b6d84a34949b67d227f5faa110826ce9940a2922cdce2f5e44beab0c11c2ce154ffc7c539),
  (0xb17ab358fce6e8cac3a31bab9eb403cdd9a181daeb4f1e1ee4de35da2236bf1b694ef8f81983022421cc61663e84460dd500fd231807af40798253a0c164ee4d04ee2629f1487974d32ca3e01fdf2e17, 0xdbe8e33ff9e6ef8f6acebbfec81f4af6692a4572ae141f0729e70ed8d31454fe11f57df75c52d343afcabc9094bb679833897452fabeb753030667b5eca00436a10ebb8fef768328924ca20c588403acb, 0x201ab3f, 0x7fea67ef3b5bb92a4d4df28e7a6a947b2d88ea890a5b3ca5a895c93e9deb782d2e754ebf7e7af8e44),
  (0x51887c158ebba9251c3c1e3b46d8d2dd670634e10b5d8bc23f505c1eeabdef6d7b1ed5a218cc52f0df40286d0aa8d593ce4c139ccac572f3d8e32b61b4d29170d86ec6b621e9282c82ae3248841, 0x7387c71eb4fafbdc7d9a1cc3921c2b7f5fdf56c93821aaf5ca239392c3d708c229204ed09b43e3cffbdbca7020d137080aac6406140f8b305a5fae89b4bc93b14f65563690a243caf2a382e9ec4, 332, 0xa31153ca1e7bfcf497d27d1eed03c8a3bfffe65ef258f05d78ab2e00b767298a48d0dc93d2d9ed),
  (0x6130ef97eb061962cf6275586aad5205681c6dbe5f0580d8b602df97171497d2e3acc21092e891b233ec386e304803ae4e3092954894fa16cde10643dde9a4e621f10da73e76c214e2dbcfac4, 0x3104168d3d3f23e9aa1dbb6f5978c8cf48ca1913947fe88aad8f011656f3d9fecbc7ec8d343987cfafff129406f8c9e25d25d6c9405e09588f3abd79d8222a24d457f28f3644e227ae170fda6, 0x6a081ddcd8c, 0x9f192801ef9a0c6e8ec210935bfcd78f1e3fa8d479c1c9de644c9707a98cfe4a146e301de9fbf),
  (0x3e3a4fe73c3b17557db2120bbbc613cd1ca5e445ca1f999376643d6e0857b6b261b676cfc95a8085c450e8d2b7b4d6a905a2193984ef5771941b36cc1190540dce77de4c6c7583, 0x2f22da520b1e77fc874c620393e2794786908de2035aead84787eee5ed750ff5f62154a08b2ca025f48a75e416fe113c7053ed0378d8640e56d14a6661dbd51d22338fe32bea5f, 0x2096141, 0x3d5e35bfd568d2de9e26b1d33b81a7f9f9fcd3c7512193460f82876d09ea6efe28a8bbac),
  (0x632867792ea6e97d433e6b784d53b90b0c8a6ded855c265a6879400254ed66cb0ddd43d3001c1aee40973df0ae4a790bbeacbb7ba97b57696dcaa2003f45cdcf01eb472e, 0x428aaf2120c31ab2ee29d5b1edbaf5a818f756a8fc000f9951f8c60f8bab1a71a4d2acc68d3b1b1b66179efaa3093f180584284ad135f129f4b94989680dc09afa32a725, 0x4888ef, 0x2f32866ff643b3805a0da7db32c34340be7d8b9e4be4bf3412515ffb371ada07a8936)] _ (by decide +kernel)
    have b0 : Nat.Prime 0x2682c4a9f044acc4d7762dbbd71409ce29fd99ecdfa4710e837a7a61d288b493ffdc2f383881afb202b1798f8d98c361cbec082b6d764d615e2e017f8f58552be0c0df987e962a2cc914e52bc4a098fb9aedb11de43d8d5e82123ff9c3aa77bd := Ecpp.seg_prime b1
      [(0x25b0e491fae03fd1f6fc3e6727715ee678390a0e68bb36d91aca3a21df477204dfcddeaf8f97c337c88431d2d52ca449e4731d17a059ec2cc3ecce2fe6be9b27bc62f521b5192043f2eafd9377eb511b32acd61a2e9c6387ea75ea0ff48fed50, 0x19e903a2f6d27adaac9188e0271dc5893e534bf843ad30b1b86ff79295168b003716bf9504a226e8eb6c0d19433aa455ce5d8b5283823109d2c4bc91114d794ddc95e085a4030e28fd5818e021ca5d962ecfbf5320d45adfe7b8e9cc8a6020d4, 80357, 0x6b41ad985b5a34d507555d2b57cce52b0c3e694fa689eab8b44a54bdda88b9148cd0b945468d99460a9048f8c950e0b8),
  (0, 0x1b4ab06c49e622ba81fced7ba6ea0cc90c8607f7b7f084651389e41ec94e54bb96814b2132778863f5da4f2a24d64a2f1394745540b52cf96ce0dcea8224eb7135955e53bc20b2714486ec3e4b75c68dcad90131a539ee1a67950a0db164, 0xa2fe7f00, 0xcb4dab30fe7e225311f243488b4b19dc7ae0b056edf2049c3158a2f70dd6dcfee0f219dd1aa25c4efde1638af3e3af),
  (0x4ea95c358130804e33e57a293ae65a6061ea754085127cabd494c4010a7b16792e3dc5d9da49a312a0e2044d95ece8bf6fec492f2af33c9248a4e5ffc7b5a0143d95f36e0f92952c52dcd74ce9a9cf3cfc982e1cf90274bb29e, 0x279cb09d5fe99b7633b717e5fdc1f9ff49e32df86ee16d3bb574bcb74da9ee14d7efc747278fc87d164628a1474052a7fd0a893ccd2c40be68451eba28a00f77bf2502f6919cbc1c8e756d08d939b0d8ee558ed80a8efda2afed, 330292, 0xabbf5e6329096297fea105f85acce3ad8c5af692ce680a39b8052f170b3c492299a198a65e5b71e5a93f967793),
  (0x4221b37a80917eecbe8da88c4a9c285112123b498da47b51b521df3fda2644da0c34d39a7e8eb83c6ffb06beb4922106aa7f6ee592dec9e8428a9e8a4ec6e9b36890fa1018b7a16d6142ef002b519c7b37b324efaaa2476, 0x2338e395adc7eb3d47630ef994e92955b615d125faeee85c38356aaec53d9f2bc545b18c53316934765ea28eb9c94fdd9c0fd3e078c57d7b53d452d9e3dc85be1a13d182601ff6db3545f3283b9ce8af90d28c85272188, 0x3f49383, 0xc5e4e5d78705bd0b2dec2c778895ab2f2efec1a0db581c66c0682c0b16b08ed2bd4b7ee6f822a45d00a15edc),
  (0x6bedd29eb5c0a2b30cc8391230a85c580425f4573e4b772ca809c0866632dbe04374aade3ca7910ca54ad1392836e327aa92454349d71c888bd5c96bd6a4091e1600cd2f0cee4fbf4890df641ec02c18cdde0850, 0x62ea18a737ebea88d0a2530f9c28e305e5529d7d84f06c41103b18b7766392b5dc268b2fa2ec65e778b7b2af15d34e9c204921059063a49947ad9d56a2edde07cb4299f0940d2418343d0f70816a78ead0e8ed03, 297, 0x515ccc99b4a468e395301e46277ccfd8aaef6b959284e6b82f973d6afe2eb7b0bc46412edc942f135d6b2)] _ (by decide +kernel)
    exact row_ok 126 149 b0 (by decide +kernel)
  · have b0 : Nat.Prime 0x9f1c53d8783341df6896c77102552743ade1379e943165b6a8fa414773dea8b74b9786738256933c3c9c6b5b39d := Ecpp.chain_prime
      [(0, 0x998a5940e7f0757707486a99528aafcdf7a5e77d8fd137543f281ed2391407fdd241c67d6344e5b6c32ea7e349, 0xaedc12dd, 0x44a0f38c6d352d779ecb0a92dadd35c0fbcabf0389c958),
  (0, 0xd3ad6dd4c5503b764537a1571db204807b5d49b1420522639f38007a04487bf2dabfbeb7c19f74d243d, 144297, 0x11f3c4208141129255c9f8ff5624ed20c64026c3fc),
  (0, 0x3660da38a44297dc1c101180d89b54872a873eb0c92fc031846302874dc447dd95208b34f45cc89, 211, 0xcd7c0106de0c7e0236f27c08403756c42125f736),
  (0x6851cb6ed9f7e9248c60c2718d39eae7d9ae93eef8451ad5f9f5ddc4dde0bb15d7f5c35874cd2, 0x72f3c9762e189e44288094ce1894dadb987b123c72d2d4bf35360cb17e58ae21bcb664ca1b57f, 499, 0xd5b165efb8bda8534d8da946fb2573ea76ea8e0),
  (0x3139b283981a09d889c9bba9626851fe5be936be4f95f069e488bc5d215e2d2dfaf82d75602, 0x3ba56b9d574debf8f80371341296803c9e849a736b1f256349bf5db200111d595d6dac32138, 0x2a22433, 0x706c5789fb0cd5378c9deaee6e586a2badc784),
  (0, 0x1698e147cfb18d8552963c07e2bd7f350ecd7b2ed85041b6e1d62727c03328f3e7896, 13324, 0x53b01218a157da4face71b9bcce2e991bc7),
  (0, 0x73bc4d7b60aacb41183ddb3caaa8c541d356793b18b99144f756e6eafb80ce9bb, 0x14c839, 0x8d182d4a2c68d5d05c1d059a822dbcc1e),
  (0, 0x2122e8fb8b4cc8fbd88cfd4b93019cb9760e2db36a378235b6adbc7dee39, 0x1ca2bec6f599, 0xf28a8919876315015fd05d5dbac87e),
  (0, 0x8e51320fe943c07e9c1761b82c99b1ad27b2c9a31eebc90a, 0x32a492bd, 0x77eb9cc4504e0c58e2808629a),
  (0, 0x103960bfc5dd1a3dfc0ad290ff192f10105df16bc4, 0x49c8579, 0x1290479bbe326d3776ad96),
  (0, 0x3881310a683065ea12c5c9c119531c0f3d6, 0x5b465e5884, 0x30c65844786d6befbf),
  (0, 0x1f7ae5df8966cb268f3f987f0, 0x13610d84, 0xa3b5edf5d7349),
  (0, 0xdb9384226a24964e3, 0x24d380193, 0x2f9b8806f6),
  (0x1eb13dd231, 0x5484bdbea, 152416, 841597),
  (165862, 0x12ea01, 614, 3401),
  (1239, 146, 12, 127)] _ (by decide +kernel)
    exact row_ok 5 149 b0 (by decide +kernel)
  · exact absurd (by decide) h3
  · have b1 : Nat.Prime 0x1acbcaf2b685 := Ecpp.chain_prime
      [(0x7ec13c40d06, 0x7d07efb4790, 0x15bed3, 0xb846f0),
  (0xa5fc63, 0x1041a70, 870, 14511),
  (20786, 19543, 68, 483)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xfe9d7563ff39d5ca85a47a506394487e865d8e2ed922721cb216308aa4f617117a3fdb51a5992f338e90c530ed := Ecpp.seg_prime b1
      [(0xadbf7048ed46a86ff3d4a2d5a175a7ae4cac564b269c7f394993025c209d20314a9690a22d45bf03f24e0d589a, 0x250430953a3e9d1cc926eaa426f10cd50935495a64f5a01050a453e8cf525460aaa0d7137409e4129d0d44bcc1, 364493, 0x3fb41f9756ddf73c86d55a6b0600f788df02067ca1d232),
  (0, 0x10d77d392235380736a8fbd18e398faba4d8cedf518757088dbd3d3c56deb35cb40477eee1ddfe46c2933f, 363, 0xff8035dca81b9013aabc7e621627649dc166aff2ef0),
  (0, 0x1ae44e7b49a6f2c12646f4f0f3a39b6e7e67b5934f8421a74b1fcbbcdd730f988992171cca0e722e0801, 25, 0x4a2cdf69048e68b669f2e351665ff7d4042be73852),
  (0x147b1add931b99fb61261f3b0cbb2a974b0e4ee7da5cb6c16647dfd2f7c5555c4d3e855598111e23d4b, 0xd2b2e93242ff84f7f5c423a3afe808da474bdb0a368438a1f81b3b34328978d9d56a021a7c006b635c, 22, 0x468d87b571fbb6e281ae9ff8de34d66b2ef8c8657b),
  (0, 0x247ab7a6595c333150bd8db1c74643b46d8f8fca8a6bbee0606103ecbae8d9612b75514e30429413, 0x633717879747, 0xb723a098b822390702aeb0da753b7ebed88a0ea2),
  (0, 0x2668be6911df9bd1b8d7f0e2331140e3ae5908b02303f76b5c428e4cf42717aa598b9d, 124887, 0x11f5f3514fff0b47f4bb2deaf47b6e7a5c12),
  (0, 0xb72577cef4d4870f8654577881ec63a5668c331c545c0c1d81c11546647f1f2e7, 0x13742a5f2c, 0x7377312f2cacf3b092cd9117cc6961adb),
  (0, 0x24afdb922926d34380de1084667bac7b591b643b6cbf9ad62a78a70a, 119673, 0x3ffe8a7a0eccf086ce27649ba1e40),
  (0, 0x7710d6cf1a74ea8f51d68c453b8a50e2563e2efc162b3b9ed227, 0x1e736ab, 0x3830cb73bda925754dada2a0f26),
  (0x4ad5671ae9da4dd4112df702c28c46a5ca19ac71113b4a, 0x61caf9a0044cf403a728188059dbad6b2ed7becdebd9b, 0x1c940c8c, 0x1dae2b09bff2fe12f8c6e695),
  (0xa1c6c3a21cc83dc4284f920063c6091a29fd0b, 0x1f80bf4297a99f3ca41b5f6e5c14409e8804f7b, 22916, 0x3dce9012069e3e4ee53d),
  (0x576344c72f231f5b93c981d83d4d9a18e3e, 0x61d1eecc1cdae374e5e8bf5fdc2e9007d64, 246, 0x9a052f7b355ccd55af),
  (0, 0x1c99ab5965f00b24c0e0408976583e295, 0x21a10679, 0xd28d555db10697eea),
  (0, 0x186576d96af215940e21427ae4, 2107, 0x11d581f75aa9e4),
  (0, 0x5599dd634c9df54b1610206, 1417, 0x3529647ff98c),
  (0, 0x23ccc9ed67e4973afa97, 0xccefd8abd, 0x6491fe5ee4a)] _ (by decide +kernel)
    exact row_ok 4 149 b0 (by decide +kernel)
  · have b4 : Nat.Prime 0x2153cd5afeb35de2161d806d71812c32d6f59992651d44cff06de900befaabc1 := Ecpp.chain_prime
      [(0x1277716a5e58b62855aedf4c5acea5ef46bae8d965260c72a341344ed3cf24d1, 0x1d85d64776469ad67dcd428c954a09d3e90ded2ddbb29278bcdf961cccff0198, 0xe3493600, 0x1630735cd81f5c66c29b1c1fbc429ea3f),
  (0, 0x101955cf8ae1f2d1bcd60f8b162f74ed3fe278432ae1f4fefb5e73b8, 1101, 0xc413571640518cb4a2aa43a8687c),
  (0x6d235bda60ed2543be18ee63204333b1a855014e57d665c0695ca, 0x48abc48e73236ae54b8087ff790ce73d9801111cbbb09e12696a6, 2682, 0xb74737985c136576787905f2ae9),
  (0xc06c4c18d8e44d925b61c0908b83ad4e567c8ebf08493b4519, 0x3e1be77b4713f65f65a09135462155407d5d0c5837faa75acd, 172, 0xeac2e17390566297bc49da8bb),
  (0, 0x5f34d80822309ee4cb3f1b0181ca2ac9206026e895fef402, 0x134fa57, 0x44879e677035ae57e4417d79e),
  (0, 0xff97946efb5c5cf9bee5821eabfff9a439194dfa35, 0x9277943665, 0x4975c33b872d2b0f7d30c4),
  (0, 0xffc679cd2506aabeaa1a4ba305b809f4, 28, 0x1ecb058c320e58d31),
  (0, 0x1044ba0bf2f246b458a952d0f597b54a, 0x571b55, 0x864553f40f4a4932),
  (0, 0x243dbf9edc963fb7ff648cc0d9, 0x5357d269c1c, 0x19ed7164cc42f5),
  (0x7071a91b89d2687, 0x3c9e0b4a21efe2d, 0xe6bd9a, 0x5f04e60b),
  (0x86be9d415, 0x3865e0844, 21315, 501940),
  (374493, 435864, 420, 5163),
  (2725, 4615, 25, 298)] _ (by decide +kernel)
    have b3 : Nat.Prime 0x1aab8a5055c559b21bdb221f2d5127973d1a3e89d1f7c1febcc57eb011166da80987669526b55e3104f16e7827596df7b7e919fcdcf17f1 := Ecpp.seg_prime b4
      [(0x14c8720e1a08db576aaa7a9e76fd9cac8c837de04827b6c399eaa47e36825fdcc04e1ff3ad0684fdb1deda41999ec9c1cba42426e8bba5, 0x60af6ad65857c1e1e06b63abbffdca3f0cedc67d05cc295cf1fd00154cf75c2f7034726098cce54e2b3e4727fb41dfc478f5d5ae3f92cb, 300, 0x3e34902b78c9e0b74a02e0722a0be253e4ccf51a788cd079067b5c4b),
  (0x10a6113bc3102d3bd3444672ec9b2d1e3d453e59ed4486c071893ced00fe84e873f86de9b313e1075047260c97ccf2f74b0953c8be642, 0x8c0c15e69210cf28c8f8579bde968149f404a940d06888415f917b138757a58391807e480ae7ed8fc87598c630ac1f20d8f8abb7d1e, 35, 0x6185fd722fd9c2d50d14e18afa5ed970e1bef73d5a46be6bded08ba),
  (0x5edf7b5a1963992ac9425154082e14e0343b9ef9cc36a6733b0fc7151a7e3f3b1d6a2686078e500f96beb298426d03b82a96d9a33be, 0x954dacb429402b8894295bccd658ec5d6c68f6c792d53cd76a7d2a63671e63e641620c53b41be33b4730ad44f5763724bf0edd11eff, 0xdbe978842b90, 0x1e955dfbdbc9d81b2c40eadbd30b0daac9292a6ded58bf2bda7bc3),
  (0, 0x75687e10997875369d55558bfb487a636b68004232449d354e34e5630db8d3f1bd03dff52d4f06d8f63f676894ef60e, 12, 0x3e93df8807df43f0a622d47977ac8f21d6006391fe8e115b),
  (0x886784d1b661380b4d4d0870c81f1453fbd9879ac3565d8b8b9d19dca60b77fa2c35929e3492a1d5f9d1730bea1490, 0xf0fbc4182eddd014db2c2ce7029c0b531a3e91e311581fa723614cce858821d289a9b1f27ff70f4264c50aa945c3dd, 0x7b62b44, 0x26b8823bfe747a17f546a64e6de6f031c1c39015e5fa78b9),
  (0x5582faf801a3673d335dc0b90c074afb8773449c59a5df795add2032efd64ba727e4b033803baecc592cee9, 0xcb6c09e4a7e57a78afc1dbede26fd8618d3e68be81b8b513798eb7647c8f5e93b886d9151892f6a25c0f6f5, 45225, 0x5ac0380f7336cb092387ba41f67a3411ba4cf6c1a2e6),
  (0x2db73eb443224c241aa2e013ccdf287277b4e0647e9b23a392b4385a49fce73ad7db0c72017937e73771, 0x17d9175064ad876bcb561a595d1e555c70638114a11e494df7361df7cdafd251f571beb66084f84f488c, 93163, 0x14b79b457ed5e0585cbb09fbf8ae92b27dcd7466dce),
  (0xe290bc8c398ceb916fa66a3a28810a1e63a9bed6b6b94cc9d45e6b2283b09e6732c06cb0ec770ea, 0x1f186d4d3811277b509d9253f78d76138eff936f117ef355fa73b92ebebba23eddad42a24c268fc1, 600350, 0x1bab3e49f2cb81809dfac9f106e46411ee48b5963),
  (0x2604044ffd87900daef7cb2079d68a5b47bc55481eaa9d2063b7bde9ecadbc19e5cad030dff, 0x3a7999569bd1f824f95d9007a031b79c85fb0354363b21a15975b1c67993e8dec4fa117dd1d, 3, 0x4bd5954f5d6fb7b7446a948b50acdf3f9cae1e),
  (0xa58371fa8158c09db71f83d9d3e527e555f39fd4791d6b1016a9db3e25721e340e08d85ed7, 0xd1b0a528bad77ce94b5cbaa48ee99bbc6c2588f46400885c44c66eedfaddc618a0e98cced7, 0x98bd526a996, 0x51f488c4c9dba2313ba312e3cf8b9a62051467)] _ (by decide +kernel)
    have b2 : Nat.Prime 0x1fd79f602fc4c25bfeaacf31a4b93aa3cfe444120980d068174870ef48fbf35600b4668925220e306137cb399d243b0d0816039f1ccb6f742a3f15cedb33677667100a7cef943fec545424c02e3d899e387 := Ecpp.seg_prime b3
      [(0x2e3c788fd20851debcaa8a69b35935c571c9de0207a93cedfe58279e277dd0c0e8cc06c1de252973e6ddc09491d9bcc3fcd2096eafcc78fd1b61e57923762231f5c82c614278a7c7bf1ebe5fc1674ac98, 0x11c73eff0f664f5c4d71e1554da8f9f5735a6b134624d10285910c312c7dfd96e20b800706d64de82d3cd12099b63ec770c82807d4b6142d26c8f1c4e4fba4a4bf917909f9709ce27c2864e8b7eb505cb24, 0x3cd45f55, 0x6d23434e56ac522702e9a46478b56da531c1225f8af772fdfac0d91ea956fe652d3f70a1c362b9ccb4),
  (0x78eae8ae4709606d8bfd5d40b3913a98033f6b165920713e10ddd10eaba65e0ce5157d86fec4249cef175552972cc49f982c9dc8996d6f6e37535581f0b81e26811ebcfed0ba69dbf434d538ceb, 0x6b88e82d469109e79e6036cc160365fcd73ad37d81e5c15dace4156adf52200fcdfc1688e650997b0fc63a9c37e123b13b20e8a4c3a54dd865266cc3c67bafe2d76ae3485df9b78aa71ca527c4b, 0x5265e43a94, 0x73a3c33061b04ca4bb517d7fe92851ebfa02860a46d407d30cfee59728c08b64e5da37eda303d5),
  (0, 0xba40ef640c53ead27a0fa94dd5ecaef3c61842a5f06c81f8e9e5145c49e21951ec81ce484b1719968ba5ec0119ff165ad3a5ebb916ecdfa780b56484f286cd16aea5b6767fd7966fb, 0x36796c559bb0, 0x7660aeb84887abc63e00ee85856d467def17bbb8a3ac6f24a34ff72af96079c192633bc3b),
  (0, 0x72346975b7196ad2d3b6e2e9fc1d3bd1dc926fd879b245cc1565202c52b1da6b14966de140c05673c04f90af48bc774cedfdcf2a05db85f23d0fd640880056ea921041, 0x8e69cdb6ad, 0x22d13f3c7e3b6ad7c1bcb03ae3c7e6ba92b652453953e4d53050e6f532cb2e1c154a),
  (0, 0x4f7591bdc36cd7ecbd7e455df36b7f863a11656c572847740e838371fdec638b01b014b12f2cfb2aa1f0a1ac0ee55ce76bd9180983f5885eb495e318ca47, 0x599c4714, 0x9cf98d34173cbd7a7cedc207fdb335a0006023a8e9e0e8ecda57e86ca30f33),
  (0, 0x15a76cb063baf53007c070d84a4884682e1316c17bb4d17598b9529fbf91e911530046b13596eab1b46a0553666b8c844707dac213acc51dab6f1, 1561, 0xeacee9db1f1b292c13329eeb31267b873fdae306b21ee29a08a7147644),
  (0, 0x1e956fd595b734698458644975eacf8e8d0331441617c441bc874e390213208daad3130fed296d3a2b6552c9d84538d384cd68d1121e8f2cce, 15817, 0x192990caf3197b7cd6ae3fd8118d4a35bca8bf6a0c148eaf4d44a0b75c)] _ (by decide +kernel)
    have b1 : Nat.Prime 0x164e0d875a471907b5be4da5bf3e67d0a724d719321bea6119c528ed357616d771f70d6e808fab0ceb0c5c0a503443ecf1c1b2f522dfbe01778cda5f0e404818f59edae3899b1dccdd7ed203a07fdcbf758f687a966187fac04ff5222b790ca72bbe9e7cefbacf3a06f := Ecpp.seg_prime b2
      [(0xd5b84704afb80e46909901c641f1d3cdb58dbea1d1365f834dd7e83d36c11111efbf23bc2889cc3ab8ee011e3a5f5b62516935c98bfee4288a1a48a7e585538d96cd0f0d4a8020c87edca9191226857a67e0393c242ce1b1152f46907df966f1ee54156280321c622a, 0x9f9ea554e8089ab53216403b4932f31542c36ef15ca378569fd8353fea224fc44bb648dd630ecc1a4253527f6572f8a4681fbc620e0997224d7737d3bf96f59e2f5de4e2a2ce351522a543209eb2b549cfd4a2c37b1a34c3a1b5d1262d19476f32734b148623e8eb49, 0x349523f8bb1, 0x4c035905ce77edfb0b583cbf68519703f30da04b2ed68158a64a9d2678d49a1dd0bf5d10344c05d69f97699a596972b9fe72af9546),
  (0x4107b03d96741eb53e39c2a3f329a5f0c20e9e298afe94d1b5314adf0407fad802a569ebe6467d6f2cd526c6dcee885d6b1c824bc920be8966f0ae0bdc0fbbd898327915bd4aeb41ffc9e582bd3cbd93829ead623bbaccf14821352267131cc206d477fe, 0x4411a5ff3004580a8233e2f840624e74b52c94e496f4e8e94af959654d8c3bd884126104769993b3265bd3725a192f397b0ebd2860a097e80868736b608c8e589b63b0ad7a18409080d52e2f45fefbe34a3b2ef9adc794a9ae49957b8b6d914a71c659d9, 0x1b344dd91cb4, 0x322c0be96744e929d62680a423e42eeb41ecf6791e840d38f5a2f27baf70d0cb90329eab9c001b4c14f67b59676a89bf28137),
  (0xd451c4ed9e49cb62e48b4844440e219e43816ddaa805d7332cae3e929dbfadcd5325a2ef1c5cb25310bbef49b75e49e0d7a0532f20c42dfaa8ecb5ef23e2b9151ad2d5e4697748f21bce09db2ea31570cffb2846d2f9532ac88db8b679fa, 0x26f4e17145eaa7041ea67ee2223f78dd658d486fc9c7f8818013541b5688e1ddb121b83f6f0c32c709ef95a3eebfe6de63c91c26c033ccb1d318d14ba81a83791b5e42b78fe6bae83f57ca88857adfa4d86be3f4e08bf8f928cf3b0e230f, 0x52e9218b0, 0x60cb0d861cc7fd51906c73b31beb365752189b3f4924eec9c8054375892133dcceab50f71e260e8b869141978e2c55),
  (0x3e23369c423260cd26671c34fb46f2e120298e726c098eb52aace60d23f2af2d97fa2906fef0716164e4ffb23ea9fe973646a04c9ddc1de950129037db5a476f7dd7646bc3b50659abbddcf8818695fb9dab3e30c0de1ed53852, 0xad794c0939274ae0170af311b9ad0c39f34a7d5036f796fca049e562d03611792aceda3b1be9b8f64a79f67db9cf04a953c8b86f75dff839728ea2a48b0070d9d4e6b76f7b944f7a69501e3695e83d50d86b45e946a9fed59866, 0x1e6c62369, 0xcdadb7c614c8318bf3adec3b17d421427c1f0ae2c87f802efea14263f48995742738dd03bf9a0c614ee04230dc),
  (0x401907cc60e418ca834bb4b1b49dfd3e32c587367cb9e49ef2244ec12074ad293620eec827d537de9493395000bc1b88a116eb27c93f441d5678fb5e915b000203e721059660ec5de55ecdcbd229b783387723c86d2d, 0x2af1db5009b1114b38fb0343c8ff562b814d8d1e53249040e0bec9759c742b62c9d5cd98a4404d81f22feb9a477e68ffff533b554d5536504cad42be0d2bab86dd333e9c9e3374b96a811456c691e9bcba334e808f7f, 0x341cb209b8, 0xe068fca84769f7271e255c96d8cb56daef473d1305eaea54a33701dc895ed69791c68b50f7f93076a45c35)] _ (by decide +kernel)
    have b0 : Nat.Prime 0xdd0a8deed867ea996e4cf1836b3ab5558f0810efc1ca0bd2726af57e1774922cafd57e431602e53efd2399fd9f785e06da208d65ef63e0582c19b5243b187224ecd3a72a9d7e1ae4d9eb0e15de0333d427a1b928c01373c36ede1623f1201ec00046a475957533c2d88a5b3fe0d25456b1 := Ecpp.seg_prime b1
      [(0x12135d5414e52a2f8983a5d3a8a9defa361a40e1396ea338ff0ca2ac86f3d154ce0f5f14a457436d38e87d8b91ec76d04ec141fa9fa32b0baa9fce61d40f8bab626e1dff80120f5d6720e09e11688654dcd4645d3c75d5abb5c2fbe49cc899e11704e23018774d45d5fb44f3dc14f9c607, 0xc8de121389141ecbc011b18dbdab40573dac7408f3f5dbcaf66fc2ef13e37e1af7940adec0e4a3feb89d62ccce8ac3e89d4eea2d472db1fbe5edee45b5218dd740f808e8626ef4d70c164338f165bdcc82fbfb2c33fd120a7ee6bd62f36c4c82fccce57686c8245015c0da8639e4cd3e6c, 0x7d28d0, 0x35018cdfd9a85ed9f117b5fa633052d31af812bf9ffbe99f9f068743a200f3db4fee4a08782024591fd6d8938e0062824dba5eb456358e0edf),
  (0xab2a0111f8113b6ad6b037adb692102c031d704202fe76a54d142a0e89bd6a983eebf4c9724227fa6855d472c9586b604af9136820f38b1a0425ed20c69601f9c4e42465688dcc2791034863f9fd20133348b50a4da8affc1aae782d8ff7b94ee96246593f7419cbf19e57e3ffa5, 0x1555f932cf9fa10c8e472b5507fa2727ca745aae090f2ecae4b213f261cf659dd1ad80c4f7ec697d5cafd7ad58e62953e53ca32c667e304769725d3df9318c906d0e1ff3124c6d4cf7d8427ae1eff19e8c4d66dd10a7d035ba39352e3ce1d5fbd5f1efca333808f5a6deeaf11e060, 13013, 0x637db43309bfb8d913ca2ca8eaa926c68bac81c8535d5b96033e92f7135424db5b1ee64bc696618de4f8cb44dc3cea088b6edd2266c1c1a),
  (0x22d60f9f45f7ef5154e8eca28dbfa1e90ad6d6afc774d824ee17f147e4d3e47bb2c2c17c2a1dcec4867ed2d45edb2467389bccae0efd74494b9cbb8665543f7c3f73cb102688a5092a6f73e24a7dc36fd93b14b11e085b04fc2bb11e2d79e6b1188c18976fb504e037529fe33, 0x397bf09292f8b45f6b28542e2419b979ff09efecd5e083dabf95b8d30cca8c0c91172a277734ee7585f557e37c84ab084622d7b34bd15c6c03cffb78a877263243c7d67dce8064c97b3e157d7a9d70d91704b376b0ac09a7306107844926a494bf7e5f887caf7bccfcaa19540, 349, 0x90e54b13c7037389801d05c8ba9025d6d06c1f34b7f974c531a75d2d3cf49cd40e814517e7b65daddc053ce6ef7c273d5729f610c8044),
  (0x1a2fe065bb72f506fbf2e8f37fe81e7c72c83e318fac33dd7ddc8920ed612372724827019c50934de6f9119c0d6dd035efa8cd6d990187af300b0e1f19bddc66f6fffd0e1b15cdd2be44f3a2cbfaaac7731ab23ac5207eae3b94ff2ad01ef1c1b7404c6d437b48d53878763, 0x519af4ed5d9d40dd325fe9fa8cebdb1be1ea2b838d300457dbd1f6672a820855767435057bcb434d161849dbaa71311d9ec9d2e469020a7a19394a4e3925a9b214fd2956675fa6e9539c8e972701d81e60027c61304a1bf484691f4516e20d8728adb51e44d93098db84e1d, 306709, 0x43ae6b1280230fa6a89b51c530723cd6ab6d7b7f269f44488bff796edad2967f0ca72c9ad7ef1b391ea38bd2cbbe8e33f3d510f62090)] _ (by decide +kernel)
    exact row_ok 167 150 b0 (by decide +kernel)
  · exact absurd (by decide) h3

end Band

theorem OMA.solution : OMA.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  fun n h1 h2 h3 => Band.band_except n h1 h2 h3
