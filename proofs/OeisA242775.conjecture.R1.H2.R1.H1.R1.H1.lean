import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
# Prime concatenations of threes with every prime from 7 to 2592

For each prime `p` with `7 ≤ p < 2593` we give the least `k` found by a probable-prime
search and certify `concatThrees k p` prime: by Pratt certificates when it is below
`2^62`, and otherwise by an elliptic-curve (ECPP) chain ending in a Pratt-certified prime.
The largest witness, for `p = 1493`, has 298 decimal digits.

The ECPP and Pratt checkers below are copied verbatim from the merged proof
`proofs/OeisA217785.conjecture_2.R2.H1.R1.H3.lean`
(credits: @bigdegenenergy, @mjkang-estrella, @irreg, @Falcury, @sashaMSU, Lean FRO HexECPP).
The certificates were produced by a new generator using Hilbert class polynomials.
-/

namespace OMA.P_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1

namespace ECPP

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)
open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

end ECPP
namespace JacECPP

open WeierstrassCurve ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := jstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (lad n a x y q k t)

section field

variable {p n a b : ℕ} [Fact p.Prime]

theorem cast_n (hp : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr hp

theorem cast_nsub (hp : p ∣ n) {t : ℕ} (h : t ≤ n) : (((n - t : ℕ)) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, cast_n hp, zero_sub]

theorem cast_addnsub (hp : p ∣ n) {t : ℕ} (u : ℕ) (h : t ≤ n) :
    (((u + n - t : ℕ)) : ZMod p) = (u : ZMod p) - t := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, cast_n hp, add_zero]

/-- The Jacobian triple `s` represents the affine point `V` over `ZMod p`; coordinates are reduced. -/
def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
  s.1 < n ∧ s.2.1 < n ∧
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    V = .some _ _ h ∧ (s.2.2 : ZMod p) ≠ 0 ∧
      (s.1 : ZMod p) = x * (s.2.2 : ZMod p)^2 ∧ (s.2.1 : ZMod p) = y * (s.2.2 : ZMod p)^3

theorem jdbl_Z (hp : p ∣ n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.2 : ZMod p) = 2 * (Y : ZMod p) * Z := by
  simp only [jdbl, cast_mod hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem jdbl_X (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1]
  ring

theorem jdbl_Y (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4) *
        (4 * X * (Y : ZMod p)^2 - ((3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2))
        - 8 * (Y : ZMod p)^4 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1,
    cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem two_ne (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem jdbl_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hz : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jdbl n a X Y Z) (V + V) := by
  obtain ⟨-, -, x, y, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY
  have h2 := two_ne (p := p) hp3
  rw [jdbl_Z hp] at hz
  have hYne : (Y : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hYne; rw [hY, h0]; ring
  have hneg : y ≠ (shortCurve p a b).toAffine.negY x y := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero] at e
    have : (2 : ZMod p) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hy h
  have hxy' : ¬(x = x ∧ y = (shortCurve p a b).toAffine.negY x y) := fun e => hneg e.2
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x x y y := ⟨_, rfl⟩
  have hℓ : ℓ * (2 * y) = 3 * x^2 + a := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    have hd : y - -y = 2 * y := by ring
    rw [hd, div_mul_cancel₀ _ (mul_ne_zero h2 hy)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hxy hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jdbl_Z hp]; exact hz
  · rw [jdbl_X hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^8) * (3 * x^2 + a + 2 * y * ℓ)) * hℓ
  · rw [jdbl_Y hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^12) *
      (12 * x * y^2 - (3 * x^2 + a)^2 - (3 * x^2 + a) * (2 * y * ℓ) - (2 * y * ℓ)^2)) * hℓ

theorem jdbl_X_lt (hn : 0 < n) (X Y Z : ℕ) : (jdbl n a X Y Z).1 < n := Nat.mod_lt _ hn

theorem jadd_Z (hp : p ∣ n) (x y : ℕ) {X : ℕ} (Y Z : ℕ) (hX : X ≤ n) :
    ((jadd n x y X Y Z).2.2 : ZMod p) = (Z : ZMod p) * ((x : ZMod p) * (Z : ZMod p)^2 - X) := by
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, cast_nsub hp hX]
  ring

theorem jadd_X (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
        - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _)]
  ring

theorem jadd_Y (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).2.1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y) *
        (X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 -
          (((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
            - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2))
        - Y * ((x : ZMod p) * (Z : ZMod p)^2 - X)^3 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem jadd_inv (hp : p ∣ n) (hn : 0 < n) {x y X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jadd n x y X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jadd n x y X Y Z) (V + .some _ _ hW) := by
  obtain ⟨hXn, hYn, x₁, y₁, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY hXn hYn
  rw [jadd_Z hp x y Y Z hXn.le] at hz
  have hne : x₁ ≠ (x : ZMod p) := by
    intro e
    apply hz
    rw [hX, e]; ring
  have hxy' : ¬(x₁ = (x : ZMod p) ∧ y₁ = (shortCurve p a b).toAffine.negY x y) := fun e => hne e.1
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x₁ x y₁ y := ⟨_, rfl⟩
  have hℓ : ℓ * (x₁ - x) = y₁ - y := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_neg hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hW hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jadd_Z hp x y Y Z hXn.le]; exact hz
  · rw [jadd_X hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^6) * ((y₁ - y) + ℓ * (x₁ - x))) * hℓ
  · rw [jadd_Y hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^9) *
      ((y₁ - y)^2 + (y₁ - y) * (ℓ * (x₁ - x)) + (ℓ * (x₁ - x))^2 - 3 * x₁ * (x₁ - x)^2
        + (x₁ - x)^3)) * hℓ

theorem jstep_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b s V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jstep n a x y q k s)
      (V + V + (if q.testBit k then .some _ _ hW else 0)) := by
  obtain ⟨X, Y, Z⟩ := s
  unfold jstep at hz ⊢
  cases hb : q.testBit k
  · simp only [hb, cond_false, Bool.false_eq_true, if_false, add_zero] at hz ⊢
    exact jdbl_inv hp hn hp3 h hz
  · simp only [hb, cond_true, if_true] at hz ⊢
    have hd : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0 := by
      intro h0
      apply hz
      rw [jadd_Z hp x y _ _ (jdbl_X_lt hn X Y Z).le, h0, zero_mul]
    exact jadd_inv hp hn (jdbl_inv hp hn hp3 h hd) hW hz

theorem jstep_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    (h0 : (s.2.2 : ZMod p) = 0) : ((jstep n a x y q k s).2.2 : ZMod p) = 0 := by
  have hd : ((jdbl n a s.1 s.2.1 s.2.2).2.2 : ZMod p) = 0 := by
    rw [jdbl_Z hp, h0, mul_zero]
  unfold jstep
  cases hb : q.testBit k
  · simpa only [hb, cond_false] using hd
  · simp only [cond_true]
    rw [jadd_Z hp x y _ _ (jdbl_X_lt hn _ _ _).le, hd, zero_mul]

theorem lad_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q : ℕ} :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ), (s.2.2 : ZMod p) = 0 →
      ((lad n a x y q k s).2.2 : ZMod p) = 0
  | 0, s, h0 => by simpa only [lad] using h0
  | k+1, s, h0 => by
    have ht := jstep_Z0 (a := a) (x := x) (y := y) (q := q) (k := k) hp hn h0
    unfold lad
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false]
      exact lad_Z0 hp hn k _ ht
    · simpa only [hb, cond_true] using ht

theorem lad_rep (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q : ℕ}
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point),
      Inv p n a b s V → ((lad n a x y q k s).2.2 : ZMod p) ≠ 0 →
      Inv p n a b (lad n a x y q k s)
        ((2^k) • V + (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point))
  | 0, s, V, h, _ => by
    simpa only [lad, pow_zero, one_nsmul, Nat.mod_one, zero_nsmul, add_zero] using h
  | k+1, s, V, h, hz => by
    unfold lad at hz ⊢
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false] at hz ⊢
      have ht : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0 := fun h0 => hz (lad_Z0 hp hn k _ h0)
      have hstep := jstep_inv hp hn hp3 h hW ht
      have hrec := lad_rep hp hn hp3 hW k _ _ hstep hz
      have hscalar : (2^k) • (V + V + (if q.testBit k then
            (.some _ _ hW : (shortCurve p a b).toAffine.Point) else 0)) +
          (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) =
          (2^(k+1)) • V + (q % 2^(k+1)) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) := by
        rw [bit_mod_succ]
        cases hbit : q.testBit k
        · simp [pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        · simp [pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
          abel
      rw [← hscalar]
      exact hrec
    · simp only [hb, cond_true] at hz
      exact absurd (by rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero]) hz

end field

/-- One ECPP link: `(x, y)` lies on `y^2 = x^3 + a x + b` modulo `n` (with `b` recovered from the
point), the curve is nonsingular, and `(q - 1) • (x, y) = -(x, y)` modulo every prime factor of `n`. -/
def jcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)

theorem cast_ne_zero_of_gcd {p n t : ℕ} (hpp : p.Prime) (hp : p ∣ n) (h : Nat.gcd t n = 1) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.dvd_gcd hd hp
  rw [h] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem log2_split {e : ℕ} (he : e ≠ 0) : 2 ^ Nat.log2 e + e % 2 ^ Nat.log2 e = e := by
  have h1 := Nat.log2_self_le he
  have h2 := Nat.lt_log2_self (n := e)
  have h3 : e - 2 ^ Nat.log2 e < 2 ^ Nat.log2 e := by
    rw [pow_succ] at h2; omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h3]
  omega

theorem jsound (n a x y q : ℕ) (hq : q.Prime) (h : jcheck n a x y q = true) : n.Prime := by
  simp only [jcheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hm⟩, hxn⟩, hyn⟩, hq2⟩, hdisc⟩, hsize⟩, hgZ⟩, hH⟩, hgr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hpp⟩
  have hn : 0 < n := by omega
  have hp3 := prime_divisor_gt_three hpp hp hm
  set b := (y*y + (n - (x*x*x + a*x) % n)) % n with hb
  set s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1) with hs
  have hbcast : (b : ZMod p) = (y : ZMod p)^2 - ((x : ZMod p)^3 + a * x) := by
    rw [hb, cast_mod hp, Nat.cast_add, cast_nsub hp (Nat.mod_lt _ hn).le, cast_mod hp]
    push_cast
    ring
  -- the curve is elliptic modulo p
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    have := cast_ne_zero_of_gcd hpp hp hdisc
    rw [cast_mod hp] at this
    intro h0
    apply this
    push_cast
    linear_combination h0
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz'
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  have : (shortCurve p a b).toAffine.IsElliptic := by
    apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
    rw [WeierstrassCurve.Δ_of_isShortNF]
    dsimp [shortCurve]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)
  -- the base point
  have heq : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [shortCurve]
    simp only [zero_mul, add_zero]
    rw [hbcast]
    ring
  have hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let W : (shortCurve p a b).toAffine.Point := .some _ _ hW
  have hW0 : W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hW
  have hinit : Inv p n a b (x, y, 1) W :=
    ⟨hxn, hyn, _, _, hW, rfl, by simp, by simp, by simp⟩
  have hZ : (s.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd hpp hp hgZ
  have hrep := lad_rep hp hn hp3 hW (Nat.log2 (q-1)) _ _ hinit hZ
  have he : q - 1 ≠ 0 := by omega
  have hscal : (2 ^ Nat.log2 (q-1)) • W + ((q-1) % 2 ^ Nat.log2 (q-1)) • W = (q-1) • W := by
    rw [← add_nsmul, log2_split he]
  rw [hscal] at hrep
  obtain ⟨hXn, hYn, x₁, y₁, h₁, hV, -, hX, hY⟩ := hrep
  -- the final point has the abscissa of the base point and a different ordinate
  have hHc := congrArg (fun t : ℕ => (t : ZMod p)) hH
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hHc
  rw [cast_nsub hp hXn.le, hX] at hHc
  have hx : x₁ = (x : ZMod p) := by
    have h0 : ((x : ZMod p) - x₁) * (s.2.2 : ZMod p)^2 = 0 := by linear_combination hHc
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hZ
  have hrc := cast_ne_zero_of_gcd hpp hp hgr
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul] at hrc
  rw [cast_nsub hp hYn.le, hY] at hrc
  have hy : y₁ ≠ (y : ZMod p) := by
    intro e
    apply hrc
    rw [e]; ring
  have hneg : y₁ = (shortCurve p a b).toAffine.negY x y :=
    (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hW.left hx).resolve_left hy
  have hsum : (q - 1) • W + W = 0 := by
    rw [hV]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg
  have hzero : q • W = 0 := by
    have e : q = (q - 1) + 1 := by omega
    rw [e, succ_nsmul]
    exact hsum
  have hl := prime_order_le_card hq hW0 hzero
  have hu := card_short_le p a b
  have hpn : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [pow_two] using this
  have hq1 : q - 1 ≤ 2 * p := by omega
  have : (q - 1) * (q - 1) ≤ 4 * n := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1 hq1
      _ = 4 * (p * p) := by ring
      _ ≤ 4 * n := by omega
  omega


/- The following variant of the ladder uses the Nat primitives directly for
kernel evaluation. It computes the same predicate as jcheck. -/
def fastjdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := (Nat.mod (Nat.mul Y Y) n)
  let S := (Nat.mod (Nat.mul X (Nat.mul 4 YY)) n)
  let ZZ := (Nat.mod (Nat.mul Z Z) n)
  let M := (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod (Nat.mul X X) n)) (Nat.mul a (Nat.mod (Nat.mul ZZ ZZ) n))) n)
  let X3 := (Nat.mod (Nat.add (Nat.mul M M) (Nat.mul 2 (Nat.sub n S))) n)
  (X3, (Nat.mod (Nat.add (Nat.mul M (Nat.sub (Nat.add S n) X3)) (Nat.mul 8 (Nat.sub n (Nat.mod (Nat.mul YY YY) n)))) n), (Nat.mod (Nat.mul Y (Nat.mul 2 Z)) n))

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def fastjadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := (Nat.mod (Nat.mul Z Z) n)
  let H := (Nat.add (Nat.mod (Nat.mul x ZZ) n) (Nat.sub n X))
  let r := (Nat.add (Nat.mod (Nat.mul (Nat.mod (Nat.mul y Z) n) ZZ) n) (Nat.sub n Y))
  let HH := (Nat.mod (Nat.mul H H) n)
  let HHH := (Nat.mod (Nat.mul H HH) n)
  let V := (Nat.mod (Nat.mul X HH) n)
  let X3 := (Nat.mod (Nat.add (Nat.add (Nat.mul r r) (Nat.sub n HHH)) (Nat.mul 2 (Nat.sub n V))) n)
  (X3, (Nat.mod (Nat.add (Nat.mul r (Nat.sub (Nat.add V n) X3)) (Nat.sub n (Nat.mod (Nat.mul Y HHH) n))) n), (Nat.mod (Nat.mul Z H) n))

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def fastjstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := fastjdbl n a s.1 s.2.1 s.2.2
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight q k)) 0) d (fastjadd n x y d.1 d.2.1 d.2.2)

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def fastlad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := fastjstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (fastlad n a x y q k t)

def fastjcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := fastlad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)


private theorem step_eq (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) :
    fastjstep n a x y q k s = jstep n a x y q k s := by
  unfold jstep fastjstep
  have ht : q.testBit k = !(Nat.beq (Nat.land 1 (Nat.shiftRight q k)) 0) := by
    unfold Nat.testBit
    change (Nat.land 1 (Nat.shiftRight q k) != 0) = _
    generalize Nat.land 1 (Nat.shiftRight q k) = x
    cases x <;> rfl
  rw [ht]
  cases Nat.beq (Nat.land 1 (Nat.shiftRight q k)) 0 <;> rfl

private theorem ladder_eq (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) :
    fastlad n a x y q k s = lad n a x y q k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [fastlad, lad, step_eq, ih]

theorem check_eq (n a x y q : ℕ) : fastjcheck n a x y q = jcheck n a x y q := by
  simp only [fastjcheck, jcheck, ladder_eq]

end JacECPP


private structure Link where
  tAbs : ℕ
  cofactor : ℕ
  seed : ℕ
  k : ℕ

private abbrev L := Link.mk

private def next (n : ℕ) (l : Link) : ℕ :=
  (if l.seed % 2 = 1 then n + 1 + l.tAbs else n + 1 - l.tAbs) / l.cofactor

private def verifyLink (n : ℕ) (l : Link) : Bool :=
  let x := l.seed / 8
  let a := if l.seed / 2 % 4 = 1 then 0 else l.k
  let b := if l.seed / 2 % 4 = 2 then 0 else l.k
  let t := (x * (x * x + a) + b) % n
  let Y := t * t % n
  let X := x * t % n
  let A := a * Y % n
  let P := JacECPP.fastlad n A X Y l.cofactor (Nat.log2 l.cofactor) (X, Y, 1)
  let Z := P.2.2 * P.2.2 % n
  JacECPP.fastjcheck n (A * (Z * Z % n) % n) P.1 P.2.1 (next n l)

private theorem link_sound (n : ℕ) (l : Link) (hp : Nat.Prime (next n l))
    (h : verifyLink n l = true) : Nat.Prime n := by
  unfold verifyLink at h
  dsimp only at h
  rw [JacECPP.check_eq] at h
  exact JacECPP.jsound n _ _ _ _ hp h

private def verifyBlock (q : ℕ) : List Link → ℕ → Bool
  | [], n => n == q
  | l :: ls, n => verifyLink n l && verifyBlock q ls (next n l)

private theorem block_sound (q : ℕ) (ls : List Link) (n : ℕ)
    (hp : Nat.Prime q) (h : verifyBlock q ls n = true) : Nat.Prime n := by
  induction ls generalizing n with
  | nil =>
    simp only [verifyBlock, beq_iff_eq] at h
    exact h.symm ▸ hp
  | cons l ls ih =>
    rw [verifyBlock, Bool.and_eq_true] at h
    exact link_sound n l (ih _ h.2) h.1

namespace Terminal

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr


theorem certifiedPrimes (cs : List Certificate) (good : checkAll cs [] = true)
    {factors : List ℕ} (h : factors.all (fun p => (cs.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound cs [] (by simp) good
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

end Terminal

private def termCerts0 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨3319, 6, [2, 3, 7, 79]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨3323, 2, [2, 11, 151]⟩,
  ⟨3329, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨2381, 3, [2, 2, 5, 7, 17]⟩,
  ⟨333341, 2, [2, 2, 5, 7, 2381]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨557, 2, [2, 2, 139]⟩,
  ⟨3343, 5, [2, 3, 557]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨3361, 22, [2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨3371, 2, [2, 5, 337]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨3331, 3, [2, 3, 3, 5, 37]⟩,
  ⟨333101, 2, [2, 2, 5, 5, 3331]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨333103, 3, [2, 3, 7, 7, 11, 103]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok0 : ∀ q ∈ termCerts0.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts0 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts0 [] (by simp) h

private def termCerts1 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨2069, 2, [2, 2, 11, 47]⟩,
  ⟨16553, 3, [2, 2, 2, 2069]⟩,
  ⟨33107, 2, [2, 16553]⟩,
  ⟨3, 2, [2]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨3109, 6, [2, 2, 3, 7, 37]⟩,
  ⟨4139, 2, [2, 2069]⟩,
  ⟨33113, 3, [2, 2, 2, 4139]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨0x211d1ac1, 3, [2, 2, 2, 2, 2, 2, 5, 13, 83, 1609]⟩,
  ⟨0xc6aea087, 3, [2, 3, 0x211d1ac1]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨4759, 3, [2, 3, 13, 61]⟩,
  ⟨333131, 2, [2, 5, 7, 4759]⟩,
  ⟨3137, 3, [2, 2, 2, 2, 2, 2, 7, 7]⟩,
  ⟨4271, 7, [2, 5, 7, 61]⟩,
  ⟨333139, 3, [2, 3, 13, 4271]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨8287, 3, [2, 3, 1381]⟩,
  ⟨33149, 2, [2, 2, 8287]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨33151, 3, [2, 3, 5, 5, 13, 17]⟩,
  ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨2819, 2, [2, 1409]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨0x7c2d24ca5, 5, [2, 2, 3, 3, 503, 653, 2819]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨3163, 3, [2, 3, 17, 31]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨3167, 5, [2, 1583]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨3847, 5, [2, 3, 641]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨877, 2, [2, 2, 3, 73]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨0xc6aea0b5, 2, [2, 2, 13, 19, 877, 3847]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨33179, 2, [2, 53, 313]⟩,
  ⟨3181, 7, [2, 2, 3, 5, 53]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨3191, 11, [2, 5, 11, 29]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨0x1fc9fc9, 5, [2, 2, 2, 3, 3, 17, 113, 241]⟩,
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨13883, 2, [2, 11, 631]⟩,
  ⟨83299, 2, [2, 3, 13883]⟩,
  ⟨333197, 2, [2, 2, 83299]⟩,
  ⟨33199, 3, [2, 3, 11, 503]⟩,
  ⟨33211, 2, [2, 3, 3, 3, 3, 5, 41]⟩,
  ⟨33223, 10, [2, 3, 7, 7, 113]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨1811, 6, [2, 5, 181]⟩,
  ⟨166613, 2, [2, 2, 23, 1811]⟩,
  ⟨333227, 2, [2, 166613]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨3229, 6, [2, 2, 3, 269]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨333233, 3, [2, 2, 2, 2, 59, 353]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok1 : ∀ q ∈ termCerts1.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts1 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts1 [] (by simp) h

private def termCerts2 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨4229, 2, [2, 2, 7, 151]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨0x3e169267b, 6, [2, 7, 17, 29, 571, 4229]⟩,
  ⟨0x7c2d24cf7, 13, [2, 0x3e169267b]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨1213, 2, [2, 2, 3, 101]⟩,
  ⟨0x1fc9ff9, 11, [2, 2, 2, 3, 5, 229, 1213]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨3251, 6, [2, 5, 5, 5, 13]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨3257, 3, [2, 2, 2, 11, 37]⟩,
  ⟨6337, 10, [2, 2, 2, 2, 2, 2, 3, 3, 11]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨0x32dc8f, 5, [2, 263, 6337]⟩,
  ⟨333269, 2, [2, 2, 13, 13, 17, 29]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨3271, 3, [2, 3, 5, 109]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨1747, 2, [2, 3, 3, 97]⟩,
  ⟨0x32dc9d, 2, [2, 2, 3, 3, 53, 1747]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨208333, 2, [2, 2, 3, 3, 3, 3, 643]⟩,
  ⟨0x1fca021, 3, [2, 2, 2, 2, 2, 5, 208333]⟩,
  ⟨27773, 2, [2, 2, 53, 131]⟩,
  ⟨55547, 2, [2, 27773]⟩,
  ⟨333283, 11, [2, 3, 55547]⟩,
  ⟨2053, 2, [2, 2, 3, 3, 3, 19]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨40591, 13, [2, 3, 3, 5, 11, 41]⟩,
  ⟨0x13de432d, 2, [2, 2, 2053, 40591]⟩,
  ⟨3307, 2, [2, 3, 19, 29]⟩,
  ⟨3331, 3, [2, 3, 3, 5, 37]⟩,
  ⟨33311, 11, [2, 5, 3331]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨3313, 10, [2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨8329, 7, [2, 2, 2, 3, 347]⟩,
  ⟨33317, 2, [2, 2, 8329]⟩,
  ⟨333337, 5, [2, 2, 2, 3, 17, 19, 43]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨3347, 2, [2, 7, 239]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨33349, 2, [2, 2, 3, 7, 397]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨33353, 3, [2, 2, 2, 11, 379]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨3359, 11, [2, 23, 73]⟩,
  ⟨5051, 2, [2, 5, 5, 101]⟩,
  ⟨333367, 3, [2, 3, 11, 5051]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨3373, 5, [2, 2, 3, 281]⟩,
  ⟨19891, 2, [2, 3, 3, 5, 13, 17]⟩,
  ⟨0x13de4383, 3, [2, 3, 3, 7, 7, 19, 19891]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok2 : ∀ q ∈ termCerts2.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts2 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts2 [] (by simp) h

private def termCerts3 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨5953, 7, [2, 2, 2, 2, 2, 2, 3, 31]⟩,
  ⟨23813, 2, [2, 2, 5953]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨333383, 5, [2, 7, 23813]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨3389, 3, [2, 2, 7, 11, 11]⟩,
  ⟨333397, 2, [2, 2, 3, 3, 3, 3, 3, 7, 7, 7]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨2381, 3, [2, 2, 5, 7, 17]⟩,
  ⟨0x32dd19, 6, [2, 2, 2, 5, 5, 7, 2381]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨33409, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨3547, 2, [2, 3, 3, 197]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨333419, 2, [2, 47, 3547]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨381301, 6, [2, 2, 3, 5, 5, 31, 41]⟩,
  ⟨0x7c2d24dad, 2, [2, 2, 3, 5, 31, 47, 381301]⟩,
  ⟨10753, 11, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨0x32dd37, 17, [2, 5, 31, 10753]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨3433, 5, [2, 2, 2, 3, 11, 13]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨333439, 6, [2, 3, 7, 17, 467]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨809, 3, [2, 2, 2, 101]⟩,
  ⟨1619, 2, [2, 809]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨0x242aa9, 7, [2, 2, 2, 3, 61, 1619]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨15061, 2, [2, 2, 3, 5, 251]⟩,
  ⟨0x31de8ab3af, 5, [2, 3, 15061, 0x242aa9]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨3449, 3, [2, 2, 2, 431]⟩,
  ⟨3457, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩,
  ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨3463, 3, [2, 3, 577]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨3467, 2, [2, 1733]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨33479, 17, [2, 19, 881]⟩,
  ⟨5581, 6, [2, 2, 3, 3, 5, 31]⟩,
  ⟨33487, 6, [2, 3, 5581]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨3491, 2, [2, 5, 349]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨3499, 2, [2, 3, 11, 53]⟩,
  ⟨2393, 3, [2, 2, 2, 13, 23]⟩,
  ⟨33503, 5, [2, 7, 2393]⟩,
  ⟨8681, 15, [2, 2, 2, 5, 7, 31]⟩,
  ⟨833377, 5, [2, 2, 2, 2, 2, 3, 8681]⟩,
  ⟨0x32dd85, 2, [2, 2, 833377]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨33521, 6, [2, 2, 2, 2, 5, 419]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨150151, 6, [2, 3, 5, 5, 7, 11, 13]⟩,
  ⟨0x1fca113, 3, [2, 3, 37, 150151]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok3 : ∀ q ∈ termCerts3.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts3 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts3 [] (by simp) h

private def termCerts4 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨3547, 2, [2, 3, 3, 197]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨3557, 2, [2, 2, 7, 127]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨33563, 2, [2, 97, 173]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨33569, 3, [2, 2, 2, 2, 2, 1049]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨3571, 2, [2, 3, 5, 7, 17]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨33577, 5, [2, 2, 2, 3, 1399]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨33587, 6, [2, 7, 2399]⟩,
  ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨3593, 3, [2, 2, 2, 449]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨33599, 11, [2, 107, 157]⟩,
  ⟨33601, 29, [2, 2, 2, 2, 2, 2, 3, 5, 5, 7]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨3607, 5, [2, 3, 601]⟩,
  ⟨3613, 2, [2, 2, 3, 7, 43]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨3617, 3, [2, 2, 2, 2, 2, 113]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨33619, 2, [2, 3, 13, 431]⟩,
  ⟨3631, 15, [2, 3, 5, 11, 11]⟩,
  ⟨33641, 3, [2, 2, 2, 5, 29, 29]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨3643, 2, [2, 3, 607]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨16823, 5, [2, 13, 647]⟩,
  ⟨33647, 5, [2, 16823]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨1777, 5, [2, 2, 2, 2, 3, 37]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨0x32de15, 2, [2, 2, 7, 67, 1777]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨3659, 2, [2, 31, 59]⟩,
  ⟨505051, 2, [2, 3, 5, 5, 7, 13, 37]⟩,
  ⟨0x13de449d, 2, [2, 2, 3, 5, 11, 505051]⟩,
  ⟨3673, 5, [2, 2, 2, 3, 3, 3, 17]⟩,
  ⟨919, 7, [2, 3, 3, 3, 17]⟩,
  ⟨3677, 2, [2, 2, 919]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok4 : ∀ q ∈ termCerts4.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts4 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts4 [] (by simp) h

private def termCerts5 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨13441, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨0xfe50d9, 3, [2, 2, 2, 5, 31, 13441]⟩,
  ⟨0x1fca1b3, 2, [2, 0xfe50d9]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨3691, 2, [2, 3, 3, 5, 41]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨3701, 2, [2, 2, 5, 5, 37]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨3709, 2, [2, 2, 3, 3, 103]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨3719, 7, [2, 11, 13, 13]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨3727, 3, [2, 3, 3, 3, 3, 23]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨3733, 2, [2, 2, 3, 311]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨3739, 7, [2, 3, 7, 89]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨31039, 7, [2, 3, 7, 739]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨1999, 3, [2, 3, 3, 3, 37]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨0x364c45f, 3, [2, 3, 47, 101, 1999]⟩,
  ⟨9431, 7, [2, 5, 23, 41]⟩,
  ⟨0x766c7d748356ef, 5, [2, 9431, 31039, 0x364c45f]⟩,
  ⟨33751, 6, [2, 3, 3, 3, 5, 5, 5, 5]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨33757, 2, [2, 2, 3, 29, 97]⟩,
  ⟨3761, 3, [2, 2, 2, 2, 5, 47]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨3769, 7, [2, 2, 2, 3, 157]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨8443, 2, [2, 3, 3, 7, 67]⟩,
  ⟨33773, 2, [2, 2, 8443]⟩,
  ⟨5563, 2, [2, 3, 3, 3, 103]⟩,
  ⟨55631, 7, [2, 5, 5563]⟩,
  ⟨333787, 2, [2, 3, 55631]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨3797, 2, [2, 2, 13, 73]⟩,
  ⟨2113, 5, [2, 2, 2, 2, 2, 2, 3, 11]⟩,
  ⟨33809, 3, [2, 2, 2, 2, 2113]⟩,
  ⟨33811, 15, [2, 3, 5, 7, 7, 23]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨3821, 3, [2, 2, 5, 191]⟩,
  ⟨3823, 3, [2, 3, 7, 7, 13]⟩,
  ⟨1301, 2, [2, 2, 5, 5, 13]⟩,
  ⟨33827, 2, [2, 13, 1301]⟩,
  ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨2819, 2, [2, 1409]⟩,
  ⟨33829, 2, [2, 2, 3, 2819]⟩,
  ⟨85121, 6, [2, 2, 2, 2, 2, 2, 2, 5, 7, 19]⟩,
  ⟨0x9ef22a7, 17, [2, 11, 89, 85121]⟩,
  ⟨0x13de454f, 11, [2, 0x9ef22a7]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨3853, 2, [2, 2, 3, 3, 107]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok5 : ∀ q ∈ termCerts5.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts5 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts5 [] (by simp) h

private def termCerts6 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨33857, 3, [2, 2, 2, 2, 2, 2, 23, 23]⟩,
  ⟨3, 2, [2]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨59441, 3, [2, 2, 2, 2, 5, 743]⟩,
  ⟨0x8d7ddd, 5, [2, 2, 3, 13, 59441]⟩,
  ⟨0x235f775, 2, [2, 2, 0x8d7ddd]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨1303, 6, [2, 3, 7, 31]⟩,
  ⟨52121, 3, [2, 2, 2, 5, 1303]⟩,
  ⟨0x83dea2f05e6f1, 11, [2, 2, 2, 2, 3, 5, 5, 52121, 0x235f775]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨1931, 2, [2, 5, 193]⟩,
  ⟨3863, 5, [2, 1931]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨3877, 2, [2, 2, 3, 17, 19]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨3881, 13, [2, 2, 2, 5, 97]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨10247, 5, [2, 47, 109]⟩,
  ⟨0x4a6d05, 3, [2, 2, 7, 17, 10247]⟩,
  ⟨0x7c2d24f7b, 3, [2, 3, 17, 67, 0x4a6d05]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨22193, 3, [2, 2, 2, 2, 19, 73]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨0x1fca27f, 5, [2, 751, 22193]⟩,
  ⟨3907, 2, [2, 3, 3, 7, 31]⟩,
  ⟨3911, 13, [2, 5, 17, 23]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨3919, 3, [2, 3, 653]⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨3929, 3, [2, 2, 2, 491]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨33937, 5, [2, 2, 2, 2, 3, 7, 101]⟩,
  ⟨1697, 3, [2, 2, 2, 2, 2, 53]⟩,
  ⟨33941, 2, [2, 2, 5, 1697]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨1973, 2, [2, 2, 17, 29]⟩,
  ⟨3947, 2, [2, 1973]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨0xa03a401, 15, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 601]⟩,
  ⟨0x4d9c3707c1, 3, [2, 2, 2, 2, 2, 2, 31, 0xa03a401]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨3967, 6, [2, 3, 661]⟩,
  ⟨333397, 2, [2, 2, 3, 3, 3, 3, 3, 7, 7, 7]⟩,
  ⟨0x32df53, 2, [2, 5, 333397]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨0x32df59, 3, [2, 2, 2, 347, 1201]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨827, 2, [2, 7, 59]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨0x13876d, 2, [2, 2, 7, 43, 1063]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨5197, 7, [2, 2, 3, 433]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨0x12fec1de5d65, 2, [2, 2, 5, 157, 5197, 0x13876d]⟩,
  ⟨0xf573f1255ed51d, 2, [2, 2, 827, 0x12fec1de5d65]⟩,
  ⟨3089, 3, [2, 2, 2, 2, 193]⟩,
  ⟨0x13de45e7, 3, [2, 3, 3, 5, 11, 109, 3089]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨33997, 2, [2, 2, 3, 2833]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨2411, 6, [2, 5, 241]⟩,
  ⟨28933, 2, [2, 2, 3, 2411]⟩,
  ⟨173599, 6, [2, 3, 28933]⟩,
  ⟨0x1fc9741, 7, [2, 2, 2, 2, 2, 2, 3, 173599]⟩,
  ⟨7753, 10, [2, 2, 2, 3, 17, 19]⟩,
  ⟨31013, 2, [2, 2, 7753]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨1193, 3, [2, 2, 2, 149]⟩,
  ⟨31019, 2, [2, 13, 1193]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok6 : ∀ q ∈ termCerts6.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts6 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts6 [] (by simp) h

private def termCerts7 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨4003, 2, [2, 3, 23, 29]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨0x2b013a31, 11, [2, 2, 2, 2, 3, 5, 751, 4003]⟩,
  ⟨0x3081a262c4d, 10, [2, 2, 3, 5, 7, 11, 0x2b013a31]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨4729, 17, [2, 2, 2, 3, 197]⟩,
  ⟨331031, 7, [2, 5, 7, 4729]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨31033, 10, [2, 2, 2, 3, 3, 431]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨31039, 7, [2, 3, 7, 739]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨2293, 2, [2, 2, 3, 191]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨0x1fc9769, 3, [2, 2, 2, 23, 79, 2293]⟩,
  ⟨31051, 11, [2, 3, 3, 3, 5, 5, 23]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨119039, 7, [2, 53, 1123]⟩,
  ⟨238079, 7, [2, 119039]⟩,
  ⟨0x1fc9775, 2, [2, 2, 5, 7, 238079]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨31063, 3, [2, 3, 31, 167]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨31069, 2, [2, 2, 3, 3, 863]⟩,
  ⟨1231, 3, [2, 3, 5, 41]⟩,
  ⟨0x32d40f, 3, [2, 3, 11, 41, 1231]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨3109, 6, [2, 2, 3, 7, 37]⟩,
  ⟨31091, 2, [2, 5, 3109]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨3119, 7, [2, 1559]⟩,
  ⟨0x32d415, 2, [2, 2, 3, 89, 3119]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨14827, 2, [2, 3, 7, 353]⟩,
  ⟨0x1fc9799, 3, [2, 2, 2, 281, 14827]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨4159, 3, [2, 3, 3, 3, 7, 11]⟩,
  ⟨0x25323df, 3, [2, 3, 3, 521, 4159]⟩,
  ⟨0x61a3e297, 3, [2, 3, 7, 0x25323df]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨0x2fb72e1273b98f, 5, [2, 31, 223, 593, 0x61a3e297]⟩,
  ⟨9463, 3, [2, 3, 19, 83]⟩,
  ⟨37853, 2, [2, 2, 9463]⟩,
  ⟨75707, 2, [2, 37853]⟩,
  ⟨0x32d425, 2, [2, 2, 11, 75707]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨3499, 2, [2, 3, 11, 53]⟩,
  ⟨13997, 2, [2, 2, 3499]⟩,
  ⟨0x90ce2f, 3, [2, 3, 113, 13997]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨237973, 6, [2, 2, 3, 7, 2833]⟩,
  ⟨0xbd7a625404cad, 5, [2, 2, 3, 3, 41, 237973, 0x90ce2f]⟩,
  ⟨31123, 3, [2, 3, 3, 7, 13, 19]⟩,
  ⟨4957, 2, [2, 2, 3, 7, 59]⟩,
  ⟨138797, 2, [2, 2, 7, 4957]⟩,
  ⟨0x32d439, 22, [2, 2, 2, 3, 138797]⟩,
  ⟨31151, 7, [2, 5, 5, 7, 89]⟩,
  ⟨31153, 10, [2, 2, 2, 2, 3, 11, 59]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨60397, 5, [2, 2, 3, 7, 719]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨0x15a41bd59, 3, [2, 2, 2, 11, 1093, 60397]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨0x1e51057e0cdb, 2, [2, 19, 151, 0x15a41bd59]⟩,
  ⟨331171, 10, [2, 3, 5, 7, 19, 83]⟩,
  ⟨31181, 2, [2, 2, 5, 1559]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨3613, 2, [2, 2, 3, 7, 43]⟩,
  ⟨0x32d473, 2, [2, 461, 3613]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok7 : ∀ q ∈ termCerts7.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts7 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts7 [] (by simp) h

private def termCerts8 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨557, 2, [2, 2, 139]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨31193, 5, [2, 2, 2, 7, 557]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨0x1fc9801, 22, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 31]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨3943, 3, [2, 3, 3, 3, 73]⟩,
  ⟨331213, 2, [2, 2, 3, 7, 3943]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨331217, 3, [2, 2, 2, 2, 127, 163]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨31223, 5, [2, 67, 233]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨0x582c81d, 2, [2, 2, 3, 13, 29, 107, 191]⟩,
  ⟨0x77dc8076d, 2, [2, 2, 3, 29, 0x582c81d]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨0x1e51057e0d1d, 3, [2, 2, 7, 37, 0x77dc8076d]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨31231, 6, [2, 3, 3, 5, 347]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨31237, 6, [2, 2, 3, 19, 137]⟩,
  ⟨31249, 23, [2, 2, 2, 2, 3, 3, 7, 31]⟩,
  ⟨3907, 2, [2, 3, 3, 7, 31]⟩,
  ⟨15629, 2, [2, 2, 3907]⟩,
  ⟨31259, 2, [2, 15629]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨31277, 2, [2, 2, 7, 1117]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨0x1fc984f, 3, [2, 3, 23, 41, 43, 137]⟩,
  ⟨11831, 7, [2, 5, 7, 13, 13]⟩,
  ⟨23663, 5, [2, 11831]⟩,
  ⟨331283, 2, [2, 7, 23663]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨8269, 2, [2, 2, 3, 13, 53]⟩,
  ⟨0xf85a48ab, 2, [2, 5, 41, 1229, 8269]⟩,
  ⟨0x7c2d24559, 3, [2, 2, 2, 0xf85a48ab]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨321469, 13, [2, 2, 3, 7, 43, 89]⟩,
  ⟨0x139ef5, 2, [2, 2, 321469]⟩,
  ⟨8527, 5, [2, 3, 7, 7, 29]⟩,
  ⟨0x146c5d14d9, 3, [2, 2, 2, 8527, 0x139ef5]⟩,
  ⟨0xbf77e8a3727, 6, [2, 3, 5, 5, 0x146c5d14d9]⟩,
  ⟨0x1e328950c72c6b, 2, [2, 17, 19, 0xbf77e8a3727]⟩,
  ⟨3457, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨373357, 2, [2, 2, 3, 3, 3, 3457]⟩,
  ⟨0xc6ae9961, 10, [2, 2, 2, 2, 2, 3, 3, 31, 373357]⟩,
  ⟨3313, 10, [2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨331301, 2, [2, 2, 5, 5, 3313]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨50047, 6, [2, 3, 19, 439]⟩,
  ⟨0x1fc9867, 3, [2, 3, 3, 37, 50047]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨1423, 3, [2, 3, 3, 79]⟩,
  ⟨31307, 2, [2, 11, 1423]⟩,
  ⟨2237, 2, [2, 2, 13, 43]⟩,
  ⟨31319, 7, [2, 7, 2237]⟩,
  ⟨31321, 7, [2, 2, 2, 3, 3, 3, 5, 29]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨31327, 6, [2, 3, 23, 227]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨30773, 3, [2, 2, 7, 7, 157]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨0xc6ae99a1, 3, [2, 2, 2, 2, 2, 5, 677, 30773]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨23669, 2, [2, 2, 61, 97]⟩,
  ⟨331367, 5, [2, 7, 23669]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok8 : ∀ q ∈ termCerts8.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts8 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts8 [] (by simp) h

private def termCerts9 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨3, 2, [2]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨1931, 2, [2, 5, 193]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨0x7c2d245ad, 2, [2, 2, 11, 367, 1069, 1931]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨4271, 7, [2, 5, 7, 61]⟩,
  ⟨0x32d535, 2, [2, 2, 3, 5, 13, 4271]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨331399, 19, [2, 3, 3, 3, 17, 19, 19]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨17351, 11, [2, 5, 5, 347]⟩,
  ⟨208213, 5, [2, 2, 3, 17351]⟩,
  ⟨0x32d551, 3, [2, 2, 2, 2, 208213]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨331423, 3, [2, 3, 7, 13, 607]⟩,
  ⟨547, 2, [2, 3, 7, 13]⟩,
  ⟨8753, 3, [2, 2, 2, 2, 547]⟩,
  ⟨0xfe4c71, 3, [2, 2, 2, 2, 7, 17, 8753]⟩,
  ⟨0x1fc98e3, 2, [2, 0xfe4c71]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨0x1fc98e5, 2, [2, 2, 3, 3, 13, 67, 1063]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨58889, 3, [2, 2, 2, 17, 433]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨0x84753d05e62f, 3, [2, 3, 31, 59, 179, 1259, 58889]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨0x101a01, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 229]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨2677, 2, [2, 2, 3, 223]⟩,
  ⟨0x4d9c36fdef, 11, [2, 59, 2677, 0x101a01]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨331447, 3, [2, 3, 37, 1493]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨331451, 2, [2, 5, 5, 7, 947]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨1223, 5, [2, 13, 47]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨0x32d57d, 2, [2, 2, 3, 227, 1223]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨411617, 3, [2, 2, 2, 2, 2, 19, 677]⟩,
  ⟨0x3499fc7, 7, [2, 67, 411617]⟩,
  ⟨4441, 21, [2, 2, 2, 3, 5, 37]⟩,
  ⟨79939, 3, [2, 3, 3, 4441]⟩,
  ⟨0x333aff, 7, [2, 3, 7, 79939]⟩,
  ⟨0xbd7a625404e03, 2, [2, 3, 3, 0x333aff, 0x3499fc7]⟩,
  ⟨4789, 2, [2, 2, 3, 3, 7, 19]⟩,
  ⟨0x10f409, 3, [2, 2, 2, 29, 4789]⟩,
  ⟨0x1fc990f, 3, [2, 3, 5, 0x10f409]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨31481, 6, [2, 2, 2, 5, 787]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨1669, 2, [2, 2, 3, 139]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨983, 5, [2, 491]⟩,
  ⟨0x13dc6ef, 3, [2, 3, 3, 11, 107, 983]⟩,
  ⟨0x4f71bbd, 2, [2, 2, 0x13dc6ef]⟩,
  ⟨0x1dcaa66f, 5, [2, 3, 0x4f71bbd]⟩,
  ⟨0xba329035d, 3, [2, 2, 5, 5, 0x1dcaa66f]⟩,
  ⟨0x45d2f6142f, 3, [2, 3, 0xba329035d]⟩,
  ⟨0x8724bc0038a7c5, 2, [2, 2, 19, 1669, 0x45d2f6142f]⟩,
  ⟨9203, 2, [2, 43, 107]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨0x32d59f, 5, [2, 181, 9203]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨31489, 7, [2, 2, 2, 2, 2, 2, 2, 2, 3, 41]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨2579, 2, [2, 1289]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨0x1f027d, 2, [2, 2, 197, 2579]⟩,
  ⟨0x2d0f9da41, 5, [2, 2, 2, 2, 2, 2, 3, 31, 0x1f027d]⟩,
  ⟨0x32b1915893, 3, [2, 3, 3, 0x2d0f9da41]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨87671, 11, [2, 5, 11, 797]⟩,
  ⟨0x32d5ab, 2, [2, 19, 87671]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨31511, 7, [2, 5, 23, 137]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨7207, 3, [2, 3, 1201]⟩,
  ⟨331523, 2, [2, 23, 7207]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨31531, 2, [2, 3, 5, 1051]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨31543, 3, [2, 3, 7, 751]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok9 : ∀ q ∈ termCerts9.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts9 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts9 [] (by simp) h

private def termCerts10 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨3, 2, [2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨1973, 2, [2, 2, 17, 29]⟩,
  ⟨3947, 2, [2, 1973]⟩,
  ⟨331549, 14, [2, 2, 3, 7, 3947]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨331553, 3, [2, 2, 2, 2, 2, 13, 797]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨0x12f09b, 2, [2, 59, 67, 157]⟩,
  ⟨0x31b796f, 3, [2, 3, 7, 0x12f09b]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨0x4d9c36fe67, 7, [2, 23, 139, 0x31b796f]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨5261, 2, [2, 2, 5, 263]⟩,
  ⟨31567, 6, [2, 3, 5261]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨0x144b13959, 3, [2, 2, 2, 7, 13, 17, 179, 2459]⟩,
  ⟨0xa2589cac9, 3, [2, 2, 2, 0x144b13959]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨331579, 2, [2, 3, 3, 13, 13, 109]⟩,
  ⟨1579, 3, [2, 3, 263]⟩,
  ⟨15791, 29, [2, 5, 1579]⟩,
  ⟨31583, 5, [2, 15791]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨46819, 2, [2, 3, 3, 3, 3, 17, 17]⟩,
  ⟨0xb850c7, 5, [2, 3, 43, 46819]⟩,
  ⟨0x200a0a979, 3, [2, 2, 2, 89, 0xb850c7]⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨0x24174fae7ad7, 3, [2, 3, 769, 0x200a0a979]⟩,
  ⟨0xbd7a625404e8d, 2, [2, 2, 3, 7, 0x24174fae7ad7]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨31601, 3, [2, 2, 2, 2, 5, 5, 79]⟩,
  ⟨7901, 2, [2, 2, 5, 5, 79]⟩,
  ⟨15803, 2, [2, 7901]⟩,
  ⟨31607, 5, [2, 15803]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨331609, 7, [2, 2, 2, 3, 41, 337]⟩,
  ⟨82903, 3, [2, 3, 41, 337]⟩,
  ⟨331613, 2, [2, 2, 82903]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨8431, 3, [2, 3, 5, 281]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨2909, 2, [2, 2, 727]⟩,
  ⟨0x40093094cb, 2, [2, 3, 3, 7, 89, 2909, 8431]⟩,
  ⟨0x70101504635, 5, [2, 2, 7, 0x40093094cb]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨0x32d625, 2, [2, 2, 3, 3, 5, 83, 223]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨31627, 3, [2, 3, 3, 7, 251]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨0x8dfcc1, 7, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 359]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨0x4e8cf445b, 2, [2, 11, 103, 0x8dfcc1]⟩,
  ⟨0x75d36e6889, 14, [2, 2, 2, 3, 0x4e8cf445b]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨31657, 5, [2, 2, 2, 3, 1319]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨1759, 6, [2, 3, 293]⟩,
  ⟨31663, 3, [2, 3, 3, 1759]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨31667, 2, [2, 71, 223]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨1283, 2, [2, 641]⟩,
  ⟨92377, 7, [2, 2, 2, 3, 3, 1283]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨0xc6ae9ad5, 2, [2, 2, 3, 31, 97, 92377]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨331693, 2, [2, 2, 3, 131, 211]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨20731, 2, [2, 3, 5, 691]⟩,
  ⟨331697, 3, [2, 2, 2, 2, 20731]⟩,
  ⟨587, 2, [2, 293]⟩,
  ⟨31699, 2, [2, 3, 3, 3, 587]⟩,
  ⟨0x4c0c01, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 31, 157]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨464467, 5, [2, 3, 199, 389]⟩,
  ⟨0x435eb6df4a7, 5, [2, 464467, 0x4c0c01]⟩,
  ⟨0x4bca8dbb33bf, 3, [2, 3, 3, 0x435eb6df4a7]⟩,
  ⟨0x12f2a36eccefd, 2, [2, 2, 0x4bca8dbb33bf]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok10 : ∀ q ∈ termCerts10.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts10 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts10 [] (by simp) h

private def termCerts11 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨31721, 11, [2, 2, 2, 5, 13, 61]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨31723, 3, [2, 3, 17, 311]⟩,
  ⟨1361, 3, [2, 2, 2, 2, 5, 17]⟩,
  ⟨832933, 2, [2, 2, 3, 3, 17, 1361]⟩,
  ⟨0x32d695, 2, [2, 2, 832933]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨31741, 6, [2, 2, 3, 5, 23, 23]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨0x32d6a3, 2, [2, 3, 3, 3, 11, 71, 79]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨331753, 5, [2, 2, 2, 3, 23, 601]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨0x11a919f, 3, [2, 3, 5, 7, 163, 541]⟩,
  ⟨0x13de3d2f, 3, [2, 3, 3, 0x11a919f]⟩,
  ⟨331777, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨0x13de3d47, 3, [2, 3, 7, 19, 617, 677]⟩,
  ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨2111, 7, [2, 5, 211]⟩,
  ⟨295541, 2, [2, 2, 5, 7, 2111]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨0xbd7a625404f4b, 2, [2, 17, 157, 677, 3121, 295541]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨0x3fed115, 5, [2, 2, 3, 3, 11, 19, 59, 151]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨0x40acd883f1, 6, [2, 2, 2, 2, 7, 37, 0x3fed115]⟩,
  ⟨0x3081a262f4d, 2, [2, 2, 3, 0x40acd883f1]⟩,
  ⟨331801, 11, [2, 2, 2, 3, 5, 5, 7, 79]⟩,
  ⟨3221, 10, [2, 2, 5, 7, 23]⟩,
  ⟨38653, 2, [2, 2, 3, 3221]⟩,
  ⟨449153, 3, [2, 2, 2, 2, 2, 2, 2, 11, 11, 29]⟩,
  ⟨0x523e0c1, 11, [2, 2, 2, 2, 2, 2, 3, 449153]⟩,
  ⟨0x1e51057e0f63, 2, [2, 5, 38653, 0x523e0c1]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨2927, 5, [2, 7, 11, 19]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨0x3553b7, 6, [2, 3, 199, 2927]⟩,
  ⟨0x5ebd312a027b7, 7, [2, 5, 7, 13, 17, 29, 1063, 0x3553b7]⟩,
  ⟨0xbd7a625404f6f, 5, [2, 0x5ebd312a027b7]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨0x32d6f7, 3, [2, 3, 5, 17, 47, 139]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨15923, 2, [2, 19, 419]⟩,
  ⟨31847, 5, [2, 15923]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨185177, 3, [2, 2, 2, 79, 293]⟩,
  ⟨0x1fc9a95, 2, [2, 2, 3, 3, 5, 185177]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨0x1fc9a9b, 2, [2, 3, 17, 229, 1427]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨331871, 13, [2, 5, 7, 11, 431]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨31873, 11, [2, 2, 2, 2, 2, 2, 2, 3, 83]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨48413, 2, [2, 2, 7, 7, 13, 19]⟩,
  ⟨0xc6ae9ba5, 2, [2, 2, 7, 2459, 48413]⟩,
  ⟨1669, 2, [2, 2, 3, 139]⟩,
  ⟨56747, 2, [2, 17, 1669]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨0x13de3da7, 6, [2, 3, 11, 89, 56747]⟩,
  ⟨3457, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨20743, 5, [2, 3, 3457]⟩,
  ⟨331889, 3, [2, 2, 2, 2, 20743]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨0x13b7879, 17, [2, 2, 2, 3, 5, 13, 29, 457]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨0x1e51057e1547, 6, [2, 3, 3, 3, 73, 409, 0x13b7879]⟩,
  ⟨0xbd7a625404fbd, 2, [2, 2, 5, 5, 0x1e51057e1547]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok11 : ∀ q ∈ termCerts11.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts11 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts11 [] (by simp) h

private def termCerts12 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨31907, 2, [2, 7, 43, 53]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨2857, 11, [2, 2, 2, 3, 7, 17]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨1823, 5, [2, 911]⟩,
  ⟨0x27bc7b9, 3, [2, 2, 2, 1823, 2857]⟩,
  ⟨0x13de3dc9, 3, [2, 2, 2, 0x27bc7b9]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨7933, 2, [2, 2, 3, 661]⟩,
  ⟨47599, 3, [2, 3, 7933]⟩,
  ⟨0x32d75b, 6, [2, 5, 7, 47599]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨0x91795fc9, 10, [2, 2, 2, 3, 11, 17, 691, 787]⟩,
  ⟨0xbd7a625404fdd, 2, [2, 2, 3, 7, 71, 229, 0x91795fc9]⟩,
  ⟨13417, 5, [2, 2, 2, 3, 13, 43]⟩,
  ⟨6211, 2, [2, 3, 3, 3, 5, 23]⟩,
  ⟨0x13de3ded, 2, [2, 2, 6211, 13417]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨9337, 5, [2, 2, 2, 3, 389]⟩,
  ⟨317459, 2, [2, 17, 9337]⟩,
  ⟨0x13de3def, 6, [2, 3, 5, 5, 7, 317459]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨7993, 5, [2, 2, 2, 3, 3, 3, 37]⟩,
  ⟨31973, 2, [2, 2, 7993]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨4153, 5, [2, 2, 2, 3, 173]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨4013, 2, [2, 2, 17, 59]⟩,
  ⟨0x1fc9b0b, 2, [2, 4013, 4153]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨16249, 17, [2, 2, 2, 3, 677]⟩,
  ⟨0x13de3e13, 2, [2, 3, 13, 263, 16249]⟩,
  ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨165343, 3, [2, 3, 17, 1621]⟩,
  ⟨661373, 2, [2, 2, 165343]⟩,
  ⟨0x13de3e19, 15, [2, 2, 2, 3, 3, 7, 661373]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨331997, 2, [2, 2, 7, 71, 167]⟩,
  ⟨55333, 6, [2, 2, 3, 3, 29, 53]⟩,
  ⟨331999, 6, [2, 3, 55333]⟩,
  ⟨16001, 3, [2, 2, 2, 2, 2, 2, 2, 5, 5, 5]⟩,
  ⟨32003, 2, [2, 16001]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨332011, 7, [2, 3, 3, 5, 7, 17, 31]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨1753, 7, [2, 2, 2, 3, 73]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨0x179cb67, 5, [2, 31, 37, 43, 251]⟩,
  ⟨0x1d83e40d, 7, [2, 2, 5, 0x179cb67]⟩,
  ⟨0xec1f2069, 3, [2, 2, 2, 0x1d83e40d]⟩,
  ⟨0x12f2a36ecd031, 15, [2, 2, 2, 2, 3, 1753, 0xec1f2069]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨32027, 2, [2, 67, 239]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨32029, 2, [2, 2, 3, 17, 157]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨332039, 7, [2, 7, 37, 641]⟩,
  ⟨332053, 2, [2, 2, 3, 7, 59, 67]⟩,
  ⟨32063, 5, [2, 17, 23, 41]⟩,
  ⟨8017, 5, [2, 2, 2, 2, 3, 167]⟩,
  ⟨32069, 2, [2, 2, 8017]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨332081, 6, [2, 2, 2, 2, 5, 7, 593]⟩,
  ⟨5347, 3, [2, 3, 3, 3, 3, 3, 11]⟩,
  ⟨32083, 2, [2, 3, 5347]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨5351, 11, [2, 5, 5, 107]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨0x57c75565a9, 3, [2, 2, 2, 5, 13, 157, 863, 5351]⟩,
  ⟨0x20eac0061f7, 3, [2, 3, 0x57c75565a9]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok12 : ∀ q ∈ termCerts12.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts12 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts12 [] (by simp) h

private def termCerts13 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨32089, 13, [2, 2, 2, 3, 7, 191]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨32099, 2, [2, 11, 1459]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨4909, 6, [2, 2, 3, 409]⟩,
  ⟨0x1fc9b8f, 7, [2, 5, 7, 97, 4909]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨332113, 5, [2, 2, 2, 2, 3, 11, 17, 37]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨2593, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨508229, 10, [2, 2, 7, 7, 2593]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨1579, 3, [2, 3, 263]⟩,
  ⟨34739, 6, [2, 11, 1579]⟩,
  ⟨0x1e51057e10a1, 3, [2, 2, 2, 2, 2, 59, 34739, 508229]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨4507, 2, [2, 3, 751]⟩,
  ⟨0xc6ae9ca3, 2, [2, 3, 5, 89, 277, 4507]⟩,
  ⟨1361, 3, [2, 2, 2, 2, 5, 17]⟩,
  ⟨8167, 3, [2, 3, 1361]⟩,
  ⟨0x32d829, 11, [2, 2, 2, 3, 17, 8167]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨1607, 5, [2, 11, 73]⟩,
  ⟨32141, 2, [2, 2, 5, 1607]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨32143, 6, [2, 3, 11, 487]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨2719, 3, [2, 3, 3, 151]⟩,
  ⟨467669, 2, [2, 2, 43, 2719]⟩,
  ⟨0x6a8a0807, 7, [2, 3, 7, 7, 13, 467669]⟩,
  ⟨0x680acbd6d7, 11, [2, 5, 5, 5, 0x6a8a0807]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨332161, 13, [2, 2, 2, 2, 2, 2, 2, 3, 5, 173]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨332179, 3, [2, 3, 7, 11, 719]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨1789, 6, [2, 2, 3, 149]⟩,
  ⟨32203, 2, [2, 3, 3, 1789]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨332207, 5, [2, 7, 61, 389]⟩,
  ⟨8053, 2, [2, 2, 3, 11, 61]⟩,
  ⟨32213, 2, [2, 2, 8053]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨332221, 6, [2, 2, 3, 5, 7, 7, 113]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨8059, 3, [2, 3, 17, 79]⟩,
  ⟨32237, 2, [2, 2, 8059]⟩,
  ⟨1153, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨25367, 5, [2, 11, 1153]⟩,
  ⟨0x1fc9c0f, 3, [2, 3, 3, 73, 25367]⟩,
  ⟨1249, 7, [2, 2, 2, 2, 2, 3, 13]⟩,
  ⟨552059, 6, [2, 13, 17, 1249]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨0xc6ae9d13, 2, [2, 3019, 552059]⟩,
  ⟨32251, 3, [2, 3, 5, 5, 5, 43]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨238019, 2, [2, 11, 31, 349]⟩,
  ⟨0x32d8ab, 2, [2, 7, 238019]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨57991, 6, [2, 3, 5, 1933]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨0x13de3f2d, 2, [2, 2, 3, 479, 57991]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨332273, 5, [2, 2, 2, 2, 19, 1093]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨3967, 6, [2, 3, 661]⟩,
  ⟨0x32d8b9, 22, [2, 2, 2, 3, 5, 7, 3967]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok13 : ∀ q ∈ termCerts13.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts13 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts13 [] (by simp) h

private def termCerts14 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨55381, 6, [2, 2, 3, 5, 13, 71]⟩,
  ⟨332287, 6, [2, 3, 55381]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨46691, 2, [2, 5, 7, 23, 29]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨10651, 7, [2, 3, 5, 5, 71]⟩,
  ⟨0x1b9147ee52b7, 13, [2, 5, 5, 23, 53, 10651, 46691]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨32297, 3, [2, 2, 2, 11, 367]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨32309, 2, [2, 2, 41, 197]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨32099, 2, [2, 11, 1459]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨1487, 5, [2, 743]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨0x6e9975b97, 5, [2, 311, 1487, 32099]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨5563, 2, [2, 3, 3, 3, 103]⟩,
  ⟨122387, 2, [2, 11, 5563]⟩,
  ⟨0xc6ae9d6d, 2, [2, 2, 11, 619, 122387]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨0x32d8f3, 2, [2, 89, 97, 193]⟩,
  ⟨32341, 2, [2, 2, 3, 5, 7, 7, 11]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨63131, 2, [2, 5, 59, 107]⟩,
  ⟨505049, 3, [2, 2, 2, 63131]⟩,
  ⟨0x34fb53f, 11, [2, 5, 11, 505049]⟩,
  ⟨0x13de3f7b, 2, [2, 3, 0x34fb53f]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨1993, 5, [2, 2, 2, 3, 83]⟩,
  ⟨0x1f6249, 11, [2, 2, 2, 3, 43, 1993]⟩,
  ⟨2801, 3, [2, 2, 2, 2, 5, 5, 7]⟩,
  ⟨0x1e51057e154b, 2, [2, 11, 263, 2801, 0x1f6249]⟩,
  ⟨0x3ca20afc2a97, 5, [2, 0x1e51057e154b]⟩,
  ⟨0xbd7a62540517f, 13, [2, 5, 5, 0x3ca20afc2a97]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨4597, 5, [2, 2, 3, 383]⟩,
  ⟨45971, 2, [2, 5, 4597]⟩,
  ⟨91943, 5, [2, 45971]⟩,
  ⟨0x10d5d41, 10, [2, 2, 2, 2, 2, 2, 3, 91943]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨491731, 2, [2, 3, 5, 37, 443]⟩,
  ⟨0x2d04f21, 10, [2, 2, 2, 2, 2, 3, 491731]⟩,
  ⟨0xbd7a625405185, 2, [2, 2, 0x10d5d41, 0x2d04f21]⟩,
  ⟨32371, 2, [2, 3, 5, 13, 83]⟩,
  ⟨32377, 5, [2, 2, 2, 3, 19, 71]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨809, 3, [2, 2, 2, 101]⟩,
  ⟨1619, 2, [2, 809]⟩,
  ⟨32381, 2, [2, 2, 5, 1619]⟩,
  ⟨1489, 14, [2, 2, 2, 2, 3, 31]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨0x32d91f, 5, [2, 3, 373, 1489]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨2027, 2, [2, 1013]⟩,
  ⟨0x32d925, 2, [2, 2, 3, 137, 2027]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨41549, 3, [2, 2, 13, 17, 47]⟩,
  ⟨332393, 3, [2, 2, 2, 41549]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨332399, 7, [2, 11, 29, 521]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨32411, 2, [2, 5, 7, 463]⟩,
  ⟨332417, 3, [2, 2, 2, 2, 2, 2, 2, 7, 7, 53]⟩,
  ⟨32423, 5, [2, 13, 29, 43]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨6037, 5, [2, 2, 3, 503]⟩,
  ⟨277703, 5, [2, 23, 6037]⟩,
  ⟨0x32d955, 2, [2, 2, 3, 277703]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨32441, 3, [2, 2, 2, 5, 811]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨332447, 5, [2, 113, 1471]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok14 : ∀ q ∈ termCerts14.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts14 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts14 [] (by simp) h

private def termCerts15 : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨3, 2, [2]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨0x1fc9ceb, 2, [2, 89, 271, 691]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨32467, 2, [2, 3, 7, 773]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨1979, 2, [2, 23, 43]⟩,
  ⟨332473, 20, [2, 2, 2, 3, 7, 1979]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨332477, 2, [2, 2, 43, 1933]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨5417, 3, [2, 2, 2, 677]⟩,
  ⟨32503, 3, [2, 3, 5417]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨929, 3, [2, 2, 2, 2, 2, 29]⟩,
  ⟨0x1fc9d29, 7, [2, 2, 2, 3, 5, 13, 23, 929]⟩,
  ⟨3253, 2, [2, 2, 3, 271]⟩,
  ⟨32531, 2, [2, 5, 3253]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨15031, 3, [2, 3, 3, 5, 167]⟩,
  ⟨90187, 2, [2, 3, 15031]⟩,
  ⟨360749, 2, [2, 2, 90187]⟩,
  ⟨721499, 2, [2, 360749]⟩,
  ⟨0x13de403b, 10, [2, 3, 7, 11, 721499]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨0x11e1485, 2, [2, 2, 3, 3, 7, 13, 59, 97]⟩,
  ⟨0xa2e02eb8d, 2, [2, 2, 11, 53, 0x11e1485]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨16927, 6, [2, 3, 7, 13, 31]⟩,
  ⟨0xc6ae9e45, 2, [2, 2, 7, 13, 541, 16927]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨0x32d9c7, 15, [2, 3, 5, 5, 13, 1709]⟩,
  ⟨180793, 10, [2, 2, 2, 3, 3, 3, 3, 3, 3, 31]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨1571, 2, [2, 5, 157]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨512147, 2, [2, 163, 1571]⟩,
  ⟨0x3081a26324d, 2, [2, 2, 3, 3, 180793, 512147]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨32579, 6, [2, 7, 13, 179]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨9007, 3, [2, 3, 19, 79]⟩,
  ⟨0x32d9ef, 11, [2, 5, 37, 9007]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok15 : ∀ q ∈ termCerts15.map Terminal.Certificate.prime, Nat.Prime q := by
  have h : Terminal.checkAll termCerts15 [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts15 [] (by simp) h

theorem digits_len {p d : ℕ} (h1 : 10 ^ d ≤ p) (h2 : p < 10 ^ (d + 1)) :
    max 1 (Nat.digits 10 p).length = d + 1 := by
  have hp : p ≠ 0 := by
    have := Nat.one_le_pow d 10 (by decide)
    omega
  rw [Nat.length_digits 10 p (by decide) hp, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]
  omega

theorem concat_val {k p d N : ℕ} (h1 : 10 ^ d ≤ p) (h2 : p < 10 ^ (d + 1))
    (hN : (10 ^ k - 1) / 3 * 10 ^ (d + 1) + p = N) (hp : N.Prime) :
    (OeisA242775.concatThrees k p).Prime := by
  unfold OeisA242775.concatThrees
  rw [digits_len h1 h2, hN]
  exact hp

private theorem w7 : (OeisA242775.concatThrees 1 7).Prime :=
  concat_val (d := 0) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 37 (by decide +kernel))

private theorem w11 : (OeisA242775.concatThrees 1 11).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 311 (by decide +kernel))

private theorem w13 : (OeisA242775.concatThrees 1 13).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 313 (by decide +kernel))

private theorem w17 : (OeisA242775.concatThrees 1 17).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 317 (by decide +kernel))

private theorem w19 : (OeisA242775.concatThrees 2 19).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 3319 (by decide +kernel))

private theorem w23 : (OeisA242775.concatThrees 2 23).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 3323 (by decide +kernel))

private theorem w29 : (OeisA242775.concatThrees 2 29).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 3329 (by decide +kernel))

private theorem w31 : (OeisA242775.concatThrees 1 31).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 331 (by decide +kernel))

private theorem w37 : (OeisA242775.concatThrees 1 37).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 337 (by decide +kernel))

private theorem w41 : (OeisA242775.concatThrees 4 41).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 333341 (by decide +kernel))

private theorem w43 : (OeisA242775.concatThrees 2 43).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 3343 (by decide +kernel))

private theorem w47 : (OeisA242775.concatThrees 1 47).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 347 (by decide +kernel))

private theorem w53 : (OeisA242775.concatThrees 1 53).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 353 (by decide +kernel))

private theorem w59 : (OeisA242775.concatThrees 1 59).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 359 (by decide +kernel))

private theorem w61 : (OeisA242775.concatThrees 2 61).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 3361 (by decide +kernel))

private theorem w67 : (OeisA242775.concatThrees 1 67).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 367 (by decide +kernel))

private theorem w71 : (OeisA242775.concatThrees 2 71).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 3371 (by decide +kernel))

private theorem w73 : (OeisA242775.concatThrees 1 73).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 373 (by decide +kernel))

private theorem w79 : (OeisA242775.concatThrees 1 79).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 379 (by decide +kernel))

private theorem w83 : (OeisA242775.concatThrees 1 83).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 383 (by decide +kernel))

private theorem w89 : (OeisA242775.concatThrees 1 89).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 389 (by decide +kernel))

private theorem w97 : (OeisA242775.concatThrees 1 97).Prime :=
  concat_val (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 397 (by decide +kernel))

private theorem w101 : (OeisA242775.concatThrees 3 101).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 333101 (by decide +kernel))

private theorem w103 : (OeisA242775.concatThrees 3 103).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok0 333103 (by decide +kernel))

private theorem w107 : (OeisA242775.concatThrees 2 107).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33107 (by decide +kernel))

private theorem w109 : (OeisA242775.concatThrees 1 109).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 3109 (by decide +kernel))

private theorem w113 : (OeisA242775.concatThrees 2 113).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33113 (by decide +kernel))

private theorem w127 : (OeisA242775.concatThrees 7 127).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 0xc6aea087 (by decide +kernel))

private theorem w131 : (OeisA242775.concatThrees 3 131).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 333131 (by decide +kernel))

private theorem w137 : (OeisA242775.concatThrees 1 137).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 3137 (by decide +kernel))

private theorem w139 : (OeisA242775.concatThrees 3 139).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 333139 (by decide +kernel))

private theorem w149 : (OeisA242775.concatThrees 2 149).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33149 (by decide +kernel))

private theorem w151 : (OeisA242775.concatThrees 2 151).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33151 (by decide +kernel))

private theorem w157 : (OeisA242775.concatThrees 8 157).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 0x7c2d24ca5 (by decide +kernel))

private theorem w163 : (OeisA242775.concatThrees 1 163).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 3163 (by decide +kernel))

private theorem w167 : (OeisA242775.concatThrees 1 167).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 3167 (by decide +kernel))

private theorem w173 : (OeisA242775.concatThrees 7 173).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 0xc6aea0b5 (by decide +kernel))

private theorem w179 : (OeisA242775.concatThrees 2 179).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33179 (by decide +kernel))

private theorem w181 : (OeisA242775.concatThrees 1 181).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 3181 (by decide +kernel))

private theorem w191 : (OeisA242775.concatThrees 1 191).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 3191 (by decide +kernel))

private theorem w193 : (OeisA242775.concatThrees 5 193).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 0x1fc9fc9 (by decide +kernel))

private theorem w197 : (OeisA242775.concatThrees 3 197).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 333197 (by decide +kernel))

private theorem w199 : (OeisA242775.concatThrees 2 199).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33199 (by decide +kernel))

private theorem w211 : (OeisA242775.concatThrees 2 211).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33211 (by decide +kernel))

private theorem w223 : (OeisA242775.concatThrees 2 223).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 33223 (by decide +kernel))

private theorem w227 : (OeisA242775.concatThrees 3 227).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 333227 (by decide +kernel))

private theorem w229 : (OeisA242775.concatThrees 1 229).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 3229 (by decide +kernel))

private theorem w233 : (OeisA242775.concatThrees 3 233).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok1 333233 (by decide +kernel))

private theorem w239 : (OeisA242775.concatThrees 8 239).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 0x7c2d24cf7 (by decide +kernel))

private theorem w241 : (OeisA242775.concatThrees 5 241).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 0x1fc9ff9 (by decide +kernel))

private theorem w251 : (OeisA242775.concatThrees 1 251).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3251 (by decide +kernel))

private theorem w257 : (OeisA242775.concatThrees 1 257).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3257 (by decide +kernel))

private theorem w263 : (OeisA242775.concatThrees 4 263).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 0x32dc8f (by decide +kernel))

private theorem w269 : (OeisA242775.concatThrees 3 269).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 333269 (by decide +kernel))

private theorem w271 : (OeisA242775.concatThrees 1 271).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3271 (by decide +kernel))

private theorem w277 : (OeisA242775.concatThrees 4 277).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 0x32dc9d (by decide +kernel))

private theorem w281 : (OeisA242775.concatThrees 5 281).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 0x1fca021 (by decide +kernel))

private theorem w283 : (OeisA242775.concatThrees 3 283).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 333283 (by decide +kernel))

private theorem w293 : (OeisA242775.concatThrees 6 293).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 0x13de432d (by decide +kernel))

private theorem w307 : (OeisA242775.concatThrees 1 307).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3307 (by decide +kernel))

private theorem w311 : (OeisA242775.concatThrees 2 311).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 33311 (by decide +kernel))

private theorem w313 : (OeisA242775.concatThrees 1 313).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3313 (by decide +kernel))

private theorem w317 : (OeisA242775.concatThrees 2 317).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 33317 (by decide +kernel))

private theorem w331 : (OeisA242775.concatThrees 1 331).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3331 (by decide +kernel))

private theorem w337 : (OeisA242775.concatThrees 3 337).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 333337 (by decide +kernel))

private theorem w347 : (OeisA242775.concatThrees 1 347).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3347 (by decide +kernel))

private theorem w349 : (OeisA242775.concatThrees 2 349).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 33349 (by decide +kernel))

private theorem w353 : (OeisA242775.concatThrees 2 353).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 33353 (by decide +kernel))

private theorem w359 : (OeisA242775.concatThrees 1 359).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3359 (by decide +kernel))

private theorem w367 : (OeisA242775.concatThrees 3 367).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 333367 (by decide +kernel))

private theorem w373 : (OeisA242775.concatThrees 1 373).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 3373 (by decide +kernel))

private theorem w379 : (OeisA242775.concatThrees 6 379).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok2 0x13de4383 (by decide +kernel))

private theorem w383 : (OeisA242775.concatThrees 3 383).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 333383 (by decide +kernel))

private theorem w389 : (OeisA242775.concatThrees 1 389).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3389 (by decide +kernel))

private theorem w397 : (OeisA242775.concatThrees 3 397).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 333397 (by decide +kernel))

private theorem w401 : (OeisA242775.concatThrees 4 401).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 0x32dd19 (by decide +kernel))

private theorem w409 : (OeisA242775.concatThrees 2 409).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 33409 (by decide +kernel))

private theorem w419 : (OeisA242775.concatThrees 3 419).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 333419 (by decide +kernel))

private theorem w421 : (OeisA242775.concatThrees 8 421).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 0x7c2d24dad (by decide +kernel))

private theorem w431 : (OeisA242775.concatThrees 4 431).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 0x32dd37 (by decide +kernel))

private theorem w433 : (OeisA242775.concatThrees 1 433).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3433 (by decide +kernel))

private theorem w439 : (OeisA242775.concatThrees 3 439).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 333439 (by decide +kernel))

private def bl443_0 : List Link := [L 0x2f8bdb1ec9dcc7a5 0x6d5bb250d31d5 32 0x178c889591632eb07f08346127853a9, L 0x83acb5438 0x1e229ebd4 48 0x58fba2b14aa2ce34f2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w443 : (OeisA242775.concatThrees 34 443).Prime := by
  have hq1 : Nat.Prime 0x31de8ab3af := term_ok3 _ (by decide +kernel)
  have hb0 : verifyBlock 0x31de8ab3af bl443_0 0x281fa059c9e179daafc1235555555c3 = true := by decide +kernel
  have hq0 : Nat.Prime 0x281fa059c9e179daafc1235555555c3 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w449 : (OeisA242775.concatThrees 1 449).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3449 (by decide +kernel))

private theorem w457 : (OeisA242775.concatThrees 1 457).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3457 (by decide +kernel))

private theorem w461 : (OeisA242775.concatThrees 1 461).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3461 (by decide +kernel))

private theorem w463 : (OeisA242775.concatThrees 1 463).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3463 (by decide +kernel))

private theorem w467 : (OeisA242775.concatThrees 1 467).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3467 (by decide +kernel))

private theorem w479 : (OeisA242775.concatThrees 2 479).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 33479 (by decide +kernel))

private theorem w487 : (OeisA242775.concatThrees 2 487).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 33487 (by decide +kernel))

private theorem w491 : (OeisA242775.concatThrees 1 491).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3491 (by decide +kernel))

private theorem w499 : (OeisA242775.concatThrees 1 499).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 3499 (by decide +kernel))

private theorem w503 : (OeisA242775.concatThrees 2 503).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 33503 (by decide +kernel))

private theorem w509 : (OeisA242775.concatThrees 4 509).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 0x32dd85 (by decide +kernel))

private theorem w521 : (OeisA242775.concatThrees 2 521).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 33521 (by decide +kernel))

private theorem w523 : (OeisA242775.concatThrees 5 523).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok3 0x1fca113 (by decide +kernel))

private theorem w541 : (OeisA242775.concatThrees 1 541).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3541 (by decide +kernel))

private theorem w547 : (OeisA242775.concatThrees 1 547).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3547 (by decide +kernel))

private theorem w557 : (OeisA242775.concatThrees 1 557).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3557 (by decide +kernel))

private theorem w563 : (OeisA242775.concatThrees 2 563).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33563 (by decide +kernel))

private theorem w569 : (OeisA242775.concatThrees 2 569).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33569 (by decide +kernel))

private theorem w571 : (OeisA242775.concatThrees 1 571).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3571 (by decide +kernel))

private theorem w577 : (OeisA242775.concatThrees 2 577).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33577 (by decide +kernel))

private theorem w587 : (OeisA242775.concatThrees 2 587).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33587 (by decide +kernel))

private theorem w593 : (OeisA242775.concatThrees 1 593).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3593 (by decide +kernel))

private theorem w599 : (OeisA242775.concatThrees 2 599).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33599 (by decide +kernel))

private theorem w601 : (OeisA242775.concatThrees 2 601).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33601 (by decide +kernel))

private theorem w607 : (OeisA242775.concatThrees 1 607).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3607 (by decide +kernel))

private theorem w613 : (OeisA242775.concatThrees 1 613).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3613 (by decide +kernel))

private theorem w617 : (OeisA242775.concatThrees 1 617).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3617 (by decide +kernel))

private theorem w619 : (OeisA242775.concatThrees 2 619).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33619 (by decide +kernel))

private theorem w631 : (OeisA242775.concatThrees 1 631).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3631 (by decide +kernel))

private theorem w641 : (OeisA242775.concatThrees 2 641).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33641 (by decide +kernel))

private theorem w643 : (OeisA242775.concatThrees 1 643).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3643 (by decide +kernel))

private theorem w647 : (OeisA242775.concatThrees 2 647).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 33647 (by decide +kernel))

private theorem w653 : (OeisA242775.concatThrees 4 653).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 0x32de15 (by decide +kernel))

private theorem w659 : (OeisA242775.concatThrees 1 659).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3659 (by decide +kernel))

private theorem w661 : (OeisA242775.concatThrees 6 661).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 0x13de449d (by decide +kernel))

private theorem w673 : (OeisA242775.concatThrees 1 673).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3673 (by decide +kernel))

private theorem w677 : (OeisA242775.concatThrees 1 677).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok4 3677 (by decide +kernel))

private theorem w683 : (OeisA242775.concatThrees 5 683).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 0x1fca1b3 (by decide +kernel))

private theorem w691 : (OeisA242775.concatThrees 1 691).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3691 (by decide +kernel))

private theorem w701 : (OeisA242775.concatThrees 1 701).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3701 (by decide +kernel))

private theorem w709 : (OeisA242775.concatThrees 1 709).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3709 (by decide +kernel))

private theorem w719 : (OeisA242775.concatThrees 1 719).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3719 (by decide +kernel))

private theorem w727 : (OeisA242775.concatThrees 1 727).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3727 (by decide +kernel))

private theorem w733 : (OeisA242775.concatThrees 1 733).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3733 (by decide +kernel))

private theorem w739 : (OeisA242775.concatThrees 1 739).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3739 (by decide +kernel))

private theorem w743 : (OeisA242775.concatThrees 14 743).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 0x766c7d748356ef (by decide +kernel))

private theorem w751 : (OeisA242775.concatThrees 2 751).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 33751 (by decide +kernel))

private theorem w757 : (OeisA242775.concatThrees 2 757).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 33757 (by decide +kernel))

private theorem w761 : (OeisA242775.concatThrees 1 761).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3761 (by decide +kernel))

private theorem w769 : (OeisA242775.concatThrees 1 769).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3769 (by decide +kernel))

private theorem w773 : (OeisA242775.concatThrees 2 773).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 33773 (by decide +kernel))

private theorem w787 : (OeisA242775.concatThrees 3 787).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 333787 (by decide +kernel))

private theorem w797 : (OeisA242775.concatThrees 1 797).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3797 (by decide +kernel))

private theorem w809 : (OeisA242775.concatThrees 2 809).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 33809 (by decide +kernel))

private theorem w811 : (OeisA242775.concatThrees 2 811).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 33811 (by decide +kernel))

private theorem w821 : (OeisA242775.concatThrees 1 821).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3821 (by decide +kernel))

private theorem w823 : (OeisA242775.concatThrees 1 823).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3823 (by decide +kernel))

private theorem w827 : (OeisA242775.concatThrees 2 827).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 33827 (by decide +kernel))

private theorem w829 : (OeisA242775.concatThrees 2 829).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 33829 (by decide +kernel))

private theorem w839 : (OeisA242775.concatThrees 6 839).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 0x13de454f (by decide +kernel))

private theorem w853 : (OeisA242775.concatThrees 1 853).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok5 3853 (by decide +kernel))

private theorem w857 : (OeisA242775.concatThrees 2 857).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 33857 (by decide +kernel))

private def bl859_0 : List Link := [L 0x8d433f9461c4 0x82ae781adba8 9 0x40e977b8c16a5959d94924b1b]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w859 : (OeisA242775.concatThrees 27 859).Prime := by
  have hq1 : Nat.Prime 0x83dea2f05e6f1 := term_ok6 _ (by decide +kernel)
  have hb0 : verifyBlock 0x83dea2f05e6f1 bl859_0 0x4350edef0177c4f4e15555763 = true := by decide +kernel
  have hq0 : Nat.Prime 0x4350edef0177c4f4e15555763 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w863 : (OeisA242775.concatThrees 1 863).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3863 (by decide +kernel))

private theorem w877 : (OeisA242775.concatThrees 1 877).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3877 (by decide +kernel))

private theorem w881 : (OeisA242775.concatThrees 1 881).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3881 (by decide +kernel))

private theorem w883 : (OeisA242775.concatThrees 8 883).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 0x7c2d24f7b (by decide +kernel))

private theorem w887 : (OeisA242775.concatThrees 5 887).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 0x1fca27f (by decide +kernel))

private theorem w907 : (OeisA242775.concatThrees 1 907).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3907 (by decide +kernel))

private theorem w911 : (OeisA242775.concatThrees 1 911).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3911 (by decide +kernel))

private theorem w919 : (OeisA242775.concatThrees 1 919).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3919 (by decide +kernel))

private theorem w929 : (OeisA242775.concatThrees 1 929).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3929 (by decide +kernel))

private theorem w937 : (OeisA242775.concatThrees 2 937).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 33937 (by decide +kernel))

private theorem w941 : (OeisA242775.concatThrees 2 941).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 33941 (by decide +kernel))

private theorem w947 : (OeisA242775.concatThrees 1 947).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3947 (by decide +kernel))

private theorem w953 : (OeisA242775.concatThrees 9 953).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 0x4d9c3707c1 (by decide +kernel))

private theorem w967 : (OeisA242775.concatThrees 1 967).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 3967 (by decide +kernel))

private theorem w971 : (OeisA242775.concatThrees 4 971).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 0x32df53 (by decide +kernel))

private theorem w977 : (OeisA242775.concatThrees 4 977).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 0x32df59 (by decide +kernel))

private def bl983_0 : List Link := [L 0x33a35369759b 0x70557c0149 16 0x2035968b69a6461b6e1bdab6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w983 : (OeisA242775.concatThrees 26 983).Prime := by
  have hq1 : Nat.Prime 0xf573f1255ed51d := term_ok6 _ (by decide +kernel)
  have hb0 : verifyBlock 0xf573f1255ed51d bl983_0 0x6bb4afe4cf2607ee355557df = true := by decide +kernel
  have hq0 : Nat.Prime 0x6bb4afe4cf2607ee355557df := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w991 : (OeisA242775.concatThrees 6 991).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 0x13de45e7 (by decide +kernel))

private theorem w997 : (OeisA242775.concatThrees 2 997).Prime :=
  concat_val (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 33997 (by decide +kernel))

private theorem w1009 : (OeisA242775.concatThrees 4 1009).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 0x1fc9741 (by decide +kernel))

private theorem w1013 : (OeisA242775.concatThrees 1 1013).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 31013 (by decide +kernel))

private theorem w1019 : (OeisA242775.concatThrees 1 1019).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok6 31019 (by decide +kernel))

private theorem w1021 : (OeisA242775.concatThrees 9 1021).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x3081a262c4d (by decide +kernel))

private theorem w1031 : (OeisA242775.concatThrees 2 1031).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 331031 (by decide +kernel))

private theorem w1033 : (OeisA242775.concatThrees 1 1033).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31033 (by decide +kernel))

private theorem w1039 : (OeisA242775.concatThrees 1 1039).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31039 (by decide +kernel))

private theorem w1049 : (OeisA242775.concatThrees 4 1049).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x1fc9769 (by decide +kernel))

private theorem w1051 : (OeisA242775.concatThrees 1 1051).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31051 (by decide +kernel))

private theorem w1061 : (OeisA242775.concatThrees 4 1061).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x1fc9775 (by decide +kernel))

private theorem w1063 : (OeisA242775.concatThrees 1 1063).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31063 (by decide +kernel))

private theorem w1069 : (OeisA242775.concatThrees 1 1069).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31069 (by decide +kernel))

private theorem w1087 : (OeisA242775.concatThrees 3 1087).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x32d40f (by decide +kernel))

private theorem w1091 : (OeisA242775.concatThrees 1 1091).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31091 (by decide +kernel))

private theorem w1093 : (OeisA242775.concatThrees 3 1093).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x32d415 (by decide +kernel))

private theorem w1097 : (OeisA242775.concatThrees 4 1097).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x1fc9799 (by decide +kernel))

private def bl1103_0 : List Link := [L 0x84ad5e32686983f3e5f1fd5d3a0544264d0228c448fa72405f5fcb6a9c 0x7e3955f525dc88ec 25 0x11858846debd08a3a7f208439fad451d4b0b43b4eebeac2789c17bbe63365b27111f587957ef4b15ba6674b42c7af2ce0cc89da9cc6288131e8f, L 0xb903c0c1b1b37a4df85707106c5aa1298101469f58f6a503cd 0xfe50669bf 9 0xe112ef6ab774a2a00268743922a225e29446439495e086e7747fa5087c96fb773d05194bb5e26fd35d8296eab5ba5eb16bb, L 0x8411283b19604bfb72a817ce4c20aa4d620c325950cec 0xea015fdde 25 0x1f0c2b890702546e050ce6eeef17eef9c5f5c93389eed0b61c2943afaeddc17d04731f94192a04053a44b6b8be0]
private def bl1103_1 : List Link := [L 0xc232db0d5002f32cf9196b9d8acf53cff4911b5b4 0x7ff0a21904 8 0x1de0b3528c747017fcb74727ab790caeac2d5b4416d14c5edc38ab448c9d56af9f9603ea9d79c89157, L 0xc67796fde934ce723c2dbaa0b14ef69a24a2 0x3edbef9d42e82 24 0x2ee250f6294a96180ddbca7739d5c84daaaa934d996431fde9953c8fd11cc77e15ffcfed, L 0x85da92188ae525c15e197074ed58cb 0x21b7d8d67 8 0x28ab549d24deaee50d63d48cbf674e3fcf535f24c9fa4f8d78d3c77e709]
private def bl1103_2 : List Link := [L 0x43fbae63c1b6e64fa296530699 0x11a25bed3ad53 9 0x38029ac9a606a6c01b6a062a2cf53621e159895d654bc08fb0b, L 0x3e8fa3e4f3ed35178e52 0x3f4781b8166bb4 24 0x255fbf029b4355fdd243c742c7bbeb6d24cf5ab, L 0xb8ab80b3760ea 0xbe6f4c04f62e 16 0x1b88298ccef49c6b183b980c7a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1103 : (OeisA242775.concatThrees 135 1103).Prime := by
  have hq3 : Nat.Prime 0x2fb72e1273b98f := term_ok7 _ (by decide +kernel)
  have hb2 : verifyBlock 0x2fb72e1273b98f bl1103_2 0x9ab81bea3bae479759a5ac05b1d527c5a86c6740dfcb93bdf5d = true := by decide +kernel
  have hq2 : Nat.Prime 0x9ab81bea3bae479759a5ac05b1d527c5a86c6740dfcb93bdf5d := block_sound _ _ _ hq3 hb2
  have hb1 : verifyBlock 0x9ab81bea3bae479759a5ac05b1d527c5a86c6740dfcb93bdf5d bl1103_1 0x2802e41acae984407958a9520a0fe3bb168486964775a14dc4c05afaec50ed3d040c36c90e8a4cdedf = true := by decide +kernel
  have hq1 : Nat.Prime 0x2802e41acae984407958a9520a0fe3bb168486964775a14dc4c05afaec50ed3d040c36c90e8a4cdedf := block_sound _ _ _ hq2 hb1
  have hb0 : verifyBlock 0x2802e41acae984407958a9520a0fe3bb168486964775a14dc4c05afaec50ed3d040c36c90e8a4cdedf bl1103_0 0x11ea11f1618c3c8045ce26e05d1a5ae494da723e67bb23ba92ce3be0901200d0e7d0507a1cd85ee24d5555555555555555555555555555554c9f = true := by decide +kernel
  have hq0 : Nat.Prime 0x11ea11f1618c3c8045ce26e05d1a5ae494da723e67bb23ba92ce3be0901200d0e7d0507a1cd85ee24d5555555555555555555555555555554c9f := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w1109 : (OeisA242775.concatThrees 3 1109).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x32d425 (by decide +kernel))

private theorem w1117 : (OeisA242775.concatThrees 12 1117).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0xbd7a625404cad (by decide +kernel))

private theorem w1123 : (OeisA242775.concatThrees 1 1123).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31123 (by decide +kernel))

private theorem w1129 : (OeisA242775.concatThrees 3 1129).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x32d439 (by decide +kernel))

private theorem w1151 : (OeisA242775.concatThrees 1 1151).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31151 (by decide +kernel))

private theorem w1153 : (OeisA242775.concatThrees 1 1153).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31153 (by decide +kernel))

private theorem w1163 : (OeisA242775.concatThrees 10 1163).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x1e51057e0cdb (by decide +kernel))

private theorem w1171 : (OeisA242775.concatThrees 2 1171).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 331171 (by decide +kernel))

private theorem w1181 : (OeisA242775.concatThrees 1 1181).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 31181 (by decide +kernel))

private theorem w1187 : (OeisA242775.concatThrees 3 1187).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok7 0x32d473 (by decide +kernel))

private theorem w1193 : (OeisA242775.concatThrees 1 1193).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31193 (by decide +kernel))

private theorem w1201 : (OeisA242775.concatThrees 4 1201).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 0x1fc9801 (by decide +kernel))

private theorem w1213 : (OeisA242775.concatThrees 2 1213).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 331213 (by decide +kernel))

private theorem w1217 : (OeisA242775.concatThrees 2 1217).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 331217 (by decide +kernel))

private theorem w1223 : (OeisA242775.concatThrees 1 1223).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31223 (by decide +kernel))

private theorem w1229 : (OeisA242775.concatThrees 10 1229).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 0x1e51057e0d1d (by decide +kernel))

private theorem w1231 : (OeisA242775.concatThrees 1 1231).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31231 (by decide +kernel))

private theorem w1237 : (OeisA242775.concatThrees 1 1237).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31237 (by decide +kernel))

private theorem w1249 : (OeisA242775.concatThrees 1 1249).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31249 (by decide +kernel))

private theorem w1259 : (OeisA242775.concatThrees 1 1259).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31259 (by decide +kernel))

private theorem w1277 : (OeisA242775.concatThrees 1 1277).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31277 (by decide +kernel))

private theorem w1279 : (OeisA242775.concatThrees 4 1279).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 0x1fc984f (by decide +kernel))

private theorem w1283 : (OeisA242775.concatThrees 2 1283).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 331283 (by decide +kernel))

private theorem w1289 : (OeisA242775.concatThrees 7 1289).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 0x7c2d24559 (by decide +kernel))

private def bl1291_0 : List Link := [L 0x6a260eb0598075235fe67a8 0xdf7ef64 16 0xad8264045809c0589f9f1ad55399a5cef1c2af9dde01d, L 0x2badc9abd56f6de86a26 0x1fbea962516af0 16 0x67f8365a44030f2eaf9ae84e3284b8b2f0c9c9, L 0x4acc5f54a313f 0xaa54275b188b 8 0x8d6b4b184e30c3e2fb7ea1628]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1291 : (OeisA242775.concatThrees 51 1291).Prime := by
  have hq1 : Nat.Prime 0x1e328950c72c6b := term_ok8 _ (by decide +kernel)
  have hb0 : verifyBlock 0x1e328950c72c6b bl1291_0 0x22cd373822a5abe65553737b53e04d3cd5555555554d5b = true := by decide +kernel
  have hq0 : Nat.Prime 0x22cd373822a5abe65553737b53e04d3cd5555555554d5b := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w1297 : (OeisA242775.concatThrees 6 1297).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 0xc6ae9961 (by decide +kernel))

private theorem w1301 : (OeisA242775.concatThrees 2 1301).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 331301 (by decide +kernel))

private theorem w1303 : (OeisA242775.concatThrees 4 1303).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 0x1fc9867 (by decide +kernel))

private theorem w1307 : (OeisA242775.concatThrees 1 1307).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31307 (by decide +kernel))

private theorem w1319 : (OeisA242775.concatThrees 1 1319).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31319 (by decide +kernel))

private theorem w1321 : (OeisA242775.concatThrees 1 1321).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31321 (by decide +kernel))

private theorem w1327 : (OeisA242775.concatThrees 1 1327).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 31327 (by decide +kernel))

private theorem w1361 : (OeisA242775.concatThrees 6 1361).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 0xc6ae99a1 (by decide +kernel))

private theorem w1367 : (OeisA242775.concatThrees 2 1367).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok8 331367 (by decide +kernel))

private theorem w1373 : (OeisA242775.concatThrees 7 1373).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x7c2d245ad (by decide +kernel))

private theorem w1381 : (OeisA242775.concatThrees 3 1381).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x32d535 (by decide +kernel))

private theorem w1399 : (OeisA242775.concatThrees 2 1399).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 331399 (by decide +kernel))

private theorem w1409 : (OeisA242775.concatThrees 3 1409).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x32d551 (by decide +kernel))

private theorem w1423 : (OeisA242775.concatThrees 2 1423).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 331423 (by decide +kernel))

private theorem w1427 : (OeisA242775.concatThrees 4 1427).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x1fc98e3 (by decide +kernel))

private theorem w1429 : (OeisA242775.concatThrees 4 1429).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x1fc98e5 (by decide +kernel))

private def bl1433_0 : List Link := [L 0x4bf7d43353 0xda46019 8 0x360dc7e432e8f56cb9c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1433 : (OeisA242775.concatThrees 19 1433).Prime := by
  have hq1 : Nat.Prime 0x84753d05e62f := term_ok9 _ (by decide +kernel)
  have hb0 : verifyBlock 0x84753d05e62f bl1433_0 0x70f00ed4b18fcd54de9 = true := by decide +kernel
  have hq0 : Nat.Prime 0x70f00ed4b18fcd54de9 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w1439 : (OeisA242775.concatThrees 8 1439).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x4d9c36fdef (by decide +kernel))

private theorem w1447 : (OeisA242775.concatThrees 2 1447).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 331447 (by decide +kernel))

private theorem w1451 : (OeisA242775.concatThrees 2 1451).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 331451 (by decide +kernel))

private theorem w1453 : (OeisA242775.concatThrees 3 1453).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x32d57d (by decide +kernel))

private theorem w1459 : (OeisA242775.concatThrees 12 1459).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0xbd7a625404e03 (by decide +kernel))

private theorem w1471 : (OeisA242775.concatThrees 4 1471).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x1fc990f (by decide +kernel))

private theorem w1481 : (OeisA242775.concatThrees 1 1481).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 31481 (by decide +kernel))

private def bl1483_0 : List Link := [L 0x238e5727424 0x5391998 24 0x2a8a6c718b744f336d471]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1483 : (OeisA242775.concatThrees 21 1483).Prime := by
  have hq1 : Nat.Prime 0x8724bc0038a7c5 := term_ok9 _ (by decide +kernel)
  have hb0 : verifyBlock 0x8724bc0038a7c5 bl1483_0 0x2c1dc5cb155c2c3554e1b = true := by decide +kernel
  have hq0 : Nat.Prime 0x2c1dc5cb155c2c3554e1b := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w1487 : (OeisA242775.concatThrees 3 1487).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x32d59f (by decide +kernel))

private theorem w1489 : (OeisA242775.concatThrees 1 1489).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 31489 (by decide +kernel))

private def bl1493_0 : List Link := [L 0x13391edaa494f128aabbde11e8ef840738cd2396cf99706bd92f64b9e699f29ae9c27b4a40da599e27a9c46611058dab6c6c5f25495f8d03b18b96486038 0x1a4212 8 0x138733e6808333fc1fbbe4d73e179e6bfb0151f0b338df8453ff9393bf8e3f57319a98e6117c597c3529e55798cf9f0c8b5fee63b60e42098f8841576132b776ab88724507f22abeb335f22a634c1560865cd37680fef60ba145c61374a3401f0fd8d82ec53f4f3251b3b8091198375492d4b8b2a26277e72ef2b306, L 0x3b1f013952c9592f951ba4d788a1647f4eced38b1e1db5bb0c23faadc92d491201ec4fc1ab21ae2fb6b7a4a94157a3482c23c329cd06343fd87b9e288 0x15ab46da8 17 0xb2784a6fcd670ec1d4b1540ec59e83eafb5511a4074be2ff1bf81820c59c870d3c66d8306fec5e02fb39787ec23c437ec60a55202d2a6b0c0e6a54db1744c60f6bfed704a9695351d33b4e63327e8c56df23beed24bc26eab84c98d905291f3a905388782059c22378e86c5dc6c1dba4b7ae4b4e4305d59208, L 0xc1aa376fd8e9261c6b50f8fd99d4da71d38439d9e46ac4b4fbb42f4bcda6edc4755e0dd7b9de3c13a80daa5b85d71b6dcbf2f66b3bea8b081e426 0x1020b50934 17 0x52e088e109b4006213d2526483fb74f41127fde48149f5a421c81d9dd45d7e6b4a6982795f0f0d5aad3ac6e144f4a27b8482708f86eef0d5ba5b9fc35f73377efd1414e7bce8c436e5f526a407c0d21f46b0a601430e0917cc3b5d66a2b622f71cbf320067638b99614fe57281acabf9a8799a6b45]
private def bl1493_1 : List Link := [L 0xbc4ba04a67b014021a4ac88c4ece69e74f5e41f83d331a5f3b8f95b9901d66f04bddcd4bf8baed4bf156266b0bc479bd118727ed8b4452a 0x42b4f8e0 24 0x7eff4b6e621a3dbd0b9973818506f02459ddfb3c749ebf74f3b9de4bf82083d9eb328c35572f7b68caad7bff291b56e7db9658c970025cc5cb1c8ff655c00611fe1141fc6094cfdf100c86c7a0cd24a686462bb6513b3a190c58d96e3d01b53d29f8f631a7460c889d995b706ee94d3b7, L 0xa26c396e0f614e90b3fbb8617a5b35820ab98d64ec699c4f31bbe381c67f855bb8674f64ca9375df466e2b6e7b1796d7ba3c8388d2c3a 0xc6f6b9414 8 0x9e7800f11a1f9f75d339a33981fc472ef37ca80bb82f0979b2d3642c2437a0b6e777a9d7c84127ff5ef2f1ae1579314e807b1daad47cbc94999bb06aac6ebd3807203ab8e5cb6fbe92b2d17b94d66d793c8d4b0e7094b25f7ed604ce451aed842740ca8b0fc1e7ec5c29bb51f, L 0x12faf89762b31089313203dc6c73bc215165fee7534ffce3aa4bdddd01593d15c726eef8b9233cfc9962e8ba20fbdbf0f6c65b1bc 0x5ca88353492f0 9 0xdd13ee96bd3449130a73e9884a7465c097baa7078fba4a59f4d1087516ecf8b2573f9820ed75346653803fa40e9c5eb169a312191a8135fe396a07ea30a52099a12262e5cddc2490b750b22fdc4666402ef7fcd3f216dc4863bd08d1cbe9135407940ffeebee2af5]
private def bl1493_2 : List Link := [L 0x1582f1410a2bbaa9e4062874a7138b70e0c99d22f7fbee331d4b36f4b2bdd2c2b9dda9300d452cacf07b20e79edc725c5c7 0x14387781f 41 0x3816b6c8556a5b2ace09a8002dde6401d150c13c0734769d7c70f682b915f206fd93923f5781dc5fd4c8a69141635f41a093b4d1359cf17a5fed584be5de6f3f79a8a318e90f02e1f4799eaffa6c4010d49c8a846d7fc9ce92a936864f029b607085, L 0x53a0c8f1e4359189731ec1e3400893fd363c9ca1e552bf82cf0188ddedde62c17d92a0b02a530e75560474218dad5b 0xc8eee5a2f 10 2, L 0x5967e83ed6f8d9c9f9958e00e34d2f97014ad1cbc209145307be36a49c4cdf63659f577f5f2488ee464e9030a2 0xbccd0f1d8fa7626 17 0x6c2eccca0db7876d353d60543957231f152c535492847d05fdb601c4b8afc6edb13bc9854d5d212bde8694072c7945698f00282e63b2db13d8f7843b9baad95fe89bed3caf726cf2905f42354d10a870e466b24eae72f677e76]
private def bl1493_3 : List Link := [L 0x1413ca2f617f5c1a0f48a9cbf61808fdd041a382bc81075205097e7e4d30f7b1c09bfb73124af2405aa 0x30fbe73c 17 0x4c2f77bfad539bc4e999b9830cf9faffb81cd58985ba26581b32da04b40eafbc5770faa4f11b160227df4971c710685bd8ab447a4efb83b0814fd9e3d5d7c267d5bde22a476cd9dacaa23c5364eff9b6a182, L 0x188c0622e57407766381e986ed9cafba42f6c33c5968cfa11447594b84d849ef9d5963092bfe07b 0x268199 33 0x24fabbe3106912b89c39ef36bddd7d6265e3290d767316ad3f7d80282d748700a1865585b8c6d0a9d1bbf55e3bbcc06395297f90abda9eab3e3a2133aa3c8527e5901f6f4e012d80f0b94ebac3cad, L 0x6869eade21b7b1478eb0ce6f4eaa235a43cf26c60520e7dbc3fc2fb8293548935d6671922043 0x6239dfd5157 16 0x35d4cd7f4fe331c6582370056152b40427818537f4b575bbc5a432cee03bd8621b5f04450e8506e622e562f79e57f391b0d992e48e5c4462c7abcaaa41159b7acc4673b1f51860822c16942]
private def bl1493_4 : List Link := [L 0x39d6ebce1f8355ec94fcb5ceeb9b1da955700ead0117b37c390ce7733af5106d113114 0x14075434 9 0x2b72ce541bfd8b64d57342fba792229598490cc5a6c051c9726a3d60315f3e8b573f3230d5aa58b05ebf01253c412516b8d28b0e2f679abce4b23480f017edbdf91e3cd82f97, L 0xa48802b1513f9d1710482ec68df36354f10e8843a60b55a300fe5a38a9542c35894 0xbe61308a18671a 33 0x96c7a73a5f1be751cda6ff53a0f93ad2610a98be5b11c647fbdc4ce841ccadd9ebe7db7581a07c974b72e2bba203e28a0c36e81755c030c628e85d0376d41f42adbf3, L 0xf4016c7c38ec847e3e4e200401811b2d041367057d8d58e95837d7756958 0xd0bf66ce 48 0x2d65d152346fa07205411a2faab9b43f81582f11f3dfaafae59e1842594254d1aa30182ee29ee7ea49822a7e7d6d0ae64852459662f3695722f89fa2]
private def bl1493_5 : List Link := [L 0x11c7de62b76afb66771c1355c23de83d791f2ce8a3e1b659667e23070 0x9ee82e5464 16 0x281e0b07434d364334d774762755f694534ef15159cc044e30d613e576bccb76f405d64cf0aaec30efefba6068cb49620bac5009448dd7e2, L 0x15b809b6cfa228c5faadeb544a974b7887e0eb39e111c469cbe0 0x3bbbcc2c 32 0x7eb1c13f77b22fd87e419ef218483df07ae2a4e9c23294d47796bc699c992088e78037f56efe5a03e798fe99f9d25210513772, L 0x7ebbfc1cd9e3e579938276402ac5e93061eb06bc99af1bd 0x46d7f9fc2f9e2b 16 0x9ea0b2636188aaff068d32ef7fbc2b7d39ee88068b236cb039d5f5741cec8f0971fa67e64727ef404ff483f77f35e6]
private def bl1493_6 : List Link := [L 0x568c97d6f783da225e8fd3ffed1a93190c94b21de 0x99a3780 9 0x481c8e3912ae42403f54417e3414a65319a1b7c6b160437971a74118fd5510b6e58f8e6a1fb36adad, L 0xf42309ac735e58cf598ecf076d2be06eb5b60 0x58f07e84 11 1, L 0x125401ffd96a4d532dc0eb953130dfe3e6 0x42878815d0d2a 9 0x6df768f63e1d3fa3c9f9a1f5ffa82ac298772e4a6d3dd6911fbef3acdc9c776524]
private def bl1493_7 : List Link := [L 0x131a227e71572c31889a66913442 0x5dad37dce2 16 0x1dd0bae64c0b848fa9a3930dd42996125f8b0f972a2d1cf616899c, L 0x39ae6a8f39b8e62a991013 0x4272331d 9 0x1377414f69689326e8a7ce6724fe4b54f92b01f2dc896, L 0x1166deb1e4582423b3d 0x13799607f25 9 0x38f772c874025b4c0fa824334b26df9bc897c]
private def bl1493_8 : List Link := [L 0x2a41f4b1a7dafa 0x19b90ba5d0c 16 0x467fa5172f6b403cef8bb147417, L 0x2236c358 0xf189272 17 0x2c4cc3895bb9fec65]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1493 : (OeisA242775.concatThrees 294 1493).Prime := by
  have hq9 : Nat.Prime 0x32b1915893 := term_ok9 _ (by decide +kernel)
  have hb8 : verifyBlock 0x32b1915893 bl1493_8 0x4ce4eade3c12098247702669555 = true := by decide +kernel
  have hq8 : Nat.Prime 0x4ce4eade3c12098247702669555 := block_sound _ _ _ hq9 hb8
  have hb7 : verifyBlock 0x4ce4eade3c12098247702669555 bl1493_7 0x8e3ad5cec126566adbcecc1f653ec90aaee53e46cd170e1faa5437 = true := by decide +kernel
  have hq7 : Nat.Prime 0x8e3ad5cec126566adbcecc1f653ec90aaee53e46cd170e1faa5437 := block_sound _ _ _ hq8 hb7
  have hb6 : verifyBlock 0x8e3ad5cec126566adbcecc1f653ec90aaee53e46cd170e1faa5437 bl1493_6 0x7b4f6a0df80018488f022fa7b3d8edcbc69e528b1932ceb38c19831d4ce99de55a8f12eb90a7978a1 = true := by decide +kernel
  have hq6 : Nat.Prime 0x7b4f6a0df80018488f022fa7b3d8edcbc69e528b1932ceb38c19831d4ce99de55a8f12eb90a7978a1 := block_sound _ _ _ hq7 hb6
  have hb5 : verifyBlock 0x7b4f6a0df80018488f022fa7b3d8edcbc69e528b1932ceb38c19831d4ce99de55a8f12eb90a7978a1 bl1493_5 0x4f143e701d7df3d2b84c3a44b7e6022c044ce605f224b46ab1fa05fd23cdf0e61c862105c18ccc4443363ebd3f76f91d1c684c64066e9bdb = true := by decide +kernel
  have hq5 : Nat.Prime 0x4f143e701d7df3d2b84c3a44b7e6022c044ce605f224b46ab1fa05fd23cdf0e61c862105c18ccc4443363ebd3f76f91d1c684c64066e9bdb := block_sound _ _ _ hq6 hb5
  have hb4 : verifyBlock 0x4f143e701d7df3d2b84c3a44b7e6022c044ce605f224b46ab1fa05fd23cdf0e61c862105c18ccc4443363ebd3f76f91d1c684c64066e9bdb bl1493_4 0x3c073582bdfdbb0b70d71b2cef898729c84825ef912c5a22e420234803abff2703da80d0ff370a08f2c2fa92bed262f5325b755a966ea8948816edf8a967c388db2c8012b866f = true := by decide +kernel
  have hq4 : Nat.Prime 0x3c073582bdfdbb0b70d71b2cef898729c84825ef912c5a22e420234803abff2703da80d0ff370a08f2c2fa92bed262f5325b755a966ea8948816edf8a967c388db2c8012b866f := block_sound _ _ _ hq5 hb4
  have hb3 : verifyBlock 0x3c073582bdfdbb0b70d71b2cef898729c84825ef912c5a22e420234803abff2703da80d0ff370a08f2c2fa92bed262f5325b755a966ea8948816edf8a967c388db2c8012b866f bl1493_3 0xa9b3bcf754a224d57e7e8e8cb5d626c24376e6cd778c7255a84bca5b1ee9c45d0f7fae513de5c51964c850a15ea5f340b31a6dad9d8fe12d030b214db1b0a16b96ff9be620a352ca7c430f74d527d5fab2f9 = true := by decide +kernel
  have hq3 : Nat.Prime 0xa9b3bcf754a224d57e7e8e8cb5d626c24376e6cd778c7255a84bca5b1ee9c45d0f7fae513de5c51964c850a15ea5f340b31a6dad9d8fe12d030b214db1b0a16b96ff9be620a352ca7c430f74d527d5fab2f9 := block_sound _ _ _ hq4 hb3
  have hb2 : verifyBlock 0xa9b3bcf754a224d57e7e8e8cb5d626c24376e6cd778c7255a84bca5b1ee9c45d0f7fae513de5c51964c850a15ea5f340b31a6dad9d8fe12d030b214db1b0a16b96ff9be620a352ca7c430f74d527d5fab2f9 bl1493_2 0x7c25ac14cae1f950a8f41329e3248e444c53f96c31f525edcb55af945ac37b5536f0add4b5ee3b7dc9775d330d8ba6485778d4f945b8d3226d20e56d7b3d15be28f6c909c72c7d4173c790f9aac2a1dea2d5b45455dddb83287122693d125f05b081 = true := by decide +kernel
  have hq2 : Nat.Prime 0x7c25ac14cae1f950a8f41329e3248e444c53f96c31f525edcb55af945ac37b5536f0add4b5ee3b7dc9775d330d8ba6485778d4f945b8d3226d20e56d7b3d15be28f6c909c72c7d4173c790f9aac2a1dea2d5b45455dddb83287122693d125f05b081 := block_sound _ _ _ hq3 hb2
  have hb1 : verifyBlock 0x7c25ac14cae1f950a8f41329e3248e444c53f96c31f525edcb55af945ac37b5536f0add4b5ee3b7dc9775d330d8ba6485778d4f945b8d3226d20e56d7b3d15be28f6c909c72c7d4173c790f9aac2a1dea2d5b45455dddb83287122693d125f05b081 bl1493_1 0x9199fc637d8f3ba8ae0c3d03a3cc3da701695c434c374709e57592850dfafef33311217165e5a3a9e398f501cebc12a32402f72e85ab9d023a242c4bb7d2a8b1faa4eb8bf0c82821a24d7d8a4f26cac1d426e204af3469064db3dce61f075ba9ff85d11e887d14efcc7aea2fdbe77cb89 = true := by decide +kernel
  have hq1 : Nat.Prime 0x9199fc637d8f3ba8ae0c3d03a3cc3da701695c434c374709e57592850dfafef33311217165e5a3a9e398f501cebc12a32402f72e85ab9d023a242c4bb7d2a8b1faa4eb8bf0c82821a24d7d8a4f26cac1d426e204af3469064db3dce61f075ba9ff85d11e887d14efcc7aea2fdbe77cb89 := block_sound _ _ _ hq2 hb1
  have hb0 : verifyBlock 0x9199fc637d8f3ba8ae0c3d03a3cc3da701695c434c374709e57592850dfafef33311217165e5a3a9e398f501cebc12a32402f72e85ab9d023a242c4bb7d2a8b1faa4eb8bf0c82821a24d7d8a4f26cac1d426e204af3469064db3dce61f075ba9ff85d11e887d14efcc7aea2fdbe77cb89 bl1493_0 0x1463303d710832e61118a4f2c347656a2aea0b8601af06f071df73f96e5b2d68ebc4e6dc5d514f2666e61271880ae8654ad1bcc8e1024518a42fa2cd7e8bbcfc8f1b710c506d0f0d2c10cf88b05e77b089b293a86218a155555555555555555555555555555555555555555555555555555555555555555555554e25 = true := by decide +kernel
  have hq0 : Nat.Prime 0x1463303d710832e61118a4f2c347656a2aea0b8601af06f071df73f96e5b2d68ebc4e6dc5d514f2666e61271880ae8654ad1bcc8e1024518a42fa2cd7e8bbcfc8f1b710c506d0f0d2c10cf88b05e77b089b293a86218a155555555555555555555555555555555555555555555555555555555555555555555554e25 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by decide +kernel) hq0

private theorem w1499 : (OeisA242775.concatThrees 3 1499).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 0x32d5ab (by decide +kernel))

private theorem w1511 : (OeisA242775.concatThrees 1 1511).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 31511 (by decide +kernel))

private theorem w1523 : (OeisA242775.concatThrees 2 1523).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 331523 (by decide +kernel))

private theorem w1531 : (OeisA242775.concatThrees 1 1531).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 31531 (by decide +kernel))

private theorem w1543 : (OeisA242775.concatThrees 1 1543).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok9 31543 (by decide +kernel))

private theorem w1549 : (OeisA242775.concatThrees 2 1549).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 331549 (by decide +kernel))

private theorem w1553 : (OeisA242775.concatThrees 2 1553).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 331553 (by decide +kernel))

private theorem w1559 : (OeisA242775.concatThrees 8 1559).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 0x4d9c36fe67 (by decide +kernel))

private theorem w1567 : (OeisA242775.concatThrees 1 1567).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31567 (by decide +kernel))

private def bl1571_0 : List Link := [L 0x7b6c47a86 0x1c7e8642a 25 0xf01b315c88fbf1309]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1571 : (OeisA242775.concatThrees 17 1571).Prime := by
  have hq1 : Nat.Prime 0xa2589cac9 := term_ok10 _ (by decide +kernel)
  have hb0 : verifyBlock 0xa2589cac9 bl1571_0 0x1211ede4974a354e73 = true := by decide +kernel
  have hq0 : Nat.Prime 0x1211ede4974a354e73 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w1579 : (OeisA242775.concatThrees 2 1579).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 331579 (by decide +kernel))

private theorem w1583 : (OeisA242775.concatThrees 1 1583).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31583 (by decide +kernel))

private theorem w1597 : (OeisA242775.concatThrees 12 1597).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 0xbd7a625404e8d (by decide +kernel))

private theorem w1601 : (OeisA242775.concatThrees 1 1601).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31601 (by decide +kernel))

private theorem w1607 : (OeisA242775.concatThrees 1 1607).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31607 (by decide +kernel))

private theorem w1609 : (OeisA242775.concatThrees 2 1609).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 331609 (by decide +kernel))

private theorem w1613 : (OeisA242775.concatThrees 2 1613).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 331613 (by decide +kernel))

private def bl1619_0 : List Link := [L 0x106cbc66f 0x2947a01 8 0xf8e3f41389edf855]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1619 : (OeisA242775.concatThrees 17 1619).Prime := by
  have hq1 : Nat.Prime 0x70101504635 := term_ok10 _ (by decide +kernel)
  have hb0 : verifyBlock 0x70101504635 bl1619_0 0x1211ede4974a354ea3 = true := by decide +kernel
  have hq0 : Nat.Prime 0x1211ede4974a354ea3 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w1621 : (OeisA242775.concatThrees 3 1621).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 0x32d625 (by decide +kernel))

private theorem w1627 : (OeisA242775.concatThrees 1 1627).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31627 (by decide +kernel))

private def bl1637_0 : List Link := [L 0x11f8bcce5a 0x1889b6e7c 8 0x56fc536aa268755f44]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1637 : (OeisA242775.concatThrees 18 1637).Prime := by
  have hq1 : Nat.Prime 0x75d36e6889 := term_ok10 _ (by decide +kernel)
  have hb0 : verifyBlock 0x75d36e6889 bl1637_0 0xb4b34aede8e6154eb5 = true := by decide +kernel
  have hq0 : Nat.Prime 0xb4b34aede8e6154eb5 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w1657 : (OeisA242775.concatThrees 1 1657).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31657 (by decide +kernel))

private theorem w1663 : (OeisA242775.concatThrees 1 1663).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31663 (by decide +kernel))

private theorem w1667 : (OeisA242775.concatThrees 1 1667).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31667 (by decide +kernel))

private theorem w1669 : (OeisA242775.concatThrees 6 1669).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 0xc6ae9ad5 (by decide +kernel))

private theorem w1693 : (OeisA242775.concatThrees 2 1693).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 331693 (by decide +kernel))

private theorem w1697 : (OeisA242775.concatThrees 2 1697).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 331697 (by decide +kernel))

private theorem w1699 : (OeisA242775.concatThrees 1 1699).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 31699 (by decide +kernel))

private theorem w1709 : (OeisA242775.concatThrees 11 1709).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok10 0x12f2a36eccefd (by decide +kernel))

private theorem w1721 : (OeisA242775.concatThrees 1 1721).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 31721 (by decide +kernel))

private theorem w1723 : (OeisA242775.concatThrees 1 1723).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 31723 (by decide +kernel))

private theorem w1733 : (OeisA242775.concatThrees 3 1733).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x32d695 (by decide +kernel))

private theorem w1741 : (OeisA242775.concatThrees 1 1741).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 31741 (by decide +kernel))

private theorem w1747 : (OeisA242775.concatThrees 3 1747).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x32d6a3 (by decide +kernel))

private theorem w1753 : (OeisA242775.concatThrees 2 1753).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 331753 (by decide +kernel))

private theorem w1759 : (OeisA242775.concatThrees 5 1759).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x13de3d2f (by decide +kernel))

private theorem w1777 : (OeisA242775.concatThrees 2 1777).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 331777 (by decide +kernel))

private theorem w1783 : (OeisA242775.concatThrees 5 1783).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x13de3d47 (by decide +kernel))

private theorem w1787 : (OeisA242775.concatThrees 12 1787).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0xbd7a625404f4b (by decide +kernel))

private theorem w1789 : (OeisA242775.concatThrees 9 1789).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x3081a262f4d (by decide +kernel))

private theorem w1801 : (OeisA242775.concatThrees 2 1801).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 331801 (by decide +kernel))

private theorem w1811 : (OeisA242775.concatThrees 10 1811).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x1e51057e0f63 (by decide +kernel))

private theorem w1823 : (OeisA242775.concatThrees 12 1823).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0xbd7a625404f6f (by decide +kernel))

private theorem w1831 : (OeisA242775.concatThrees 3 1831).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x32d6f7 (by decide +kernel))

private theorem w1847 : (OeisA242775.concatThrees 1 1847).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 31847 (by decide +kernel))

private theorem w1861 : (OeisA242775.concatThrees 4 1861).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x1fc9a95 (by decide +kernel))

private theorem w1867 : (OeisA242775.concatThrees 4 1867).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x1fc9a9b (by decide +kernel))

private theorem w1871 : (OeisA242775.concatThrees 2 1871).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 331871 (by decide +kernel))

private theorem w1873 : (OeisA242775.concatThrees 1 1873).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 31873 (by decide +kernel))

private theorem w1877 : (OeisA242775.concatThrees 6 1877).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0xc6ae9ba5 (by decide +kernel))

private theorem w1879 : (OeisA242775.concatThrees 5 1879).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0x13de3da7 (by decide +kernel))

private theorem w1889 : (OeisA242775.concatThrees 2 1889).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 331889 (by decide +kernel))

private theorem w1901 : (OeisA242775.concatThrees 12 1901).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok11 0xbd7a625404fbd (by decide +kernel))

private theorem w1907 : (OeisA242775.concatThrees 1 1907).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 31907 (by decide +kernel))

private theorem w1913 : (OeisA242775.concatThrees 5 1913).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x13de3dc9 (by decide +kernel))

private theorem w1931 : (OeisA242775.concatThrees 3 1931).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x32d75b (by decide +kernel))

private theorem w1933 : (OeisA242775.concatThrees 12 1933).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0xbd7a625404fdd (by decide +kernel))

private theorem w1949 : (OeisA242775.concatThrees 5 1949).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x13de3ded (by decide +kernel))

private theorem w1951 : (OeisA242775.concatThrees 5 1951).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x13de3def (by decide +kernel))

private theorem w1973 : (OeisA242775.concatThrees 1 1973).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 31973 (by decide +kernel))

private theorem w1979 : (OeisA242775.concatThrees 4 1979).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x1fc9b0b (by decide +kernel))

private theorem w1987 : (OeisA242775.concatThrees 5 1987).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x13de3e13 (by decide +kernel))

private theorem w1993 : (OeisA242775.concatThrees 5 1993).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x13de3e19 (by decide +kernel))

private theorem w1997 : (OeisA242775.concatThrees 2 1997).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 331997 (by decide +kernel))

private theorem w1999 : (OeisA242775.concatThrees 2 1999).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 331999 (by decide +kernel))

private theorem w2003 : (OeisA242775.concatThrees 1 2003).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 32003 (by decide +kernel))

private theorem w2011 : (OeisA242775.concatThrees 2 2011).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 332011 (by decide +kernel))

private theorem w2017 : (OeisA242775.concatThrees 11 2017).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 0x12f2a36ecd031 (by decide +kernel))

private theorem w2027 : (OeisA242775.concatThrees 1 2027).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 32027 (by decide +kernel))

private theorem w2029 : (OeisA242775.concatThrees 1 2029).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 32029 (by decide +kernel))

private theorem w2039 : (OeisA242775.concatThrees 2 2039).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 332039 (by decide +kernel))

private theorem w2053 : (OeisA242775.concatThrees 2 2053).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 332053 (by decide +kernel))

private theorem w2063 : (OeisA242775.concatThrees 1 2063).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 32063 (by decide +kernel))

private theorem w2069 : (OeisA242775.concatThrees 1 2069).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 32069 (by decide +kernel))

private theorem w2081 : (OeisA242775.concatThrees 2 2081).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 332081 (by decide +kernel))

private theorem w2083 : (OeisA242775.concatThrees 1 2083).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok12 32083 (by decide +kernel))

private def bl2087_0 : List Link := [L 0x247dd14ca2afbf70c52395031be78121cac4073a646d9d83fa367d65a4c59a02a6a7f30 0xc843917018268 9 0x1e734559aec580ec41d34710eb255b7dc7eae731343f28f96711afba98c21aa217f4575d1d08142eae31271dd9cbd23c4fac69206029c0378797628111fd2bab026560a533d8d, L 0x19512f3925e62f3ab01c8587bc8eff831c4ef4f2fc74888d74a96fb32de31fb65 0x426f96b5 17 0xabd5759c28313b10ff9896ef5b20065fb9362e01d7e9450436d955cd214efb44fdab83df8abf1e8566041e2012f883df4ad45f73b917e561103fddcc2ebad5fd, L 0x2a16f45d3a1b4bc8424f13b49cf74b27c948cf6c3eee25a4e2c6369ca5b74 0x2edd48 9 0x11a51c6995ca4f73ae74194bdf883ebb338b6cfdfd2a1ae61fb946e82eb920af619f0d442fb6fde9ebbb9eaa5e8dcecc692b7d8b5792724932a704c07]
private def bl2087_1 : List Link := [L 0x62b7b2023f6b5ee63178eb85ed7c69850d810727b4ef34f1f6adb6f3be 0x43382eb3f5ec 24 0x2a705f11306eb129346c46191df8356ad1c14554d3feba5fbc30b351280d518980004e6a5afc145647806598a763fe080c07c149b74674ae8b2, L 0x1688cf22164f2cbc14d7bef40ae68ba8ecfdf45fb773975a9f68 0xa788da4b913f2c18f7b0 9 0xf9fa8faf6f9f9a03334b5d3a6d1f21ba8ff645a9650f21016e086466c8c13f6cb097ed7eabaa7c3a75b399e2f1177506b8a9ff0, L 0x113359717cc836c50b8afded327ec502cdcf7f3b45e 0x6814c0 8 0x347b31dcc5913ef874dce7a4a462b2c4fdb967b2b120d1a7532f86310710b61f33360bd29c5b579dc3a4]
private def bl2087_2 : List Link := [L 0x1c50abed40b44c6a7a9791ec9ab760ea9fec0c74 0x3d50a698 24 0x9ee3af5d972825eccfff58114a6da16c7536ad74c0d766c2070f25f1508753720f152b4343eaa0, L 0x2ed461a5431f40dfa759102761073fa7eb98 0x326b3817e21aafc 34 1, L 0xd5b3447134bd19a2370b65e6fde3 0x138815b6825 24 0x2f6c23aa227f3afd006575c126daf1f21bfc8292cfa8515070f290ea]
private def bl2087_3 : List Link := [L 0x10c59b9f57813c0ce40a6e9b 0x8300526ed82ed 16 0xc19a9ddbdf79c7213a5cdd0f12515738f4c4de3cc6ec5e, L 0x6f68891043388e566 0x33e6a8a069f7a3c 9 0x188e4871caf1811415a959f184de662874, L 0x2173f2b1e 0x4392aabba 9 0x5e21c9b915a7fa8c3ec]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2087 : (OeisA242775.concatThrees 166 2087).Prime := by
  have hq4 : Nat.Prime 0x20eac0061f7 := term_ok12 _ (by decide +kernel)
  have hb3 : verifyBlock 0x20eac0061f7 bl2087_3 0xe6c30e159272b3ff284e821b4cd9d68ac13f06f9601ad3 = true := by decide +kernel
  have hq3 : Nat.Prime 0xe6c30e159272b3ff284e821b4cd9d68ac13f06f9601ad3 := block_sound _ _ _ hq4 hb3
  have hb2 : verifyBlock 0xe6c30e159272b3ff284e821b4cd9d68ac13f06f9601ad3 bl2087_2 0xd49bdf5437aff32eb04d049dcf1bdca7e2742276d9c7c9bbd7e5634e99573b76801adf15e5a1bb = true := by decide +kernel
  have hq2 : Nat.Prime 0xd49bdf5437aff32eb04d049dcf1bdca7e2742276d9c7c9bbd7e5634e99573b76801adf15e5a1bb := block_sound _ _ _ hq3 hb2
  have hb1 : verifyBlock 0xd49bdf5437aff32eb04d049dcf1bdca7e2742276d9c7c9bbd7e5634e99573b76801adf15e5a1bb bl2087_1 0xeda87ac6a8d2468058c4bbbfdb079189636d84416ff8e07e8443ec2ce04a956866681d86ca5071e32a0238f0762ff4f9dcf83a699bf0f3d1731 = true := by decide +kernel
  have hq1 : Nat.Prime 0xeda87ac6a8d2468058c4bbbfdb079189636d84416ff8e07e8443ec2ce04a956866681d86ca5071e32a0238f0762ff4f9dcf83a699bf0f3d1731 := block_sound _ _ _ hq2 hb1
  have hb0 : verifyBlock 0xeda87ac6a8d2468058c4bbbfdb079189636d84416ff8e07e8443ec2ce04a956866681d86ca5071e32a0238f0762ff4f9dcf83a699bf0f3d1731 bl2087_0 0x8d51b6ca1e0ef94c2c5b125bba60e89b1adcf5c77f834890cec4e6027773f947acdad8903122e68dc0a601cebcd2f09b0a1555555555555555555555555555555555555555077 = true := by decide +kernel
  have hq0 : Nat.Prime 0x8d51b6ca1e0ef94c2c5b125bba60e89b1adcf5c77f834890cec4e6027773f947acdad8903122e68dc0a601cebcd2f09b0a1555555555555555555555555555555555555555077 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w2089 : (OeisA242775.concatThrees 1 2089).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32089 (by decide +kernel))

private theorem w2099 : (OeisA242775.concatThrees 1 2099).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32099 (by decide +kernel))

private theorem w2111 : (OeisA242775.concatThrees 4 2111).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0x1fc9b8f (by decide +kernel))

private theorem w2113 : (OeisA242775.concatThrees 2 2113).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 332113 (by decide +kernel))

private theorem w2129 : (OeisA242775.concatThrees 10 2129).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0x1e51057e10a1 (by decide +kernel))

private theorem w2131 : (OeisA242775.concatThrees 6 2131).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0xc6ae9ca3 (by decide +kernel))

private theorem w2137 : (OeisA242775.concatThrees 3 2137).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0x32d829 (by decide +kernel))

private theorem w2141 : (OeisA242775.concatThrees 1 2141).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32141 (by decide +kernel))

private theorem w2143 : (OeisA242775.concatThrees 1 2143).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32143 (by decide +kernel))

private def bl2153_0 : List Link := [L 0x13264851fa 0x1bc9edf40 40 0x13afdc6e7c83fa4134]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2153 : (OeisA242775.concatThrees 18 2153).Prime := by
  have hq1 : Nat.Prime 0x680acbd6d7 := term_ok13 _ (by decide +kernel)
  have hb0 : verifyBlock 0x680acbd6d7 bl2153_0 0xb4b34aede8e61550b9 = true := by decide +kernel
  have hq0 : Nat.Prime 0xb4b34aede8e61550b9 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w2161 : (OeisA242775.concatThrees 2 2161).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 332161 (by decide +kernel))

private theorem w2179 : (OeisA242775.concatThrees 2 2179).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 332179 (by decide +kernel))

private theorem w2203 : (OeisA242775.concatThrees 1 2203).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32203 (by decide +kernel))

private theorem w2207 : (OeisA242775.concatThrees 2 2207).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 332207 (by decide +kernel))

private theorem w2213 : (OeisA242775.concatThrees 1 2213).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32213 (by decide +kernel))

private theorem w2221 : (OeisA242775.concatThrees 2 2221).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 332221 (by decide +kernel))

private theorem w2237 : (OeisA242775.concatThrees 1 2237).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32237 (by decide +kernel))

private theorem w2239 : (OeisA242775.concatThrees 4 2239).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0x1fc9c0f (by decide +kernel))

private theorem w2243 : (OeisA242775.concatThrees 6 2243).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0xc6ae9d13 (by decide +kernel))

private theorem w2251 : (OeisA242775.concatThrees 1 2251).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 32251 (by decide +kernel))

private theorem w2267 : (OeisA242775.concatThrees 3 2267).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0x32d8ab (by decide +kernel))

private theorem w2269 : (OeisA242775.concatThrees 5 2269).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0x13de3f2d (by decide +kernel))

private theorem w2273 : (OeisA242775.concatThrees 2 2273).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 332273 (by decide +kernel))

private theorem w2281 : (OeisA242775.concatThrees 3 2281).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok13 0x32d8b9 (by decide +kernel))

private theorem w2287 : (OeisA242775.concatThrees 2 2287).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 332287 (by decide +kernel))

private def bl2293_0 : List Link := [L 0x165b0b800b36cfe 0x13e85e5d33b4 17 0x90b0fe92bee88837c3c8db627528, L 0x22d680081 0x4ca981 9 0x1018e4380040354a1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2293 : (OeisA242775.concatThrees 30 2293).Prime := by
  have hq1 : Nat.Prime 0x1b9147ee52b7 := term_ok14 _ (by decide +kernel)
  have hb0 : verifyBlock 0x1b9147ee52b7 bl2293_0 0xa45894e4829567d9da2155555145 = true := by decide +kernel
  have hq0 : Nat.Prime 0xa45894e4829567d9da2155555145 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w2297 : (OeisA242775.concatThrees 1 2297).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32297 (by decide +kernel))

private theorem w2309 : (OeisA242775.concatThrees 1 2309).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32309 (by decide +kernel))

private def bl2311_0 : List Link := [L 0x208b0e4c7 0x42ebeab9 25 0x887ff9526bcf6eac]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2311 : (OeisA242775.concatThrees 16 2311).Prime := by
  have hq1 : Nat.Prime 0x6e9975b97 := term_ok14 _ (by decide +kernel)
  have hb0 : verifyBlock 0x6e9975b97 bl2311_0 0x1ce97ca0f21055157 = true := by decide +kernel
  have hq0 : Nat.Prime 0x1ce97ca0f21055157 := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w2333 : (OeisA242775.concatThrees 6 2333).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0xc6ae9d6d (by decide +kernel))

private theorem w2339 : (OeisA242775.concatThrees 3 2339).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0x32d8f3 (by decide +kernel))

private theorem w2341 : (OeisA242775.concatThrees 1 2341).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32341 (by decide +kernel))

private theorem w2347 : (OeisA242775.concatThrees 5 2347).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0x13de3f7b (by decide +kernel))

private theorem w2351 : (OeisA242775.concatThrees 12 2351).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0xbd7a62540517f (by decide +kernel))

private theorem w2357 : (OeisA242775.concatThrees 12 2357).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0xbd7a625405185 (by decide +kernel))

private theorem w2371 : (OeisA242775.concatThrees 1 2371).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32371 (by decide +kernel))

private theorem w2377 : (OeisA242775.concatThrees 1 2377).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32377 (by decide +kernel))

private theorem w2381 : (OeisA242775.concatThrees 1 2381).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32381 (by decide +kernel))

private theorem w2383 : (OeisA242775.concatThrees 3 2383).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0x32d91f (by decide +kernel))

private theorem w2389 : (OeisA242775.concatThrees 3 2389).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0x32d925 (by decide +kernel))

private theorem w2393 : (OeisA242775.concatThrees 2 2393).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 332393 (by decide +kernel))

private theorem w2399 : (OeisA242775.concatThrees 2 2399).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 332399 (by decide +kernel))

private theorem w2411 : (OeisA242775.concatThrees 1 2411).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32411 (by decide +kernel))

private theorem w2417 : (OeisA242775.concatThrees 2 2417).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 332417 (by decide +kernel))

private theorem w2423 : (OeisA242775.concatThrees 1 2423).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32423 (by decide +kernel))

private theorem w2437 : (OeisA242775.concatThrees 3 2437).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 0x32d955 (by decide +kernel))

private theorem w2441 : (OeisA242775.concatThrees 1 2441).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 32441 (by decide +kernel))

private theorem w2447 : (OeisA242775.concatThrees 2 2447).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok14 332447 (by decide +kernel))

private theorem w2459 : (OeisA242775.concatThrees 4 2459).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 0x1fc9ceb (by decide +kernel))

private theorem w2467 : (OeisA242775.concatThrees 1 2467).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 32467 (by decide +kernel))

private theorem w2473 : (OeisA242775.concatThrees 2 2473).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 332473 (by decide +kernel))

private theorem w2477 : (OeisA242775.concatThrees 2 2477).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 332477 (by decide +kernel))

private theorem w2503 : (OeisA242775.concatThrees 1 2503).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 32503 (by decide +kernel))

private theorem w2521 : (OeisA242775.concatThrees 4 2521).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 0x1fc9d29 (by decide +kernel))

private theorem w2531 : (OeisA242775.concatThrees 1 2531).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 32531 (by decide +kernel))

private theorem w2539 : (OeisA242775.concatThrees 5 2539).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 0x13de403b (by decide +kernel))

private def bl2543_0 : List Link := [L 0x12b8a8f4f 0x1c66ce9f5 8 0x40d7a3ad2bd3405d7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2543 : (OeisA242775.concatThrees 17 2543).Prime := by
  have hq1 : Nat.Prime 0xa2e02eb8d := term_ok15 _ (by decide +kernel)
  have hb0 : verifyBlock 0xa2e02eb8d bl2543_0 0x1211ede4974a35523f = true := by decide +kernel
  have hq0 : Nat.Prime 0x1211ede4974a35523f := block_sound _ _ _ hq1 hb0
  exact concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num) hq0

private theorem w2549 : (OeisA242775.concatThrees 6 2549).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 0xc6ae9e45 (by decide +kernel))

private theorem w2551 : (OeisA242775.concatThrees 3 2551).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 0x32d9c7 (by decide +kernel))

private theorem w2557 : (OeisA242775.concatThrees 9 2557).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 0x3081a26324d (by decide +kernel))

private theorem w2579 : (OeisA242775.concatThrees 1 2579).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 32579 (by decide +kernel))

private theorem w2591 : (OeisA242775.concatThrees 3 2591).Prime :=
  concat_val (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (term_ok15 0x32d9ef (by decide +kernel))

private theorem range0 : ∀ p : ℕ, p.Prime → 7 ≤ p → p < 167 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨1, by norm_num, w7⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w11⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w13⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w17⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w19⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w23⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w29⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w31⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w37⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w41⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w43⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w47⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w53⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w59⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w61⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w67⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w71⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w73⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w79⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w83⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w89⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w97⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w101⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w103⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w107⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w109⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w113⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, by norm_num, w127⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w131⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w137⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w139⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w149⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w151⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨8, by norm_num, w157⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w163⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range1 : ∀ p : ℕ, p.Prime → 167 ≤ p → p < 327 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨1, by norm_num, w167⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, by norm_num, w173⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w179⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w181⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w191⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w193⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w197⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w199⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w211⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w223⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w227⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w229⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w233⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨8, by norm_num, w239⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w241⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w251⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w257⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w263⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w269⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w271⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w277⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w281⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w283⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w293⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w307⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w311⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w313⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w317⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range2 : ∀ p : ℕ, p.Prime → 327 ≤ p → p < 487 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w331⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w337⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w347⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w349⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w353⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w359⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w367⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w373⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w379⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w383⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w389⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w397⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w401⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w409⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w419⟩
  · exact absurd hp (by norm_num)
  · exact ⟨8, by norm_num, w421⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w431⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w433⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w439⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨34, by norm_num, w443⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w449⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w457⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w461⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w463⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w467⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w479⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range3 : ∀ p : ℕ, p.Prime → 487 ≤ p → p < 647 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨2, by norm_num, w487⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w491⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w499⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w503⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w509⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w521⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w523⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w541⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w547⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w557⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w563⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w569⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w571⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w577⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w587⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w593⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w599⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w601⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w607⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w613⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w617⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w619⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w631⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w641⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w643⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range4 : ∀ p : ℕ, p.Prime → 647 ≤ p → p < 807 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨2, by norm_num, w647⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w653⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w659⟩
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w661⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w673⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w677⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w683⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w691⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w701⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w709⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w719⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w727⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w733⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w739⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨14, by norm_num, w743⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w751⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w757⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w761⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w769⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w773⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w787⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w797⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range5 : ∀ p : ℕ, p.Prime → 807 ≤ p → p < 967 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w809⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w811⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w821⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w823⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w827⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w829⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w839⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w853⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w857⟩
  · exact absurd hp (by norm_num)
  · exact ⟨27, by norm_num, w859⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w863⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w877⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w881⟩
  · exact absurd hp (by norm_num)
  · exact ⟨8, by norm_num, w883⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w887⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w907⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w911⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w919⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w929⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w937⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w941⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w947⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨9, by norm_num, w953⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range6 : ∀ p : ℕ, p.Prime → 967 ≤ p → p < 1127 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨1, by norm_num, w967⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w971⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w977⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨26, by norm_num, w983⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w991⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w997⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1009⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1013⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1019⟩
  · exact absurd hp (by norm_num)
  · exact ⟨9, by norm_num, w1021⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1031⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1033⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1039⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1049⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1051⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1061⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1063⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1069⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1087⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1091⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1093⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1097⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨135, by norm_num, w1103⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1109⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w1117⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1123⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range7 : ∀ p : ℕ, p.Prime → 1127 ≤ p → p < 1287 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1129⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1151⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1153⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨10, by norm_num, w1163⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1171⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1181⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1187⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1193⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1201⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1213⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1217⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1223⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨10, by norm_num, w1229⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1231⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1237⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1249⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1259⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1277⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1279⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1283⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range8 : ∀ p : ℕ, p.Prime → 1287 ≤ p → p < 1447 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, by norm_num, w1289⟩
  · exact absurd hp (by norm_num)
  · exact ⟨51, by norm_num, w1291⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w1297⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1301⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1303⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1307⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1319⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1321⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1327⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w1361⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1367⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, by norm_num, w1373⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1381⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1399⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1409⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1423⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1427⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1429⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨19, by norm_num, w1433⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨8, by norm_num, w1439⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range9 : ∀ p : ℕ, p.Prime → 1447 ≤ p → p < 1607 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨2, by norm_num, w1447⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1451⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1453⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w1459⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1471⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1481⟩
  · exact absurd hp (by norm_num)
  · exact ⟨21, by norm_num, w1483⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1487⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1489⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨294, by norm_num, w1493⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1499⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1511⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1523⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1531⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1543⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1549⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1553⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨8, by norm_num, w1559⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1567⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17, by norm_num, w1571⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1579⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1583⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w1597⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1601⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range10 : ∀ p : ℕ, p.Prime → 1607 ≤ p → p < 1767 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨1, by norm_num, w1607⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1609⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1613⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17, by norm_num, w1619⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1621⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1627⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨18, by norm_num, w1637⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1657⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1663⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1667⟩
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w1669⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1693⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1697⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1699⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11, by norm_num, w1709⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1721⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1723⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1733⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1741⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1747⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1753⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1759⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range11 : ∀ p : ℕ, p.Prime → 1767 ≤ p → p < 1927 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1777⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1783⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w1787⟩
  · exact absurd hp (by norm_num)
  · exact ⟨9, by norm_num, w1789⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1801⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨10, by norm_num, w1811⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w1823⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1831⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1847⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1861⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1867⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1871⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1873⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w1877⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1879⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1889⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w1901⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1907⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1913⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range12 : ∀ p : ℕ, p.Prime → 1927 ≤ p → p < 2087 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w1931⟩
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w1933⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1949⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1951⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w1973⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w1979⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1987⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w1993⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1997⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w1999⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2003⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2011⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11, by norm_num, w2017⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2027⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2029⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2039⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2053⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2063⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2069⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2081⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2083⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range13 : ∀ p : ℕ, p.Prime → 2087 ≤ p → p < 2247 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨166, by norm_num, w2087⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2089⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2099⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w2111⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2113⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨10, by norm_num, w2129⟩
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w2131⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2137⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2141⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2143⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨18, by norm_num, w2153⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2161⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2179⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2203⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2207⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2213⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2221⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2237⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w2239⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w2243⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range14 : ∀ p : ℕ, p.Prime → 2247 ≤ p → p < 2407 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2251⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2267⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w2269⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2273⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2281⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2287⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨30, by norm_num, w2293⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2297⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2309⟩
  · exact absurd hp (by norm_num)
  · exact ⟨16, by norm_num, w2311⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w2333⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2339⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2341⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w2347⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w2351⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12, by norm_num, w2357⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2371⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2377⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2381⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2383⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2389⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2393⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2399⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range15 : ∀ p : ℕ, p.Prime → 2407 ≤ p → p < 2567 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2411⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2417⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2423⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2437⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2441⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2447⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w2459⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2467⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2473⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, by norm_num, w2477⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2503⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, w2521⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2531⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, w2539⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17, by norm_num, w2543⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, w2549⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2551⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨9, by norm_num, w2557⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem range16 : ∀ p : ℕ, p.Prime → 2567 ≤ p → p < 2593 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, by norm_num, w2579⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, w2591⟩
  · exact absurd hp (by norm_num)

theorem solved : ∀ p : ℕ, p.Prime → 7 ≤ p → p < 2593 →
    ∃ k : ℕ, 0 < k ∧ (OeisA242775.concatThrees k p).Prime := by
  intro p hp h1 h2
  rcases Nat.lt_or_ge p 167 with h | h
  · exact range0 p hp (by omega) h
  rcases Nat.lt_or_ge p 327 with h | h
  · exact range1 p hp (by omega) h
  rcases Nat.lt_or_ge p 487 with h | h
  · exact range2 p hp (by omega) h
  rcases Nat.lt_or_ge p 647 with h | h
  · exact range3 p hp (by omega) h
  rcases Nat.lt_or_ge p 807 with h | h
  · exact range4 p hp (by omega) h
  rcases Nat.lt_or_ge p 967 with h | h
  · exact range5 p hp (by omega) h
  rcases Nat.lt_or_ge p 1127 with h | h
  · exact range6 p hp (by omega) h
  rcases Nat.lt_or_ge p 1287 with h | h
  · exact range7 p hp (by omega) h
  rcases Nat.lt_or_ge p 1447 with h | h
  · exact range8 p hp (by omega) h
  rcases Nat.lt_or_ge p 1607 with h | h
  · exact range9 p hp (by omega) h
  rcases Nat.lt_or_ge p 1767 with h | h
  · exact range10 p hp (by omega) h
  rcases Nat.lt_or_ge p 1927 with h | h
  · exact range11 p hp (by omega) h
  rcases Nat.lt_or_ge p 2087 with h | h
  · exact range12 p hp (by omega) h
  rcases Nat.lt_or_ge p 2247 with h | h
  · exact range13 p hp (by omega) h
  rcases Nat.lt_or_ge p 2407 with h | h
  · exact range14 p hp (by omega) h
  rcases Nat.lt_or_ge p 2567 with h | h
  · exact range15 p hp (by omega) h
  exact range16 p hp (by omega) h2

end OMA.P_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1.H1 :=
  OMA.P_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1.solved
