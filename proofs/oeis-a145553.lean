import OMAStatements.S_oeis_a145553

-- A145553. Adapted from #35555 (statement #30591). The two
-- divisibility arguments and the seed count owe much to #35555;
-- the size bound for arbitrary seeds also appears in #35531 (A145552).
-- Here we iterate one prime, prove the sharp threshold for preserving
-- representation counts, and sieve the seed sums modulo 27.
open OMA.S_oeis_a145553

namespace CubePairs

private lemma cubes (x y : ℕ) :
    (x + y) * (x^2 + y^2 - x * y) = x^3 + y^3 ∧ (x + y)^3 ≤ 4 * (x^3 + y^3) := by
  have : x * y ≤ x^2 + y^2 := by nlinarith
  constructor
  · zify [this]; ring
  · zify
    nlinarith [show 0 ≤ ((x:ℤ) + y) * ((x:ℤ) - y)^2 by positivity]

private lemma dvd_both_of_cube_sum {p a b k M : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (small : 4 * M < p^6) (hp3 : p % 3 = 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 3 ≤ k)
    (hsum : a ^ 3 + b ^ 3 = p ^ k * M) :
    p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  let e : ℕ := (2 * p - 1) / 3
  have he : 3 * e = 2 * p - 1 := by omega
  have hpow : ∀ u : ZMod p, u ^ (2 * p - 1) = u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [zero_pow (by omega)]
    · have hsplit : 2 * p - 1 = p + (p - 1) := by omega
      rw [hsplit, pow_add, ZMod.pow_card, ZMod.pow_card_sub_one_eq_one hu, mul_one]
  have hcube_eq : (a : ZMod p) ^ 3 = (- (b : ZMod p)) ^ 3 := by
    have e := congrArg (Nat.cast : ℕ → ZMod p) hsum
    push_cast at e
    rw [ZMod.natCast_self, zero_pow (by omega), zero_mul] at e
    linear_combination e
  have hab_mod : (a : ZMod p) = - (b : ZMod p) := by
    have h1 : ((a : ZMod p) ^ 3) ^ e = ((- (b : ZMod p)) ^ 3) ^ e := congrArg (· ^ e) hcube_eq
    rw [← pow_mul, ← pow_mul, he, hpow, hpow] at h1
    exact h1
  let Q : ℕ := a ^ 2 + b ^ 2 - a * b
  by_contra hnot
  have hp_ndvd_Q : ¬ p ∣ Q := by
    intro hd
    have h := (ZMod.natCast_eq_zero_iff Q p).mpr hd
    unfold Q at h
    rw [Nat.cast_sub (by nlinarith : a*b ≤ a^2+b^2)] at h
    push_cast at h
    rw [hab_mod] at h
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro he
      have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 p).mp he)
      omega
    have e : (3 : ZMod p) * (b : ZMod p)^2 = 0 := by linear_combination h
    have hz := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left h3)
    apply hnot
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, hab_mod, hz, neg_zero]
    exact ⟨rfl,rfl⟩
  have hprod : (a + b) * Q = a ^ 3 + b ^ 3 := (cubes a b).1
  have hpk_dvd_prod : p ^ k ∣ (a + b) * Q := by
    rw [hprod, hsum]
    exact dvd_mul_right _ _
  have hcop : Nat.Coprime (p ^ k) Q := (hp.coprime_iff_not_dvd.mpr hp_ndvd_Q).pow_left k
  have hpk_dvd_sum : p ^ k ∣ a + b := hcop.dvd_of_dvd_mul_right hpk_dvd_prod
  have hle_sum : p ^ k ≤ a + b := Nat.le_of_dvd (by omega) hpk_dvd_sum
  have bound : (p^k)^3 ≤ 4 * (p^k * M) := by
    rw [← hsum]
    exact (Nat.pow_le_pow_left hle_sum 3).trans (cubes a b).2
  have : p^k * (p^k)^2 ≤ p^k * (4 * M) := by linarith
  have t := Nat.le_of_mul_le_mul_left this (pow_pos hp.pos k)
  rw [← pow_mul] at t
  have := Nat.pow_le_pow_right hp.pos (show 6 ≤ k * 2 by omega)
  omega

-- d = x + y is a multiple of 6 dividing the seed. If t = y - x, then
-- 4 * (seed / d) = d² + 3t². A single congruence eliminates all but two d.
set_option maxRecDepth 4000 in
private lemma sieve : ∀ i : Fin 180,
    let d := 1824 + 6 * i.val
    77976^2 % d = 0 → d ≤ 2897 →
    (∃ t : Fin 27, (4 * (77976^2 / d)) % 27 = (d^2 + 3 * t.val^2) % 27) →
    d = 2052 ∨ d = 2736 := by decide

private lemma base_solutions {x y : ℕ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hsum : x ^ 3 + y ^ 3 = 77976 ^ 2) :
    (x = 228 ∧ y = 1824) ∨ (x = 1026 ∧ y = 1710) := by
  let d := x + y
  have prod : d * (x^2 + y^2 - x * y) = 77976^2 := (cubes x y).1.trans hsum
  have pos : 0 < d := by omega
  have lower : 1824 ≤ d := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    have t : d^3 = x^3 + y^3 + 3 * x * y * d := by dsimp [d]; ring
    omega
  have upper : d ≤ 2897 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 2898 ≤ d by omega) 3
    have t : d^3 ≤ 4 * (x^3 + y^3) := (cubes x y).2
    omega
  have six : 6 ∣ d := by
    apply (ZMod.natCast_eq_zero_iff d 6).mp
    have t : ∀ a b : ZMod 6, a^3 + b^3 = 77976^2 → a + b=0 := by decide
    simp only [d, Nat.cast_add]
    apply t
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod 6) hsum
  have eq : 4 * (77976^2 / d) = d^2 + 3 * (y - x)^2 := by
    rw [← prod, Nat.mul_div_cancel_left _ pos]
    have : x * y ≤ x^2 + y^2 := by nlinarith
    dsimp [d]; zify [this, hxy]; ring
  have t := sieve ⟨(d - 1824) / 6, by omega⟩
  dsimp only at t
  rw [show 1824 + 6 * ((d - 1824) / 6) = d by omega] at t
  have hd : d ∣ 77976^2 := ⟨_, prod.symm⟩
  have hs : d = 2052 ∨ d = 2736 := by
    apply t (Nat.mod_eq_zero_of_dvd hd) upper
    refine ⟨⟨(y - x)%27, by omega⟩, ?_⟩
    rw [eq]
    have e : Nat.ModEq 27 (y - x) ((y - x)%27) := by simp [Nat.ModEq]
    exact (Nat.ModEq.refl _).add ((Nat.ModEq.refl _).mul (e.pow 2))
  rcases hs with h|h <;> rw [h] at eq
  · have : y - x = 1596 := by norm_num at eq; nlinarith
    left; omega
  · have : y - x = 684 := by norm_num at eq; nlinarith
    right; omega

private lemma r_base : OMA.S_oeis_a145553.r (77976 ^ 2) = 2 := by
  unfold OMA.S_oeis_a145553.r
  have heq :
      (Finset.Icc 1 (77976 ^ 2) ×ˢ Finset.Icc 1 (77976 ^ 2)).filter
          (fun t => t.1 ≤ t.2 ∧ t.1 ^ 3 + t.2 ^ 3 = 77976 ^ 2) =
        {(228, 1824), (1026, 1710)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hxy, hsum⟩
      exact base_solutions hx1 hxy hsum
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [heq, Finset.card_pair]
  decide

private def pairs (m : ℕ) :=
  (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun t => t.1 ≤ t.2 ∧ t.1^3 + t.2^3 = m)

private lemma mem (x y m : ℕ) : (x, y) ∈ pairs m ↔ 0 < x ∧ x ≤ y ∧ x^3 + y^3 = m := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have := Nat.le_pow (a := y) (by decide : 0 < 3)
  omega

private def scale (p : ℕ) (v : ℕ × ℕ) := (p * v.1, p * v.2)

private lemma inject {p : ℕ} (h : 0 < p) : Function.Injective (scale p) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ e
  simpa [scale, h.ne'] using e

private lemma scaled {p : ℕ} (h : 0 < p) (x y m : ℕ) :
    (p * x, p * y) ∈ pairs (p^3 * m) ↔ (x, y) ∈ pairs m := by
  rw [mem, mem, mul_pow, mul_pow, ← mul_add]
  simp [h, h.ne']

private lemma subset {p : ℕ} (h : 0 < p) (m : ℕ) :
    (pairs m).image (scale p) ⊆ pairs (p^3 * m) := by
  intro v hv
  obtain ⟨⟨x, y⟩, e, rfl⟩ := Finset.mem_image.mp hv
  exact (scaled h x y m).2 e

-- The smallness assumption is on the seed only, regardless of the exponent.
theorem preserve {p m : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) (h3 : p % 3 = 2)
    (small : 4 * m < p^6) (j : ℕ) : r (p^(3 * j) * m) = r m := by
  induction j with
  | zero => simp
  | succ j ih =>
    let u := p^(3 * j) * m
    have poweq : p^(3 * (j + 1)) * m = p^3 * u := by dsimp [u]; rw [mul_add, pow_add]; ring
    have eq : pairs (p^3 * u) = (pairs u).image (scale p) := by
      apply Finset.Subset.antisymm _ (subset hp.pos u)
      rintro ⟨a, b⟩ hv
      obtain ⟨ha, hab, e⟩ := (mem _ _ _).1 hv
      rw [← poweq] at e
      obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := dvd_both_of_cube_sum hp h5 small h3 ha (by omega) (by omega) e
      exact Finset.mem_image.mpr ⟨(x, y), (scaled hp.pos x y u).1 hv, rfl⟩
    rw [poweq, ← ih]
    change (pairs (p^3 * u)).card = (pairs u).card
    rw [eq, Finset.card_image_of_injective _ (inject hp.pos)]

end CubePairs

open CubePairs

theorem OMA.solution : type_of% @OMA.S_oeis_a145553.main := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  refine ⟨77976 * 59^(3 * b), ?_, ?_⟩
  · change r ((77976 * 59^(3 * b))^2) = 2
    rw [mul_pow, ← pow_mul, show 3 * b * 2 = 3 * (2 * b) by omega, mul_comm]
    exact (preserve (by norm_num) (by norm_num) (by norm_num) (by norm_num) _).trans r_base
  · have t := Nat.lt_two_pow_self (n := b)
    have u := Nat.pow_le_pow_left (by decide : 2 ≤ 59) b
    have v := Nat.pow_le_pow_right (by decide : 0 < 59) (show b ≤ 3 * b by omega)
    omega

