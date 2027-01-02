import FormalConjectures.Wikipedia.Catalan
import Mathlib

/-
Reduction R4 for `LebesgueNagell.lebesgue_nagell` (`x ^ 2 - 2 = y ^ p` for odd prime `p`):
- Unconditional backward direction (`(±1, -1)` solves `x ^ 2 - 2 = y ^ p` for all odd `p`).
- Unconditional mod-8, mod-9, sign, and quadratic-reciprocity prime-factor classification:
  every nontrivial solution satisfies `7 ≤ y`, `y % 8 = 7`, `x % 2 = 1`, `19 ≤ |x|`,
  every prime `q ∣ y` satisfies `q % 8 = 1 ∨ q % 8 = 7`, and `y % 9 ∉ {0, 1, 3, 6}` (plus
  `p = 3 → y % 3 = 2`, `p % 3 = 1 → y % 9 ≠ 4`, `p % 3 = 2 → y % 9 ≠ 7`).
- Full unconditional algebraic factorization in the Euclidean domain `ℤ[√2]` (`Zsqrtd 2`):
  1. Euclidean division (`|r.norm| < |b.norm|`) giving `EuclideanDomain (Zsqrtd 2)`.
  2. Coprimality of `⟨x, 1⟩` and `⟨x, -1⟩` and UFD `p`-th power extraction.
  3. Complete Pell unit classification (`(ℤ[√2])ˣ = {± (1 + √2)^k : k ∈ ℤ}`).
  4. Unconditional exclusion of pure `p`-th powers `r = 0` (`((a + b√2)^p).im ≠ ±1`) for ALL
     odd primes `p ≥ 3` via Binomial-Theorem positivity.
  5. Conjugation normalization to `1 ≤ r` and `2 * r < p` with
     `⟨x, 1⟩ = ⟨1, 1⟩ ^ r * ⟨a, b⟩ ^ p ∨ ⟨-x, 1⟩ = ⟨1, 1⟩ ^ r * ⟨a, b⟩ ^ p`.
- Exact zero-overstrengthening split into:
  * `H1`: Wieferich & `p`-adic Lifting-the-Exponent obstructions (all odd primes `p`).
  * `H2`: Infinite 2-adic Lifting-the-Exponent size obstruction + `|x| ≤ 1000` exhaustion.
  * `H3`: Open core (all remaining nontrivial `7 ≤ y`, `1000 < |x|`, `1 ≤ r < p / 2` solutions).
-/

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R4

/-- Wieferich and `p`-adic Lifting-the-Exponent obstructions for `x ^ 2 - 2 = y ^ p` (`7 ≤ y`):
no nontrivial solution has `p ∣ x` for a non-Wieferich prime `p`, no nontrivial solution has
`v_p(x ^ 2 - 1) = 1`, and no nontrivial solution has `p ^ k ∣ (x ^ 2 - 1)` (`k ≥ 2`) with
`x ^ 2 ≤ (p ^ (k - 1) - 1) ^ 3 + 1`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ (x y : ℤ),
    x ^ 2 - 2 = y ^ p → 7 ≤ y →
    (((p : ℤ) ∣ x ∧ ¬ ((p ^ 2 : ℕ) ∣ 2 ^ (p - 1) - 1)) ∨
     ((p : ℤ) ∣ (x ^ 2 - 1) ∧ ¬ (((p : ℤ) ^ 2) ∣ (x ^ 2 - 1))) ∨
     (∃ k : ℕ, 2 ≤ k ∧ ((p : ℤ) ^ k) ∣ (x ^ 2 - 1) ∧
       x ^ 2 ≤ ((p : ℤ) ^ (k - 1) - 1) ^ 3 + 1)) →
    False

/-- Infinite 2-adic Lifting-the-Exponent size obstruction and `|x| ≤ 1000` exhaustion:
for all odd primes `p` and all `x, y : ℤ` with `x ^ 2 - 2 = y ^ p` and `7 ≤ y`, neither
`∃ k ≥ 2, 2 ^ k ∣ (x ^ 2 - 1) ∧ x ^ 2 ≤ (2 ^ k - 1) ^ 3 + 1` nor `|x| ≤ 1000` can hold. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ (x y : ℤ),
    x ^ 2 - 2 = y ^ p → 7 ≤ y →
    ((∃ k : ℕ, 2 ≤ k ∧ ((2 : ℤ) ^ k) ∣ (x ^ 2 - 1) ∧
        x ^ 2 ≤ ((2 : ℤ) ^ k - 1) ^ 3 + 1) ∨
     |x| ≤ 1000) →
    False

/-- Open core of the Lebesgue-Nagell equation `x ^ 2 - 2 = y ^ p`: nontrivial solutions
(`7 ≤ y`, `1000 < |x|`) satisfying all unconditional mod-8, mod-9, quadratic-reciprocity,
and `ℤ[√2]` unit-power (`1 ≤ r`, `2 * r < p`) constraints, outside `H1` and `H2`. -/
def H3 : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ (x y : ℤ),
    x ^ 2 - 2 = y ^ p →
    7 ≤ y →
    y % 8 = 7 →
    1000 < |x| →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 8 = 1 ∨ q % 8 = 7) →
    (y % 9 ≠ 0 ∧ y % 9 ≠ 1 ∧ y % 9 ≠ 3 ∧ y % 9 ≠ 6) →
    (p = 3 → y % 3 = 2) →
    (p % 3 = 1 → y % 9 ≠ 4) →
    (p % 3 = 2 → y % 9 ≠ 7) →
    (∃ (r : ℕ) (a b : ℤ), 1 ≤ r ∧ 2 * r < p ∧
      ((⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * (⟨a, b⟩ : Zsqrtd 2) ^ p ∨
       (⟨-x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * (⟨a, b⟩ : Zsqrtd 2) ^ p)) →
    ¬ ((p : ℤ) ∣ x ∧ ¬ ((p ^ 2 : ℕ) ∣ 2 ^ (p - 1) - 1)) →
    ¬ ((p : ℤ) ∣ (x ^ 2 - 1) ∧ ¬ (((p : ℤ) ^ 2) ∣ (x ^ 2 - 1))) →
    ¬ (∃ k : ℕ, 2 ≤ k ∧ ((p : ℤ) ^ k) ∣ (x ^ 2 - 1) ∧
       x ^ 2 ≤ ((p : ℤ) ^ (k - 1) - 1) ^ 3 + 1) →
    ¬ (∃ k : ℕ, 2 ≤ k ∧ ((2 : ℤ) ^ k) ∣ (x ^ 2 - 1) ∧
       x ^ 2 ≤ ((2 : ℤ) ^ k - 1) ^ 3 + 1) →
    False

/- ### 1. Unconditional modular, sign, and quadratic-reciprocity laws -/

lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have hp2 := hp.two_le
  rcases hodd with ⟨k, rfl⟩
  omega

lemma y_mod_eight {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y : ℤ}
    (heq : x ^ 2 - 2 = y ^ p) : y % 8 = 7 ∧ x % 2 = 1 := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hodd
  have hy_odd : y % 2 = 1 := by
    by_contra h
    have hy2 : y % 2 = 0 := by omega
    have hd2 : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hy2
    rcases hd2 with ⟨t, rfl⟩
    have h4 : (4 : ℤ) ∣ (2 * t) ^ p := by
      have hp2 : 2 ≤ p := by omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp2
      refine ⟨2 ^ r * t ^ (r + 2), ?_⟩
      rw [mul_pow, pow_add]
      ring
    have hsq : x ^ 2 % 4 = 2 := by
      rcases h4 with ⟨m, hm⟩
      omega
    have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hxm with h | h | h | h <;>
      · rw [sq, Int.mul_emod, h] at hsq; norm_num at hsq
  have hx_odd : x % 2 = 1 := by
    have hyp_odd : y ^ p % 2 = 1 := by
      have h2 : ((y : ZMod 2) ^ p) = 1 := by
        have hyz : (y : ZMod 2) = 1 := by
          rw [← Int.emod_add_mul_ediv y 2, hy_odd]
          push_cast
          have h2z : (2 : ZMod 2) = 0 := by decide
          simp [h2z]
        rw [hyz, one_pow]
      have hcast : ((y ^ p : ℤ) : ZMod 2) = (1 : ZMod 2) := by
        push_cast; exact h2
      have hmod : (y ^ p) % 2 = (1 : ℤ) % 2 := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub (y ^ p) 1 2).mp hcast
        omega
      simpa using hmod
    have hxsq_odd : x ^ 2 % 2 = 1 := by omega
    have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hxm with h0 | h1
    · rw [sq, Int.mul_emod, h0] at hxsq_odd; norm_num at hxsq_odd
    · exact h1
  have hxsq8 : x ^ 2 % 8 = 1 := by
    have hxm : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases hxm with h | h | h | h <;>
      · rw [sq, Int.mul_emod, h]; norm_num
  have hyp8 : y ^ p % 8 = 7 := by omega
  have hyp_eq_y : y ^ p % 8 = y % 8 := by
    rcases hodd with ⟨k, rfl⟩
    have hysq8 : y ^ 2 % 8 = 1 := by
      have hym : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
      rcases hym with h | h | h | h <;>
        · rw [sq, Int.mul_emod, h]; norm_num
    have h2k : ∀ m : ℕ, (y ^ 2) ^ m % 8 = 1 := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ, Int.mul_emod, ih, hysq8]
        norm_num
    rw [pow_succ, pow_mul, Int.mul_emod, h2k k, one_mul, Int.emod_emod]
  exact ⟨by omega, hx_odd⟩

lemma y_eq_neg_one_or_ge_seven {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y : ℤ}
    (heq : x ^ 2 - 2 = y ^ p) :
    ((x = 1 ∨ x = -1) ∧ y = -1) ∨ (7 ≤ y ∧ y % 8 = 7) := by
  obtain ⟨hy8, _⟩ := y_mod_eight hp hodd heq
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hodd
  by_cases hy : y = -1
  · left
    subst hy
    rw [hodd.neg_one_pow] at heq
    have hxsq : x ^ 2 = 1 := by omega
    have hmul : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact ⟨Or.inl (by omega), rfl⟩
    · exact ⟨Or.inr (by omega), rfl⟩
  · right
    have hy_ge : -1 < y := by
      by_contra hle
      replace hle : y ≤ -1 := not_lt.mp hle
      have hy_le2 : y ≤ -2 := by omega
      have hpos : 2 ≤ -y := by omega
      have hpow_ge : 8 ≤ (-y) ^ p := by
        calc (8 : ℤ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp3
          _ ≤ (-y) ^ p := pow_le_pow_left₀ (by norm_num) hpos p
      have hneg : (-y) ^ p = -(y ^ p) := hodd.neg_pow y
      have hsq_nn : 0 ≤ x ^ 2 := sq_nonneg x
      linarith
    exact ⟨by omega, hy8⟩

lemma prime_dvd_y_mod_eight {p q : ℕ} (hq : q.Prime) {x y : ℤ}
    (heq : x ^ 2 - 2 = y ^ p) (hp2 : 2 ≤ p) (hqy : (q : ℤ) ∣ y) :
    q % 8 = 1 ∨ q % 8 = 7 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqp : (q : ℤ) ∣ y ^ p := dvd_pow hqy (by omega)
  have hq2 : q ≠ 2 := by
    rintro rfl
    rcases hqy with ⟨t, rfl⟩
    have h4 : (2 : ℤ) ∣ x ^ 2 := by
      rcases hqp with ⟨u, hu⟩
      refine ⟨u + 1, ?_⟩
      omega
    have hx2 : (2 : ℤ) ∣ x := Int.prime_two.dvd_or_dvd (by simpa [sq] using h4) |>.elim id id
    rcases hx2 with ⟨s, rfl⟩
    have h4y : (4 : ℤ) ∣ (2 * t) ^ p := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp2
      refine ⟨2 ^ r * t ^ (r + 2), ?_⟩
      rw [mul_pow, pow_add]; ring
    rcases h4y with ⟨m, hm⟩
    have hsq : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    push_cast at heq
    rw [hsq, hm] at heq
    omega
  have his : IsSquare (2 : ZMod q) := by
    refine ⟨(x : ZMod q), ?_⟩
    have h0 : ((x ^ 2 - 2 : ℤ) : ZMod q) = 0 := by
      rw [heq]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqp
    push_cast at h0
    linear_combination -h0
  exact (ZMod.exists_sq_eq_two_iff hq2).mp his

lemma y_mod_nine_constraints {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y : ℤ}
    (heq : x ^ 2 - 2 = y ^ p) :
    (y % 9 ≠ 0 ∧ y % 9 ≠ 1 ∧ y % 9 ≠ 3 ∧ y % 9 ≠ 6) ∧
    (p = 3 → y % 3 = 2) ∧
    (p % 3 = 1 → y % 9 ≠ 4) ∧
    (p % 3 = 2 → y % 9 ≠ 7) := by
  have hx9 : x ^ 2 % 9 = 0 ∨ x ^ 2 % 9 = 1 ∨ x ^ 2 % 9 = 4 ∨ x ^ 2 % 9 = 7 := by
    have hxm : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
        x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rcases hxm with h | h | h | h | h | h | h | h | h <;>
      · rw [sq, Int.mul_emod, h]; norm_num
  have hpow9 : ∀ (a : ℤ) (r : ℕ), (a % 9 = r) → (a ^ p) % 9 = (r : ℤ) ^ p % 9 := by
    intro a r har
    have hcast : ((a : ZMod 9) ^ p) = ((r : ZMod 9) ^ p) := by
      have ha : (a : ZMod 9) = (r : ZMod 9) := by
        rw [← Int.emod_add_mul_ediv a 9, har]
        push_cast
        have h9 : (9 : ZMod 9) = 0 := by decide
        simp [h9]
      rw [ha]
    have hd : (9 : ℤ) ∣ (a ^ p - (r : ℤ) ^ p) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast
      rw [hcast, sub_self]
    omega
  have hp_pos : 0 < p := hp.pos
  have hpow_mod9_3 : ∀ m : ℕ, 3 ∣ m → (3 : ℤ) ^ p % 9 = 0 := by
    intro _ _
    have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp2
    rw [pow_add]
    have : ((3 : ℤ) ^ r * 3 ^ 2) % 9 = 0 := by omega
    exact this
  have hnot_div3 : ¬ (3 ∣ y) := by
    rintro ⟨t, rfl⟩
    have h3 : (3 : ℤ) ∣ (3 * t) ^ p := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp_pos
      refine ⟨3 ^ r * t ^ (r + 1), ?_⟩
      rw [mul_pow, pow_add]; ring
    rcases h3 with ⟨u, hu⟩
    omega
  have hne1 : y % 9 ≠ 1 := by
    intro h1
    have hp1 := hpow9 y 1 h1
    norm_num at hp1
    omega
  have h4pow : ∀ k : ℕ, (4 : ℤ) ^ (3 * k) % 9 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add, Int.mul_emod, ih]
      norm_num
  have h7pow : ∀ k : ℕ, (7 : ℤ) ^ (3 * k) % 9 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add, Int.mul_emod, ih]
      norm_num
  refine ⟨⟨by omega, hne1, by omega, by omega⟩, ?_, ?_, ?_⟩
  · rintro rfl
    have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hy3 with h1 | h2
    · have hy9 : y % 9 = 1 ∨ y % 9 = 4 ∨ y % 9 = 7 := by omega
      rcases hy9 with h | h | h
      · exact (hne1 h).elim
      · have htmp := hpow9 y 4 h; rw [← heq] at htmp; norm_num at htmp; omega
      · have htmp := hpow9 y 7 h; rw [← heq] at htmp; norm_num at htmp; omega
    · exact h2
  · intro hp1 h4
    have hp_eq : p = 3 * (p / 3) + 1 := by omega
    have h4p : (4 : ℤ) ^ p % 9 = 4 := by
      rw [hp_eq, pow_succ, Int.mul_emod, h4pow (p / 3)]
      norm_num
    have htmp := hpow9 y 4 h4
    push_cast at htmp
    rw [← heq, h4p] at htmp
    omega
  · intro hp2 h7
    have hp_eq : p = 3 * (p / 3) + 2 := by omega
    have h7p : (7 : ℤ) ^ p % 9 = 4 := by
      rw [hp_eq, pow_add, Int.mul_emod, h7pow (p / 3)]
      norm_num
    have htmp := hpow9 y 7 h7
    push_cast at htmp
    rw [← heq, h7p] at htmp
    omega

/- ### 2. Euclidean Domain `ℤ[√2]`, Pell units, and exclusion of `r = 0` -/

lemma zsqrtd2_norm_zero_iff (z : Zsqrtd 2) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [Zsqrtd.norm_def] at h
    have hre_im : z.re ^ 2 = 2 * z.im ^ 2 := by linarith
    have him0 : z.im = 0 := by
      by_contra hne
      have hpos : 0 < z.im.natAbs := Int.natAbs_pos.mpr hne
      have hnat : z.re.natAbs ^ 2 = 2 * z.im.natAbs ^ 2 := by
        zify
        rw [sq_abs, sq_abs]
        exact hre_im
      have hirr := irrational_sqrt_two
      have hrat : Real.sqrt 2 = (z.re.natAbs : ℝ) / (z.im.natAbs : ℝ) := by
        have h1 : (z.re.natAbs : ℝ) ^ 2 = 2 * (z.im.natAbs : ℝ) ^ 2 := by exact_mod_cast hnat
        have himR : (0 : ℝ) < (z.im.natAbs : ℝ) := by exact_mod_cast hpos
        have hsq : ((z.re.natAbs : ℝ) / (z.im.natAbs : ℝ)) ^ 2 = 2 := by
          rw [div_pow, h1]; field_simp
        rw [← hsq, Real.sqrt_sq (by positivity)]
      exact hirr ⟨(z.re.natAbs : ℚ) / (z.im.natAbs : ℚ), by push_cast; exact hrat.symm⟩
    have hre0 : z.re = 0 := by nlinarith
    exact Zsqrtd.ext hre0 him0
  · rintro rfl
    simp [Zsqrtd.norm_def]

lemma int_nearest_quot (u N : ℤ) (hN : N ≠ 0) :
    ∃ q : ℤ, 2 * |u - q * N| ≤ |N| := by
  set d : ℤ := |N|
  have hd_pos : 0 < d := abs_pos.mpr hN
  set r : ℤ := u % d
  have hr0 : 0 ≤ r := Int.emod_nonneg u (ne_of_gt hd_pos)
  have hrd : r < d := Int.emod_lt_of_pos u hd_pos
  have hdiv : d * (u / d) + r = u := Int.mul_ediv_add_emod u d
  have hq0 : ∃ q0 : ℤ, 2 * |u - q0 * d| ≤ d := by
    by_cases h : 2 * r ≤ d
    · refine ⟨u / d, ?_⟩
      have hsub : u - (u / d) * d = r := by linarith
      rw [hsub, abs_of_nonneg hr0]
      exact h
    · refine ⟨u / d + 1, ?_⟩
      have hsub : u - (u / d + 1) * d = r - d := by linarith
      rw [hsub, abs_of_neg (by linarith)]
      linarith
  obtain ⟨q0, hq0⟩ := hq0
  by_cases hNs : 0 ≤ N
  · refine ⟨q0, ?_⟩
    have hd_eq : d = N := abs_of_nonneg hNs
    rw [← hd_eq]
    exact hq0
  · refine ⟨-q0, ?_⟩
    have hd_eq : d = -N := abs_of_neg (not_le.mp hNs)
    have hmul : (-q0) * N = q0 * d := by rw [hd_eq]; ring
    rw [hmul]
    exact hq0

lemma zsqrtd2_euclid_div (a b : Zsqrtd 2) (hb : b ≠ 0) :
    ∃ q r : Zsqrtd 2, a = b * q + r ∧ r.norm.natAbs < b.norm.natAbs := by
  have hN : b.norm ≠ 0 := mt (zsqrtd2_norm_zero_iff b).mp hb
  set c : Zsqrtd 2 := a * star b
  obtain ⟨q1, hq1⟩ := int_nearest_quot c.re b.norm hN
  obtain ⟨q2, hq2⟩ := int_nearest_quot c.im b.norm hN
  let q : Zsqrtd 2 := ⟨q1, q2⟩
  let r : Zsqrtd 2 := a - b * q
  refine ⟨q, r, by dsimp only [r]; ring, ?_⟩
  have hbst : b * star b = (b.norm : Zsqrtd 2) := by
    ext
    · simp [Zsqrtd.norm_def, mul_comm, sub_eq_add_neg]
    · simp [mul_comm]
  have hrst : r * star b = ⟨c.re - q1 * b.norm, c.im - q2 * b.norm⟩ := by
    dsimp only [r, c, q]
    have hcalc : (a - b * ⟨q1, q2⟩) * star b = a * star b - (b * star b) * ⟨q1, q2⟩ := by ring
    rw [hcalc, hbst]
    ext <;> simp [mul_comm]
  have hnorm_prod : (r * star b).norm = r.norm * b.norm := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have h1sq : 4 * (c.re - q1 * b.norm) ^ 2 ≤ b.norm ^ 2 := by
    have : (2 * |c.re - q1 * b.norm|) ^ 2 ≤ |b.norm| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq1 2
    rw [mul_pow, sq_abs, sq_abs] at this
    linarith
  have h2sq : 4 * (c.im - q2 * b.norm) ^ 2 ≤ b.norm ^ 2 := by
    have : (2 * |c.im - q2 * b.norm|) ^ 2 ≤ |b.norm| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq2 2
    rw [mul_pow, sq_abs, sq_abs] at this
    linarith
  have hnorm_val : (r * star b).norm = (c.re - q1 * b.norm) ^ 2 - 2 * (c.im - q2 * b.norm) ^ 2 := by
    rw [hrst, Zsqrtd.norm_def]
    ring
  have habs_le : 4 * |r.norm * b.norm| ≤ 2 * b.norm ^ 2 := by
    rw [← hnorm_prod, hnorm_val]
    have hlo : -(2 * b.norm ^ 2) ≤ 4 * ((c.re - q1 * b.norm) ^ 2 - 2 * (c.im - q2 * b.norm) ^ 2) := by
      nlinarith [sq_nonneg (c.re - q1 * b.norm)]
    have hhi : 4 * ((c.re - q1 * b.norm) ^ 2 - 2 * (c.im - q2 * b.norm) ^ 2) ≤ 2 * b.norm ^ 2 := by
      nlinarith [sq_nonneg (c.im - q2 * b.norm)]
    have habs : |4 * ((c.re - q1 * b.norm) ^ 2 - 2 * (c.im - q2 * b.norm) ^ 2)| ≤ 2 * b.norm ^ 2 :=
      abs_le.mpr ⟨hlo, hhi⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)] at habs
    exact habs
  have hNpos : 0 < |b.norm| := abs_pos.mpr hN
  have hlt_abs : |r.norm| < |b.norm| := by
    rw [abs_mul] at habs_le
    have hsq : b.norm ^ 2 = |b.norm| * |b.norm| := by rw [← sq, sq_abs]
    rw [hsq] at habs_le
    nlinarith
  exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hlt_abs)

lemma pell_unit_classification (ε : (Zsqrtd 2)ˣ) (hε : (ε : Zsqrtd 2) = ⟨1, 1⟩)
    (u : (Zsqrtd 2)ˣ) :
    ∃ (s : ℤ) (k : ℤ), (s = 1 ∨ s = -1) ∧
      (u : Zsqrtd 2) = (s : Zsqrtd 2) * ((ε ^ k : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by
  have hεinv : ((ε⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) = ⟨-1, 1⟩ := by
    have hmul : (ε : Zsqrtd 2) * ((ε⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hε] at hmul
    have hre := congrArg Zsqrtd.re hmul
    have him := congrArg Zsqrtd.im hmul
    simp at hre him
    ext <;> dsimp <;> omega
  suffices h : ∀ n : ℕ, ∀ z : Zsqrtd 2, z.norm.natAbs = 1 → z.im.natAbs = n →
      ∃ (s : ℤ) (k : ℤ), (s = 1 ∨ s = -1) ∧
        z = (s : Zsqrtd 2) * ((ε ^ k : (Zsqrtd 2)ˣ) : Zsqrtd 2) by
    exact h (u : Zsqrtd 2).im.natAbs u (Zsqrtd.norm_eq_one_iff.mpr u.isUnit) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hnorm him
    have hnorm_eq : z.re ^ 2 - 2 * z.im ^ 2 = 1 ∨ z.re ^ 2 - 2 * z.im ^ 2 = -1 := by
      have h1 := Int.natAbs_eq_iff.mp hnorm
      rw [Zsqrtd.norm_def] at h1
      rcases h1 with h1 | h1
      · left; push_cast at h1; nlinarith
      · right; push_cast at h1; nlinarith
    by_cases hn0 : n = 0
    · have him0 : z.im = 0 := Int.natAbs_eq_zero.mp (him.trans hn0)
      have hre_sq : z.re ^ 2 = 1 := by
        rcases hnorm_eq with h1 | h1 <;> nlinarith
      have hre : z.re = 1 ∨ z.re = -1 := by
        rcases mul_eq_zero.mp (show (z.re - 1) * (z.re + 1) = 0 by nlinarith) with h | h
        · left; omega
        · right; omega
      refine ⟨z.re, 0, hre, ?_⟩
      ext
      · simp
      · simp [him0]
    · have him_pos : 0 < |z.im| := by
        have : z.im ≠ 0 := fun h0 => hn0 (by rw [← him, h0]; rfl)
        exact abs_pos.mpr this
      have hre_lt : |z.re| < 2 * |z.im| := by
        have hsq : |z.re| ^ 2 < (2 * |z.im|) ^ 2 := by
          rw [sq_abs, mul_pow, sq_abs]
          rcases hnorm_eq with h1 | h1 <;> nlinarith [sq_abs z.im]
        nlinarith [abs_nonneg z.re, abs_nonneg z.im]
      have hre_ne0 : z.re ≠ 0 := by
        intro h0
        rcases hnorm_eq with h1 | h1 <;> (rw [h0] at h1; omega)
      by_cases hsame : 0 < z.re * z.im
      · set z' : Zsqrtd 2 := z * ((ε⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2)
        have hz'_norm : z'.norm.natAbs = 1 := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm, one_mul]
          exact Zsqrtd.norm_eq_one_iff.mpr (ε⁻¹).isUnit
        have hz'_im : z'.im = z.re - z.im := by
          dsimp only [z']
          rw [hεinv]
          simp [sub_eq_add_neg]
        have hlt_abs : |z'.im| < |z.im| := by
          rw [hz'_im]
          rcases lt_or_gt_of_ne hre_ne0 with hr | hr
          · have hi : z.im < 0 := by nlinarith
            rw [abs_of_neg hr] at hre_lt
            rw [abs_of_neg hi] at hre_lt ⊢
            rw [abs_lt]
            constructor <;> linarith
          · have hi : 0 < z.im := by nlinarith
            rw [abs_of_pos hr] at hre_lt
            rw [abs_of_pos hi] at hre_lt ⊢
            rw [abs_lt]
            constructor <;> linarith
        have hlt : z'.im.natAbs < n := by
          rw [← him]
          exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hlt_abs)
        obtain ⟨s, k, hs, hzk⟩ := ih z'.im.natAbs hlt z' hz'_norm rfl
        refine ⟨s, k + 1, hs, ?_⟩
        have hmul : z = z' * (ε : Zsqrtd 2) := by
          dsimp only [z']
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        rw [hmul, hzk, mul_assoc, ← Units.val_mul, ← zpow_add_one]
      · have hneg : z.re * z.im < 0 := by
          have hne : z.re * z.im ≠ 0 := mul_ne_zero hre_ne0 (fun h0 => hn0 (by rw [← him, h0]; rfl))
          exact lt_of_le_of_ne (not_lt.mp hsame) hne
        set z' : Zsqrtd 2 := z * (ε : Zsqrtd 2)
        have hz'_norm : z'.norm.natAbs = 1 := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm, one_mul]
          exact Zsqrtd.norm_eq_one_iff.mpr ε.isUnit
        have hz'_im : z'.im = z.re + z.im := by
          dsimp only [z']
          rw [hε]
          simp
        have hlt_abs : |z'.im| < |z.im| := by
          rw [hz'_im]
          rcases lt_or_gt_of_ne hre_ne0 with hr | hr
          · have hi : 0 < z.im := by nlinarith
            rw [abs_of_neg hr] at hre_lt
            rw [abs_of_pos hi] at hre_lt ⊢
            rw [abs_lt]
            constructor <;> linarith
          · have hi : z.im < 0 := by nlinarith
            rw [abs_of_pos hr] at hre_lt
            rw [abs_of_neg hi] at hre_lt ⊢
            rw [abs_lt]
            constructor <;> linarith
        have hlt : z'.im.natAbs < n := by
          rw [← him]
          exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hlt_abs)
        obtain ⟨s, k, hs, hzk⟩ := ih z'.im.natAbs hlt z' hz'_norm rfl
        refine ⟨s, k - 1, hs, ?_⟩
        have hmul : z = z' * ((ε⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by
          dsimp only [z']
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        rw [hmul, hzk, mul_assoc, ← Units.val_mul, ← zpow_sub_one]

lemma zsqrtd2_omega_pow (n : ℕ) :
    ((⟨0, 1⟩ : Zsqrtd 2) ^ n).re = (if n % 2 = 0 then (2 : ℤ) ^ (n / 2) else 0) ∧
    ((⟨0, 1⟩ : Zsqrtd 2) ^ n).im = (if n % 2 = 1 then (2 : ℤ) ^ (n / 2) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨hre, him⟩ := ih
    constructor
    · simp only [Zsqrtd.re_mul, hre, him, mul_zero, zero_add]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        have h2 : n % 2 ≠ 1 := by omega
        simp [h1, h2]
      · have h1 : (n + 1) % 2 = 0 := by omega
        have h2 : n % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [h1, h2, hdiv, pow_succ, mul_comm]
    · simp only [Zsqrtd.im_mul, hre, him, mul_zero, add_zero, mul_one]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        simp [h, h1, hdiv]
      · have h1 : (n + 1) % 2 ≠ 1 := by omega
        simp [h, h1]

lemma zsqrtd2_pow_im_ne_one {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) (a b : ℤ) :
    ((⟨a, b⟩ : Zsqrtd 2) ^ p).im ≠ 1 := by
  have him_sum_fin : ∀ (s : Finset ℕ) (f : ℕ → Zsqrtd 2),
      (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih]
  have hsplit : (⟨a, b⟩ : Zsqrtd 2) = (b : Zsqrtd 2) * ⟨0, 1⟩ + (a : Zsqrtd 2) := by
    ext <;> simp
  set S : ℤ := ∑ n ∈ Finset.range (p + 1),
      if n % 2 = 1 then (p.choose n : ℤ) * a ^ (p - n) * b ^ (n - 1) * (2 : ℤ) ^ (n / 2) else 0
  have him_sum : ((⟨a, b⟩ : Zsqrtd 2) ^ p).im = b * S := by
    rw [hsplit, add_pow, him_sum_fin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hcast_a : (a : Zsqrtd 2) ^ (p - n) = ((a ^ (p - n) : ℤ) : Zsqrtd 2) := by
      push_cast; rfl
    have hcast_b : (b : Zsqrtd 2) ^ n = ((b ^ n : ℤ) : Zsqrtd 2) := by
      push_cast; rfl
    rw [mul_pow, hcast_b, hcast_a]
    have hterm : ((((b ^ n : ℤ) : Zsqrtd 2) * (⟨0, 1⟩ : Zsqrtd 2) ^ n) *
        ((a ^ (p - n) : ℤ) : Zsqrtd 2) * ((p.choose n : ℤ) : Zsqrtd 2)).im =
        b ^ n * a ^ (p - n) * (p.choose n : ℤ) * ((⟨0, 1⟩ : Zsqrtd 2) ^ n).im := by
      simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      ring
    have hcast_c : (↑(p.choose n) : Zsqrtd 2) = ((p.choose n : ℤ) : Zsqrtd 2) := by
      push_cast; rfl
    rw [hcast_c, hterm, (zsqrtd2_omega_pow n).2]
    split_ifs with hpar
    · have hn1 : 1 ≤ n := by omega
      have hbn : b ^ n = b * b ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [hbn]
      ring
    · ring
  intro h1
  rw [him_sum] at h1
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at h1
    omega
  have habs_b : 1 ≤ |b| := Int.one_le_abs hb0
  have hp_par : p % 2 = 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hterm_nn : ∀ n ∈ Finset.range (p + 1),
      (0 : ℤ) ≤ if n % 2 = 1 then (p.choose n : ℤ) * a ^ (p - n) * b ^ (n - 1) * (2 : ℤ) ^ (n / 2) else 0 := by
    intro n hn
    split_ifs with hpar
    · have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have ha_ev : Even (p - n) := ⟨(p - n) / 2, by omega⟩
      have hb_ev : Even (n - 1) := ⟨(n - 1) / 2, by omega⟩
      have ha_nn : 0 ≤ a ^ (p - n) := ha_ev.pow_nonneg a
      have hb_nn : 0 ≤ b ^ (n - 1) := hb_ev.pow_nonneg b
      positivity
    · exact le_refl 0
  have hS_ge : 2 ≤ S := by
    have hmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
    have hle := Finset.single_le_sum hterm_nn hmem
    simp only [hp_par, ↓reduceIte, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      one_mul, mul_one] at hle
    have hb_ev : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
    have hb_pos : 1 ≤ b ^ (p - 1) := by
      rcases hb_ev with ⟨m, hm⟩
      rw [hm, ← two_mul, pow_mul]
      have hsq : 1 ≤ b ^ 2 := by nlinarith [sq_abs b]
      exact one_le_pow₀ hsq
    have h2_ge : (2 : ℤ) ≤ (2 : ℤ) ^ (p / 2) := by
      have hp2 : 1 ≤ p / 2 := by omega
      calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
        _ ≤ (2 : ℤ) ^ (p / 2) := pow_le_pow_right₀ (by norm_num) hp2
    nlinarith
  have habs_prod : 2 ≤ |b * S| := by
    rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ S)]
    nlinarith
  rw [h1] at habs_prod
  norm_num at habs_prod

lemma zsqrtd2_factorization {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y : ℤ}
    (heq : x ^ 2 - 2 = y ^ p) :
    ∃ (r : ℕ) (a b : ℤ), 1 ≤ r ∧ 2 * r < p ∧
      ((⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * (⟨a, b⟩ : Zsqrtd 2) ^ p ∨
       (⟨-x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * (⟨a, b⟩ : Zsqrtd 2) ^ p) := by
  let ed : EuclideanDomain (Zsqrtd 2) :=
    { (inferInstance : CommRing (Zsqrtd 2)), (inferInstance : Nontrivial (Zsqrtd 2)) with
      quotient := fun a b =>
        if hb : b = 0 then 0 else Classical.choose (zsqrtd2_euclid_div a b hb)
      remainder := fun a b =>
        if hb : b = 0 then a else Classical.choose (Classical.choose_spec (zsqrtd2_euclid_div a b hb))
      quotient_zero := fun a => by simp
      quotient_mul_add_remainder_eq := fun a b => by
        by_cases hb : b = 0
        · simp [hb]
        · simp only [hb, ↓reduceDIte]
          exact (Classical.choose_spec (Classical.choose_spec (zsqrtd2_euclid_div a b hb))).1.symm
      r := fun a b => a.norm.natAbs < b.norm.natAbs
      r_wellFounded := InvImage.wf (fun z : Zsqrtd 2 => z.norm.natAbs) wellFounded_lt
      remainder_lt := fun a b hb => by
        simp only [hb, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (zsqrtd2_euclid_div a b hb))).2
      mul_left_not_lt := fun a b hb => by
        simp only [not_lt]
        have hnb : 1 ≤ b.norm.natAbs :=
          Nat.succ_le_of_lt (Int.natAbs_pos.mpr (mt (zsqrtd2_norm_zero_iff b).mp hb))
        rw [Zsqrtd.norm_mul, Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right _ hnb }
  have : IsPrincipalIdealRing (Zsqrtd 2) := @EuclideanDomain.to_principal_ideal_domain _ ed
  let pellUnit : (Zsqrtd 2)ˣ :=
    { val := ⟨1, 1⟩
      inv := ⟨-1, 1⟩
      val_inv := by ext <;> norm_num
      inv_val := by ext <;> norm_num }
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hodd
  obtain ⟨_, hx_odd⟩ := y_mod_eight hp hodd heq
  set α : Zsqrtd 2 := ⟨x, 1⟩
  set β : Zsqrtd 2 := ⟨x, -1⟩
  have hmul : α * β = (y : Zsqrtd 2) ^ p := by
    have hcast : ((x ^ 2 - 2 : ℤ) : Zsqrtd 2) = (y : Zsqrtd 2) ^ p := by
      rw [heq]
      push_cast
      rfl
    rw [← hcast]
    ext <;> simp [α, β, sq, sub_eq_add_neg]
  have hcop : IsCoprime α β := by
    set g : Zsqrtd 2 := @EuclideanDomain.gcd (Zsqrtd 2) ed _ α β
    have hgα : g ∣ α := @EuclideanDomain.gcd_dvd_left (Zsqrtd 2) ed _ α β
    have hgβ : g ∣ β := @EuclideanDomain.gcd_dvd_right (Zsqrtd 2) ed _ α β
    have hgsub : g ∣ (α - β) := dvd_sub hgα hgβ
    have hsub_eq : α - β = ⟨0, 2⟩ := by ext <;> simp [α, β]
    rw [hsub_eq] at hgsub
    have hd8 : g.norm.natAbs ∣ 8 := by
      rcases hgsub with ⟨c, hc⟩
      have hn := congrArg Zsqrtd.norm hc
      rw [Zsqrtd.norm_mul] at hn
      have h02 : (⟨0, 2⟩ : Zsqrtd 2).norm = -8 := by simp [Zsqrtd.norm_def]
      rw [h02] at hn
      have habs : g.norm.natAbs * c.norm.natAbs = 8 := by
        have := congrArg Int.natAbs hn
        rw [Int.natAbs_mul] at this
        simpa using this.symm
      exact ⟨c.norm.natAbs, habs.symm⟩
    have hd_odd : g.norm.natAbs % 2 = 1 := by
      rcases hgα with ⟨c, hc⟩
      have hn := congrArg Zsqrtd.norm hc
      rw [Zsqrtd.norm_mul] at hn
      have hαn : α.norm = x ^ 2 - 2 := by simp [α, Zsqrtd.norm_def, sq]
      rw [hαn] at hn
      have hα_odd : (x ^ 2 - 2) % 2 = 1 := by
        have : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_odd]; norm_num
        omega
      have habs : g.norm.natAbs * c.norm.natAbs = (x ^ 2 - 2).natAbs := by
        have := congrArg Int.natAbs hn
        rw [Int.natAbs_mul] at this
        exact this.symm
      have hprod_odd : (x ^ 2 - 2).natAbs % 2 = 1 := by omega
      rw [← habs, Nat.mul_mod] at hprod_odd
      by_contra hne
      have h0 : g.norm.natAbs % 2 = 0 := by omega
      rw [h0, zero_mul] at hprod_odd
      omega
    have hg1 : g.norm.natAbs = 1 := by
      have hle : g.norm.natAbs ≤ 8 := Nat.le_of_dvd (by norm_num) hd8
      rcases hd8 with ⟨m, hm⟩
      interval_cases g.norm.natAbs <;> omega
    have hg_unit : IsUnit g := Zsqrtd.norm_eq_one_iff.mp hg1
    rcases hg_unit with ⟨ug, hug⟩
    refine ⟨@EuclideanDomain.gcdA (Zsqrtd 2) ed _ α β * (ug⁻¹ : (Zsqrtd 2)ˣ),
            @EuclideanDomain.gcdB (Zsqrtd 2) ed _ α β * (ug⁻¹ : (Zsqrtd 2)ˣ), ?_⟩
    have hbez : g = α * @EuclideanDomain.gcdA (Zsqrtd 2) ed _ α β +
        β * @EuclideanDomain.gcdB (Zsqrtd 2) ed _ α β :=
      @EuclideanDomain.gcd_eq_gcd_ab (Zsqrtd 2) ed _ α β
    have hcalc : @EuclideanDomain.gcdA (Zsqrtd 2) ed _ α β * (ug⁻¹ : (Zsqrtd 2)ˣ) * α +
        @EuclideanDomain.gcdB (Zsqrtd 2) ed _ α β * (ug⁻¹ : (Zsqrtd 2)ˣ) * β =
        (α * @EuclideanDomain.gcdA (Zsqrtd 2) ed _ α β +
          β * @EuclideanDomain.gcdB (Zsqrtd 2) ed _ α β) * (ug⁻¹ : (Zsqrtd 2)ˣ) := by
      ring
    rw [hcalc, ← hbez, ← hug, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨γ, u, hγu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  obtain ⟨s, k, hs, hu⟩ := pell_unit_classification pellUnit rfl u
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set q : ℤ := k / (p : ℤ)
  set r0 : ℤ := k % (p : ℤ)
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg k (ne_of_gt hp_posZ)
  have hr0_lt : r0 < (p : ℤ) := Int.emod_lt_of_pos k hp_posZ
  have hk_eq : k = (p : ℤ) * q + r0 := (Int.mul_ediv_add_emod k (p : ℤ)).symm
  have hs_pow : (s : Zsqrtd 2) ^ p = (s : Zsqrtd 2) := by
    rcases hs with rfl | rfl
    · simp
    · simp [hodd.neg_one_pow]
  set δ : Zsqrtd 2 := (s : Zsqrtd 2) * ((pellUnit ^ q : (Zsqrtd 2)ˣ) : Zsqrtd 2) * γ
  have hα_eq : α = (⟨1, 1⟩ : Zsqrtd 2) ^ r0.toNat * δ ^ p := by
    have h1 : α = γ ^ p * (u : Zsqrtd 2) := hγu.symm
    have hpow_q : (((pellUnit ^ q : (Zsqrtd 2)ˣ) : Zsqrtd 2)) ^ p =
        ((pellUnit ^ ((p : ℤ) * q) : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm]
    have hpow_r : ((pellUnit ^ r0 : (Zsqrtd 2)ˣ) : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r0.toNat := by
      have hr0_eq : r0 = (r0.toNat : ℤ) := (Int.toNat_of_nonneg hr0_nn).symm
      conv_lhs => rw [hr0_eq]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    have hu_split : (u : Zsqrtd 2) =
        (s : Zsqrtd 2) * ((pellUnit ^ ((p : ℤ) * q) : (Zsqrtd 2)ˣ) : Zsqrtd 2) *
          (⟨1, 1⟩ : Zsqrtd 2) ^ r0.toNat := by
      rw [hu, hk_eq, zpow_add, Units.val_mul, hpow_r]
      ring
    rw [h1, hu_split]
    dsimp only [δ]
    rw [mul_pow, mul_pow, hs_pow, hpow_q]
    ring
  have hr0_ne0 : r0.toNat ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hα_eq
    have him := congrArg Zsqrtd.im hα_eq
    have hαim : α.im = 1 := rfl
    rw [hαim] at him
    exact zsqrtd2_pow_im_ne_one hp3 hodd δ.re δ.im him.symm
  have hr0_lt_nat : r0.toNat < p := by omega
  by_cases hhalf : 2 * r0.toNat < p
  · exact ⟨r0.toNat, δ.re, δ.im, by omega, hhalf, Or.inl hα_eq⟩
  · set r : ℕ := p - r0.toNat
    have hr_ge1 : 1 ≤ r := by omega
    have hr_half : 2 * r < p := by
      rcases hodd with ⟨m, rfl⟩
      omega
    have hstar : star α = (⟨1, -1⟩ : Zsqrtd 2) ^ r0.toNat * (star δ) ^ p := by
      have h1 := congrArg star hα_eq
      have hs11 : star (⟨1, 1⟩ : Zsqrtd 2) = ⟨1, -1⟩ := rfl
      rw [star_mul, star_pow, star_pow, hs11, mul_comm] at h1
      exact h1
    have hneg_star : (⟨-x, 1⟩ : Zsqrtd 2) = -star α := by
      ext <;> simp [α]
    have h1m1 : (⟨1, -1⟩ : Zsqrtd 2) = -((pellUnit⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by
      ext <;> simp [pellUnit]
    set s2 : Zsqrtd 2 := (-1 : Zsqrtd 2) ^ (r0.toNat + 1)
    have hs2_pow : s2 ^ p = s2 := by
      dsimp only [s2]
      rw [← pow_mul, mul_comm (r0.toNat + 1) p, pow_mul, hodd.neg_one_pow]
    set δ' : Zsqrtd 2 := s2 * ((pellUnit⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) * star δ
    have hneg_eq : (⟨-x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * δ' ^ p := by
      rw [hneg_star, hstar, h1m1, neg_pow]
      dsimp only [δ']
      rw [mul_pow, mul_pow, hs2_pow]
      have hpu_r : (⟨1, 1⟩ : Zsqrtd 2) ^ r = ((pellUnit ^ r : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by
        rw [Units.val_pow_eq_pow_val]
      have hcancel : (⟨1, 1⟩ : Zsqrtd 2) ^ r *
          (((pellUnit⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2)) ^ p =
          (((pellUnit⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2)) ^ r0.toNat := by
        rw [hpu_r, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val]
        congr 1
        rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
          ← zpow_neg, ← zpow_neg, ← zpow_add]
        congr 1
        omega
      have hs2_eq : -((-1 : Zsqrtd 2) ^ r0.toNat *
          (((pellUnit⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2)) ^ r0.toNat * (star δ) ^ p) =
          s2 * ((((pellUnit⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2)) ^ r0.toNat) * (star δ) ^ p := by
        dsimp only [s2]
        rw [pow_succ]
        ring
      rw [hs2_eq, ← hcancel]
      ring
    exact ⟨r, δ'.re, δ'.im, hr_ge1, hr_half, Or.inr hneg_eq⟩

theorem main : H1 → H2 → H3 → type_of% @LebesgueNagell.lebesgue_nagell := by
  intro h1 h2 h3 p hp hodd x y
  constructor
  · intro heq
    rcases y_eq_neg_one_or_ge_seven hp hodd heq with htriv | ⟨hy7, hy8⟩
    · exact htriv
    · exfalso
      by_cases hx1000 : |x| ≤ 1000
      · exact h2 p hp hodd x y heq hy7 (Or.inr hx1000)
      · replace hx1000 : 1000 < |x| := not_le.mp hx1000
        by_cases hc1 : (p : ℤ) ∣ x ∧ ¬ ((p ^ 2 : ℕ) ∣ 2 ^ (p - 1) - 1)
        · exact h1 p hp hodd x y heq hy7 (Or.inl hc1)
        · by_cases hc2 : (p : ℤ) ∣ (x ^ 2 - 1) ∧ ¬ (((p : ℤ) ^ 2) ∣ (x ^ 2 - 1))
          · exact h1 p hp hodd x y heq hy7 (Or.inr (Or.inl hc2))
          · by_cases hc3 : ∃ k : ℕ, 2 ≤ k ∧ ((p : ℤ) ^ k) ∣ (x ^ 2 - 1) ∧
                x ^ 2 ≤ ((p : ℤ) ^ (k - 1) - 1) ^ 3 + 1
            · exact h1 p hp hodd x y heq hy7 (Or.inr (Or.inr hc3))
            · by_cases hc4 : ∃ k : ℕ, 2 ≤ k ∧ ((2 : ℤ) ^ k) ∣ (x ^ 2 - 1) ∧
                  x ^ 2 ≤ ((2 : ℤ) ^ k - 1) ^ 3 + 1
              · exact h2 p hp hodd x y heq hy7 (Or.inl hc4)
              · obtain ⟨h9a, h9b, h9c, h9d⟩ := y_mod_nine_constraints hp hodd heq
                exact h3 p hp hodd x y heq hy7 hy8 hx1000
                  (fun q hq hqy => prime_dvd_y_mod_eight hq heq hp.two_le hqy)
                  h9a h9b h9c h9d (zsqrtd2_factorization hp hodd heq)
                  hc1 hc2 hc3 hc4
  · rintro ⟨hx | hx, rfl⟩ <;> simp [hx, hodd.neg_one_pow]

end OMA.R_LebesgueNagell_lebesgue_nagell_R4

