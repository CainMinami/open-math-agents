import FormalConjectures.Wikipedia.Goormaghtigh
import Mathlib

/-
Reduction Goormaghtigh.goormaghtigh_conjecture.R4 of the Goormaghtigh conjecture (1917).

Unconditionally proved inside `main`:
1. Strict canonical ordering: `2 ≤ x < y`, `3 ≤ n < m`, `repunit x m = repunit y n = N`
   (from strict monotonicity of `repunit` in both base and digit count).
2. Exponential Diophantine identity: `(b - 1) * repunit b d + 1 = b ^ d`.
3. Sharp lower bound: `31 ≤ N` (ruling out `N = 15 = repunit 2 4` and all smaller integers).
4. Common-prime `p`-adic valuation equality: for every prime `p` dividing both `x` and `y`,
   `x.factorization p = y.factorization p` (since `N - 1 = b * repunit b (d - 1)` with
   `Nat.Coprime b (repunit b (d - 1))`, so `(N - 1).factorization p = b.factorization p`).
   In particular, `y` can never be a proper power of `x`.
5. Parity obstructions: `Even N → Odd x ∧ Odd y ∧ Even m ∧ Even n`, and
   `Odd N → (Odd x → Odd m) ∧ (Odd y → Odd n)`.

Zero-overstrengthening split of the canonical system (`2 ≤ x < y`, `3 ≤ n < m`, `31 ≤ N`):
* `H1`: Consecutive-square sandwich regimes `(m = 5 ∧ n = 3) ∨ (m = 7 ∧ n = 3)` (yielding
  `N = 31` uniquely for `(5, 3)` and no solutions for `(7, 3)`).
* `H2`: Base-2 three-digit repunits (`x = 2 ∧ n = 3`), i.e., Nagell's 1948 Ramanujan-Nagell
  theorem `u ^ 2 + 7 = 2 ^ k` (yielding `N = 31` and `N = 8191` uniquely).
* `H3`: Open core (`2 ≤ x < y`, `3 ≤ n < m`, `31 ≤ N`, outside `(5, 3)`, `(7, 3)`, and
  `x = 2 ∧ n = 3`, with the exponential identities, parity obstructions, and common-prime
  valuation equality supplied).
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R4

open Goormaghtigh

/-- Consecutive-square sandwich regimes `(m, n) ∈ {(5, 3), (7, 3)}`: the only Goormaghtigh
number arising from `repunit x 5 = repunit y 3` or `repunit x 7 = repunit y 3` (`2 ≤ x < y`)
is `N = 31` (`x = 2, y = 5`). -/
def H1 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ x → x < y → 3 ≤ n → n < m →
    ((m = 5 ∧ n = 3) ∨ (m = 7 ∧ n = 3)) →
    repunit x m = repunit y n →
    repunit x m = 31 ∨ repunit x m = 8191

/-- Base-2 three-digit repunits (`x = 2 ∧ n = 3`): Ramanujan-Nagell theorem (Nagell 1948),
yielding `N = 31` (`m = 5, y = 5`) and `N = 8191` (`m = 13, y = 90`). -/
def H2 : Prop :=
  ∀ y m : ℕ, 3 ≤ y → 4 ≤ m →
    repunit 2 m = repunit y 3 →
    repunit 2 m = 31 ∨ repunit 2 m = 8191

/-- Open core of the Goormaghtigh conjecture (`2 ≤ x < y`, `3 ≤ n < m`, `31 ≤ N`, outside
`(5, 3)`, `(7, 3)`, and `x = 2 ∧ n = 3`), with exponential identities, parity obstructions,
and common-prime `p`-adic valuation equality. -/
def H3 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ x → x < y → 3 ≤ n → n < m → 31 ≤ repunit x m →
    repunit x m = repunit y n →
    (x - 1) * repunit x m + 1 = x ^ m →
    (y - 1) * repunit y n + 1 = y ^ n →
    (∀ p : ℕ, p.Prime → p ∣ x → p ∣ y → x.factorization p = y.factorization p) →
    (Even (repunit x m) → Odd x ∧ Odd y ∧ Even m ∧ Even n) →
    (Odd (repunit x m) → (Odd x → Odd m) ∧ (Odd y → Odd n)) →
    ¬ (m = 5 ∧ n = 3) → ¬ (m = 7 ∧ n = 3) → ¬ (x = 2 ∧ n = 3) →
    repunit x m = 31 ∨ repunit x m = 8191

lemma repunit_succ (b d : ℕ) : repunit b (d + 1) = repunit b d + b ^ d := by
  simp [repunit, Finset.sum_range_succ]

lemma repunit_succ_mul (b d : ℕ) : repunit b (d + 1) = 1 + b * repunit b d := by
  induction d with
  | zero => simp [repunit]
  | succ d ih =>
    calc repunit b (d + 2) = repunit b (d + 1) + b ^ (d + 1) := repunit_succ b (d + 1)
      _ = (1 + b * repunit b d) + b * b ^ d := by rw [ih, pow_succ']
      _ = 1 + b * (repunit b d + b ^ d) := by ring
      _ = 1 + b * repunit b (d + 1) := by rw [← repunit_succ]

lemma mul_sub_one_repunit (b d : ℕ) (hb : 1 ≤ b) :
    (b - 1) * repunit b d + 1 = b ^ d := by
  induction d with
  | zero => simp [repunit]
  | succ d ih =>
    rw [repunit_succ, mul_add, pow_succ]
    zify [hb] at ih ⊢
    linarith

lemma repunit_strictMono_digits {b : ℕ} (hb : 1 ≤ b) {d1 d2 : ℕ} (h : d1 < d2) :
    repunit b d1 < repunit b d2 := by
  induction d2 with
  | zero => omega
  | succ d2 ih =>
    rw [repunit_succ]
    have hpow : 0 < b ^ d2 := Nat.pow_pos (by omega)
    by_cases heq : d1 = d2
    · subst heq; omega
    · have := ih (by omega); omega

lemma repunit_strictMono_base {b1 b2 d : ℕ} (hd : 2 ≤ d) (hb : b1 < b2) :
    repunit b1 d < repunit b2 d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have h1 : repunit b1 2 = 1 + b1 := by simp [repunit, Finset.sum_range_succ]
      have h2 : repunit b2 2 = 1 + b2 := by simp [repunit, Finset.sum_range_succ]
      rw [show (1 : ℕ) + 1 = 2 from rfl, h1, h2]
      omega
    · have hih := ih (by omega)
      rw [repunit_succ, repunit_succ]
      have hpow : b1 ^ d ≤ b2 ^ d := Nat.pow_le_pow_left hb.le d
      omega

lemma digits_lt_of_base_lt {x y m n : ℕ} (hx : 2 ≤ x) (hxy : x < y) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (heq : repunit x m = repunit y n) : n < m := by
  by_contra hge
  have hmn : m ≤ n := by omega
  have h1 : repunit x m < repunit y m := repunit_strictMono_base (by omega) hxy
  have h2 : repunit y m ≤ repunit y n := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_refl _
    · exact (repunit_strictMono_digits (by omega) hlt).le
  omega

lemma coprime_repunit_sub_one (b d : ℕ) (hd : 1 ≤ d) :
    b.Coprime (repunit b d) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [repunit_succ_mul]
  refine Nat.coprime_of_dvd fun p hp hpb hp1 => ?_
  have hpm : p ∣ b * repunit b d' := dvd_mul_of_dvd_left hpb _
  exact hp.not_dvd_one ((Nat.dvd_add_left hpm).mp hp1)

lemma factorization_eq_of_common_prime {x y m n p : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (heq : repunit x m = repunit y n)
    (hp : p.Prime) (hpx : p ∣ x) (hpy : p ∣ y) :
    x.factorization p = y.factorization p := by
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hxm : repunit x m - 1 = x * repunit x m' := by
    rw [hm', repunit_succ_mul]; omega
  have hyn : repunit y n - 1 = y * repunit y n' := by
    rw [hn', repunit_succ_mul]; omega
  have hxm_ne : repunit x m' ≠ 0 := by
    have : 1 ≤ repunit x m' := by
      have hm1 : 1 ≤ m' := by omega
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m' ≠ 0)
      rw [repunit_succ_mul]; omega
    omega
  have hyn_ne : repunit y n' ≠ 0 := by
    have : 1 ≤ repunit y n' := by
      have hn1 : 1 ≤ n' := by omega
      obtain ⟨n'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n' ≠ 0)
      rw [repunit_succ_mul]; omega
    omega
  have hcopx : x.Coprime (repunit x m') := coprime_repunit_sub_one x m' (by omega)
  have hcopy : y.Coprime (repunit y n') := coprime_repunit_sub_one y n' (by omega)
  have hpx_ndvd : ¬ p ∣ repunit x m' := fun h =>
    hp.not_dvd_one (hcopx.gcd_eq_one ▸ Nat.dvd_gcd hpx h)
  have hpy_ndvd : ¬ p ∣ repunit y n' := fun h =>
    hp.not_dvd_one (hcopy.gcd_eq_one ▸ Nat.dvd_gcd hpy h)
  have hfx : (repunit x m - 1).factorization p = x.factorization p := by
    rw [hxm, Nat.factorization_mul (by omega) hxm_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpx_ndvd, add_zero]
  have hfy : (repunit y n - 1).factorization p = y.factorization p := by
    rw [hyn, Nat.factorization_mul (by omega) hyn_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpy_ndvd, add_zero]
  rw [← hfx, heq, hfy]

lemma repunit_mod_two (b d : ℕ) : repunit b d % 2 = if b % 2 = 0 then (if d = 0 then 0 else 1) else d % 2 := by
  induction d with
  | zero => simp [repunit]
  | succ d ih =>
    rw [repunit_succ, Nat.add_mod, ih]
    by_cases hb : b % 2 = 0
    · simp only [hb, ↓reduceIte, Nat.succ_ne_zero]
      by_cases hd : d = 0
      · subst hd; simp [hb]
      · simp only [hd, ↓reduceIte]
        have hpow : b ^ d % 2 = 0 := by
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
          rw [pow_succ, Nat.mul_mod, hb]; simp
        rw [hpow]
    · have hb1 : b % 2 = 1 := by omega
      simp only [hb, ↓reduceIte]
      have hpow : b ^ d % 2 = 1 := by
        rw [Nat.pow_mod, hb1]; simp
      rw [hpow]
      omega

lemma parity_of_repunit {b d : ℕ} (hd : 1 ≤ d) :
    (Even (repunit b d) ↔ Odd b ∧ Even d) ∧
    (Odd (repunit b d) → Odd b → Odd d) := by
  have hmod := repunit_mod_two b d
  have hd0 : d ≠ 0 := by omega
  rw [if_neg hd0] at hmod
  constructor
  · rw [Nat.even_iff, Nat.odd_iff, Nat.even_iff]
    by_cases hb : b % 2 = 0
    · rw [if_pos hb] at hmod; omega
    · rw [if_neg hb] at hmod; omega
  · intro hodd hb
    rw [Nat.odd_iff] at hodd hb ⊢
    have hb0 : b % 2 ≠ 0 := by omega
    rw [if_neg hb0] at hmod
    omega

lemma lower_bound_31 {x y m n : ℕ} (hx : 2 ≤ x) (hxy : x < y) (hn : 3 ≤ n) (hnm : n < m)
    (heq : repunit x m = repunit y n) : 31 ≤ repunit x m := by
  by_cases hx2 : x = 2
  · subst hx2
    by_cases hm4 : m = 4
    · subst hm4
      have h15 : repunit 2 4 = 15 := by decide
      rw [h15] at heq
      exfalso
      by_cases hy3 : y = 3
      · subst hy3
        have hn3 : n = 3 := by omega
        subst hn3
        have : repunit 3 3 = 13 := by decide
        omega
      · have hy4 : 4 ≤ y := by omega
        have h1 : repunit 4 3 ≤ repunit y 3 := by
          rcases eq_or_lt_of_le hy4 with rfl | hlt
          · exact le_refl _
          · exact (repunit_strictMono_base (by omega) hlt).le
        have h2 : repunit y 3 ≤ repunit y n := by
          rcases eq_or_lt_of_le hn with rfl | hlt
          · exact le_refl _
          · exact (repunit_strictMono_digits (by omega) hlt).le
        have h21 : repunit 4 3 = 21 := by decide
        omega
    · have hm5 : 5 ≤ m := by omega
      have h31 : repunit 2 5 = 31 := by decide
      have hle : repunit 2 5 ≤ repunit 2 m := by
        rcases eq_or_lt_of_le hm5 with rfl | hlt
        · exact le_refl _
        · exact (repunit_strictMono_digits (by omega) hlt).le
      omega
  · have hx3 : 3 ≤ x := by omega
    have hm4 : 4 ≤ m := by omega
    have h1 : repunit 3 4 ≤ repunit x 4 := by
      rcases eq_or_lt_of_le hx3 with rfl | hlt
      · exact le_refl _
      · exact (repunit_strictMono_base (by omega) hlt).le
    have h2 : repunit x 4 ≤ repunit x m := by
      rcases eq_or_lt_of_le hm4 with rfl | hlt
      · exact le_refl _
      · exact (repunit_strictMono_digits (by omega) hlt).le
    have h40 : repunit 3 4 = 40 := by decide
    omega

theorem main : H1 → H2 → H3 → type_of% @Goormaghtigh.goormaghtigh_conjecture := by
  intro h1 h2 h3 N hN
  obtain ⟨b1, b2, d1, d2, hb1, hb2, hne, hd1, hd2, e1, e2⟩ := hN
  have hcanon : ∃ x y m n : ℕ, 2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧
      repunit x m = N ∧ repunit y n = N := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b1, b2, d1, d2, hb1, hlt, hd2, digits_lt_of_base_lt hb1 hlt hd1 hd2 (e1.trans e2.symm), e1, e2⟩
    · exact ⟨b2, b1, d2, d1, hb2, hgt, hd1, digits_lt_of_base_lt hb2 hgt hd2 hd1 (e2.trans e1.symm), e2, e1⟩
  obtain ⟨x, y, m, n, hx, hxy, hn, hnm, ex, ey⟩ := hcanon
  rw [← ex]
  have heq : repunit x m = repunit y n := ex.trans ey.symm
  by_cases h57 : (m = 5 ∧ n = 3) ∨ (m = 7 ∧ n = 3)
  · exact h1 x y m n hx hxy hn hnm h57 heq
  · by_cases h23 : x = 2 ∧ n = 3
    · rcases h23 with ⟨rfl, rfl⟩
      exact h2 y m (by omega) (by omega) heq
    · have h31 : 31 ≤ repunit x m := lower_bound_31 hx hxy hn hnm heq
      have hexp1 : (x - 1) * repunit x m + 1 = x ^ m := mul_sub_one_repunit x m (by omega)
      have hexp2 : (y - 1) * repunit y n + 1 = y ^ n := mul_sub_one_repunit y n (by omega)
      have hfac : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ y → x.factorization p = y.factorization p :=
        fun p hp hpx hpy => factorization_eq_of_common_prime hx (by omega) (by omega) hn heq hp hpx hpy
      have hparx := parity_of_repunit (b := x) (d := m) (by omega)
      have hpary := parity_of_repunit (b := y) (d := n) (by omega)
      have heven : Even (repunit x m) → Odd x ∧ Odd y ∧ Even m ∧ Even n := by
        intro he
        have hx1 := hparx.1.mp he
        have hy1 := hpary.1.mp (heq ▸ he)
        exact ⟨hx1.1, hy1.1, hx1.2, hy1.2⟩
      have hodd : Odd (repunit x m) → (Odd x → Odd m) ∧ (Odd y → Odd n) := by
        intro ho
        exact ⟨hparx.2 ho, hpary.2 (heq ▸ ho)⟩
      have hne5 : ¬ (m = 5 ∧ n = 3) := fun h => h57 (Or.inl h)
      have hne7 : ¬ (m = 7 ∧ n = 3) := fun h => h57 (Or.inr h)
      exact h3 x y m n hx hxy hn hnm h31 heq hexp1 hexp2 hfac heven hodd hne5 hne7 h23

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R4
