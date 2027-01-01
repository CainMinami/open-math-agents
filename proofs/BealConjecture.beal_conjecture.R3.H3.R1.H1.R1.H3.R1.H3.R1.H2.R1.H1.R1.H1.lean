import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-!
Write n = s^r = a + b and p = a*b. The hypotheses give
t^r + 5 p n^2 = n^4 + 5 p^2, i.e. n^4 - t^r = 5 p (n^2 - p).
Because a <= 5 and b < n we have p < 5 n, so 5 p (n^2 - p) < 25 n^3.
On the other hand t < s^4 gives t^r <= (s^4 - 1)^r, so
n^4 - t^r >= (s^4)^r - (s^4 - 1)^r >= r (s^4 - 1)^(r - 1) >= 25 n^3,
the last step from 16 (s^4 - 1) >= 15 s^4, r 15^(r-1) >= 25 8^r (for r >= 7)
and s^(r-4) >= 2^(r-4). Contradiction.
-/

namespace Aux

open scoped BigOperators

theorem binom_lower (b k : ℕ) (hk : 1 ≤ k) : b ^ k + k * b ^ (k - 1) ≤ (b + 1) ^ k := by
  rw [add_pow b 1 k]
  simp only [one_pow, mul_one]
  have hkm : k - 1 + 1 = k := by omega
  have h1 : k - 1 < k + 1 := by omega
  have h2 : k < k + 1 := by omega
  have hsub : ({k - 1, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [Finset.mem_range, h1, h2]
  have hne : (k - 1) ≠ k := by omega
  calc b ^ k + k * b ^ (k - 1)
      = ∑ m ∈ ({k - 1, k} : Finset ℕ), b ^ m * Nat.choose k m := by
        rw [Finset.sum_pair hne]
        have hc : Nat.choose k (k - 1) = k := by
          rw [← hkm]
          exact Nat.choose_succ_self_right (k - 1)
        rw [hc, Nat.choose_self, mul_one, mul_comm]
        omega
    _ ≤ ∑ m ∈ Finset.range (k + 1), b ^ m * Nat.choose k m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i _ _; positivity)

theorem pow_sub_lower (b c k : ℕ) (hb : b < c) (hk : 1 ≤ k) :
    k * b ^ (k - 1) ≤ c ^ k - b ^ k := by
  have h1 : b + 1 ≤ c := hb
  have h2 : (b + 1) ^ k ≤ c ^ k := Nat.pow_le_pow_left h1 k
  have h3 := binom_lower b k hk
  omega

theorem key_pow (r : ℕ) (hr : 7 ≤ r) : 25 * 8 ^ r ≤ r * 15 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
      have hpos : 0 < r := by omega
      have h15 : 15 ^ r = 15 * 15 ^ (r - 1) := by
        calc 15 ^ r = 15 ^ ((r - 1) + 1) := by rw [show r - 1 + 1 = r by omega]
          _ = 15 * 15 ^ (r - 1) := pow_succ' 15 (r - 1)
      have hmul : r * ((r + 1) * 15 ^ r) ≥ r * (25 * 8 ^ (r + 1)) := by
        calc r * ((r + 1) * 15 ^ r)
            = (r + 1) * 15 * (r * 15 ^ (r - 1)) := by rw [h15]; ring
          _ ≥ (r + 1) * 15 * (25 * 8 ^ r) := Nat.mul_le_mul_left _ ih
          _ ≥ (8 * r) * (25 * 8 ^ r) := by
                apply Nat.mul_le_mul_right
                omega
          _ = r * (25 * 8 ^ (r + 1)) := by
                rw [pow_succ']
                ring
      exact Nat.le_of_mul_le_mul_left hmul hpos

theorem deficit_ge (s r : ℕ) (hs : 2 ≤ s) (hr : 7 ≤ r) :
    25 * s ^ (3 * r) ≤ (s ^ 4) ^ r - (s ^ 4 - 1) ^ r := by
  have hs4 : 16 ≤ s ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4
  have hlt : s ^ 4 - 1 < s ^ 4 := by omega
  have h2 := pow_sub_lower (s ^ 4 - 1) (s ^ 4) r hlt (by omega)
  refine le_trans ?_ h2
  have hk := key_pow r hr
  have hmul16 : 15 * s ^ 4 ≤ 16 * (s ^ 4 - 1) := by omega
  have h4 : (15 * s ^ 4) ^ (r - 1) ≤ (16 * (s ^ 4 - 1)) ^ (r - 1) :=
    Nat.pow_le_pow_left hmul16 (r - 1)
  rw [mul_pow, mul_pow] at h4
  have hpow2 : 2 ^ (r - 4) ≤ s ^ (r - 4) := Nat.pow_le_pow_left hs (r - 4)
  have e16 : 16 ^ (r - 1) = 2 ^ (3 * r) * 2 ^ (r - 4) := by
    have h1 : 16 = 2 ^ 4 := by norm_num
    rw [h1, ← pow_mul, ← pow_add]
    congr 1
    omega
  have e8 : 8 ^ r = 2 ^ (3 * r) := by
    have h1 : 8 = 2 ^ 3 := by norm_num
    rw [h1, ← pow_mul]
  have es : (s ^ 4) ^ (r - 1) = s ^ (3 * r) * s ^ (r - 4) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hstep1 : 25 * s ^ (3 * r) * 16 ^ (r - 1) ≤ 25 * 8 ^ r * (s ^ 4) ^ (r - 1) := by
    rw [e16, e8, es]
    have h := Nat.mul_le_mul_left (s ^ (3 * r)) hpow2
    have h' := Nat.mul_le_mul_left (25 * 2 ^ (3 * r)) h
    calc 25 * s ^ (3 * r) * (2 ^ (3 * r) * 2 ^ (r - 4))
        = 25 * 2 ^ (3 * r) * (s ^ (3 * r) * 2 ^ (r - 4)) := by ring
      _ ≤ 25 * 2 ^ (3 * r) * (s ^ (3 * r) * s ^ (r - 4)) := h'
  have hstep2 : 25 * 8 ^ r * (s ^ 4) ^ (r - 1) ≤ r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1) :=
    Nat.mul_le_mul_right _ hk
  have hstep3 : r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1) ≤
      r * (16 ^ (r - 1) * (s ^ 4 - 1) ^ (r - 1)) := by
    have h := Nat.mul_le_mul_left r h4
    calc r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1)
        = r * (15 ^ (r - 1) * (s ^ 4) ^ (r - 1)) := by ring
      _ ≤ r * (16 ^ (r - 1) * (s ^ 4 - 1) ^ (r - 1)) := h
  have hmain : 25 * s ^ (3 * r) * 16 ^ (r - 1) ≤
      r * (s ^ 4 - 1) ^ (r - 1) * 16 ^ (r - 1) := by
    calc 25 * s ^ (3 * r) * 16 ^ (r - 1) ≤ 25 * 8 ^ r * (s ^ 4) ^ (r - 1) := hstep1
      _ ≤ r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1) := hstep2
      _ ≤ r * (16 ^ (r - 1) * (s ^ 4 - 1) ^ (r - 1)) := hstep3
      _ = r * (s ^ 4 - 1) ^ (r - 1) * 16 ^ (r - 1) := by ring
  have hpos16 : 0 < 16 ^ (r - 1) := by positivity
  exact Nat.le_of_mul_le_mul_right hmain hpos16

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro a b r s t h0a ha5 h0b hcop hrp hr7 hndvd hab hs2 ht11 ht10 ht2 hac hbs hbst hq htlt hle
    hpar hmod1 hz hmod8 heq hmod2 hquot
  have htlt4 : t < s ^ 4 := htlt
  have hle4 : (s ^ 4) ^ r ≤ 2 ^ 4 * t ^ r := hle
  set p := a * b with hp
  set n := s ^ r with hn
  have hnab : a + b = n := by rw [hn]; exact hab
  have hb_lt_n : b < n := by omega
  have hp_lt : p < 5 * n := by
    calc p = a * b := hp
      _ ≤ 5 * b := Nat.mul_le_mul_right b ha5
      _ < 5 * n := Nat.mul_lt_mul_of_pos_left hb_lt_n (by norm_num)
  have hn_ge : 128 ≤ n := by
    rw [hn]
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ s ^ 7 := Nat.pow_le_pow_left hs2 7
      _ ≤ s ^ r := Nat.pow_le_pow_right (by omega) hr7
  have hn4 : (s ^ r) ^ 4 = (s ^ 4) ^ r := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have htpow_lt : t ^ r < n ^ 4 := by
    have h1 : t ^ r < (s ^ 4) ^ r := Nat.pow_lt_pow_left htlt4 (by omega)
    have h2 : n ^ 4 = (s ^ 4) ^ r := by rw [hn]; exact hn4
    omega
  have hp_le_n2 : p ≤ n ^ 2 := by
    have h1 : a ≤ n := by omega
    have h2 : b ≤ n := by omega
    calc p = a * b := hp
      _ ≤ n * n := Nat.mul_le_mul h1 h2
      _ = n ^ 2 := by ring
  have hp_pos : 0 < p := by
    rw [hp]
    exact Nat.mul_pos h0a h0b
  have heq_n : t ^ r + 5 * p * n ^ 2 = n ^ 4 + 5 * p ^ 2 := by
    rw [hp, hn]
    exact heq
  have hp2 : 5 * p ^ 2 ≤ 5 * p * n ^ 2 := by
    have h1 : p ^ 2 ≤ p * n ^ 2 := by
      have h2 : p * p ≤ p * n ^ 2 := Nat.mul_le_mul_left p hp_le_n2
      rw [pow_two]
      exact h2
    calc 5 * p ^ 2 ≤ 5 * (p * n ^ 2) := Nat.mul_le_mul_left 5 h1
      _ = 5 * p * n ^ 2 := by ring
  have hdef : n ^ 4 - t ^ r = 5 * p * (n ^ 2 - p) := by
    have h3 : n ^ 4 - t ^ r = 5 * p * n ^ 2 - 5 * p ^ 2 := by omega
    have h5 : 5 * p ^ 2 = 5 * p * p := by ring
    rw [h3, h5, ← Nat.mul_sub_left_distrib (5 * p) (n ^ 2) p]
  have hupper : 5 * p * (n ^ 2 - p) < 25 * n ^ 3 := by
    have h1 : 5 * p < 25 * n := by omega
    have h2 : n ^ 2 - p ≤ n ^ 2 := Nat.sub_le _ _
    have h3 : 0 < n ^ 2 - p := by
      have hlt2 : p < n ^ 2 := by nlinarith
      omega
    calc 5 * p * (n ^ 2 - p) < 25 * n * (n ^ 2 - p) := Nat.mul_lt_mul_of_pos_right h1 h3
      _ ≤ 25 * n * n ^ 2 := Nat.mul_le_mul_left _ h2
      _ = 25 * n ^ 3 := by ring
  have hlower : 25 * n ^ 3 ≤ n ^ 4 - t ^ r := by
    have hD := Aux.deficit_ge s r hs2 hr7
    have e1 : (s ^ 4) ^ r = n ^ 4 := by rw [hn]; exact hn4.symm
    have e2 : s ^ (3 * r) = n ^ 3 := by
      rw [hn, ← pow_mul]
      congr 1
      ring
    rw [e1, e2] at hD
    have htr : t ^ r ≤ (s ^ 4 - 1) ^ r :=
      Nat.pow_le_pow_left (by omega : t ≤ s ^ 4 - 1) r
    calc 25 * n ^ 3 ≤ n ^ 4 - (s ^ 4 - 1) ^ r := hD
      _ ≤ n ^ 4 - t ^ r := by omega
  omega
