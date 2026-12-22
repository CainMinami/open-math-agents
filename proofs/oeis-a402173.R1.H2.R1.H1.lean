import OMAReductions.R_oeis_a402173_R1_H2_R1
import Mathlib

open Filter OMA.S_oeis_a402173

private def count29 (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun p =>
    p % 30 = 29 ∧ p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 3).Prime).card

private lemma mod30_eq_29_of_quadruple {p : ℕ}
    (hp : p.Prime) (hp2 : (p + 2).Prime) (h2p1 : (2 * p + 1).Prime) (h2p3 : (2 * p + 3).Prime)
    (hne5 : p ≠ 5) : p % 30 = 29 := by
  have hp_gt5 : 5 < p := by
    by_contra hle
    have hge2 := hp.two_le
    interval_cases p
    · norm_num at hp2
    · norm_num at h2p3
    · norm_num at hp
    · exact hne5 rfl
  have not_dvd3 : ∀ m : ℕ, 3 < m → m.Prime → m % 3 ≠ 0 := by
    intro m hm hmp h0
    rcases hmp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have not_dvd5 : ∀ m : ℕ, 5 < m → m.Prime → m % 5 ≠ 0 := by
    intro m hm hmp h0
    rcases hmp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have ha3 : p % 3 ≠ 0 := not_dvd3 p (by omega) hp
  have ha5 : p % 5 ≠ 0 := not_dvd5 p hp_gt5 hp
  have hb3 : (p + 2) % 3 ≠ 0 := not_dvd3 (p + 2) (by omega) hp2
  have hb5 : (p + 2) % 5 ≠ 0 := not_dvd5 (p + 2) (by omega) hp2
  have hc3 : (2 * p + 1) % 3 ≠ 0 := not_dvd3 (2 * p + 1) (by omega) h2p1
  have hc5 : (2 * p + 1) % 5 ≠ 0 := not_dvd5 (2 * p + 1) (by omega) h2p1
  have hd3 : (2 * p + 3) % 3 ≠ 0 := not_dvd3 (2 * p + 3) (by omega) h2p3
  have hd5 : (2 * p + 3) % 5 ≠ 0 := not_dvd5 (2 * p + 3) (by omega) h2p3
  set q := p / 30
  set r := p % 30
  have hlt30 : r < 30 := Nat.mod_lt p (by decide)
  have hp_eq : p = 30 * q + r := (Nat.div_add_mod p 30).symm
  rw [hp_eq] at h_odd ha3 ha5 hb3 hb5 hc3 hc5 hd3 hd5
  interval_cases r <;> omega

private lemma count_eq_count29_add_one {n : ℕ} (hn : 1 ≤ n) : count n = count29 n + 1 := by
  have h5_lt : 5 < 10 ^ n := by
    calc
      5 < 10 ^ 1 := by decide
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hset :
      ((Finset.range (10 ^ n)).filter fun p =>
        p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 3).Prime) =
      insert 5
        ((Finset.range (10 ^ n)).filter fun p =>
          p % 30 = 29 ∧ p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 3).Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hp, hp2, h2p1, h2p3⟩
      by_cases h5 : p = 5
      · exact Or.inl h5
      · exact Or.inr ⟨hlt, mod30_eq_29_of_quadruple hp hp2 h2p1 h2p3 h5, hp, hp2, h2p1, h2p3⟩
    · rintro (rfl | ⟨hlt, -, hp, hp2, h2p1, h2p3⟩)
      · exact ⟨h5_lt, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨hlt, hp, hp2, h2p1, h2p3⟩
  have hnotmem :
      5 ∉ ((Finset.range (10 ^ n)).filter fun p =>
        p % 30 = 29 ∧ p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 3).Prime) := by
    simp
  unfold count count29
  rw [hset, Finset.card_insert_of_notMem hnotmem]

theorem OMA.solution : OMA.R_oeis_a402173_R1_H2_R1.H1 := by
  intro h29
  have hdecay : Tendsto (fun n : ℕ => (1 : ℝ) / estimate 1 n) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 / (10 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num)
    have hscaled : Tendsto (fun n : ℕ => Real.log 10 ^ 4 * ((n : ℝ) ^ 4 / (10 : ℝ) ^ n))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hpow
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    unfold estimate
    rw [Real.log_pow]
    have h10 : (10 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h10]
  have hsum : Tendsto
      (fun n : ℕ => ((count29 n : ℝ) / estimate 1 n - partialConstant n) + (1 : ℝ) / estimate 1 n)
      atTop (nhds 0) := by
    have h29' : Tendsto (fun n : ℕ => (count29 n : ℝ) / estimate 1 n - partialConstant n)
        atTop (nhds 0) := h29
    simpa using h29'.add hdecay
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [count_eq_count29_add_one hn, Nat.cast_add, Nat.cast_one, add_div]
  ring
