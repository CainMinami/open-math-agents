import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mse-3683851.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-3683851.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n k : ℕ, 1200 < n → n ≤ 2400 → 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

-- Credit: @parton69 (factorial coprimality test for primality)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407944
private theorem small_prime {p : ℕ} (h : 2 ≤ p ∧ p < 50 ^ 2 ∧ p.Coprime (Nat.factorial 49)) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hd' hdvd
  have hs : Nat.sqrt p < 50 := Nat.sqrt_lt.mpr h.2.1
  have hd49 : d ∣ Nat.factorial 49 := Nat.dvd_factorial (by omega) (by omega)
  have := Nat.eq_one_of_dvd_coprimes h.2.2 hdvd hd49
  omega

-- 前の上端から34以内にある素数を順に確認し、最後に2400以上に達する。
private def covers : ℕ → List ℕ → Bool
  | m, [] => decide (2400 ≤ m)
  | m, p :: ps =>
    (decide (2 ≤ p ∧ p < 50 ^ 2 ∧ p.Coprime (Nat.factorial 49)) &&
      decide (p ≤ m + 34)) && covers p ps

private theorem covers_spec (ps : List ℕ) :
    ∀ m n : ℕ, covers m ps = true → m < n → n ≤ 2400 →
      ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + 34 := by
  induction ps with
  | nil =>
    intro m n h hmn hn
    simp only [covers, decide_eq_true_eq] at h
    omega
  | cons p ps ih =>
    intro m n h hmn hn
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hnp : n ≤ p
    · obtain ⟨⟨hp, hgap⟩, _⟩ := h
      exact ⟨p, small_prime hp, hnp, by omega⟩
    · exact ih p n h.2 (by omega) hn

private def primes : List ℕ :=
  [1231, 1259, 1291, 1321, 1327, 1361, 1381, 1409,
   1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637,
   1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879,
   1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099,
   2131, 2161, 2179, 2213, 2243, 2273, 2297, 2311,
   2341, 2371, 2399, 2423]

private theorem covered : covers 1200 primes = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi _ hnk
  have hk : 35 ≤ k := by
    by_contra! h
    have : k ^ 2 ≤ 1156 := Nat.pow_le_pow_left (show k ≤ 34 by omega) 2
    omega
  obtain ⟨p, hp, hnp, hbound⟩ := covers_spec primes 1200 n covered hlo hhi
  exact ⟨p, hp, hnp, by omega⟩
