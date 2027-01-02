import OMAStatements.S_arxiv_2609_29250_c2
import Mathlib

namespace ES2609

open OMA.S_arxiv_2609_29250_c2

lemma scale (n k : ℕ) (hk : 0 < k) (h : ErdosStraus n) : ErdosStraus (n * k) := by
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := h
  refine ⟨a * k, b * k, c * k, Nat.mul_pos ha hk, Nat.mul_pos hb hk, Nat.mul_pos hc hk, ?_⟩
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have e2 : (4 : ℚ) / ((n * k : ℕ) : ℚ) = (4 / n) / k := by push_cast; ring
  rw [e2, e]
  push_cast
  field_simp

lemma cases (n : ℕ) (hn : 2 < n) (h24 : n % 24 ≠ 1) : ErdosStraus n := by
  by_cases h2 : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    refine ⟨k, 2 * k, 2 * k, by omega, by omega, by omega, ?_⟩
    have : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    push_cast; field_simp; ring
  by_cases h3 : n % 3 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    refine ⟨k, 6 * k, 6 * k, by omega, by omega, by omega, ?_⟩
    have : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    push_cast; field_simp; ring
  by_cases h4 : n % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    refine ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1), by omega,
      by positivity, by positivity, ?_⟩
    have : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  by_cases h5 : n % 3 = 2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    refine ⟨3 * k + 2, k + 1, (3 * k + 2) * (k + 1), by omega, by omega, by positivity, ?_⟩
    have : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  by_cases h8 : n % 8 = 5
  · obtain ⟨x, rfl⟩ : ∃ x, n = 8 * x + 5 := ⟨n / 8, by omega⟩
    refine ⟨2 * (x + 1), (8 * x + 5) * (x + 1), 2 * (8 * x + 5) * (x + 1), by omega,
      by positivity, by positivity, ?_⟩
    have : (8 * (x : ℚ) + 5) ≠ 0 := by positivity
    have : ((x : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  exfalso
  omega

lemma reduce (hp : ∀ p : ℕ, p.Prime → p % 24 = 1 → ErdosStraus p) (n : ℕ) (hn : 2 < n) :
    ErdosStraus n := by
  by_cases h24 : n % 24 = 1
  · have hp' : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hge : 2 < n.minFac := by
      have h2 := hp'.two_le
      rcases Nat.lt_or_ge 2 n.minFac with h | h
      · exact h
      · have : n.minFac = 2 := by omega
        rw [this] at hdvd
        omega
    have hES : ErdosStraus n.minFac := by
      by_cases hq : n.minFac % 24 = 1
      · exact hp _ hp' hq
      · exact cases _ hge hq
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; omega
      · exact h
    rw [hk]
    exact scale _ _ hk0 hES
  · exact cases n hn h24

end ES2609

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29250_c2.main :=
  ⟨ES2609.cases, ES2609.reduce⟩
