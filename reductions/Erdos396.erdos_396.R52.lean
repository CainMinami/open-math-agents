import FormalConjectures.ErdosProblems.«396»

/-!
# Reduction for Erdős Problem 396

We unconditionally discharge the base cases `k = 0` (`n = 1`) and `k = 1` (`n = 2`),
and prove that any valid witness `n` must satisfy `k + 1 ≤ n` (since `n.descFactorial (k + 1) = 0`
for `n ≤ k` while `n.centralBinom > 0`). The remaining range `k ≥ 2` is split by the parity of `k`:
* `H1`: even indices `k = 2 * m` (`m ≥ 1`),
* `H2`: odd indices `k = 2 * m + 1` (`m ≥ 1`).
-/

namespace OMA.R_Erdos396_erdos_396_R52

private lemma witness_ge_succ (k n : ℕ)
    (hdvd : n.descFactorial (k + 1) ∣ n.centralBinom) : k + 1 ≤ n := by
  by_contra hlt
  have hle : n < k + 1 := by omega
  have hzero : n.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hle
  rw [hzero, zero_dvd_iff] at hdvd
  exact (Nat.centralBinom_pos n).ne' hdvd

private lemma case_zero : ∃ n : ℕ, n.descFactorial 1 ∣ n.centralBinom := by
  refine ⟨1, ?_⟩
  decide

private lemma case_one : ∃ n : ℕ, n.descFactorial 2 ∣ n.centralBinom := by
  refine ⟨2, ?_⟩
  decide

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 2 * m + 1 ≤ n ∧ n.descFactorial (2 * m + 1) ∣ n.centralBinom

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 2 * m + 2 ≤ n ∧ n.descFactorial (2 * m + 2) ∣ n.centralBinom

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  rcases k with _ | _ | k'
  · exact case_zero
  · exact case_one
  · rcases Nat.even_or_odd (k' + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hk : k' + 2 + 1 = 2 * m + 1 := by omega
      obtain ⟨n, hn_ge, hdvd⟩ := h1 m hm1
      have _ := witness_ge_succ (2 * m) n hdvd
      rw [hk]
      exact ⟨n, hdvd⟩
    · have hm1 : 1 ≤ m := by omega
      have hk : k' + 2 + 1 = 2 * m + 2 := by omega
      obtain ⟨n, hn_ge, hdvd⟩ := h2 m hm1
      have _ := witness_ge_succ (2 * m + 1) n hdvd
      rw [hk]
      exact ⟨n, hdvd⟩

end OMA.R_Erdos396_erdos_396_R52
