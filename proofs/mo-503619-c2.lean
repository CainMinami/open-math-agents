import OMAStatements.S_mo_503619_c2
-- Problem: mo-503619-c2
-- Upstream: open-math-agents statements/mo-503619-c2.lean (declaration OMA.S_mo_503619_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `2n+1 = q k`. If `2n+1` is not prime then `k ≠ 1`, and `k` is odd and nonzero, so `k ≥ 3` and `3q ≤ 2n+1` (second part). For the first part, `←` takes `q = 2n+1`; for `→`, if `2n+1` were not prime then `3n ≤ 3q ≤ 2n+1` forces `n = 1`, but `3` is prime.
-/

namespace OMA.P5036

lemma cof {n q : ℕ} (hq : q.Prime) (hd : q ∣ 2 * n + 1) (hnp : ¬ (2 * n + 1).Prime) :
    3 * q ≤ 2 * n + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hk1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; exact hnp (hk ▸ hq)
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk2 : k ≠ 2 := by rintro rfl; omega
  have hq2 := hq.two_le
  have : 3 ≤ k := by omega
  rw [hk]; nlinarith

theorem sol_aux : ∀ n : ℕ, 1 ≤ n →
    ((∃ q : ℕ, q.Prime ∧ q ∣ 2 * n + 1 ∧ n ≤ q) ↔ (2 * n + 1).Prime) ∧
    (¬ (2 * n + 1).Prime → ∀ q : ℕ, q.Prime → q ∣ 2 * n + 1 → 3 * q ≤ 2 * n + 1) := by
  intro n hn
  refine ⟨⟨fun ⟨q, hq, hd, hnq⟩ => ?_, fun h => ⟨2 * n + 1, h, dvd_rfl, by omega⟩⟩,
    fun hnp q hq hd => cof hq hd hnp⟩
  by_contra hnp
  have := cof hq hd hnp
  have h3 : n = 1 := by omega
  subst h3
  exact hnp (by norm_num)

end OMA.P5036

theorem OMA.solution : type_of% @OMA.S_mo_503619_c2.main := OMA.P5036.sol_aux
