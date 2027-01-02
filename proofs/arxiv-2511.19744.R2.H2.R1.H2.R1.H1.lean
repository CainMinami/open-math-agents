import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R1

-- Step arxiv-2511.19744.R2.H2.R1.H2.R1.H1
-- Reduction by @givanse. Proof written by Claude Code (Claude Opus) agents.
-- Each of q = 59, 107, 173, 317, 4373 is an odd prime other than 5 with q - 1 ∣ 4 N₀ ∣ 4n.
-- An odd prime q ≥ 5 with q - 1 ∣ 4n and q ∤ n is a Toda prime of n (if q ∣ 4n / (q - 1)
-- then q ∣ 4n, so q ∣ 4 or q ∣ n). If none of the five were a Toda prime, all five would
-- divide n, and being pairwise coprime so would their product, contrary to the hypothesis.

namespace OMA.SolArxiv2511R2H1

open OMA.S_arxiv_2511_19744

lemma toda_of (n p : ℕ) (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hd : (p - 1) ∣ 4 * n) (hn : ¬ p ∣ n) : IsTodaPrime n p := by
  refine ⟨hp, hodd, hd, ?_⟩
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h4 : p ∣ 4 * n := by
    have := Nat.mul_dvd_mul_right h (p - 1)
    rw [Nat.div_mul_cancel hd] at this
    exact dvd_trans (dvd_mul_right p (p - 1)) this
  rcases (Nat.Prime.dvd_mul hp).mp h4 with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    omega
  · exact hn h

end OMA.SolArxiv2511R2H1

open OMA.SolArxiv2511R2H1 in
theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R1.H1 := by
  intro n _ _ _ _ _ hN hnot
  have h4 : 4 * (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) ∣ 4 * n :=
    Nat.mul_dvd_mul_left 4 hN
  by_contra hall
  push_neg at hall
  have key : ∀ q : ℕ, q.Prime → Odd q → 5 ≤ q → q ≠ 5 →
      (q - 1) ∣ 4 * (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) → q ∣ n := by
    intro q hq ho h5 hne hd
    by_contra hqn
    exact hall q hne (toda_of n q hq ho h5 (dvd_trans hd h4) hqn)
  have a := key 59 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have b := key 107 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have c := key 173 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have d := key 317 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have e := key 4373 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  apply hnot
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a b) c) d) e
