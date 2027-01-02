import OMAReductions.R_arxiv_2511_19744_R1_H2_R1_H2_R1

-- Step arxiv-2511.19744.R1.H2.R1.H2.R1.H1
-- Reduction by @givanse. Proof written by Claude Code (Claude Opus) agents.
-- Each of the 39 listed numbers is an odd prime at least 5. For such a prime p with
-- p - 1 ∣ 4n and p ∤ n, p cannot divide 4n / (p - 1): otherwise p ∣ 4n, so p ∣ 4 or p ∣ n.
-- Hence p is a Toda prime of n, and two distinct members of the filter give two Toda primes.

namespace OMA.SolArxiv2511H1

open OMA.S_arxiv_2511_19744

lemma list_prime : ∀ p ∈ ({5, 11, 29, 31, 43, 53, 59, 61, 71, 79, 107, 131, 157, 173, 211, 317, 349, 421, 431, 547, 743, 911, 1061, 1093, 1291, 1571, 1741, 2213, 2237, 2371, 2437, 2731, 3011, 3181, 3319, 3613, 4373, 4397, 4583} : Finset ℕ),
    p.Prime ∧ Odd p ∧ 5 ≤ p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by decide, by norm_num⟩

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

end OMA.SolArxiv2511H1

open OMA.SolArxiv2511H1 in
theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ _ hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  rw [Finset.mem_filter] at ha hb
  obtain ⟨pa, oa, fa⟩ := list_prime a ha.1
  obtain ⟨pb, ob, fb⟩ := list_prime b hb.1
  exact ⟨a, b, hab, toda_of n a pa oa fa ha.2.1 ha.2.2, toda_of n b pb ob fb hb.2.1 hb.2.2⟩
