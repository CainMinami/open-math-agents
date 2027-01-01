import OMAStatements.S_mo_378415_c2
import Mathlib

namespace MO378415B

open OMA.S_mo_378415_c2

lemma sum_two_mul (n : ℕ) (hn : 0 < n) :
    2 * (∑ d ∈ n.divisors, (d : ℚ)) + 1 ≤ ∑ d ∈ (2 * n).divisors, (d : ℚ) := by
  have hsub : insert 1 (n.divisors.image (fun d => 2 * d)) ⊆ (2 * n).divisors := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_image] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | ⟨d, hd, rfl⟩
    · exact ⟨one_dvd _, by omega⟩
    · rw [Nat.mem_divisors] at hd
      exact ⟨Nat.mul_dvd_mul_left 2 hd.1, by omega⟩
  have h1 : (1 : ℕ) ∉ n.divisors.image (fun d => 2 * d) := by
    rw [Finset.mem_image]; rintro ⟨d, _, hd⟩; omega
  have hinj : Set.InjOn (fun d : ℕ => 2 * d) n.divisors := by
    intro a _ b _ h; simp only at h; omega
  calc 2 * (∑ d ∈ n.divisors, (d : ℚ)) + 1
      = ∑ d ∈ insert (1 : ℕ) (n.divisors.image (fun d : ℕ => 2 * d)), (d : ℚ) := by
        rw [Finset.sum_insert h1, Finset.sum_image hinj, Finset.mul_sum]
        push_cast; ring
    _ ≤ ∑ d ∈ (2 * n).divisors, (d : ℚ) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

lemma abund_two_mul (n : ℕ) (hn : 0 < n) : abund n < abund (2 * n) := by
  unfold abund
  have h := sum_two_mul n hn
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ hn' (by push_cast; positivity)]
  push_cast
  nlinarith

lemma next (n : ℕ) (hn : SA n) : ∃ m : ℕ, SA m ∧ n < m ∧ m ≤ 2 * n := by
  obtain ⟨hn1, hnS⟩ := hn
  have hne : (Finset.Icc 1 (2 * n)).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.Icc 1 (2 * n)) abund hne
  have hex : ∃ j, (1 ≤ j ∧ j ≤ 2 * n) ∧ abund j = abund k := ⟨k, by simpa using hk, rfl⟩
  classical
  let m := Nat.find hex
  have hm : (1 ≤ m ∧ m ≤ 2 * n) ∧ abund m = abund k := Nat.find_spec hex
  have hmin : ∀ j < m, ¬ ((1 ≤ j ∧ j ≤ 2 * n) ∧ abund j = abund k) :=
    fun j hj => Nat.find_min hex hj
  have h2n : abund (2 * n) ≤ abund k := hkmax _ (by simp; omega)
  have hlt := abund_two_mul n (by omega)
  have hnm : n < m := by
    by_contra hc
    push Not at hc
    have : abund m ≤ abund n := by
      rcases lt_or_eq_of_le hc with h | h
      · exact (hnS m (by omega) h).le
      · rw [h]
    linarith [hm.2]
  refine ⟨m, ⟨by omega, ?_⟩, hnm, hm.1.2⟩
  intro s hs hsm
  have hsk : abund s ≤ abund k := hkmax _ (by simp; omega)
  rcases lt_or_eq_of_le hsk with h | h
  · rw [hm.2]; exact h
  · exact absurd ⟨⟨by omega, by omega⟩, h⟩ (hmin s hsm)

lemma abund_vals : abund 1 = 1 ∧ abund 2 = 3 / 2 ∧ abund 3 = 4 / 3 ∧ abund 4 = 7 / 4 := by
  unfold abund
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end MO378415B

open OMA.S_mo_378415_c2 MO378415B in
theorem OMA.solution : type_of% @OMA.S_mo_378415_c2.main := by
  refine ⟨next, ?_, ?_⟩
  · intro n n' hn hn' hlt hcons
    obtain ⟨m, hm, hnm, hm2⟩ := next n hn
    by_contra hc
    exact hcons m hnm (by omega) hm
  · obtain ⟨h1, h2, h3, h4⟩ := abund_vals
    refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
    · intro s hs hs2
      obtain rfl : s = 1 := by omega
      rw [h1, h2]; norm_num
    · intro s hs hs4
      interval_cases s
      · rw [h1, h4]; norm_num
      · rw [h2, h4]; norm_num
      · rw [h3, h4]; norm_num
    · rintro ⟨_, h⟩
      have := h 2 (by norm_num) (by norm_num)
      rw [h2, h3] at this; norm_num at this
