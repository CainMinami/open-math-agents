import OMAReductions.R_oeis_a270413_R1

open OMA.S_oeis_a270413

private lemma sigma_ge_succ (m : ℕ) (hm2 : 2 ≤ m) : m + 1 ≤ ∑ d ∈ m.divisors, d := by
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | hdm
    · exact Nat.one_mem_divisors.mpr (by omega)
    · rw [hdm]; exact Nat.mem_divisors_self m (by omega)
  calc m + 1 = ∑ d ∈ ({1, m} : Finset ℕ), d := by rw [Finset.sum_pair (by omega)]; omega
    _ ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub

private lemma preimage_lt31 {m p : ℕ} (hp : p.Prime) (hp30 : p < 31)
    (hs : ∑ d ∈ m.divisors, d = p) :
    (p = 3 ∧ m = 2) ∨ (p = 7 ∧ m = 4) ∨ (p = 13 ∧ m = 9) := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hc : m = 0 ∨ m = 1 := by omega
    rcases hc with rfl | rfl <;> (simp at hs; subst hs; norm_num at hp)
  have hle29 : m ≤ 29 := by
    have := sigma_ge_succ m hm2; omega
  subst hs
  have hmem : m ∈ Finset.Icc 2 29 := Finset.mem_Icc.mpr ⟨hm2, hle29⟩
  revert hp hp30
  revert hmem
  revert m
  decide

theorem OMA.solution : OMA.R_oeis_a270413_R1.H1 := by
  refine ⟨⟨by decide, by decide⟩, fun p x y hp hle31 hx hy hne hsx hsy => ?_⟩
  by_cases h31 : p = 31
  · exact h31
  · have hlt31 : p < 31 := by omega
    have hx' := preimage_lt31 hp hlt31 hsx
    have hy' := preimage_lt31 hp hlt31 hsy
    rcases hx' with ⟨rfl, hmx⟩ | ⟨rfl, hmx⟩ | ⟨rfl, hmx⟩ <;>
      rcases hy' with ⟨_, hmy⟩ | ⟨_, hmy⟩ | ⟨_, hmy⟩ <;> omega
