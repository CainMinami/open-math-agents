import OMAReductions.R_oeis_a290639_R1
import Mathlib

theorem omaKey (M : ℕ) (hM : 0 < M) : ∃ k : ℕ, 1 < k ∧ (1 + M * k).Prime := by
  obtain ⟨p, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one (M + 1) (by omega : M ≠ 0)
  have h1 : 1 ≤ p := hp.one_le
  have hd : M ∣ p - 1 := (Nat.modEq_iff_dvd' h1).mp hmod.symm
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, ?_⟩
  · by_contra hc
    have : k ≤ 1 := by omega
    have : M * k ≤ M := by nlinarith
    omega
  · have : 1 + M * k = p := by omega
    rw [this]; exact hp

theorem OMA.solution : OMA.R_oeis_a290639_R1.H2 := by
  unfold OMA.R_oeis_a290639_R1.H2
  intro M hM
  exact omaKey M hM
