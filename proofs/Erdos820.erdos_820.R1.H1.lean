import OMAReductions.R_Erdos820_erdos_820_R1
import Mathlib

-- Step Erdos820.erdos_820.R1.H1

theorem OMA.solution : OMA.R_Erdos820_erdos_820_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, h1, hc⟩ := h (N+1)
  have c : Nat.Coprime (2^n-1) (3^n-1) := Nat.coprime_of_dvd fun p hp a b => by
    have m : ∀ k, 1 ≤ k → p ∣ k^n-1 → k^n % p = 1 ∧ p ≠ k := fun k hk d => by
      refine ⟨Eq.trans ((Nat.modEq_iff_dvd' (Nat.one_le_pow n k hk)).2 d).symm (Nat.mod_eq_of_lt hp.one_lt), ?_⟩
      rintro rfl
      have e := Nat.dvd_sub (dvd_pow_self p (by omega : n ≠ 0)) d
      rw [Nat.sub_sub_self (Nat.one_le_pow n p hk)] at e
      exact hp.not_dvd_one e
    obtain ⟨m2, n2⟩ := m 2 (by omega) a
    obtain ⟨m3, n3⟩ := m 3 (by omega) b
    have := hp.two_le
    have : p ≠ 4 := by rintro rfl; norm_num at hp
    exact (hc p hp (by omega)).elim (· m2) (· m3)
  refine ⟨n, le_antisymm (Nat.sInf_le ⟨2, le_rfl, by omega, c⟩) (le_csInf ⟨3, 2, le_rfl, by omega, c⟩ ?_), by omega⟩
  rintro l ⟨k, hk, hl, -⟩
  omega
