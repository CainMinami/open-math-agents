import OMAReductions.R_oeis_a305931_c2_R2

namespace DecimalBlocks

-- Equality of two suffixes forces their exponents to be far apart.
lemma gap {d m : ℕ} (hd : 0 < d) (h : 1 ≡ 3^d [MOD 10^(m+2)]) : 10^m ≤ d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h4 : 1 ≡ 3^d [MOD 4] :=
    h.of_dvd (dvd_trans (by decide : 4 ∣ 10^2) (pow_dvd_pow _ (by omega)))
  have he : Even d := by
    rcases Nat.even_or_odd d with e | ⟨k,rfl⟩
    · exact e
    have hh := (show 3^2 ≡ 1 [MOD 4] by decide).pow k
    rw [one_pow] at hh
    rw [pow_succ, pow_mul] at h4
    exact (by decide : ¬ (1 ≡ 1*3 [MOD 4])) (h4.trans (hh.mul_right 3)) |>.elim
  have h2 := h.of_dvd (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) (m+2))
  have hv := padicValNat.pow_two_sub_one (by decide : 1 < 3) (by decide) hd.ne' he
  have hp : 1 < 3^d := one_lt_pow₀ (by decide) hd.ne'
  have ha := (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hp).ne').mp
    ((Nat.modEq_iff_dvd' hp.le).mp h2)
  have htwo : 2^m ∣ d := by
    have : ¬ 3 ≤ padicValNat 2 (3+1) := by
      rw [← padicValNat_dvd_iff_le (by decide : 3+1 ≠ 0)]; decide
    have : ¬ 2 ≤ padicValNat 2 (3-1) := by
      rw [← padicValNat_dvd_iff_le (by decide : 3-1 ≠ 0)]; decide
    exact (padicValNat_dvd_iff_le hd.ne').mpr (by omega)
  have h5 := (h.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) (m+2))).pow 4
  rw [one_pow, ← pow_mul, mul_comm d, pow_mul] at h5
  have hq : 1 < 81^d := one_lt_pow₀ (by decide) hd.ne'
  have hb := (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hq).ne').mp
    ((Nat.modEq_iff_dvd' hq.le).mp h5)
  have hw := padicValNat.pow_sub_pow (by decide : Odd 5) (by decide : 1 < 81)
    (by decide) (by decide) hd.ne'
  rw [one_pow] at hw
  have : ¬ 2 ≤ padicValNat 5 (81-1) := by
    rw [← padicValNat_dvd_iff_le (by decide : 81-1 ≠ 0)]; decide
  have hfive : 5^m ∣ d := (padicValNat_dvd_iff_le hd.ne').mpr (by omega)
  apply Nat.le_of_dvd hd
  rw [show 10 = 2*5 by decide, mul_pow]
  exact ((by decide : Nat.Coprime 2 5).pow m m).mul_dvd_of_dvd_of_dvd htwo hfive

lemma growth (n : ℕ) (hn : 10 ≤ n) : n*1000 ≤ 3^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    exact le_trans (Nat.mul_le_mul_right 1000 (by omega : n+1 ≤ n*3)) (by rw [mul_right_comm]; exact Nat.mul_le_mul_right 3 ih)

end DecimalBlocks

theorem OMA.solution : OMA.R_oeis_a305931_c2_R2.H2 := by
  intro A hA
  dsimp only
  constructor
  · intro n hn
    have h := (Finset.mem_Ico.mp hn).1
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 10 (by omega : A ≠ 0))).trans
      ((DecimalBlocks.growth A (by omega)).trans (Nat.pow_le_pow_right (by decide) h))
  · have aux (i j : ℕ) (hi : i ∈ Finset.Ico A (2*A)) (hj : j ∈ Finset.Ico A (2*A))
        (hij : i < j) (e : 3^i ≡ 3^j [MOD 10^(Nat.log 10 A + 3)]) : False := by
      have hh := Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 10 3).pow (Nat.log 10 A + 3) i).gcd_eq_one)
        (show 3^i * 1 ≡ 3^i * 3^(j-i) [MOD 10^(Nat.log 10 A + 3)] by
          rw [mul_one, ← pow_add, Nat.add_sub_of_le hij.le]; exact e)
      have := DecimalBlocks.gap (m := Nat.log 10 A + 1) (Nat.sub_pos_of_lt hij) hh
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) A
      have := Finset.mem_Ico.mp hi
      have := Finset.mem_Ico.mp hj
      omega
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact (aux i j hi hj h e).elim
    · exact h
    · exact (aux j i hj hi h e.symm).elim

