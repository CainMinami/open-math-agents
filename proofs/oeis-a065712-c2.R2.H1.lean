import OMAReductions.R_oeis_a065712_c2_R2

-- Step oeis-a065712-c2.R2.H1: hypothesis H1 of reduction oeis-a065712-c2.R2
-- Credit: @dayi233

open Finset

private lemma two_mul_add_four_le_pow_twenty_five (k : ℕ) (hk : 1 ≤ k) :
    2 * (k + 2) ≤ 25 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k =>
      have h := ih (by omega)
      have hpow : 25 ^ (k + 2) = 25 ^ (k + 1) * 25 := pow_succ 25 (k + 1)
      omega

private lemma pow_sixteen_five_pow (j : ℕ) :
    ∃ c : ℕ, 16 ^ (5 ^ j) = 1 + 5 ^ (j + 1) * c ∧ ¬ (5 ∣ c) := by
  induction j with
  | zero =>
    exact ⟨3, by norm_num, by decide⟩
  | succ j ih =>
    rcases ih with ⟨c, hcj, hndvd⟩
    let c' := c + 5 * (2 * 5 ^ j * c ^ 2 + 2 * 5 ^ (2 * j + 1) * c ^ 3 +
      5 ^ (3 * j + 2) * c ^ 4 + 5 ^ (4 * j + 2) * c ^ 5)
    refine ⟨c', ?_, ?_⟩
    · have hpow : 16 ^ (5 ^ (j + 1)) = (16 ^ (5 ^ j)) ^ 5 := by
        rw [← pow_mul, pow_succ]
      rw [hpow, hcj]
      dsimp [c']
      have h2 : 5 ^ (j + 1) * 5 ^ (j + 1) = 5 ^ (j + 2) * 5 ^ j := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h3 : 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) = 5 ^ (j + 2) * 5 ^ (2 * j + 1) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have h4 : 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) =
          5 ^ (j + 2) * 5 ^ (3 * j + 2) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have h5 : 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) =
          5 ^ (j + 2) * 5 ^ (4 * j + 3) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hs : 5 ^ (j + 2) = 5 ^ (j + 1) * 5 := pow_succ 5 (j + 1)
      have hs4 : 5 ^ (4 * j + 3) = 5 ^ (4 * j + 2) * 5 := pow_succ 5 (4 * j + 2)
      calc
        (1 + 5 ^ (j + 1) * c) ^ 5
            = 1 + 5 * (5 ^ (j + 1) * c)
              + 10 * (5 ^ (j + 1) * 5 ^ (j + 1)) * c ^ 2
              + 10 * (5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1)) * c ^ 3
              + 5 * (5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1)) * c ^ 4
              + (5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1) * 5 ^ (j + 1)) * c ^ 5 := by
          ring
        _ = 1 + 5 ^ (j + 2) * (c + 5 * (2 * 5 ^ j * c ^ 2 + 2 * 5 ^ (2 * j + 1) * c ^ 3 +
              5 ^ (3 * j + 2) * c ^ 4 + 5 ^ (4 * j + 2) * c ^ 5)) := by
          rw [h5, h4, h3, h2, hs4]
          rw [show 5 * (5 ^ (j + 1) * c) = 5 ^ (j + 2) * c by rw [hs]; ring]
          ring
    · intro hdvd
      have : 5 ∣ c := (Nat.dvd_add_left (dvd_mul_right 5 _)).mp hdvd
      exact hndvd this

private lemma one_add_mul_pow_mod (M a r : ℕ) :
    (1 + M * a) ^ r ≡ 1 + r * M * a [MOD M * M] := by
  induction r with
  | zero =>
    simp [Nat.ModEq]
  | succ r ih =>
    have hmul := ih.mul_right (1 + M * a)
    have hcong : (1 + r * M * a) * (1 + M * a) ≡ 1 + (r + 1) * M * a [MOD M * M] := by
      have heq : (1 + r * M * a) * (1 + M * a) =
          1 + (r + 1) * M * a + M * M * (r * a * a) := by ring
      rw [heq]
      exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (M * M) _))
    rw [pow_succ]
    exact hmul.trans hcong

private lemma five_pow_dvd_of_sixteen_pow_modEq (k d : ℕ) (hd : 0 < d)
    (hmod : 16 ^ d ≡ 1 [MOD 5 ^ k]) : 5 ^ (k - 1) ∣ d := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    let t := padicValNat 5 d
    let r := d / 5 ^ t
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have htdvd : 5 ^ t ∣ d := pow_padicValNat_dvd
    have hdr : d = 5 ^ t * r := (Nat.mul_div_cancel' htdvd).symm
    have hrndvd : ¬ (5 ∣ r) := by
      intro h5r
      have hsucc : 5 ^ (t + 1) ∣ d := by
        rw [hdr, pow_succ]
        rcases h5r with ⟨u, hu⟩
        exact ⟨u, by rw [hu]; ring⟩
      have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hd)).mp hsucc
      omega
    by_contra hnot
    have htk : t < k := by
      by_contra hge
      push Not at hge
      exact hnot (dvd_trans (Nat.pow_dvd_pow 5 hge) htdvd)
    have hle : t + 2 ≤ k + 1 := by omega
    have hmod' : 16 ^ d ≡ 1 [MOD 5 ^ (t + 2)] :=
      hmod.of_dvd (Nat.pow_dvd_pow 5 hle)
    rcases pow_sixteen_five_pow t with ⟨c, hct, hcndvd⟩
    have hpow : 16 ^ d = (1 + 5 ^ (t + 1) * c) ^ r := by
      rw [hdr, pow_mul, hct]
    rw [hpow] at hmod'
    have hlin := one_add_mul_pow_mod (5 ^ (t + 1)) c r
    have hdvd_sq : 5 ^ (t + 2) ∣ 5 ^ (t + 1) * 5 ^ (t + 1) := by
      rw [← pow_add]
      exact Nat.pow_dvd_pow 5 (by omega)
    have hlin' : (1 + 5 ^ (t + 1) * c) ^ r ≡ 1 + r * 5 ^ (t + 1) * c [MOD 5 ^ (t + 2)] :=
      hlin.of_dvd hdvd_sq
    have h1 : 1 + r * 5 ^ (t + 1) * c ≡ 1 + 0 [MOD 5 ^ (t + 2)] := by
      rw [add_zero]
      exact hlin'.symm.trans hmod'
    have h0 : r * 5 ^ (t + 1) * c ≡ 0 [MOD 5 ^ (t + 2)] :=
      Nat.ModEq.add_left_cancel' 1 h1
    have hdvd2 : 5 ^ (t + 2) ∣ r * 5 ^ (t + 1) * c := Nat.modEq_zero_iff_dvd.mp h0
    have hdvd5 : 5 ∣ r * c := by
      rcases hdvd2 with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have hmul : 5 ^ (t + 1) * (r * c) = 5 ^ (t + 1) * (5 * u) := by
        calc
          5 ^ (t + 1) * (r * c) = r * 5 ^ (t + 1) * c := by ring
          _ = 5 ^ (t + 2) * u := hu
          _ = 5 ^ (t + 1) * (5 * u) := by rw [pow_succ]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ (t + 1)) hmul
    rcases (by decide : Nat.Prime 5).dvd_mul.mp hdvd5 with h5r | h5c
    · exact hrndvd h5r
    · exact hcndvd h5c

theorem OMA.solution : OMA.R_oeis_a065712_c2_R2.H1 := by
  intro A hA
  let m := Nat.log 25 A + 2
  have h2m_le_A : 2 * m ≤ A := by
    dsimp [m]
    by_cases hlog : Nat.log 25 A = 0
    · rw [hlog]; omega
    · have h1 : 1 ≤ Nat.log 25 A := Nat.pos_of_ne_zero hlog
      have hpow : 25 ^ Nat.log 25 A ≤ A := Nat.pow_log_le_self 25 (by omega)
      exact le_trans (two_mul_add_four_le_pow_twenty_five _ h1) hpow
  refine ⟨?_, ?_⟩
  · have haux : ∀ n₁ n₂, A ≤ n₁ → n₁ < 2 * A → A ≤ n₂ → n₂ < 2 * A → n₁ < n₂ →
        2 ^ n₁ % 10 ^ (2 * m) = 2 ^ n₂ % 10 ^ (2 * m) → False := by
      intro n₁ n₂ hn1a hn1b hn2a hn2b hlt heq
      let d := n₂ - n₁
      have hd_pos : 0 < d := by omega
      have hd_lt : d < A := by omega
      have hn2 : n₂ = n₁ + d := by omega
      have h5dvd10 : 5 ^ (2 * m) ∣ 10 ^ (2 * m) := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
        exact dvd_mul_left _ _
      have hmod5 : 2 ^ n₁ ≡ 2 ^ n₂ [MOD 5 ^ (2 * m)] :=
        (show 2 ^ n₁ ≡ 2 ^ n₂ [MOD 10 ^ (2 * m)] from heq).of_dvd h5dvd10
      have hle_pow : 2 ^ n₁ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by omega) (by omega)
      have hdvd_diff : 5 ^ (2 * m) ∣ 2 ^ n₂ - 2 ^ n₁ :=
        (Nat.modEq_iff_dvd' hle_pow).mp hmod5
      have hfact : 2 ^ n₂ - 2 ^ n₁ = 2 ^ n₁ * (2 ^ d - 1) := by
        rw [hn2, pow_add, Nat.mul_sub_left_distrib, mul_one]
      rw [hfact] at hdvd_diff
      have hcop : Nat.Coprime (5 ^ (2 * m)) (2 ^ n₁) :=
        (by decide : Nat.Coprime 5 2).pow _ _
      have hdvd2d : 5 ^ (2 * m) ∣ 2 ^ d - 1 := hcop.dvd_of_dvd_mul_left hdvd_diff
      have h2d_mod : 2 ^ d ≡ 1 [MOD 5 ^ (2 * m)] :=
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by omega))).mpr hdvd2d).symm
      have h16d_mod : 16 ^ d ≡ 1 [MOD 5 ^ (2 * m)] := by
        have h4 := h2d_mod.pow 4
        have h16 : (2 ^ d) ^ 4 = 16 ^ d := by
          rw [← pow_mul, mul_comm d 4, pow_mul]
          norm_num
        rwa [h16, one_pow] at h4
      have h5pow_dvd : 5 ^ (2 * m - 1) ∣ d :=
        five_pow_dvd_of_sixteen_pow_modEq (2 * m) d hd_pos h16d_mod
      have h5pow_le : 5 ^ (2 * m - 1) ≤ d := Nat.le_of_dvd hd_pos h5pow_dvd
      have hAlt : A < 25 ^ (Nat.log 25 A + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 25) A
      have h25_le : 25 ^ (Nat.log 25 A + 1) ≤ 5 ^ (2 * m - 1) := by
        have h25 : 25 ^ (Nat.log 25 A + 1) = 5 ^ (2 * (Nat.log 25 A + 1)) := by
          rw [pow_mul]
          norm_num
        rw [h25]
        exact Nat.pow_le_pow_right (by omega) (by dsimp [m]; omega)
      omega
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact haux n₁ n₂ hn₁.1 hn₁.2 hn₂.1 hn₂.2 hlt heq
    · exact haux n₂ n₁ hn₂.1 hn₂.2 hn₁.1 hn₁.2 hgt heq.symm
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    have h4m_dvd_2n : 4 ^ m ∣ 2 ^ n := by
      have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
      rw [h4]
      exact Nat.pow_dvd_pow 2 (by omega)
    have h4m_dvd_10 : 4 ^ m ∣ 10 ^ (2 * m) := by
      rw [pow_mul, show (10 : ℕ) ^ 2 = 4 * 25 by norm_num, mul_pow]
      exact dvd_mul_right _ _
    have hdecomp := Nat.mod_add_div (2 ^ n) (10 ^ (2 * m))
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left h4m_dvd_10 _)).mp (hdecomp.symm ▸ h4m_dvd_2n)
