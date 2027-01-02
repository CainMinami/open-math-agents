import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace BealAux901

def icbrtAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ 3 ≤ m then icbrtAux m f ((lo + hi) / 2) hi
    else icbrtAux m f lo ((lo + hi) / 2)

def icbrt (m : ℕ) : ℕ := icbrtAux m 30 0 4194304

def cubeTest (N : ℕ) : Bool :=
  decide (N % 7 ≠ 0) ||
    (decide (icbrt (N / 7) ^ 3 < N / 7) && decide (N / 7 < (icbrt (N / 7) + 1) ^ 3))

def check (u : ℕ) : Bool :=
  decide (u % 7 = 0) || decide (u % 3 = 0) ||
    cubeTest ((u ^ 7 + (1323 - u) ^ 7) / (u + (1323 - u)))

def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => check (662 + n) && checkAll n

theorem checkAll_sound : ∀ n : ℕ, checkAll n = true → ∀ k, k < n → check (662 + k) = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact checkAll_sound n h.2 k (by omega)

theorem cubeTest_sound (N t : ℕ) (h : cubeTest N = true) : N ≠ 7 * t ^ 3 := by
  intro hN
  simp only [cubeTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [hN] at h; omega
  · rw [hN, Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)] at h1 h2
    generalize icbrt (t ^ 3) = r at h1 h2
    have ha : r < t := (Nat.pow_lt_pow_iff_left (by norm_num)).mp h1
    have hb : t < r + 1 := (Nat.pow_lt_pow_iff_left (by norm_num)).mp h2
    omega

theorem check_sound (u t : ℕ) (h : check u = true) (h7 : ¬ 7 ∣ u)
    (hg : Nat.gcd u (1323 - u) = 1) :
    (u ^ 7 + (1323 - u) ^ 7) / (u + (1323 - u)) ≠ 7 * t ^ 3 := by
  simp only [check, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain (h | h) | h := h
  · exact absurd (Nat.dvd_of_mod_eq_zero h) h7
  · exfalso
    have h3 : 3 ∣ Nat.gcd u (1323 - u) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by omega)
    rw [hg] at h3
    omega
  · exact cubeTest_sound _ t h

end BealAux901

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro u v s t hlo hhi hv hvu hcop h7u _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _
  have hs_le : s ≤ 3 := by
    by_contra h
    have h64 : 64 ≤ s ^ 3 := by
      calc (64:ℕ) = 4 ^ 3 := by norm_num
        _ ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hs_ge : 3 ≤ s := by
    by_contra h
    have h8 : s ^ 3 ≤ 8 := by
      calc s ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 := by norm_num
    omega
  have hs3 : s = 3 := by omega
  subst hs3
  have h1323 : u + v = 1323 := by rw [hS]; norm_num
  have hv' : v = 1323 - u := by omega
  subst hv'
  have hall0 : BealAux901.checkAll 239 = true := by decide +kernel
  have hc := BealAux901.checkAll_sound 239 hall0 (u - 662) (by omega)
  rw [show 662 + (u - 662) = u by omega] at hc
  exact BealAux901.check_sound u t hc h7u (Nat.Coprime.gcd_eq_one hcop)
