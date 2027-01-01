import OMAReductions.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a282459.R1.H2.R1.H1.R1.H2.R1.H1
-- by @AmbiguousBazooka: https://github.com/lefttosolve2/open-math-agents/commit/c895a4c2d54f4ede4eb3bff6092c7b99bf031457

/-!
Here `2 * n + 1 = 43730115 * q` with `3149 ≤ q ≤ 6285` and `q ≡ 13 (mod 14)`
(oddness of `2 * n + 1`, and `2 * q ≡ 5 (mod 7)`), so there are 225 candidates `q`.
For each of them the table below gives `k > 0` and a divisor `d` of `43730115 * q - 2 ^ k`
with `1 < d < 43730115 * q - 2 ^ k`, so `43730115 * q - 2 ^ k` is not prime.
-/

namespace Aux

def wits : List (ℕ × ℕ) := [(1, 13159), (1, 43), (1, 31), (1, 6143), (1, 491), (1, 9887), (1, 17), (2, 751), (1, 1741), (2, 7237), (1, 113), (1, 419), (1, 16481), (1, 54013), (2, 41), (1, 233), (1, 1583), (1, 23), (1, 61), (1, 41), (1, 47), (2, 73), (1, 101), (1, 17), (1, 99871), (2, 173059), (1, 2293), (1, 5039), (1, 1567), (1, 53), (1, 2111), (1, 73), (2, 971), (1, 31), (1, 397), (1, 71), (3, 109), (2, 761), (3, 23), (2, 17), (1, 17), (1, 241), (1, 1523), (1, 19861), (1, 43), (1, 3037), (1, 6551), (1, 7529), (1, 79), (2, 3271), (2, 65677), (1, 727), (1, 829), (1, 157), (1, 1039), (2, 41), (1, 131), (1, 17), (1, 6793), (2, 9413), (1, 41), (3, 23), (1, 389), (1, 23), (1, 31), (2, 67), (1, 67), (1, 47), (2, 257), (1, 239), (1, 1489), (1, 97), (1, 1031), (2, 17), (1, 17), (2, 149), (1, 263), (1, 179939), (1, 103), (1, 61), (1, 3727), (1, 859), (1, 53), (1, 47819), (1, 3733), (1, 374893), (1, 23), (1, 43), (1, 107), (1, 1109), (1, 149), (1, 17), (2, 313333), (1, 661), (2, 73), (1, 31), (1, 853), (1, 223), (1, 18593), (1, 307), (1, 569), (1, 41), (1, 10979), (1, 433), (1, 73), (1, 19709), (1, 71), (1, 15161), (1, 17), (1, 23), (1, 4933), (1, 41627), (1, 83), (1, 271241), (1, 47), (1, 167), (1, 2663), (1, 14549), (1, 1993), (1, 59), (1, 191), (1, 1619), (1, 359), (1, 101), (2, 17), (1, 17), (1, 31), (1, 79), (1, 53591), (3, 43), (1, 43), (1, 163), (1, 23), (1, 67), (2, 47), (1, 53), (1, 1879), (1, 127), (1, 317), (2, 23), (1, 61), (2, 17), (1, 17), (1, 677), (1, 227), (1, 1747), (1, 421), (2, 31), (1, 3469), (1, 179), (1, 1889), (1, 257), (1, 229), (1, 5441), (2, 13217), (1, 23), (2, 509), (1, 31), (1, 193), (1, 17), (1, 173), (1, 47), (1, 181), (1, 327179), (1, 2789), (2, 27779), (2, 97), (2, 73), (1, 97), (1, 3803), (1, 269), (3, 263), (1, 73847), (1, 43), (1, 3529), (1, 177487), (1, 17), (1, 71), (1, 23), (1, 367), (1, 7109), (1, 103), (3, 617), (1, 41), (3, 79), (2, 23), (2, 48679), (1, 131), (1, 31), (2, 59), (1, 2251), (1, 311), (2, 17), (1, 17), (1, 163151), (1, 83), (1, 37397), (1, 89), (2, 106391), (1, 1531), (1, 67), (1, 23), (1, 37783), (1, 139), (1, 233251), (1, 761), (1, 79), (3, 17), (1, 47), (2, 17), (1, 17), (1, 193133), (4, 13399), (1, 60331), (2, 277), (1, 17257), (1, 43), (1, 647), (1, 523), (1, 31), (1, 1201), (1, 519769), (2, 10007), (1, 373), (1, 23)]

set_option maxRecDepth 40000 in
lemma wits_len : wits.length = 225 := rfl

def chkOne (m k d : ℕ) : Bool :=
  Nat.blt 0 k && Nat.blt (2 ^ k + 1) m && Nat.blt 1 d && Nat.blt d (m - 2 ^ k) &&
    Nat.beq ((m - 2 ^ k) % d) 0

def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | q, (k, d) :: rest => chkOne (43730115 * q) k d && chk (q + 14) rest

set_option maxRecDepth 40000 in
lemma wits_ok : chk 3149 wits = true := rfl

lemma chk_aux : ∀ (l : List (ℕ × ℕ)) (q : ℕ), chk q l = true →
    ∀ (i : ℕ), i < l.length →
      ∃ k d : ℕ, 0 < k ∧ 2 ^ k + 1 < 43730115 * (q + 14 * i) ∧
        1 < d ∧ d < 43730115 * (q + 14 * i) - 2 ^ k ∧
        (43730115 * (q + 14 * i) - 2 ^ k) % d = 0 := by
  intro l
  induction l with
  | nil => intro q _ i hi; simp at hi
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    intro q h i hi
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      have h1 := h.1
      simp only [chkOne, Bool.and_eq_true] at h1
      exact ⟨k, d, Nat.blt_eq.mp h1.1.1.1.1, Nat.blt_eq.mp h1.1.1.1.2,
        Nat.blt_eq.mp h1.1.1.2, Nat.blt_eq.mp h1.1.2, Nat.eq_of_beq_eq_true h1.2⟩
    | succ i =>
      have hi' : i < tl.length := by simpa using hi
      have hrec := ih (q + 14) h.2 i hi'
      simpa only [show q + 14 + 14 * i = q + 14 * (i + 1) by omega] using hrec

lemma chk_spec (h : chk 3149 wits = true) (i : ℕ) (hi : i < wits.length) :
    ∃ k d : ℕ, 0 < k ∧ 2 ^ k + 1 < 43730115 * (3149 + 14 * i) ∧
      1 < d ∧ d < 43730115 * (3149 + 14 * i) - 2 ^ k ∧
      (43730115 * (3149 + 14 * i) - 2 ^ k) % d = 0 :=
  chk_aux wits 3149 h i hi

end Aux

theorem OMA.solution : OMA.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hmod7
  set q := (2 * n + 1) / 43730115
  have hmq : 2 * n + 1 = 43730115 * q := by
    have h := Nat.div_add_mod (2 * n + 1) 43730115
    rw [hmod, add_zero] at h
    exact h.symm
  clear hmod
  clear_value q
  have hq_odd : q % 2 = 1 := by
    have h2 : (2 * n + 1) % 2 = (43730115 * q) % 2 := congrArg (· % 2) hmq
    rw [Nat.mul_add_mod, Nat.mul_mod] at h2
    have h1 : 1 % 2 = 1 := rfl
    have h3 : 43730115 % 2 = 1 := rfl
    simpa [h1, h3] using h2.symm
  have hq_mod7 : q % 7 = 6 := by
    have h7 : (2 * n + 1) % 7 = (43730115 * q) % 7 := congrArg (· % 7) hmq
    rw [hmod7, Nat.mul_mod] at h7
    have hc : 43730115 % 7 = 2 := rfl
    rw [hc] at h7
    clear hlo hhi hmq hmod7
    omega
  have hq_rem : q % 14 = 13 := by clear hlo hhi hmq hmod7; omega
  have hq_lo : 3149 ≤ q := by
    by_contra hlt
    have hle : q ≤ 3135 := by clear hlo hhi hmq hmod7; omega
    have h1 : 43730115 * q ≤ 43730115 * 3135 := Nat.mul_le_mul_left _ hle
    linarith
  have hq_hi : q ≤ 6285 := by
    by_contra hlt
    have hge : 6299 ≤ q := by clear hlo hhi hmq hmod7; omega
    have h1 : 43730115 * 6299 ≤ 43730115 * q := Nat.mul_le_mul_left _ hge
    linarith
  clear hlo hhi hmod7
  have hi_lt : (q - 3149) / 14 < Aux.wits.length := by
    rw [Aux.wits_len]; clear hmq; omega
  have hq_eq : 3149 + 14 * ((q - 3149) / 14) = q := by clear hmq; omega
  obtain ⟨k, d, hk0, hlt, hd1, hdlt, hdmod⟩ :=
    Aux.chk_spec Aux.wits_ok ((q - 3149) / 14) hi_lt
  rw [hq_eq, ← hmq] at hlt hdlt hdmod
  clear hmq hq_odd hq_mod7 hq_rem hq_lo hq_hi hi_lt hq_eq
  refine ⟨k, hk0, by omega, by omega, ?_⟩
  intro hpr
  have hdvd := Nat.dvd_of_mod_eq_zero hdmod
  rcases hpr.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega
