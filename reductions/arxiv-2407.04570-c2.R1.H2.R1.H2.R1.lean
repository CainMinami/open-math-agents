import OMAReductions.R_arxiv_2407_04570_c2_R1_H2_R1

-- Reduction arxiv-2407.04570-c2.R1.H2.R1.H2.R1 of A degree bound for planar functions
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @adavidzh
-- Credit: @Nocitule
-- Source: Christof Beierle and Tim Beyne, arXiv:2407.04570, Conjecture 5.1

namespace OMA.R_arxiv_2407_04570_c2_R1_H2_R1_H2_R1
open OMA.S_arxiv_2407_04570_c2

/-- The case `n = 1`. -/
def H1 : Prop :=
  ∀ (p n d : ℕ), n = 1 → p ≠ 3 → p % 2 ≠ 0 → p.Prime → 0 < n → 0 < d →
    d ≤ p ^ n - 1 →
    ¬ d ≡ 1 [MOD p - 1] → ¬ d ≡ (p + 1) / 2 [MOD p - 1] →
    ¬ IsException p n d →
    ∃ e : ℕ, 0 < e ∧ e ≤ p ^ n - 1 ∧
      n * (p - 1) + 2 * digitSum p e < 2 * digitSum p (star (p ^ n) e d)

/-- The remaining case: `n ≠ 1`. -/
def H2 : Prop :=
  ∀ (p n d : ℕ), n ≠ 1 → p ≠ 3 → p % 2 ≠ 0 → p.Prime → 0 < n → 0 < d →
    d ≤ p ^ n - 1 →
    ¬ d ≡ 1 [MOD p - 1] → ¬ d ≡ (p + 1) / 2 [MOD p - 1] →
    ¬ IsException p n d →
    ∃ e : ℕ, 0 < e ∧ e ≤ p ^ n - 1 ∧
      n * (p - 1) + 2 * digitSum p e < 2 * digitSum p (star (p ^ n) e d)

theorem main : H1 → H2 → OMA.R_arxiv_2407_04570_c2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p n d hp3 hodd hprime hn hd hle h1mod h2mod hexc
  by_cases hc : n = 1
  · exact h1 p n d hc hp3 hodd hprime hn hd hle h1mod h2mod hexc
  · exact h2 p n d hc hp3 hodd hprime hn hd hle h1mod h2mod hexc

/-- The case `n = 1` holds. Here `d ≤ p - 1`, `d ∉ {1, 2, (p+1)/2}`
(the first and third by the congruence hypotheses, `d = 2` by exception
(i) since `s_p(2) = 2`). If `d > (p+1)/2`, take `e = 1`, so
`e ⋆ d = d` and `2d > p + 1`. Otherwise `3 ≤ d < (p+1)/2`; take
`e = ⌊(p-1)/d⌋ ≥ 2`, so `e ⋆ d = e * d ≤ p - 1` and
`(p-1) + 2e < 2ed`. -/
theorem H1_holds : H1 := by
  intro p n d hn hp3 hodd hprime _hn hdpos hdle h1mod h2mod hexc
  subst hn
  have hp5 : 5 ≤ p := by
    have h2 := hprime.two_le
    omega
  rw [pow_one] at hdle
  -- `d ≥ 3`: `d ≠ 1` by the first congruence, `d ≠ 2` by exception (i).
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact h1mod (Nat.ModEq.refl 1)
  have hd2 : d ≠ 2 := by
    rintro rfl
    apply hexc
    left
    unfold digitSum
    rw [Nat.digits_of_lt p 2 (by norm_num) (by omega)]
    rfl
  have hd3 : 3 ≤ d := by omega
  -- For `0 < x ≤ p - 1`, `digitSum p x = x`.
  have hdig : ∀ x : ℕ, 0 < x → x ≤ p - 1 → digitSum p x = x := by
    intro x hx0 hxle
    unfold digitSum
    rw [Nat.digits_of_lt p x (Nat.pos_iff_ne_zero.mp hx0) (by omega)]
    simp
  -- For `0 < e`, `0 < d` and `e * d ≤ p - 1`, `star p e d = e * d`.
  have hstar : ∀ e : ℕ, 0 < e → e * d ≤ p - 1 →
      OMA.S_arxiv_2407_04570_c2.star p e d = e * d := by
    intro e he0 hele
    unfold OMA.S_arxiv_2407_04570_c2.star
    rw [if_neg (by simp [Nat.pos_iff_ne_zero.mp he0, Nat.pos_iff_ne_zero.mp hdpos])]
    have hpos : 0 < e * d := Nat.mul_pos he0 hdpos
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases hbig : (p + 1) / 2 < d
  · -- Take `e = 1`.
    refine ⟨1, by norm_num, by rw [pow_one]; omega, ?_⟩
    rw [pow_one, hdig 1 (by norm_num) (by omega)]
    have hs : OMA.S_arxiv_2407_04570_c2.star p 1 d = d := by
      have := hstar 1 (by norm_num) (by simpa using hdle)
      simpa using this
    rw [hs, hdig d hdpos hdle]
    omega
  · -- Take `e = (p - 1) / d`.
    have hdlt : d < (p + 1) / 2 := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hbig) with h | h
      · exact h
      · exfalso
        apply h2mod
        rw [h]
    set e := (p - 1) / d with he
    have he2 : 2 ≤ e := by
      rw [he, Nat.le_div_iff_mul_le (by omega)]
      omega
    have hed_le : e * d ≤ p - 1 := Nat.div_mul_le_self _ _
    have hlt : p - 1 < (e + 1) * d := by
      have hmod : (p - 1) % d < d := Nat.mod_lt _ (by omega)
      have hdm : d * ((p - 1) / d) + (p - 1) % d = p - 1 :=
        Nat.div_add_mod _ _
      rw [← he] at hdm
      have hexp : (e + 1) * d = e * d + d := by ring
      have hcomm : d * e = e * d := Nat.mul_comm _ _
      omega
    have hele : e ≤ p - 1 :=
      le_trans (Nat.le_mul_of_pos_right e hdpos) hed_le
    refine ⟨e, by omega, by rw [pow_one]; omega, ?_⟩
    rw [pow_one, hdig e (by omega) (by omega), hstar e (by omega) hed_le,
      hdig (e * d) (Nat.mul_pos (by omega) hdpos) hed_le]
    -- The arithmetic: `(p - 1) + 2e < 2 * (e * d)`.
    by_cases hd_eq : d = 3
    · subst hd_eq
      have hp9 : p ≠ 9 := by
        rintro rfl
        norm_num at hprime
      omega
    · have hd4 : 4 ≤ d := by omega
      have hkey : d + 2 * e ≤ e * d := by
        have h1 : 2 * d ≤ e * d := Nat.mul_le_mul_right d he2
        have h2 : 4 * e ≤ e * d := by
          rw [Nat.mul_comm e d]
          exact Nat.mul_le_mul_right e hd4
        omega
      have hexpand : (e + 1) * d = e * d + d := by ring
      omega

end OMA.R_arxiv_2407_04570_c2_R1_H2_R1_H2_R1
