import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro a b t h150 h300 _ u v c d ha h5a hb hb150 hb11 ht hcop h3a hbp huv hb_eq hcop5 hc0 hdabs hacd hs hn3c hd30 hd11 hv25 hdp hev hnorm hteq hQ
  have ha300 : (a:ℤ) ≤ 300 := by exact_mod_cast h300
  have ha0 : (0:ℤ) < a := by exact_mod_cast ha
  have hdc : 59 ≤ d ∨ d ≤ -61 := by omega
  have hcd : c = 1 ∧ d = 59 := by
    rcases hdc with hd | hd
    · have hc : 0 < c := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -c) (by linarith : (0:ℤ) ≤ d - 59)]
      have hc1 : c = 1 := by
        by_contra hc1
        have hc2 : 2 ≤ c := by omega
        nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ c - 2) (by linarith : (0:ℤ) ≤ d - 59)]
      subst hc1
      exact ⟨rfl, by omega⟩
    · exfalso
      have hc : c < 0 := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg hc (by linarith : (0:ℤ) ≤ -61 - d)]
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -1 - c) (by linarith : (0:ℤ) ≤ -61 - d)]
  obtain ⟨rfl, rfl⟩ := hcd
  have h4b : 4 * (b:ℤ) = 390625 + 3 * v ^ 2 := by
    linear_combination (-4) * hb_eq + (2 * u - v + 625) * hs
  have hW : 3 * v ^ 2 = 4 * (b:ℤ) - 390625 := by linarith
  have hQ2 : (b:ℤ) ^ 2 - 3 * b * (4 * (b:ℤ) - 390625) + (4 * (b:ℤ) - 390625) ^ 2 = 5 * 59 ^ 5 := by
    rw [← hW]; linear_combination hQ
  have h5 : 5 * (2 * (b:ℤ) - 390625) ^ 2 = 5 * 33377275321 := by
    linear_combination 4 * hQ2
  have hx : (2 * (b:ℤ) - 390625) ^ 2 = 33377275321 := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℤ, x = 2 * (b:ℤ) - 390625 := ⟨_, rfl⟩
  rw [← hxdef] at hx
  rcases (by omega : x ≤ -182695 ∨ (-182694 ≤ x ∧ x ≤ 182694) ∨ 182695 ≤ x) with h | ⟨h1, h2⟩ | h
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -182695 - x) (by linarith : (0:ℤ) ≤ 182695 - x)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 182694 - x) (by linarith : (0:ℤ) ≤ x + 182694)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ x - 182695) (by linarith : (0:ℤ) ≤ x + 182695)]
