import OMAStatements.S_arxiv_2009_04585_c2
import Mathlib

namespace ToricLiftW01

open OMA.S_arxiv_2009_04585_c2

lemma cramer (v₁ v₂ w : ℤ × ℤ) (a b : ℝ) (h1 : (w.1 : ℝ) = a * v₁.1 + b * v₂.1)
    (h2 : (w.2 : ℝ) = a * v₁.2 + b * v₂.2) :
    a * (det v₁ v₂ : ℝ) = ((w.1 * v₂.2 - w.2 * v₂.1 : ℤ) : ℝ) ∧
    b * (det v₁ v₂ : ℝ) = ((v₁.1 * w.2 - v₁.2 * w.1 : ℤ) : ℝ) := by
  unfold det; push_cast
  constructor
  · rw [h1, h2]; ring
  · rw [h1, h2]; ring

lemma divides_of_lift (v₁ v₂ e : ℤ × ℤ) (hd : det v₁ v₂ ≠ 0)
    (H : ∀ w : ℤ × ℤ, InCone v₁ v₂ w → Lifts v₁ v₂ w) :
    det v₁ v₂ ∣ e.1 * v₂.2 - e.2 * v₂.1 ∧ det v₁ v₂ ∣ v₁.1 * e.2 - v₁.2 * e.1 := by
  set d := det v₁ v₂ with hdd
  set na : ℤ := e.1 * v₂.2 - e.2 * v₂.1 with hna
  set nb : ℤ := v₁.1 * e.2 - v₁.2 * e.1 with hnb
  set M : ℕ := na.natAbs + nb.natAbs with hM
  set w : ℤ × ℤ := (e.1 + M * (v₁.1 + v₂.1), e.2 + M * (v₁.2 + v₂.2)) with hw
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have bound : ∀ n : ℤ, (n.natAbs : ℝ) ≤ M → 0 ≤ (n : ℝ) / d + M := by
    intro n hn
    have h1 : |(n : ℝ) / d| ≤ |(n : ℝ)| := by
      rw [abs_div]; exact div_le_self (abs_nonneg _) hd1
    have h2 : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 := neg_abs_le ((n : ℝ) / d)
    linarith
  have hcone : InCone v₁ v₂ w := by
    refine ⟨(na : ℝ) / d + M, (nb : ℝ) / d + M, bound na ?_, bound nb ?_, ?_, ?_⟩
    · rw [hM]; push_cast; linarith [(Nat.cast_nonneg (nb.natAbs) : (0 : ℝ) ≤ _)]
    · rw [hM]; push_cast; linarith [(Nat.cast_nonneg (na.natAbs) : (0 : ℝ) ≤ _)]
    · have key : ((na * v₁.1 + nb * v₂.1 : ℤ) : ℝ) = ((e.1 * d : ℤ) : ℝ) := by
        congr 1; rw [hna, hnb, hdd]; unfold det; ring
      push_cast at key
      have : ((na : ℝ) / d + M) * v₁.1 + ((nb : ℝ) / d + M) * v₂.1
          = ((na : ℝ) * v₁.1 + nb * v₂.1) / d + M * (v₁.1 + v₂.1) := by ring
      rw [this, key, mul_div_cancel_right₀ _ hdR, hw]; push_cast; ring
    · have key : ((na * v₁.2 + nb * v₂.2 : ℤ) : ℝ) = ((e.2 * d : ℤ) : ℝ) := by
        congr 1; rw [hna, hnb, hdd]; unfold det; ring
      push_cast at key
      have : ((na : ℝ) / d + M) * v₁.2 + ((nb : ℝ) / d + M) * v₂.2
          = ((na : ℝ) * v₁.2 + nb * v₂.2) / d + M * (v₁.2 + v₂.2) := by ring
      rw [this, key, mul_div_cancel_right₀ _ hdR, hw]; push_cast; ring
  obtain ⟨p, q, hp1, hp2⟩ := H w hcone
  have e1 : w.1 * v₂.2 - w.2 * v₂.1 = na + M * d := by
    rw [hw, hna, hdd]; unfold det; ring
  have e2 : v₁.1 * w.2 - v₁.2 * w.1 = nb + M * d := by
    rw [hw, hnb, hdd]; unfold det; ring
  have f1 : w.1 * v₂.2 - w.2 * v₂.1 = p * d := by
    rw [hp1, hp2, hdd]; unfold det; ring
  have f2 : v₁.1 * w.2 - v₁.2 * w.1 = q * d := by
    rw [hp1, hp2, hdd]; unfold det; ring
  constructor
  · have : na = (p - M) * d := by linarith
    exact ⟨p - M, by rw [this]; ring⟩
  · have : nb = (q - M) * d := by linarith
    exact ⟨q - M, by rw [this]; ring⟩

end ToricLiftW01

open OMA.S_arxiv_2009_04585_c2 ToricLiftW01 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585_c2.main := by
  intro v₁ v₂ hd
  constructor
  · intro H
    have A := divides_of_lift v₁ v₂ (1, 0) hd H
    have B := divides_of_lift v₁ v₂ (0, 1) hd H
    simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero, zero_sub] at A B
    have hy2 : det v₁ v₂ ∣ v₂.2 := A.1
    have hy1 : det v₁ v₂ ∣ v₁.2 := (dvd_neg).1 A.2
    have hx2 : det v₁ v₂ ∣ v₂.1 := (dvd_neg).1 B.1
    have hx1 : det v₁ v₂ ∣ v₁.1 := B.2
    have hdd : det v₁ v₂ * det v₁ v₂ ∣ det v₁ v₂ := by
      conv_rhs => rw [det]
      exact dvd_sub (mul_dvd_mul hx1 hy2) (mul_dvd_mul hy1 hx2)
    obtain ⟨k, hk⟩ := hdd
    have h1 : det v₁ v₂ * k = 1 := by
      have : det v₁ v₂ * (det v₁ v₂ * k) = det v₁ v₂ * 1 := by rw [mul_one]; linarith [hk]
      exact mul_left_cancel₀ hd (by rw [← mul_assoc]; linarith [this, hk])
    exact Int.eq_one_or_neg_one_of_mul_eq_one h1
  · intro hu w ⟨a, b, ha, hb, h1, h2⟩
    obtain ⟨ca, cb⟩ := cramer v₁ v₂ w a b h1 h2
    have hsq : (det v₁ v₂ : ℝ) * det v₁ v₂ = 1 := by
      rcases hu with h | h <;> rw [h] <;> norm_num
    set d := det v₁ v₂
    obtain ⟨A, hAd⟩ : ∃ A : ℤ, A = (w.1 * v₂.2 - w.2 * v₂.1) * d := ⟨_, rfl⟩
    obtain ⟨B, hBd⟩ : ∃ B : ℤ, B = (v₁.1 * w.2 - v₁.2 * w.1) * d := ⟨_, rfl⟩
    have hA : (A : ℝ) = a := by
      have : a = a * d * d := by rw [mul_assoc, hsq, mul_one]
      rw [this, ca, hAd]; push_cast; ring
    have hB : (B : ℝ) = b := by
      have : b = b * d * d := by rw [mul_assoc, hsq, mul_one]
      rw [this, cb, hBd]; push_cast; ring
    have hA0 : 0 ≤ A := by exact_mod_cast (hA ▸ ha)
    have hB0 : 0 ≤ B := by exact_mod_cast (hB ▸ hb)
    refine ⟨A.toNat, B.toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg hA0, Int.toNat_of_nonneg hB0]
      have : ((w.1 : ℤ) : ℝ) = ((A * v₁.1 + B * v₂.1 : ℤ) : ℝ) := by
        push_cast; rw [hA, hB]; exact h1
      exact_mod_cast this
    · rw [Int.toNat_of_nonneg hA0, Int.toNat_of_nonneg hB0]
      have : ((w.2 : ℤ) : ℝ) = ((A * v₁.2 + B * v₂.2 : ℤ) : ℝ) := by
        push_cast; rw [hA, hB]; exact h2
      exact_mod_cast this
