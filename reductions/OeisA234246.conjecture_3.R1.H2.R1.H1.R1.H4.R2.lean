import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1
import Mathlib

/-! Bounding the contribution of proper prime powers to a short Goldbach sum. -/

open ArithmeticFunction

namespace OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2

def H1 : Prop :=
  ∀ e : ℕ,
    ∃ B : Finset ℕ, B.card ≤ (Nat.sqrt e + 1) * (Nat.log 2 e + 1) ∧
      ∀ n : ℕ, n ≤ e → Λ n ≠ 0 → ¬n.Prime → n ∈ B

def H2 : Prop :=
    ∀ (e : ℕ) (S B : Finset ℕ) (w : ℕ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ n ∈ S, n ≤ e) → (∀ n ∈ S, w n ≤ L) →
      2 * (B.card : ℝ) * L < ∑ n ∈ S, w n →
      ∃ n ∈ S, n ∉ B ∧ e - n ∉ B ∧ 0 < w n

def H3 : Prop :=
  ∀ e : ℕ, 4000000000000000000 < e → Even e → 3 ∣ e →
    2 * (((Nat.sqrt e + 1) * (Nat.log 2 e + 1) : ℕ) : ℝ) * (Real.log e) ^ 2 <
      ∑ n ∈ Finset.Icc 1 ((e - 1) / 16), Λ n * Λ (e - n)

theorem main : H1 → H2 → H3 → OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1.H4 := by
  intro hcover hextract hcorr e he hev _ h3
  obtain ⟨B, hcard, hbad⟩ := hcover e
  let S := Finset.Icc 1 ((e - 1) / 16)
  let w := fun n : ℕ => Λ n * Λ (e - n)
  have hsmall (n : ℕ) (hn : n ∈ S) : 1 ≤ n ∧ 16 * n < e := by
    have := Finset.mem_Icc.mp hn
    omega
  have hw (n : ℕ) (hn : n ∈ S) : w n ≤ (Real.log e) ^ 2 := by
    have h := hsmall n hn
    have hlog (k : ℕ) (hk : 0 < k) (hke : k ≤ e) : Λ k ≤ Real.log e :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hke))
    rw [pow_two]
    exact mul_le_mul (hlog n (by omega) (by omega)) (hlog (e - n) (by omega) (by omega))
      vonMangoldt_nonneg (vonMangoldt_nonneg.trans (hlog n (by omega) (by omega)))
  have hsum : 2 * (B.card : ℝ) * (Real.log e) ^ 2 < ∑ n ∈ S, w n := by
    apply lt_of_le_of_lt _ (hcorr e he hev h3)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)) (sq_nonneg _)
  obtain ⟨n, hn, hnB, hmB, hpos⟩ := hextract e S B w _ (sq_nonneg _)
    (fun n hn => by
      have := hsmall n hn
      omega) hw hsum
  have h := hsmall n hn
  have hne : Λ n * Λ (e - n) ≠ 0 := ne_of_gt hpos
  have hnP : n.Prime := by
    by_contra hnp
    exact hnB (hbad n (by omega) (left_ne_zero_of_mul hne) hnp)
  have hmP : (e - n).Prime := by
    by_contra hmp
    exact hmB (hbad (e - n) (by omega) (right_ne_zero_of_mul hne) hmp)
  exact ⟨n, e - n, hnP, hmP, by omega, by omega, Or.inr h.2⟩

end OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2
