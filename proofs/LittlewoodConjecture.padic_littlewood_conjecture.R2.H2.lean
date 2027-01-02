import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R2
import Mathlib.NumberTheory.Padics.PadicNorm

/-
Proof of H2 of LittlewoodConjecture.padic_littlewood_conjecture.R2:
de Mathan-Teulie rational `×p`-orbit accumulation theorem.
If there exists `q ≥ 1` such that `distToNearestInt ((p^k * q) * α)` becomes arbitrarily
small for arbitrarily large `k`, then for `n = p^k * q` we have
`n * |n|_p = (p^k * q) * (p^{-k} * |q|_p) = q * |q|_p ≤ q`,
so choosing `k ≥ N₀` with `distToNearestInt ((p^k * q) * α) < ε / q` yields
`n ≥ N₀` and `n * |n|_p * distToNearestInt (n * α) ≤ ε`.
-/

open Filter

private lemma distToNearestInt_nonneg_p2h2 (x : ℝ) : 0 ≤ distToNearestInt x :=
  abs_nonneg _

private lemma liminf_eq_zero_of_frequently_le_p2h2 (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ≤ ε) :
    atTop.liminf f = 0 := by
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hf0)⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) f := by
    refine ⟨1, fun b hb => ?_⟩
    rw [eventually_map, eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    obtain ⟨n, hn, hfn⟩ := hfreq 1 one_pos N
    exact le_trans (hN n hn) hfn
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le (frequently_atTop.mpr (hfreq ε hε)) hbdd
  · exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall hf0)

private lemma padicNorm_prime_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicNorm p ((p ^ k : ℕ) : ℚ) = ((p : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hcast : ((p ^ (k + 1) : ℕ) : ℚ) = ((p ^ k : ℕ) : ℚ) * (p : ℚ) := by
      push_cast
      rw [pow_succ]
    rw [hcast, padicNorm.mul, ih, padicNorm.padicNorm_p hp1, pow_succ, mul_inv]

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R2.H2 := by
  intro α p hp _ _ _ ⟨q, hq1, horb⟩
  have : Fact p.Prime := ⟨hp⟩
  apply liminf_eq_zero_of_frequently_le_p2h2
  · intro n
    have hpn : (0 : ℝ) ≤ (padicNorm p (n : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpn) (distToNearestInt_nonneg_p2h2 _)
  · intro ε hε N₀
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hεq : 0 < ε / (q : ℝ) := div_pos hε hq_pos
    obtain ⟨k, hkN, hklt⟩ := horb (ε / (q : ℝ)) hεq N₀
    let n : ℕ := p ^ k * q
    have hn_ge : N₀ ≤ n := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have h3 : p ^ k ≤ p ^ k * q := Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [n]
      omega
    have hpn_bound : (padicNorm p (n : ℚ) : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ := by
      have hqnorm : padicNorm p (n : ℚ) ≤ ((p : ℚ) ^ k)⁻¹ := by
        have hcast : (n : ℚ) = ((p ^ k : ℕ) : ℚ) * (q : ℚ) := by
          dsimp only [n]
          push_cast
          rfl
        rw [hcast, padicNorm.mul, padicNorm_prime_pow p k]
        have hqle : padicNorm p (q : ℚ) ≤ 1 := padicNorm.of_nat q
        have hinv_nn : (0 : ℚ) ≤ ((p : ℚ) ^ k)⁻¹ :=
          inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg p) k)
        calc ((p : ℚ) ^ k)⁻¹ * padicNorm p (q : ℚ)
            ≤ ((p : ℚ) ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hqle hinv_nn
          _ = ((p : ℚ) ^ k)⁻¹ := mul_one _
      have hq_real : (padicNorm p (n : ℚ) : ℝ) ≤ ((((p : ℚ) ^ k)⁻¹ : ℚ) : ℝ) :=
        Rat.cast_le.mpr hqnorm
      simpa using hq_real
    have hpk_ne : ((p : ℝ) ^ k) ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hnp_le : (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) ≤ (q : ℝ) := by
      have hn_cast : (n : ℝ) = (p : ℝ) ^ k * (q : ℝ) := by
        dsimp only [n]
        push_cast
        rfl
      calc (n : ℝ) * (padicNorm p (n : ℚ) : ℝ)
          ≤ (n : ℝ) * ((p : ℝ) ^ k)⁻¹ :=
            mul_le_mul_of_nonneg_left hpn_bound (Nat.cast_nonneg n)
        _ = (p : ℝ) ^ k * (q : ℝ) * ((p : ℝ) ^ k)⁻¹ := by rw [hn_cast]
        _ = (q : ℝ) := by field_simp [hpk_ne]
    refine ⟨n, hn_ge, ?_⟩
    have hdist_le : distToNearestInt ((n : ℝ) * α) ≤ ε / (q : ℝ) := hklt.le
    calc (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) * distToNearestInt ((n : ℝ) * α)
        ≤ (q : ℝ) * distToNearestInt ((n : ℝ) * α) :=
          mul_le_mul_of_nonneg_right hnp_le (distToNearestInt_nonneg_p2h2 _)
      _ ≤ (q : ℝ) * (ε / (q : ℝ)) := mul_le_mul_of_nonneg_left hdist_le hq_pos.le
      _ = ε := mul_div_cancel₀ ε hq_pos.ne'
