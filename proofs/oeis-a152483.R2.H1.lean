import OMAReductions.R_oeis_a152483_R2
import Mathlib

namespace OMA.P_oeis_a152483_R2_H1

open scoped BigOperators

lemma cos_two_mul_nat_pi (m : ℕ) : Real.cos (2 * (m : ℝ) * Real.pi) = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi = 2 * (k : ℝ) * Real.pi + 2 * Real.pi := by
      push_cast
      ring
    rw [h, Real.cos_add_two_pi, ih]

lemma sum_cos_range_eq_zero {n m : ℕ} (hn : 0 < n) (hm : ¬ (n ∣ m)) :
    ∑ t ∈ Finset.range n, Real.cos (2 * Real.pi * (t : ℝ) * (m : ℝ) / (n : ℝ)) = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * (m : ℂ) / (n : ℂ) * Complex.I)
  have hzn : z ^ n = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have h1 : (n : ℂ) * (2 * ↑Real.pi * ↑m / ↑n * Complex.I) = ↑m * (2 * ↑Real.pi * Complex.I) := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn0]
    rw [h1, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hz1 : z ≠ 1 := by
    intro h
    dsimp [z] at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk' : (m : ℂ) = (k : ℂ) * (n : ℂ) := by
      apply mul_right_cancel₀ hpi
      calc (m : ℂ) * (2 * ↑Real.pi * Complex.I)
          = (2 * ↑Real.pi * ↑m / ↑n * Complex.I) * ↑n := by field_simp [hn0]
        _ = (↑k * (2 * ↑Real.pi * Complex.I)) * ↑n := by rw [hk]
        _ = ↑k * ↑n * (2 * ↑Real.pi * Complex.I) := by ring
    have hkz : (m : ℤ) = k * (n : ℤ) := by
      exact_mod_cast hk'
    have hknonneg : 0 ≤ k := by
      nlinarith [ (by positivity : (0 : ℤ) < (n : ℤ)), (by positivity : (0 : ℤ) ≤ (m : ℤ)) ]
    lift k to ℕ using hknonneg
    have hmn : m = k * n := by exact_mod_cast hkz
    exact hm ⟨k, by linarith⟩
  have hsum : ∑ t ∈ Finset.range n, z ^ t = 0 := by
    rw [geom_sum_eq hz1, hzn, sub_self, zero_div]
  have hre : (∑ t ∈ Finset.range n, z ^ t).re = 0 := by
    rw [hsum, Complex.zero_re]
  rw [Complex.re_sum] at hre
  convert hre using 2 with t ht
  dsimp [z]
  rw [← Complex.exp_nat_mul]
  have harg : (t : ℂ) * (2 * ↑Real.pi * ↑m / ↑n * Complex.I) =
      ↑(2 * Real.pi * (t : ℝ) * (m : ℝ) / (n : ℝ)) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

end OMA.P_oeis_a152483_R2_H1

open OMA.P_oeis_a152483_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a152483_R2.H1 := by
  unfold OMA.R_oeis_a152483_R2.H1
  intro n hn he A hA hno
  let f : ℕ → ℝ := fun t =>
    ∑ a ∈ A, ∑ b ∈ A, Real.cos (2 * Real.pi * (t : ℝ) * ((a : ℝ) + (b : ℝ)) / (n : ℝ))
  change ∑ t ∈ ((Finset.range n).erase 0).erase (n / 2), f t = -2 * (A.card : ℝ) ^ 2
  have hfull : ∑ t ∈ Finset.range n, f t = 0 := by
    dsimp [f]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b hb
    have ha' := hA a ha
    have hb' := hA b hb
    have hab_ne : a + b ≠ n := hno a ha b hb
    have hndiv : ¬ (n ∣ a + b) := by
      rintro ⟨k, hk⟩
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith [ha'.2.1, hb'.2.1]
    have hcast : ∀ t : ℕ,
        Real.cos (2 * Real.pi * (t : ℝ) * ((a : ℝ) + (b : ℝ)) / (n : ℝ)) =
        Real.cos (2 * Real.pi * (t : ℝ) * ((a + b : ℕ) : ℝ) / (n : ℝ)) := by
      intro t
      rw [Nat.cast_add]
    simp_rw [hcast]
    exact sum_cos_range_eq_zero hn hndiv
  have hf0 : f 0 = (A.card : ℝ) ^ 2 := by
    dsimp [f]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    ring
  have hfn2 : f (n / 2) = (A.card : ℝ) ^ 2 := by
    dsimp [f]
    rcases he with ⟨k, rfl⟩
    have hk : 0 < k := by omega
    have hk2 : (k + k) / 2 = k := by omega
    rw [hk2]
    have hterm : ∀ a ∈ A, ∀ b ∈ A,
        Real.cos (2 * Real.pi * (k : ℝ) * ((a : ℝ) + (b : ℝ)) / ((k + k : ℕ) : ℝ)) = 1 := by
      intro a ha b hb
      rcases (hA a ha).2.2 with ⟨ma, rfl⟩
      rcases (hA b hb).2.2 with ⟨mb, rfl⟩
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have harg :
          2 * Real.pi * (k : ℝ) * (((2 * ma + 1 : ℕ) : ℝ) + ((2 * mb + 1 : ℕ) : ℝ)) /
            ((k + k : ℕ) : ℝ) =
          2 * ((ma + mb + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast
        have h2k : (k : ℝ) + (k : ℝ) ≠ 0 := by positivity
        field_simp [h2k]
        ring
      rw [harg]
      exact cos_two_mul_nat_pi (ma + mb + 1)
    have hsum1 : ∑ a ∈ A, ∑ b ∈ A,
        Real.cos (2 * Real.pi * (k : ℝ) * ((a : ℝ) + (b : ℝ)) / ((k + k : ℕ) : ℝ)) =
        ∑ a ∈ A, ∑ b ∈ A, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact hterm a ha b hb
    rw [hsum1]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hmem0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hmem2 : n / 2 ∈ (Finset.range n).erase 0 := by
    rcases he with ⟨k, hk⟩
    rw [Finset.mem_erase, Finset.mem_range]
    omega
  have herase1 := Finset.sum_erase_add (Finset.range n) f hmem0
  have herase2 := Finset.sum_erase_add ((Finset.range n).erase 0) f hmem2
  linarith
