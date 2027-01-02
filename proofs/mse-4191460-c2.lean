import OMAStatements.S_mse_4191460_c2
import Mathlib

namespace W4191460
open OMA.S_mse_4191460_c2 ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma abund (n d : ℕ) (hn0 : n ≠ 0) (hd : d ∣ n) : n / d * σ 1 d ≤ σ 1 n := by
  obtain ⟨t, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hn0
  have ht0 : t ≠ 0 := by rintro rfl; simp at hn0
  rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0), sigma_one_apply, sigma_one_apply,
    Finset.mul_sum]
  have hinj : Set.InjOn (fun e => t * e) (d.divisors : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht0) h
  have := Finset.sum_image (f := fun x : ℕ => x) hinj
  rw [← this]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  rw [Nat.mem_divisors] at he ⊢
  exact ⟨by rw [mul_comm d t]; exact mul_dvd_mul_left t he.1, hn0⟩

private lemma sq_le (m : ℕ) (hm : m ≠ 0) : σ 1 (m ^ 2) ≤ σ 1 m ^ 2 := by
  rw [sigma_one_apply, sigma_one_apply, sq, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hsub : (m * m).divisors ⊆ (m.divisors ×ˢ m.divisors).image (fun x => x.1 * x.2) := by
    intro f hf
    rw [Nat.mem_divisors] at hf
    obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp hf.1
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, hm⟩, Nat.mem_divisors.mpr ⟨hb, hm⟩⟩, rfl⟩
  calc ∑ f ∈ (m * m).divisors, f ≤ ∑ f ∈ (m.divisors ×ˢ m.divisors).image (fun x => x.1 * x.2), f :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ x ∈ m.divisors ×ˢ m.divisors, x.1 * x.2 :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

end W4191460

open scoped ArithmeticFunction.sigma in
open W4191460 in
theorem OMA.solution : type_of% @OMA.S_mse_4191460_c2.main := by
  intro p k m hp hp4 hk4 hcop hm hperf
  have hm0 : m ≠ 0 := hm.ne'
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hk1 : 1 ≤ k := by omega
  have hmul : σ 1 (p ^ k * m ^ 2) = σ 1 (p ^ k) * σ 1 (m ^ 2) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow k 2 hcop)
  have hgeo : (σ 1 (p ^ k) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (k + 1) - 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    push_cast
    exact geom_sum_mul (p : ℚ) (k + 1)
  have hlin : (m * σ 1 m : ℚ) ≤ σ 1 (m ^ 2) := by
    have := abund (m ^ 2) m (pow_ne_zero 2 hm0) (dvd_pow_self m two_ne_zero)
    rw [sq, Nat.mul_div_cancel _ hm, ← sq] at this
    exact_mod_cast this
  have hsq : (σ 1 (m ^ 2) : ℚ) ≤ (σ 1 m : ℚ) ^ 2 := by exact_mod_cast sq_le m hm0
  have he : (σ 1 (p ^ k) : ℚ) * σ 1 (m ^ 2) = 2 * ((p : ℚ) ^ k * (m : ℚ) ^ 2) := by
    have := congrArg (Nat.cast : ℕ → ℚ) (hmul.symm.trans hperf)
    push_cast at this
    exact this
  set S : ℚ := (σ 1 (p ^ k) : ℚ)
  set T : ℚ := (σ 1 (m ^ 2) : ℚ)
  set U : ℚ := (σ 1 m : ℚ)
  have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp5
  have hP1 : (p : ℚ) ≤ (p : ℚ) ^ k := by
    calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk1
  set P : ℚ := (p : ℚ) ^ k
  have hpk : (p : ℚ) ^ (k + 1) = p * P := by rw [pow_succ, mul_comm]
  rw [hpk] at hgeo
  have hMpos : (0 : ℚ) < m := by exact_mod_cast hm
  have hM2 : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  have hPpos : (0 : ℚ) < P := by linarith
  have hS4 : 4 * S < 5 * P := by nlinarith
  have hSP : P < S := by nlinarith
  have hSpos : 0 < S := by linarith
  have hT1 : 8 * (m : ℚ) ^ 2 < 5 * T := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hSpos.le]
  have hT2 : T < 2 * (m : ℚ) ^ 2 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hSpos.le]
  have hTpos : 0 < T := by linarith
  unfold OMA.S_mse_4191460_c2.abundancy
  push_cast
  have a1 : S / P < 5 / 4 := by rw [div_lt_iff₀ hPpos]; linarith
  have a2 : 8 / 5 < T / (m : ℚ) ^ 2 := by rw [lt_div_iff₀ hM2]; linarith
  have a3 : T / (m : ℚ) ^ 2 < 2 := by rw [div_lt_iff₀ hM2]; linarith
  have a4 : U / m ≤ T / (m : ℚ) ^ 2 := by
    rw [div_le_div_iff₀ hMpos hM2]; nlinarith
  have a5 : T / (m : ℚ) ^ 2 ≤ (U / m) ^ 2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_right hsq hM2.le
  exact ⟨a1, a2, a3, a4, a5, lt_of_lt_of_le a2 a5, lt_of_le_of_lt a4 a3⟩
