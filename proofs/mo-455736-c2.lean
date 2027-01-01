import OMAStatements.S_mo_455736_c2
import Mathlib

namespace P455736

lemma small_of_dvd (q : ℕ) (v : ℤ) (hb : |v| < q) (hdvd : (q : ℤ) ∣ v) : v = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · ring
  · exfalso
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs (by omega)
    have hq : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    have hle : (q : ℤ) ≤ |(q : ℤ) * k| := by
      rw [abs_mul, Int.abs_natCast]
      nlinarith
    have : |(q : ℤ) * k| < (q : ℤ) := hb
    omega

lemma hg (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (X Y q : ℕ) (x₀ y₀ : ℤ)
    (hx : |x₀| ≤ (X : ℤ)) (hy : |y₀| ≤ (Y : ℤ))
    (hsmall : (∑ m ∈ s, |c m| * (X : ℤ) ^ m.1 * (Y : ℤ) ^ m.2) < q)
    (hdvd : (q : ℤ) ∣ ∑ m ∈ s, c m * x₀ ^ m.1 * y₀ ^ m.2) :
    ∑ m ∈ s, c m * x₀ ^ m.1 * y₀ ^ m.2 = 0 := by
  refine small_of_dvd q _ ?_ hdvd
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ hsmall)
  refine Finset.sum_le_sum fun m _ => ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  have h1 : |x₀| ^ m.1 ≤ (X : ℤ) ^ m.1 := pow_le_pow_left₀ (abs_nonneg _) hx _
  have h2 : |y₀| ^ m.2 ≤ (Y : ℤ) ^ m.2 := pow_le_pow_left₀ (abs_nonneg _) hy _
  calc |c m| * |x₀| ^ m.1 * |y₀| ^ m.2 ≤ |c m| * (X : ℤ) ^ m.1 * |y₀| ^ m.2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |c m| * (X : ℤ) ^ m.1 * (Y : ℤ) ^ m.2 := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma shape (a : ℕ → ℤ) (X Y q : ℕ) (x₀ y₀ : ℤ) (hx : |x₀| ≤ (X : ℤ)) (hy : |y₀| ≤ (Y : ℤ))
    (hsmall : (X : ℤ) ^ 2 * Y + ∑ i ∈ Finset.range 5, |a i| * (X : ℤ) ^ i < q)
    (hdvd : (q : ℤ) ∣ x₀ ^ 2 * y₀ - ∑ i ∈ Finset.range 5, a i * x₀ ^ i) :
    x₀ ^ 2 * y₀ = ∑ i ∈ Finset.range 5, a i * x₀ ^ i := by
  rw [← sub_eq_zero]
  refine small_of_dvd q _ ?_ hdvd
  have h1 : |x₀ ^ 2 * y₀| ≤ (X : ℤ) ^ 2 * Y := by
    rw [abs_mul, abs_pow]
    have := pow_le_pow_left₀ (abs_nonneg x₀) hx 2
    have h2 : |y₀| ≤ (Y : ℤ) := hy
    have : (0 : ℤ) ≤ |y₀| := abs_nonneg _
    nlinarith [abs_nonneg x₀, pow_nonneg (abs_nonneg x₀) 2]
  have h2 : |∑ i ∈ Finset.range 5, a i * x₀ ^ i| ≤ ∑ i ∈ Finset.range 5, |a i| * (X : ℤ) ^ i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
  have := abs_sub (x₀ ^ 2 * y₀) (∑ i ∈ Finset.range 5, a i * x₀ ^ i)
  omega

end P455736

theorem OMA.solution : type_of% @OMA.S_mo_455736_c2.main := ⟨P455736.hg, P455736.shape⟩
