import OMAStatements.S_arxiv_2502_20935_c2
import Mathlib

namespace MoMArx250220935

open OMA.S_arxiv_2502_20935_c2

lemma sound (n x₀ t₀ q : ℕ) (hn : 0 < n) (hx : 0 < x₀) (ht : 0 < t₀) (hlt : n < 4 * x₀)
    (hsq : SqCond n x₀ t₀ q) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (y : ℤ) = (4 * x₀ - n) * t₀ + q ∧ (z : ℤ) = (4 * x₀ - n) * t₀ - q ∧
      (4 : ℚ) / n = 1 / x₀ + 1 / y + 1 / z := by
  unfold SqCond at hsq
  set a : ℤ := 4 * (x₀ : ℤ) - n with ha
  have ha0 : 0 < a := by rw [ha]; omega
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hxz : (0 : ℤ) < x₀ := by exact_mod_cast hx
  have htz : (0 : ℤ) < t₀ := by exact_mod_cast ht
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hat : 0 < a * t₀ := mul_pos ha0 htz
  have hprod : 0 < 2 * (n : ℤ) * x₀ * t₀ := by positivity
  have hZ : (q : ℤ) < a * t₀ := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  refine ⟨(a * t₀ + q).toNat, (a * t₀ - q).toNat, by omega, by omega, by omega, by omega, ?_⟩
  have e1 : (((a * t₀ + q).toNat : ℕ) : ℤ) = a * t₀ + q := Int.toNat_of_nonneg (by omega)
  have e2 : (((a * t₀ - q).toNat : ℕ) : ℤ) = a * t₀ - q := Int.toNat_of_nonneg (by omega)
  set Y := (a * t₀ + q).toNat
  set Z := (a * t₀ - q).toNat
  have hYZ : (Y : ℤ) * Z = 2 * n * x₀ * t₀ := by rw [e1, e2]; linear_combination hsq
  have hsum : (Y : ℤ) + Z = 2 * a * t₀ := by rw [e1, e2]; ring
  have hYZq : (Y : ℚ) * Z = 2 * n * x₀ * t₀ := by exact_mod_cast hYZ
  have hsumq : (Y : ℚ) + Z = 2 * (4 * x₀ - n) * t₀ := by
    have : ((Y : ℤ) : ℚ) + ((Z : ℤ) : ℚ) = ((2 * a * t₀ : ℤ) : ℚ) := by exact_mod_cast hsum
    rw [ha] at this
    push_cast at this
    exact this
  have hY : (0 : ℚ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hZ' : (0 : ℚ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hxq : (0 : ℚ) < x₀ := by exact_mod_cast hx
  have htq : (0 : ℚ) < t₀ := by exact_mod_cast ht
  rw [div_add_div _ _ hxq.ne' hY.ne', div_add_div _ _ (by positivity) hZ'.ne',
    div_eq_div_iff hnq.ne' (by positivity)]
  have : (4 : ℚ) * (x₀ * Y * Z) - (((1 * Y + x₀ * 1) * Z + x₀ * Y * 1) * n) =
      ((4 * x₀ - n) * (Y * Z) - n * x₀ * (Y + Z)) := by ring
  rw [← sub_eq_zero, this, hYZq, hsumq]
  ring

lemma wit (n : ℕ) (hn : 2 ≤ n) (hc : Covered n) :
    ∃ x₀ t₀ q : ℕ, 0 < x₀ ∧ 0 < t₀ ∧ n < 4 * x₀ ∧ SqCond n x₀ t₀ q := by
  unfold Covered at hc
  unfold SqCond
  rcases hc with h | h | h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    refine ⟨k, 1, 0, by omega, by omega, by omega, ?_⟩
    push_cast; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
    refine ⟨m + 1, 2 * (4 * m + 3) * (m + 1), 0, by omega, by positivity, by omega, ?_⟩
    push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 20 * j + 5 := ⟨n / 20, by omega⟩
    refine ⟨5 * j + 2, 2 * (4 * j + 1) * (5 * j + 2), 4 * (4 * j + 1) * (5 * j + 2),
      by omega, by positivity, by omega, ?_⟩
    push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 20 * j + 17 := ⟨n / 20, by omega⟩
    refine ⟨5 * j + 5, 2 * (20 * j + 17) * (j + 1), 4 * (20 * j + 17) * (j + 1),
      by omega, by positivity, by omega, ?_⟩
    push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 16 * j + 13 := ⟨n / 16, by omega⟩
    refine ⟨4 * j + 4, (16 * j + 13) * (j + 1), (16 * j + 13) * (j + 1),
      by omega, by positivity, by omega, ?_⟩
    push_cast; ring

end MoMArx250220935

open MoMArx250220935 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_20935_c2.main := by
  refine ⟨sound, wit, ?_⟩
  intro n hn hc
  obtain ⟨x₀, t₀, q, hx, ht, hlt, hsq⟩ := wit n hn hc
  obtain ⟨y, z, hy, hz, -, -, h⟩ := sound n x₀ t₀ q (by omega) hx ht hlt hsq
  exact ⟨x₀, y, z, hx, hy, hz, h⟩
