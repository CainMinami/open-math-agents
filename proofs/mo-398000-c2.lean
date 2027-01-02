import OMAStatements.S_mo_398000_c2
import Mathlib

open OMA.S_mo_398000_c2

open Classical in
private lemma H_eq (x y z : ℕ) :
    H x y z = ((Finset.Icc 1 x).filter (fun n => ∃ d : ℕ, d ∣ n ∧ y < d ∧ d ≤ z)).card := by
  unfold H; congr

private lemma window (x y z Δ : ℕ) (hyz : y < z) (hzΔ : z ≤ Δ) (hΔx : Δ ≤ x) :
    H (x - Δ) y z < H x y z := by
  rw [H_eq, H_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨z * (x / z), ?_, ?_⟩
    · have hz : 0 < z := by omega
      have h1 : z * (x / z) ≤ x := Nat.mul_div_le x z
      have h2 : x < z * (x / z) + z := by
        have := Nat.lt_mul_div_succ x hz
        rw [Nat.mul_succ] at this; exact this
      have h3 : 1 ≤ x / z := (Nat.one_le_div_iff hz).mpr (by omega)
      have h4 : z ≤ z * (x / z) := Nat.le_mul_of_pos_right z h3
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, h1⟩, ⟨z, dvd_mul_right _ _, hyz, le_rfl⟩⟩
    · have h2 : x < z * (x / z) + z := by
        have := Nat.lt_mul_div_succ x (show 0 < z by omega)
        rw [Nat.mul_succ] at this; exact this
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
      intro h
      omega
  · intro n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩

private lemma flat (y Δ : ℕ) (hΔ : Δ ≤ y) :
    H ((y + 1) ^ 2 + y - Δ) y (y + 1) = H ((y + 1) ^ 2 + y) y (y + 1) := by
  rw [H_eq, H_eq]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, ⟨d, ⟨k, rfl⟩, hd1, hd2⟩⟩
    have hd : d = y + 1 := by omega
    subst hd
    refine ⟨⟨h1, ?_⟩, ⟨y + 1, ⟨k, rfl⟩, hd1, hd2⟩⟩
    by_contra hc
    have e : (y + 1) ^ 2 = (y + 1) * (y + 1) := sq _
    have a1 : (y + 1) * (y + 1) < (y + 1) * k := by
      rw [e] at hc
      generalize (y + 1) * k = m at hc ⊢
      generalize (y + 1) * (y + 1) = s at hc ⊢
      omega
    have a2 : (y + 1) * k < (y + 1) * (y + 2) := by nlinarith
    have b1 := Nat.lt_of_mul_lt_mul_left a1
    have b2 := Nat.lt_of_mul_lt_mul_left a2
    omega

private lemma pos (y : ℕ) : 1 ≤ H ((y + 1) ^ 2 + y) y (y + 1) := by
  rw [H_eq]
  apply Finset.card_pos.mpr
  refine ⟨y + 1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, by nlinarith⟩, ⟨y + 1, dvd_rfl, by omega, le_rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_398000_c2.main := by
  refine ⟨window, fun y Δ _ hΔ => ⟨flat y Δ hΔ, pos y⟩, ?_⟩
  rintro ⟨c, hc, N, hN⟩
  set y := N + 2
  have h := hN ((y + 1) ^ 2 + y) y (y + 1) (N + 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by have hy : y = N + 2 := rfl; nlinarith)
  rw [← flat y (N + 1) (by omega), sub_self] at h
  have hH : (1 : ℝ) ≤ (H ((y + 1) ^ 2 + y - (N + 1)) y (y + 1) : ℝ) := by
    rw [flat y (N + 1) (by omega)]
    exact_mod_cast pos y
  have hx : (0 : ℝ) < (((y + 1) ^ 2 + y : ℕ) : ℝ) := by positivity
  have : 0 < c * ((N + 1 : ℕ) : ℝ) / (((y + 1) ^ 2 + y : ℕ) : ℝ) *
      (H ((y + 1) ^ 2 + y - (N + 1)) y (y + 1) : ℝ) := by
    apply mul_pos (div_pos (mul_pos hc (by positivity)) hx) (by linarith)
  rw [flat y (N + 1) (by omega)] at this h
  push_cast at this h
  linarith
