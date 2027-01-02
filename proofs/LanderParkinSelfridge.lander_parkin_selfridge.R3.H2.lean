import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R3
import Mathlib

/-
Proof of `LanderParkinSelfridge.lander_parkin_selfridge.R3.H2` (constant-side power-collapse
theorem: `n * a ^ k = m * b ^ k` with `a ≠ b` implies `k ≤ 2 ^ k ≤ max n m < n + m`).

Canceling `g = Nat.gcd a b` yields coprime `u = a / g`, `v = b / g` with `u ≠ v` and
`n * u ^ k = m * v ^ k`. Since `Nat.Coprime (u ^ k) (v ^ k)`, we have `v ^ k ∣ n` and
`u ^ k ∣ m`. Because `u ≠ v`, at least one of `u, v` is at least `2`, so
`k < 2 ^ k ≤ max (v ^ k) (u ^ k) ≤ max n m < n + m`, contradicting `n + m < k`.
-/

private lemma lt_two_pow : ∀ k : ℕ, k < 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := lt_two_pow k
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R3.H2 := by
  intro k n m x y _ hn hnm hlt hx hy hxy hcx hcy hsum
  let i0 : Fin n := ⟨0, hn⟩
  let j0 : Fin m := ⟨0, by omega⟩
  let a : ℕ := x i0
  let b : ℕ := y j0
  have ha : 0 < a := hx i0
  have hb : 0 < b := hy j0
  have hab : a ≠ b := hxy i0 j0
  have hL : ∑ i : Fin n, x i ^ k = n * a ^ k := by
    have : ∑ i : Fin n, x i ^ k = ∑ _i : Fin n, a ^ k :=
      Finset.sum_congr rfl fun i _ => by rw [hcx i i0]
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hR : ∑ j : Fin m, y j ^ k = m * b ^ k := by
    have : ∑ j : Fin m, y j ^ k = ∑ _j : Fin m, b ^ k :=
      Finset.sum_congr rfl fun j _ => by rw [hcy j j0]
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hL, hR] at hsum
  let g : ℕ := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let u : ℕ := a / g
  let v : ℕ := b / g
  have hu_mul : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hv_mul : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have huv_ne : u ≠ v := by
    intro heq
    apply hab
    rw [← hu_mul, ← hv_mul, heq]
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_pow : (u ^ k).Coprime (v ^ k) := (hcop.pow_left k).pow_right k
  have hred : n * u ^ k = m * v ^ k := by
    have hmul : g ^ k * (n * u ^ k) = g ^ k * (m * v ^ k) := by
      calc g ^ k * (n * u ^ k) = n * (g * u) ^ k := by rw [mul_pow]; ring
        _ = n * a ^ k := by rw [hu_mul]
        _ = m * b ^ k := hsum
        _ = m * (g * v) ^ k := by rw [hv_mul]
        _ = g ^ k * (m * v ^ k) := by rw [mul_pow]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) hmul
  have hv_dvd_n : v ^ k ∣ n := by
    have h1 : v ^ k ∣ n * u ^ k := ⟨m, by rw [hred, mul_comm]⟩
    exact hcop_pow.symm.dvd_of_dvd_mul_right h1
  have hu_dvd_m : u ^ k ∣ m := by
    have h1 : u ^ k ∣ m * v ^ k := ⟨n, by rw [← hred, mul_comm]⟩
    exact hcop_pow.dvd_of_dvd_mul_right h1
  have h2k : k < 2 ^ k := lt_two_pow k
  have hge2 : 2 ≤ u ∨ 2 ≤ v := by omega
  rcases hge2 with hu2 | hv2
  · have hle1 : 2 ^ k ≤ u ^ k := Nat.pow_le_pow_left hu2 k
    have hle2 : u ^ k ≤ m := Nat.le_of_dvd (by omega) hu_dvd_m
    omega
  · have hle1 : 2 ^ k ≤ v ^ k := Nat.pow_le_pow_left hv2 k
    have hle2 : v ^ k ≤ n := Nat.le_of_dvd hn hv_dvd_n
    omega
