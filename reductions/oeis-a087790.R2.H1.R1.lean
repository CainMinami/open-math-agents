import OMAReductions.R_oeis_a087790_R2
import Mathlib

/-! For the centered return sum only block endpoints matter. Each intervening
interval has at most two surviving branches at every step, so its negative
part is bounded even though positive return times have no pointwise bound. -/
namespace OMA.R_oeis_a087790_R2_H1_R1

open OMA.S_oeis_a087790 Finset

def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℤ, (∀ n, -4 ≤ T 0 n) →
    (∀ h n, T (h+1) n = if 3∣n then 0 else T h ((4*n+2)/3)) →
    ∀ h x L : ℕ, L ≤ 3^h → -(4*(2:ℤ)^h) ≤ ∑ i ∈ range L, T h (x+i)

def H2 : Prop :=
  ∀ (f : ℕ → ℤ) (m N : ℕ) (D A : ℤ), 0 < m →
    (∀ x l, l ≤ m → -D ≤ ∑ i ∈ range l, f (x+i)) →
    (∀ q, m*q ≤ N+m → N ≤ m*q+m → |∑ i ∈ range (m*q), f i| ≤ A) →
    |∑ i ∈ range N, f i| ≤ A+D

def H3 : Prop :=
  let T : ℕ → ℕ → ℤ := Nat.rec (fun m => b m-3) (fun _ prev n =>
    if 3∣n then 0 else prev ((4*n+2)/3))
  ∃ C : ℕ, ∀ h q : ℕ, 3^h*q ≤ 4^(h+1) + 3^h → 4^h ≤ 3^h*q + 3^h →
    |∑ i ∈ range (3^h*q), T h i| ≤ (C:ℤ)*2^h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087790_R2.H1 := by
  intro h1 h2 h3
  let T : ℕ → ℕ → ℤ := Nat.rec (fun m => b m-3) (fun _ prev n =>
    if 3∣n then 0 else prev ((4*n+2)/3))
  obtain ⟨C,hb⟩ := h3
  have hz (n : ℕ) : -4 ≤ T 0 n := by
    change -4 ≤ b n - 3
    have := OMA.R_oeis_a087790_R2.recursion.1 n
    omega
  have hi := h1 T hz (fun _ _ => rfl)
  unfold OMA.R_oeis_a087790_R2.H1
  apply Asymptotics.IsBigO.of_bound (2*((C:ℝ)+4))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  let h := Nat.log 4 (n+1)
  have hl : 4^h ≤ n+1 := Nat.pow_log_le_self _ (by omega)
  have hu : n+1 ≤ 4^(h+1) := (Nat.lt_pow_succ_log_self (by decide : 1<4) (n+1)).le
  have he := h2 (T h) (3^h) (n+1) (4*2^h) ((C:ℤ)*2^h) (by positivity)
    (hi h) (fun q l u => hb h q (by omega) (by omega))
  rw [← add_mul] at he
  have hr : |((∑ i ∈ range (n+1), T h i : ℤ) : ℝ)| ≤ ((C:ℝ)+4)*2^h := by
    exact_mod_cast he
  have hp : ((2:ℝ)^h)^2 ≤ (n:ℝ)+1 := by
    rw [← pow_mul, mul_comm h 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast hl
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (2:ℝ)^h ≤ 2*Real.sqrt n := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity), Real.sqrt_nonneg (n:ℝ)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply hr.trans
  convert mul_le_mul_of_nonneg_left hs (show 0 ≤ (C:ℝ)+4 by positivity) using 1
  ring

end OMA.R_oeis_a087790_R2_H1_R1
