import OMAReductions.R_oeis_a161847_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A161847 and https://oeis.org/A161846
-- Parent reduction by Zihanbubu, https://github.com/lefttosolve2/open-math-agents/pull/350336

/-!
# Prime mass between the two endpoints in A161847

H1 is the short-interval conjecture for the von Mangoldt function.
The other inputs concern the scale of the window and a finite comparison
with the Chebyshev theta function. Mathlib's uniform square-root bound
on psi minus theta removes all proper prime powers, even if clustered.

The count in the parent uses strict upper bounds. Both Chebyshev functions
include their right endpoint, so both evaluations are shifted down by one.
-/

namespace OMA.R_oeis_a161847_R1_H1_R1
open Filter Chebyshev OMA.S_oeis_a161847
open scoped Topology

/-- Mean von Mangoldt weight in the window tends to one. -/
def H1 : Prop :=
  let x (n : ℕ) := prime (n^2)
  let y (n : ℕ) := x n + 4 * prime n
  Tendsto (fun n => (psi ((y n : ℝ) - 1) - psi ((x n : ℝ) - 1)) /
    (4 * (prime n : ℝ))) atTop (𝓝 1)

/-- The square root of the upper endpoint is negligible on the window scale. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => Real.sqrt (prime (n^2) + 4 * prime n : ℕ) / prime n)
    atTop (𝓝 0)

/-- The logarithms of both endpoints are asymptotic to twice the mean prime spacing. -/
def H3 : Prop :=
  let x (n : ℕ) := prime (n^2)
  let y (n : ℕ) := x n + 4 * prime n
  Tendsto (fun n : ℕ => (n : ℝ) * Real.log (x n) / (2 * prime n)) atTop (𝓝 1) ∧
  Tendsto (fun n : ℕ => (n : ℝ) * Real.log (y n) / (2 * prime n)) atTop (𝓝 1)

/-- Bracket the sum of log p on the half-open interval [x,y). -/
def H4 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → x ≤ y →
    let d := (Nat.count Nat.Prime y : ℝ) - Nat.count Nat.Prime x
    let w := theta ((y : ℝ) - 1) - theta ((x : ℝ) - 1)
    d * Real.log x ≤ w ∧ w ≤ d * Real.log y

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a161847_R1.H1 := by
  rintro hψ hsmall ⟨hx, hy⟩ hfinite
  let x (n : ℕ) := prime (n^2)
  let y (n : ℕ) := x n + 4 * prime n
  let w (n : ℕ) := theta ((y n : ℝ) - 1) - theta ((x n : ℝ) - 1)
  let d (n : ℕ) := (Nat.count Nat.Prime (y n) : ℝ) - Nat.count Nat.Prime (x n)
  let t (n : ℕ) := w n / (4 * prime n)
  have hp (n : ℕ) : 0 < (prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime (n-1)).pos
  have x2 (n : ℕ) : 2 ≤ x n := (Nat.prime_nth_prime _).two_le
  have xy (n : ℕ) : x n ≤ y n := Nat.le_add_right _ _
  obtain ⟨B, hB⟩ := psi_sub_theta_le_mul_sqrt
  have err (z : ℕ → ℕ) (hz : ∀ n, z n ≤ y n) :
      Tendsto (fun n => (psi ((z n : ℝ) - 1) - theta ((z n : ℝ) - 1)) /
        (4 * prime n)) atTop (𝓝 0) := by
    have upper : Tendsto (fun n => |B| / 4 * (Real.sqrt (y n) / prime n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsmall.const_mul (|B| / 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper ?_ ?_
    · intro n
      exact div_nonneg (sub_nonneg.mpr (theta_le_psi _)) (by positivity)
    · intro n
      have bound : psi ((z n : ℝ) - 1) - theta ((z n : ℝ) - 1) ≤ |B| * Real.sqrt (y n) :=
        (hB _).trans (mul_le_mul (le_abs_self B)
          (Real.sqrt_le_sqrt ((sub_le_self _ zero_le_one).trans (by exact_mod_cast hz n)))
          (Real.sqrt_nonneg _) (abs_nonneg _))
      exact (div_le_div_of_nonneg_right bound (show (0:ℝ) ≤ 4 * prime n by positivity)).trans
        (le_of_eq (by ring))
  have ht : Tendsto t atTop (𝓝 1) := by
    have h := (hψ.sub (err y fun _ => le_rfl)).add (err x xy)
    rw [sub_zero, add_zero] at h
    apply h.congr'
    filter_upwards with n
    dsimp only [t, w, x, y]
    ring
  have lim (z : ℕ → ℕ)
      (hz : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (z n) / (2 * prime n)) atTop (𝓝 1)) :
      Tendsto (fun n => 2 * t n / ((n : ℝ) * Real.log (z n) / (2 * prime n)))
        atTop (𝓝 2) := by
    simpa only [mul_one, div_one, Pi.div_def] using (ht.const_mul 2).div hz (by norm_num)
  change Tendsto (fun n => d n / (n : ℝ)) atTop (𝓝 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim y hy) (lim x hx) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hlog : 0 < Real.log (y n) :=
      Real.log_pos (by exact_mod_cast (show 1 < y n from (x2 n).trans (xy n)))
    have hpn := hp n
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h : w n ≤ d n * Real.log (y n) := (hfinite _ _ (x2 n) (xy n)).2
    calc
      _ = w n / Real.log (y n) / (n : ℝ) := by dsimp only [t]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hlog).mpr h) hn'.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hlog : 0 < Real.log (x n) :=
      Real.log_pos (by exact_mod_cast (show 1 < x n from x2 n))
    have hpn := hp n
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h : d n * Real.log (x n) ≤ w n := (hfinite _ _ (x2 n) (xy n)).1
    calc
      _ ≤ w n / Real.log (x n) / (n : ℝ) :=
        div_le_div_of_nonneg_right ((le_div_iff₀ hlog).mpr h) hn'.le
      _ = _ := by dsimp only [t]; field_simp; ring

end OMA.R_oeis_a161847_R1_H1_R1
