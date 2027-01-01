import OMAStatements.S_oeis_a161846
import Mathlib

/-!
# A161846: forcing the only possible limit by elementary growth bounds

Chebyshev bounds suffice to show that the quotient cannot eventually
stay strictly on either side of 4 by a fixed margin. This does not use
a prime number theorem in short intervals.
-/
-- Credit: @kumagi

namespace OMA.R_oeis_a161846_R2
open OMA.S_oeis_a161846 Filter Topology Real

lemma index_bound (n : ℕ) : (n : ℝ) + 1 ≤ prime n := by
  have := Nat.add_two_le_nth_prime (n-1)
  unfold prime
  exact_mod_cast (show n + 1 ≤ Nat.nth Nat.Prime (n-1) by omega)

lemma pmono : Monotone prime := by
  intro a b hab
  exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (Nat.sub_le_sub_right hab 1)

lemma count_index {n : ℕ} (hn : 1 ≤ n) : Nat.primeCounting (prime n) = n := by
  have h : Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1) + 1) = n-1+1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime _
  exact h.trans (Nat.sub_add_cancel hn)

/-- Coarse constants only. For the upper bound, use the tangent estimate
for log at 8n to absorb the term involving the unknown prime. -/
lemma coarse : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * log n ≤ 5 * prime n ∧ (prime n : ℝ) ≤ 16 * (n * log n) := by
  have ht : Tendsto (fun n : ℕ => (prime n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [index_bound n] : ∀ n : ℕ, (n : ℝ) ≤ prime n)
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8,
    ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))] with n hn h
  have hc := count_index (show 1 ≤ n by omega)
  rw [Nat.floor_natCast, hc] at h
  have hx : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hi := index_bound n
  have hp : 1 < (prime n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog := log_pos hp
  constructor
  · have h₁ := (le_div_iff₀ hlog).mp h
    have h₂ := mul_le_mul_of_nonneg_left (log_le_log hn0 (by linarith : (n : ℝ) ≤ prime n))
      hn0.le
    nlinarith [mul_le_mul_of_nonneg_right (log_le_self (show (0:ℝ) ≤ 4 by norm_num))
      (show (0:ℝ) ≤ prime n by positivity)]
  · have hg := Chebyshev.pi_ge (prime n)
    rw [hc, div_le_iff₀ hlog] at hg
    have hplus : log ((prime n : ℝ) + 1) ≤ 2 * log (prime n) := by
      have hl := log_le_log (by positivity : 0 < (prime n : ℝ) + 1)
        (show (prime n : ℝ) + 1 ≤ (prime n : ℝ)^2 by nlinarith)
      simpa [log_pow] using hl
    have hfirst : (prime n : ℝ) / 2 ≤ 2 * n * log (prime n) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
        (show 0 ≤ (prime n : ℝ) by positivity)]
    have htan := log_le_self (show 0 ≤ (prime n : ℝ) / (8 * n) by positivity)
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hn0.ne',
      le_div_iff₀ (by positivity)] at htan
    nlinarith [mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 8) hx) hn0.le]

/-- Discrete derivative of x log x along squares, with explicit error. -/
lemma derivative {n : ℕ} (hn : 1 ≤ n) :
    let W := fun k : ℕ => (k : ℝ) * log k
    |W ((n+1)^2) - W (n^2) - 4 * W n| ≤ 10 * n := by
  intro W
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have hlo := log_nonneg hx
  have hle := log_le_self h0.le
  have h₁ := log_le_log h0 (show (n : ℝ) ≤ n+1 by linarith)
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ)+1)/n)
  rw [log_div (by positivity) h0.ne', le_sub_iff_add_le] at h₂
  have h₃ : ((n : ℝ)+1)^2 * (log ((n : ℝ)+1) - log n) ≤ 4 * n := by
    have h₄ := (le_div_iff₀ h0).mp h₂
    nlinarith [mul_le_mul_of_nonneg_left
      (show (log ((n : ℝ)+1) - log n) * n ≤ 1 by linarith) h0.le,
      mul_le_mul_of_nonneg_right (show ((n : ℝ)+1)^2 ≤ 4 * (n : ℝ)^2 by nlinarith)
        (sub_nonneg.mpr h₁)]
  unfold W
  push_cast
  rw [log_pow, log_pow]
  norm_num
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg ((n : ℝ)+1)) (sub_nonneg.mpr h₁)]

lemma drift (u : ℕ → ℝ) (h : ∀ᶠ n in atTop, u n + 1 ≤ u (n+1)) :
    ∀ᶠ n in atTop, 0 ≤ u n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨M, hM⟩ := exists_nat_gt (-u N)
  filter_upwards [eventually_ge_atTop (N+M)] with n hn
  have aux : ∀ i : ℕ, u N + i ≤ u (N+i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add ih (le_refl (1 : ℝ))).trans (hN (N+i) (by omega))
  have hm : (M : ℝ) ≤ (↑(n-N : ℕ) : ℝ) := by exact_mod_cast (show M ≤ n-N by omega)
  have hw := aux (n-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at hw
  linarith

set_option maxHeartbeats 1000000 in
/-- Propagate a lower comparison across the square map. The quadratic
reserve absorbs both rounding to an adjacent square and either sign of b.
This works for increasing F and for decreasing F. -/
lemma lift_lower (F : ℕ → ℝ) (hm : Monotone F ∨ Antitone F)
    (b e : ℝ) (he : 0 < e) :
    let W := fun k : ℕ => (k : ℝ) * log k
    (∀ᶠ n in atTop, (4*b + e) * W n ≤ F ((n+1)^2) - F (n^2)) →
    ∀ᶠ n in atTop, b * W n ≤ F n := by
  intro W h
  let u := fun n : ℕ => F (n^2) - b * W (n^2) - 14 * |b| * (n : ℝ)^2
  have hu : ∀ᶠ n in atTop, 0 ≤ u n := by
    apply drift
    have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [h, eventually_ge_atTop 1, hl.eventually
      (eventually_ge_atTop ((52 * |b| + 1) / e))] with n hn hn1 hlog
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have ha : |W ((n+1)^2) - W (n^2) - 4 * W n| ≤ 10 * n := derivative hn1
    have hb := mul_le_mul_of_nonneg_left ha (abs_nonneg b)
    rw [← abs_mul] at hb
    have ht : (52 * |b| + 1) * n ≤ e * W n := by
      have hc := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hlog)
        (show 0 ≤ (n : ℝ) by positivity)
      unfold W
      linarith
    unfold u
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [hx, hn, ht, (abs_le.mp hb).2,
      mul_le_mul_of_nonneg_left hx (abs_nonneg b)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_ge_atTop ((N+1)*(N+1))] with m hm'
  let n := Nat.sqrt m
  have hn : N+1 ≤ n := Nat.le_sqrt.mpr hm'
  have hn1 : 1 ≤ n := by omega
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : n^2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
  have hR : m ≤ (n+1)^2 := (Nat.lt_succ_sqrt' m).le
  have wm {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : W i ≤ W j := by
    have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h₂ : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact mul_le_mul h₂ (log_le_log (by linarith) h₂)
      (log_nonneg h₁) (by positivity)
  have hA := wm (show 1 ≤ n^2 by nlinarith) hL
  have hB := wm (show 1 ≤ m by nlinarith) hR
  have bound : W ((n+1)^2) - W (n^2) ≤ 14 * (n : ℝ)^2 := by
    have ha : |W ((n+1)^2) - W (n^2) - 4 * W n| ≤ 10 * n := derivative hn1
    have hc : W n ≤ (n : ℝ)^2 := by
      unfold W
      nlinarith [log_le_self (show 0 ≤ (n : ℝ) by positivity)]
    nlinarith [(abs_le.mp ha).2]
  obtain ⟨i, hi, hi', hfi⟩ :
      ∃ i, n ≤ i ∧ i ≤ n+1 ∧ F (i^2) ≤ F m := by
    rcases hm with hm | hm
    · exact ⟨n, le_rfl, by omega, hm hL⟩
    · exact ⟨n+1, by omega, le_rfl, hm hR⟩
  have hw : |W m - W (i^2)| ≤ 14 * (i : ℝ)^2 := by
    have hsq : (n : ℝ)^2 ≤ (i : ℝ)^2 := by gcongr
    have hcases : i = n ∨ i = n+1 := by omega
    rcases hcases with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have hb := mul_le_mul_of_nonneg_left hw (abs_nonneg b)
  rw [← abs_mul] at hb
  have hiu := hN i (by omega)
  unfold u at hiu
  linarith [(abs_le.mp hb).2]

/-- Uniform excess in the difference inequality contradicts even very
weak two-sided bounds. Each iteration improves the coefficient by e/8. -/
lemma impossible (F : ℕ → ℝ) (hm : Monotone F ∨ Antitone F)
    (e : ℝ) (he : 0 < e) :
    let W := fun k : ℕ => (k : ℝ) * log k
    (∀ᶠ n in atTop, |F n| ≤ 16 * W n) →
    (∀ᶠ n in atTop, 4 * F n + e * W n ≤ F ((n+1)^2) - F (n^2)) → False := by
  intro W hbd h
  have iter (j : ℕ) : ∀ᶠ n in atTop, (-16 + j * e / 8) * W n ≤ F n := by
    induction j with
    | zero =>
      filter_upwards [hbd] with n hn
      push_cast
      linarith [(abs_le.mp hn).1]
    | succ j ih =>
      apply lift_lower F hm _ (e / 2) (by positivity)
      filter_upwards [h, ih] with n hn hi
      rw [Nat.cast_succ]
      unfold W at *
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (256/e)
  have hbig := (div_lt_iff₀ he).mp hj
  obtain ⟨n, hn, hu, hl⟩ :=
    ((eventually_ge_atTop 2).and (hbd.and (iter j))).exists
  have hw : 0 < W n := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact mul_pos (by linarith) (log_pos hn')
  linarith [mul_lt_mul_of_pos_right hbig hw, (abs_le.mp hu).2]

/-- No fixed positive separation above four can persist. -/
theorem often_small {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n in atTop, ratio n < 4 + ε := by
  by_contra h
  simp only [not_frequently, not_lt] at h
  have hm : Monotone (fun n => (prime n : ℝ)) := fun _ _ h => Nat.cast_le.mpr (pmono h)
  apply impossible _ (Or.inl hm) (ε/5) (by positivity)
  · filter_upwards [coarse] with n hn
    rw [abs_of_nonneg (by positivity)]
    exact hn.2
  · filter_upwards [h, coarse] with n hn hc
    have hp : (0 : ℝ) < prime n := by linarith [index_bound n, Nat.cast_nonneg (α := ℝ) n]
    unfold ratio at hn
    have hh := (le_div_iff₀ hp).mp hn
    linarith [mul_le_mul_of_nonneg_left hc.1 hε.le]

/-- No fixed positive separation below four can persist either. -/
theorem often_large {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n in atTop, 4 - ε < ratio n := by
  by_contra h
  simp only [not_frequently, not_lt] at h
  have hm : Antitone (fun n => -(prime n : ℝ)) := by
    intro i j hij
    exact neg_le_neg (by exact_mod_cast pmono hij)
  apply impossible _ (Or.inr hm) (ε/5) (by positivity)
  · filter_upwards [coarse] with n hn
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact hn.2
  · filter_upwards [h, coarse] with n hn hc
    have hp : (0 : ℝ) < prime n := by linarith [index_bound n, Nat.cast_nonneg (α := ℝ) n]
    unfold ratio at hn
    have hh := (div_le_iff₀ hp).mp hn
    linarith [mul_le_mul_of_nonneg_left hc.1 hε.le]

theorem only_limit {L : ℝ} (hl : Tendsto ratio atTop (𝓝 L)) : L = 4 := by
  rcases lt_trichotomy L 4 with h|h|h
  · obtain ⟨n, hn, hn'⟩ := ((often_large (ε := (4-L)/2) (by linarith)).and_eventually
      (hl.eventually (gt_mem_nhds (show L < 4-(4-L)/2 by linarith)))).exists
    exact absurd hn (not_lt_of_ge (le_of_lt hn'))
  · exact h
  · obtain ⟨n, hn, hn'⟩ := ((often_small (ε := (L-4)/2) (by linarith)).and_eventually
      (hl.eventually (lt_mem_nhds (show 4+(L-4)/2 < L by linarith)))).exists
    exact absurd hn (not_lt_of_ge (le_of_lt hn'))

/-- Small adjacent jumps alone force arbitrarily late returns near four,
without any dyadic convergence assumption. -/
theorem returns (hj : Tendsto (fun n : ℕ => ratio (n+1) - ratio n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n in atTop, |ratio n - 4| < ε := by
  by_contra h
  simp only [not_frequently, not_lt] at h
  have hj' : ∀ᶠ n : ℕ in atTop, dist (ratio (n+1) - ratio n) 0 < ε :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hj ε hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.and hj')
  obtain ⟨m, hm, hsmall⟩ := frequently_atTop.mp (often_small hε) N
  have low (n : ℕ) (hn : m ≤ n) : ratio n ≤ 4 - ε := by
    induction n, hn using Nat.le_induction with
    | base =>
      rcases le_abs.mp (hN m hm).1 with h₁ | h₁ <;> linarith
    | succ n hn ih =>
      have ht := (hN n (hm.trans hn)).2
      rw [Real.dist_eq, sub_zero] at ht
      rcases le_abs.mp (hN (n+1) (by omega)).1 with h₁ | h₁ <;>
        linarith [(abs_lt.mp ht).2]
  obtain ⟨n, hn, hbig⟩ := frequently_atTop.mp (often_large hε) m
  exact (not_lt_of_ge (low n hn)) hbig

/-- Existence of a finite limit on the dyadic subsequence. No value
is supplied or assumed. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun j : ℕ => ratio (2^j)) atTop (𝓝 L)

/-- Local flatness: a block of indices between successive powers of
two has vanishing variation from its left endpoint. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) →
    |ratio n - ratio (2^j)| < ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161846.main := by
  rintro ⟨L, hl⟩ h
  have ht : Tendsto ratio atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨A, ha⟩ := Metric.tendsto_atTop.mp hl (ε/2) (half_pos hε)
    obtain ⟨B, hb⟩ := eventually_atTop.mp (h (ε/2) (half_pos hε))
    refine ⟨2^(max A B), fun n hn => ?_⟩
    have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hj := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    have h₁ := hb (Nat.log 2 n) (by omega) n (Nat.pow_log_le_self 2 hn'.ne')
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
    have h₂ := ha (Nat.log 2 n) (by omega)
    rw [← Real.dist_eq] at h₁
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  exact (only_limit ht) ▸ ht

/-- The two conditions together are also necessary for convergence. -/
lemma necessary {L : ℝ} (hl : Tendsto ratio atTop (𝓝 L)) : H1 ∧ H2 := by
  have hp : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨⟨L, hl.comp hp⟩, ?_⟩
  intro ε hε
  obtain ⟨N, hn⟩ := Metric.tendsto_atTop.mp hl (ε/2) (half_pos hε)
  filter_upwards [hp.eventually (eventually_ge_atTop N)] with j hj
  intro n h₁ _
  rw [← Real.dist_eq]
  exact (dist_triangle_right _ _ L).trans_lt
    ((add_lt_add (hn n (hj.trans h₁)) (hn _ hj)).trans_eq (add_halves ε))

end OMA.R_oeis_a161846_R2

