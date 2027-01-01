import OMAStatements.S_mo_499047_c2
import Mathlib

namespace P499047
open OMA.S_mo_499047_c2 Filter Topology

section core
variable {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
include hp hs h0 h1

lemma one_sub_pgf : Summable (fun n => p n * (1 - (1 - ε) ^ n)) ∧
    1 - pgf p (1 - ε) = ∑' n, p n * (1 - (1 - ε) ^ n) := by
  have hle : ∀ n, (1 - ε) ^ n ≤ 1 := fun n => pow_le_one₀ (by linarith) (by linarith)
  have hnn : ∀ n, 0 ≤ (1 - ε) ^ n := fun n => pow_nonneg (by linarith) n
  have h2 : Summable (fun n => p n * (1 - ε) ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (hnn n))
      (fun n => mul_le_of_le_one_right (hp n) (hle n)) hs.summable
  have h3 := hs.sub h2.hasSum
  have e : (fun n => p n - p n * (1 - ε) ^ n) = fun n => p n * (1 - (1 - ε) ^ n) := by
    funext n; ring
  rw [e] at h3
  exact ⟨h3.summable, h3.tsum_eq.symm⟩

lemma lower (m : ℕ) : (1 - (1 - ε) ^ m) * tail p m ≤ 1 - pgf p (1 - ε) := by
  obtain ⟨hsum, e⟩ := one_sub_pgf hp hs h0 h1
  have hnn : ∀ n, 0 ≤ p n * (1 - (1 - ε) ^ n) := fun n =>
    mul_nonneg (hp n) (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith)))
  rw [e, ← hsum.sum_add_tsum_nat_add m, tail, ← tsum_mul_left]
  have h2 : ∑' n, (1 - (1 - ε) ^ m) * p (n + m) ≤ ∑' n, p (n + m) * (1 - (1 - ε) ^ (n + m)) := by
    refine Summable.tsum_le_tsum (fun n => ?_) (((summable_nat_add_iff m).2 hs.summable).mul_left _)
      ((summable_nat_add_iff m).2 hsum)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hp _)
    have := pow_le_pow_of_le_one (show 0 ≤ 1 - ε by linarith) (by linarith) (Nat.le_add_left m n)
    linarith
  have h3 := Finset.sum_nonneg (s := Finset.range m) (fun n _ => hnn n)
  linarith

lemma upper (m : ℕ) : 1 - pgf p (1 - ε) ≤ tail p m + ε * m := by
  obtain ⟨hsum, e⟩ := one_sub_pgf hp hs h0 h1
  rw [e, ← hsum.sum_add_tsum_nat_add m, tail, add_comm]
  refine add_le_add ?_ ?_
  · refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff m).2 hsum)
      ((summable_nat_add_iff m).2 hs.summable)
    refine mul_le_of_le_one_right (hp _) ?_
    have : 0 ≤ (1 - ε) ^ (n + m) := pow_nonneg (by linarith) _
    linarith
  · calc ∑ n ∈ Finset.range m, p n * (1 - (1 - ε) ^ n) ≤ ∑ n ∈ Finset.range m, p n * (ε * m) := by
          refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (hp n)
          have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) n
          rw [← sub_eq_add_neg] at hb
          have hn' : (n : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hn).le
          nlinarith
      _ = (∑ n ∈ Finset.range m, p n) * (ε * m) := by rw [Finset.sum_mul]
      _ ≤ 1 * (ε * m) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact sum_le_hasSum _ (fun n _ => hp n) hs
      _ = ε * m := one_mul _

lemma pow_small (m : ℕ) {L : ℝ} (hL : L ≤ ε * m) : (1 - ε) ^ m ≤ Real.exp (-L) := by
  calc (1 - ε) ^ m ≤ (Real.exp (-ε)) ^ m :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ε) m
    _ = Real.exp (-(ε * m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end core

lemma tail_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (m : ℕ) : 0 ≤ tail p m := tsum_nonneg fun n => hp _

/-- logarithms of comparable quantities are asymptotically equal -/
lemma ratio {α : Type} {l : Filter α} {u v : α → ℝ} (hu : Tendsto u l atTop)
    (h : ∀ᶠ a in l, u a / (Real.log (u a)) ^ 2 ≤ v a ∧ v a ≤ 2 * (u a * (Real.log (u a)) ^ 2)) :
    Tendsto (fun a => Real.log (v a) / Real.log (u a)) l (𝓝 1) := by
  have hL : Tendsto (fun a => Real.log (u a)) l atTop := Real.tendsto_log_atTop.comp hu
  have hLL : Tendsto (fun a => Real.log (Real.log (u a)) / Real.log (u a)) l (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hL
  have h2 : Tendsto (fun a => Real.log 2 / Real.log (u a)) l (𝓝 0) := hL.const_div_atTop _
  have l1 : Tendsto (fun a => 1 - 2 * (Real.log (Real.log (u a)) / Real.log (u a))) l (𝓝 1) := by
    simpa using (hLL.const_mul 2).const_sub 1
  have l2 : Tendsto (fun a => 1 + 2 * (Real.log (Real.log (u a)) / Real.log (u a)) + Real.log 2 / Real.log (u a))
      l (𝓝 1) := by
    simpa using ((hLL.const_mul 2).const_add 1).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [h, hu.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with a ha h3 h4
    have h5 : 0 < u a / Real.log (u a) ^ 2 := by positivity
    have := Real.log_le_log h5 ha.1
    rw [Real.log_div h3.ne' (by positivity), Real.log_pow] at this
    rw [le_div_iff₀ h4]
    field_simp
    push_cast at this
    linarith
  · filter_upwards [h, hu.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with a ha h3 h4
    have h5 : 0 < u a / Real.log (u a) ^ 2 := by positivity
    have := Real.log_le_log (h5.trans_le ha.1) ha.2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul h3.ne' (by positivity), Real.log_pow] at this
    rw [div_le_iff₀ h4]
    field_simp
    push_cast at this
    linarith

lemma forward {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1) (c : ℝ)
    (h : Tendsto (fun m : ℕ => Real.log m * tail p m) atTop (𝓝 c)) :
    Tendsto (fun ε : ℝ => Real.log (1 / ε) * (1 - pgf p (1 - ε))) (𝓝[>] 0) (𝓝 c) := by
  have hx : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hL : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := Real.tendsto_log_atTop.comp hx
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := Ioo_mem_nhdsGT one_pos
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- general transfer along a choice of cut-off
  have gen : ∀ m : ℝ → ℕ, (∀ᶠ ε : ℝ in 𝓝[>] 0, (1 / ε) / (Real.log (1 / ε)) ^ 2 ≤ m ε ∧
      (m ε : ℝ) ≤ 2 * ((1 / ε) * (Real.log (1 / ε)) ^ 2)) →
      Tendsto (fun ε => Real.log (1 / ε) * tail p (m ε)) (𝓝[>] 0) (𝓝 c) := by
    intro m hm
    have r := ratio hx hm
    have hq : Tendsto (fun x : ℝ => x / (Real.log x) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
        filter_upwards [eventually_gt_atTop 1] with x hx
        have := Real.log_pos hx
        exact Set.mem_Ioi.2 (div_pos (by positivity) (by linarith))
      refine (tendsto_inv_nhdsGT_zero.comp h2).congr fun x => ?_
      simp
    have hmt : Tendsto m (𝓝[>] 0) atTop := by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      exact tendsto_atTop_mono' _ (hm.mono fun _ h => h.1) (hq.comp hx)
    have h3 := (r.inv₀ one_ne_zero).mul (h.comp hmt)
    rw [inv_one, one_mul] at h3
    refine h3.congr' ?_
    have hlm : Tendsto (fun ε => Real.log (m ε)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hmt)
    filter_upwards [hlm.eventually_gt_atTop 0] with ε h4
    simp only [Function.comp]
    field_simp
  have up := gen (fun ε => ⌈(1 / ε) / (Real.log (1 / ε)) ^ 2⌉₊) (by
    filter_upwards [hpos, hL.eventually_ge_atTop 1] with ε ⟨h1, h2⟩ h3
    refine ⟨Nat.le_ceil _, ?_⟩
    have h4 : 1 ≤ 1 / ε := by rw [le_div_iff₀ h1]; linarith
    have h5 : 1 ≤ (Real.log (1 / ε)) ^ 2 := one_le_pow₀ h3
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have h6 : 1 / ε / (Real.log (1 / ε)) ^ 2 ≤ 1 / ε := div_le_self (by positivity) h5
    nlinarith)
  have lo := gen (fun ε => ⌈(1 / ε) * Real.log (1 / ε)⌉₊) (by
    filter_upwards [hpos, hL.eventually_ge_atTop 1] with ε ⟨h1, h2⟩ h3
    have h4 : 1 ≤ 1 / ε := by rw [le_div_iff₀ h1]; linarith
    have h5 : 1 ≤ (Real.log (1 / ε)) ^ 2 := one_le_pow₀ h3
    have h6 : 1 / ε / (Real.log (1 / ε)) ^ 2 ≤ 1 / ε := div_le_self (by positivity) h5
    have h7 : 1 / ε ≤ 1 / ε * Real.log (1 / ε) := le_mul_of_one_le_right (by positivity) h3
    refine ⟨(h6.trans h7).trans (Nat.le_ceil _), ?_⟩
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have h8 : 1 / ε * Real.log (1 / ε) ≤ 1 / ε * (Real.log (1 / ε)) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith)
  have hεL : Tendsto (fun ε : ℝ => ε * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hx
    refine this.congr fun ε => ?_
    simp [mul_comm]
  have lo' : Tendsto (fun ε => (1 - ε) * (Real.log (1 / ε) * tail p ⌈(1 / ε) * Real.log (1 / ε)⌉₊)) (𝓝[>] 0) (𝓝 c) := by
    simpa using (hε.const_sub 1).mul lo
  have up' : Tendsto (fun ε => Real.log (1 / ε) * tail p ⌈(1 / ε) / (Real.log (1 / ε)) ^ 2⌉₊ +
      1 / Real.log (1 / ε) + ε * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 c) := by
    simpa using (up.add (hL.const_div_atTop 1)).add hεL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo' up' ?_ ?_
  · filter_upwards [hpos, hL.eventually_ge_atTop 1] with ε ⟨h1, h2⟩ h3
    have h4 := lower hp hs h1 h2 ⌈(1 / ε) * Real.log (1 / ε)⌉₊
    have h5 : Real.log (1 / ε) ≤ ε * (⌈(1 / ε) * Real.log (1 / ε)⌉₊ : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil ((1 / ε) * Real.log (1 / ε))) h1.le
      rwa [← mul_assoc, mul_one_div_cancel h1.ne', one_mul] at this
    have h6 := pow_small hp hs h1 h2 _ h5
    have h7 : Real.exp (-Real.log (1 / ε)) = ε := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
    rw [h7] at h6
    have h8 := tail_nonneg hp ⌈(1 / ε) * Real.log (1 / ε)⌉₊
    have h9 : (1 - ε) * tail p ⌈(1 / ε) * Real.log (1 / ε)⌉₊ ≤ 1 - pgf p (1 - ε) :=
      (mul_le_mul_of_nonneg_right (by linarith) h8).trans h4
    have := mul_le_mul_of_nonneg_left h9 (show 0 ≤ Real.log (1 / ε) by linarith)
    linarith
  · filter_upwards [hpos, hL.eventually_ge_atTop 1] with ε ⟨h1, h2⟩ h3
    have h4 := upper hp hs h1 h2 ⌈(1 / ε) / (Real.log (1 / ε)) ^ 2⌉₊
    have h5 := (Nat.ceil_lt_add_one (show 0 ≤ (1 / ε) / (Real.log (1 / ε)) ^ 2 by positivity)).le
    have h6 := mul_le_mul_of_nonneg_left h5 h1.le
    have h7 : ε * (1 / ε / (Real.log (1 / ε)) ^ 2 + 1) = 1 / (Real.log (1 / ε)) ^ 2 + ε := by
      field_simp
    rw [h7] at h6
    have h8 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add le_rfl h6)) (show 0 ≤ Real.log (1 / ε) by linarith)
    have h9 : Real.log (1 / ε) * (1 / (Real.log (1 / ε)) ^ 2) = 1 / Real.log (1 / ε) := by
      have : Real.log (1 / ε) ≠ 0 := by linarith
      field_simp
    linarith

lemma backward {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1) (c : ℝ)
    (h : Tendsto (fun ε : ℝ => Real.log (1 / ε) * (1 - pgf p (1 - ε))) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun m : ℕ => Real.log m * tail p m) atTop (𝓝 c) := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp hm
  have hlm : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hm
  have gen : ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝[>] 0) → (∀ᶠ m : ℕ in atTop, (m : ℝ) / (Real.log m) ^ 2 ≤ 1 / e m ∧
      1 / e m ≤ 2 * ((m : ℝ) * (Real.log m) ^ 2)) →
      Tendsto (fun m : ℕ => Real.log m * (1 - pgf p (1 - e m))) atTop (𝓝 c) := by
    intro e he hb
    have r := ratio hm hb
    have h3 := (r.inv₀ one_ne_zero).mul (h.comp he)
    rw [inv_one, one_mul] at h3
    refine h3.congr' ?_
    have hx : Tendsto (fun m => Real.log (1 / e m)) atTop atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp he
    filter_upwards [hx.eventually_gt_atTop 0] with m h4
    simp only [Function.comp]
    field_simp
  have b1 : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlm, ?_⟩
    filter_upwards [hL.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with m h1 h2
    exact Set.mem_Ioi.2 (div_pos h1 h2)
  have b2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) * (Real.log m) ^ 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (hm.atTop_mul_atTop₀ ((tendsto_pow_atTop two_ne_zero).comp hL)).const_div_atTop 1
    · filter_upwards [hL.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with m h1 h2
      exact Set.mem_Ioi.2 (div_pos one_pos (by positivity))
  have g1 := gen _ b1 (by
    filter_upwards [hL.eventually_ge_atTop 1, hm.eventually_gt_atTop 0] with m h1 h2
    have h3 : 0 < Real.log m := by linarith
    rw [one_div_div]
    constructor
    · exact div_le_div_of_nonneg_left h2.le h3 (by nlinarith)
    · have := div_le_self h2.le h1
      have h5 : (m : ℝ) ≤ m * (Real.log m) ^ 2 := le_mul_of_one_le_right h2.le (one_le_pow₀ h1)
      linarith)
  have g2 := gen _ b2 (by
    filter_upwards [hL.eventually_ge_atTop 1, hm.eventually_gt_atTop 0] with m h1 h2
    rw [one_div_one_div]
    have h5 : (m : ℝ) ≤ m * (Real.log m) ^ 2 := le_mul_of_one_le_right h2.le (one_le_pow₀ h1)
    exact ⟨(div_le_self h2.le (one_le_pow₀ h1)).trans h5, by linarith⟩)
  have inv0 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := hm.const_div_atTop 1
  have up : Tendsto (fun m : ℕ => Real.log m * (1 - pgf p (1 - Real.log m / m)) / (1 - 1 / (m : ℝ))) atTop (𝓝 c) := by
    have := g1.div (inv0.const_sub 1) (by norm_num)
    simpa [Pi.div_def] using this
  have lo : Tendsto (fun m : ℕ => Real.log m * (1 - pgf p (1 - 1 / ((m : ℝ) * (Real.log m) ^ 2))) - 1 / Real.log m)
      atTop (𝓝 c) := by
    simpa using g2.sub (hL.const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [hL.eventually_ge_atTop 1, hm.eventually_gt_atTop 1] with m h1 h2
    have h3 : 0 < Real.log m := by linarith
    have h4 : 1 < (m : ℝ) * (Real.log m) ^ 2 := by nlinarith [one_le_pow₀ h1 (n := 2)]
    have h5 := upper hp hs (show 0 < 1 / ((m : ℝ) * (Real.log m) ^ 2) by positivity)
      (by rw [div_lt_one (by linarith)]; exact h4) m
    have h6 := mul_le_mul_of_nonneg_left h5 h3.le
    have h7 : Real.log m * (1 / ((m : ℝ) * (Real.log m) ^ 2) * m) = 1 / Real.log m := by
      have : (m : ℝ) ≠ 0 := by linarith
      field_simp
    rw [mul_add, h7] at h6
    linarith
  · filter_upwards [hL.eventually_ge_atTop 1, hm.eventually_gt_atTop 1, hlm.eventually_lt_const one_pos] with m h1 h2 h8
    have h3 : 0 < Real.log m := by linarith
    have h0 : (0 : ℝ) < m := by linarith
    have h4 := lower hp hs (div_pos h3 h0) h8 m
    have h5 := pow_small hp hs (div_pos h3 h0) h8 m (L := Real.log m) (by rw [div_mul_cancel₀ _ h0.ne'])
    rw [Real.exp_neg, Real.exp_log h0] at h5
    have h6 : 0 < 1 - 1 / (m : ℝ) := by
      rw [sub_pos, div_lt_one h0]; exact h2
    rw [le_div_iff₀ h6]
    have h7 := (mul_le_mul_of_nonneg_right (show 1 - 1 / (m : ℝ) ≤ 1 - (1 - Real.log m / m) ^ m by
      rw [one_div]; linarith) (tail_nonneg hp m)).trans h4
    have := mul_le_mul_of_nonneg_left h7 h3.le
    linarith

lemma oneD_sum : HasSum (fun n : ℕ => 1 / ((n : ℝ) * (n + 1))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity), ← tendsto_add_atTop_iff_nat 1]
  have e : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) * (i + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp_rw [e]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

lemma oneD (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    1 - pgf (fun n : ℕ => 1 / ((n : ℝ) * (n + 1))) (1 - ε) = ε / (1 - ε) * Real.log (1 / ε) := by
  have hs : (1 - ε) ≠ 0 := by linarith
  have a := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - ε) (by rw [abs_lt]; constructor <;> linarith)
  have b : HasSum (fun n : ℕ => (1 - ε) ^ n / (n : ℝ)) (-Real.log (1 - (1 - ε))) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using a
  have c := (b.sub (a.div_const (1 - ε))).add (hasSum_ite_eq 0 (1 : ℝ))
  have e : pgf (fun n : ℕ => 1 / ((n : ℝ) * (n + 1))) (1 - ε) =
      -Real.log (1 - (1 - ε)) - -Real.log (1 - (1 - ε)) / (1 - ε) + 1 := by
    refine HasSum.tsum_eq ?_
    convert! c using 1
    funext n
    rcases n with _ | n
    · simp [hs]
    · have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      rw [if_neg (by omega), pow_succ (1 - ε) (n + 1)]
      field_simp
      ring
  rw [e, one_div, Real.log_inv, sub_sub_cancel]
  field_simp
  ring

end P499047

open P499047 in
theorem OMA.solution : type_of% @OMA.S_mo_499047_c2.main :=
  ⟨fun _ hp hs c => ⟨forward hp hs c, backward hp hs c⟩, oneD_sum, oneD⟩
