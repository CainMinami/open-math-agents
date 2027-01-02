import OMAStatements.S_mo_176691_c2
import Mathlib

namespace W4_176691

open Filter Topology

lemma pow_pred_mul (x : ℝ) (m : ℕ) : x * ((m : ℝ) * x ^ (m - 1)) = m * x ^ m := by
  rcases m with _ | m
  · simp
  · simp [pow_succ]; ring

lemma part1 (v : ℝ) (m : ℕ) (g g' : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hg : ∀ s : ℝ, |s - 1| < ε → HasDerivAt g (g' s) s) (hg' : ContinuousAt g' 1) (h1 : g 1 ≠ 0)
    (hfv : ContinuousAt (fun s : ℝ => (s - 1) ^ m * g s) v)
    (heq : ∀ s : ℝ, 0 < |s - 1| → |s - 1| < ε →
        (s * v - 1) ^ m * g (s * v) =
          (s - 1) * deriv (fun t : ℝ => (t - 1) ^ m * g t) s / ((s - 1) ^ m * g s)) :
    (v - 1) ^ m * g v = m := by
  set f : ℝ → ℝ := fun s => (s - 1) ^ m * g s with hf
  have hgc : ContinuousAt g 1 := (hg 1 (by simpa using hε)).continuousAt
  -- the right-hand side tends to m
  have hR : Tendsto (fun s : ℝ => (m : ℝ) + (s - 1) * g' s / g s) (𝓝 1) (𝓝 (m : ℝ)) := by
    have hc : ContinuousAt (fun s : ℝ => (m : ℝ) + (s - 1) * g' s / g s) 1 := by
      apply continuousAt_const.add
      apply ContinuousAt.div _ hgc h1
      exact (continuousAt_id.sub continuousAt_const).mul hg'
    have := hc.tendsto
    simpa using this
  -- the left-hand side tends to f v
  have hL : Tendsto (fun s : ℝ => f (s * v)) (𝓝 1) (𝓝 (f v)) := by
    have hmul : Tendsto (fun s : ℝ => s * v) (𝓝 1) (𝓝 v) := by
      simpa using (continuous_mul_const v).tendsto (1 : ℝ)
    exact hfv.tendsto.comp hmul
  -- eventually, the two sides agree and the right side has the form m + ...
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℝ), f (s * v) = (m : ℝ) + (s - 1) * g' s / g s := by
    have hne : ∀ᶠ s in 𝓝 (1 : ℝ), g s ≠ 0 := hgc.eventually_ne h1
    have hball : ∀ᶠ s in 𝓝 (1 : ℝ), |s - 1| < ε := by
      have : Metric.ball (1 : ℝ) ε ∈ 𝓝 (1 : ℝ) := Metric.ball_mem_nhds 1 hε
      filter_upwards [this] with s hs
      simpa [Real.dist_eq] using hs
    filter_upwards [nhdsWithin_le_nhds hne, nhdsWithin_le_nhds hball, self_mem_nhdsWithin]
      with s hs1 hs2 hs3
    have hs3 : s - 1 ≠ 0 := sub_ne_zero.mpr hs3
    have hpos : 0 < |s - 1| := abs_pos.mpr hs3
    have hd : HasDerivAt f ((m : ℝ) * (s - 1) ^ (m - 1) * 1 * g s + (s - 1) ^ m * g' s) s :=
      (((hasDerivAt_id s).sub_const 1).pow m).mul (hg s hs2)
    have := heq s hpos hs2
    rw [hd.deriv] at this
    simp only [hf]
    rw [this]
    have hpm : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs3
    have key := pow_pred_mul (s - 1) m
    field_simp
    linear_combination g s * key
  have hR' : Tendsto (fun s : ℝ => f (s * v)) (𝓝[≠] 1) (𝓝 (m : ℝ)) :=
    (hR.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun s hs => hs.symm)
  exact tendsto_nhds_unique (hL.mono_left nhdsWithin_le_nhds) hR'

lemma part2 (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : s ≠ 1) :
    (m : ℝ) * (1 - s * 0) ^ m =
      (s - 1) * deriv (fun t : ℝ => (m : ℝ) * (1 - t) ^ m) s / ((m : ℝ) * (1 - s) ^ m) := by
  have hd : HasDerivAt (fun t : ℝ => (m : ℝ) * (1 - t) ^ m)
      ((m : ℝ) * ((m : ℝ) * (1 - s) ^ (m - 1) * (-1))) s :=
    (((hasDerivAt_id s).const_sub 1).pow m).const_mul (m : ℝ)
  rw [hd.deriv]
  have h1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hp : (1 - s) ^ m ≠ 0 := pow_ne_zero _ h1
  have key := pow_pred_mul (1 - s) m
  simp only [mul_zero, sub_zero, one_pow, mul_one]
  rw [eq_div_iff (mul_ne_zero hm0 hp)]
  linear_combination (-(m : ℝ)) * key

end W4_176691

theorem OMA.solution : type_of% @OMA.S_mo_176691_c2.main :=
  ⟨W4_176691.part1, W4_176691.part2⟩
