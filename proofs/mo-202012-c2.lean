import OMAStatements.S_mo_202012_c2
import Mathlib

namespace W10_mo202012

open OMA.S_mo_202012_c2 Filter Topology

theorem prod_single (p : ℕ) (hp : p.Prime) (z : ℝ) (hz1 : (p : ℝ) < z) (hz2 : z < p + 1) :
    sieveProd p z = (1 - 1 / (p : ℝ))⁻¹ := by
  unfold sieveProd
  have hs : (Finset.range ⌈z⌉₊).filter (fun q : ℕ => q.Prime ∧ (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z)
      = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, h1, h2⟩
      have a1 : p ≤ q := by exact_mod_cast h1
      have a2 : (q : ℝ) < (p : ℝ) + 1 := lt_trans h2 hz2
      have a3 : q < p + 1 := by exact_mod_cast a2
      omega
    · rintro rfl
      exact ⟨Nat.lt_ceil.mpr hz1, hp, le_refl _, hz1⟩
  rw [hs, Finset.prod_singleton]

theorem bound (K : ℝ)
    (hK : ∀ w z : ℝ, 2 ≤ w → w < z →
        sieveProd w z < Real.log z / Real.log w * (1 + K / Real.log w))
    (p : ℕ) (hp : p.Prime) : Real.log p / ((p : ℝ) - 1) ≤ K := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hc : 0 < Real.log p := Real.log_pos (by linarith)
  set c := Real.log p with hcdef
  set f : ℝ → ℝ := fun z => Real.log z / c * (1 + K / c) with hf
  have hev : ∀ᶠ z in 𝓝[>] (p : ℝ), (1 - 1 / (p : ℝ))⁻¹ ≤ f z := by
    filter_upwards [Ioo_mem_nhdsGT (show (p : ℝ) < p + 1 by linarith)] with z hz
    have h := hK p z hp2 hz.1
    rw [prod_single p hp z hz.1 hz.2] at h
    exact h.le
  have hcont : ContinuousAt f (p : ℝ) := by
    have : ContinuousAt Real.log (p : ℝ) := Real.continuousAt_log (by linarith)
    exact (this.div_const c).mul continuousAt_const
  have ht : Tendsto f (𝓝[>] (p : ℝ)) (𝓝 (f p)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle := ge_of_tendsto ht hev
  have hfp : f p = 1 + K / c := by
    simp only [hf]
    rw [div_self hc.ne', one_mul]
  rw [hfp] at hle
  have he : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [he] at hle
  have h2 : 1 / ((p : ℝ) - 1) ≤ K / c := by linarith
  rw [le_div_iff₀ hc] at h2
  calc c / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) * c := by ring
    _ ≤ K := h2

end W10_mo202012

theorem OMA.solution : type_of% @OMA.S_mo_202012_c2.main := by
  intro K hK
  refine ⟨W10_mo202012.bound K hK, ?_⟩
  have h := W10_mo202012.bound K hK 2 Nat.prime_two
  norm_num at h
  exact h
