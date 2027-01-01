import OMAStatements.S_mo_103625_c2
import Mathlib

namespace MO103625D

open OMA.S_mo_103625_c2 Filter Topology

lemma two_zpow_eq_one {n : ℤ} (h : (2 : ℝ) ^ n = 1) : n = 0 := by
  have := zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
  exact this (by simpa using h)

lemma free (n : ℤ) (z : ℝ × ℝ) (hz : z ≠ 0) (h : F n z = z) : n = 0 := by
  obtain ⟨x, y⟩ := z
  simp only [F, Prod.mk.injEq] at h
  have h2 : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro hx; exact hz (by simp [hx, hy])
    have : (2 : ℝ) ^ n = 1 := by
      have h1 := h.1
      rw [div_eq_iff h2.ne'] at h1
      have : x * (1 - 2 ^ n) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hx
      · linarith
    exact two_zpow_eq_one this
  · have : y * (2 ^ n - 1) = 0 := by linarith [h.2]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hy
    · exact two_zpow_eq_one (by linarith)

/-- The invariant "second coordinate is zero". -/
def g (z : X) : Prop := z.1.2 = 0

lemma g_inv (z w : X) (h : orbitRel z w) : g z = g w := by
  obtain ⟨n, hn⟩ := h
  have h2 : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  simp only [g, ← hn, F]
  apply propext
  constructor
  · intro h; simp [h]
  · intro h; rcases mul_eq_zero.1 h with h | h
    · exact absurd h h2.ne'
    · exact h

lemma half_pow_tendsto : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma not_t2 : ¬ T2Space (Quot orbitRel) := by
  intro hT
  let p : X := ⟨(1, 0), by simp⟩
  let q : X := ⟨(0, 1), by simp⟩
  have hpq : Quot.mk orbitRel p ≠ Quot.mk orbitRel q := by
    intro h
    have := congrArg (Quot.lift g g_inv) h
    simp only [g, p, q] at this
    simp at this
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  have hU' : IsOpen (Quot.mk orbitRel ⁻¹' U) := hU.preimage continuous_quot_mk
  have hV' : IsOpen (Quot.mk orbitRel ⁻¹' V) := hV.preimage continuous_quot_mk
  let z : ℕ → X := fun k => ⟨(1, (1 / 2 : ℝ) ^ k), by simp⟩
  let w : ℕ → X := fun k => ⟨((1 / 2 : ℝ) ^ k, 1), by simp⟩
  have hz : Tendsto z atTop (𝓝 p) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.prodMk_nhds half_pow_tendsto
  have hw : Tendsto w atTop (𝓝 q) := by
    rw [tendsto_subtype_rng]
    exact half_pow_tendsto.prodMk_nhds tendsto_const_nhds
  have e1 := hz.eventually (hU'.mem_nhds hpU)
  have e2 := hw.eventually (hV'.mem_nhds hqV)
  obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
  have hrel : orbitRel (z k) (w k) := by
    refine ⟨(k : ℤ), ?_⟩
    simp only [F, z, w, zpow_natCast, Prod.mk.injEq]
    constructor
    · rw [one_div_pow]
    · rw [one_div_pow, mul_one_div_cancel (pow_ne_zero _ (by norm_num))]
  have heq : Quot.mk orbitRel (z k) = Quot.mk orbitRel (w k) := Quot.sound hrel
  have hk1' : Quot.mk orbitRel (z k) ∈ U := hk1
  have hk2' : Quot.mk orbitRel (w k) ∈ V := hk2
  rw [heq] at hk1'
  exact Set.disjoint_left.1 hUV hk1' hk2'

end MO103625D

theorem OMA.solution : type_of% @OMA.S_mo_103625_c2.main :=
  ⟨MO103625D.free, MO103625D.not_t2⟩
