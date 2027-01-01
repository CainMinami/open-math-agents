import OMAStatements.S_arxiv_1901_08393_c2
import Mathlib

namespace W1901c2

open OMA.S_arxiv_1901_08393_c2

theorem key {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : LinearMap.BilinForm ℝ E) (load : E →ₗ[ℝ] ℝ) (u : E)
    (hsym : ∀ x y, a x y = a y x) (hex : ∀ w, a u w = load w)
    (V : Submodule ℝ E) (uh v : E) (hg : IsGalerkin a load V uh) (hv : v ∈ V) :
    load u - load uh = a (u - uh) (u - uh) ∧
      a (u - v) (u - v) = a (u - uh) (u - uh) + a (uh - v) (uh - v) := by
  obtain ⟨huh, hV⟩ := hg
  have e1 := hex uh
  have e2 := hV uh huh
  have e3 := hex v
  have e4 := hV v hv
  have e5 := hex u
  have s1 := hsym u uh
  have s2 := hsym u v
  have s3 := hsym uh v
  simp only [map_sub, LinearMap.sub_apply]
  constructor <;> linarith

theorem part1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : LinearMap.BilinForm ℝ E) (load : E →ₗ[ℝ] ℝ) (u : E) (c C : ℝ) (hc : 0 < c)
    (hsym : ∀ x y, a x y = a y x)
    (hb : ∀ x, c * ‖x‖ ^ 2 ≤ a x x ∧ a x x ≤ C * ‖x‖ ^ 2) (hex : ∀ w, a u w = load w)
    (V : Submodule ℝ E) (uh v : E) (hg : IsGalerkin a load V uh) (hv : v ∈ V) :
    capacity load uh ≤ capacity load u ∧
      4 * Real.pi * (capacity load u - capacity load uh) ≤ C * ‖u - v‖ ^ 2 := by
  obtain ⟨k1, k2⟩ := key a load u hsym hex V uh v hg hv
  have hpi : 0 < 4 * Real.pi := by positivity
  have nn : ∀ x, 0 ≤ a x x := fun x => le_trans (by positivity) (hb x).1
  have hcap : 4 * Real.pi * (capacity load u - capacity load uh) = load u - load uh := by
    unfold capacity; field_simp
  constructor
  · have : load uh ≤ load u := by linarith [nn (u - uh)]
    unfold capacity
    exact div_le_div_of_nonneg_right this hpi.le
  · rw [hcap, k1]
    linarith [nn (uh - v), (hb (u - v)).2]

theorem part2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : LinearMap.BilinForm ℝ E) (load : E →ₗ[ℝ] ℝ) (u : E) (c C : ℝ) (hc : 0 < c)
    (hsym : ∀ x y, a x y = a y x)
    (hb : ∀ x, c * ‖x‖ ^ 2 ≤ a x x ∧ a x x ≤ C * ‖x‖ ^ 2) (hex : ∀ w, a u w = load w)
    (V₁ V₂ : Submodule ℝ E) (u₁ u₂ : E) (hle : V₁ ≤ V₂) (g1 : IsGalerkin a load V₁ u₁)
    (g2 : IsGalerkin a load V₂ u₂) : capacity load u₁ ≤ capacity load u₂ := by
  have nn : ∀ x, 0 ≤ a x x := fun x => le_trans (by positivity) (hb x).1
  obtain ⟨k1, -⟩ := key a load u hsym hex V₁ u₁ u₁ g1 g1.1
  obtain ⟨k2, k3⟩ := key a load u hsym hex V₂ u₂ u₁ g2 (hle g1.1)
  have hpi : 0 < 4 * Real.pi := by positivity
  have : load u₁ ≤ load u₂ := by linarith [nn (u₂ - u₁)]
  unfold capacity
  exact div_le_div_of_nonneg_right this hpi.le

theorem part3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : LinearMap.BilinForm ℝ E) (load : E →ₗ[ℝ] ℝ) (u : E) (c C : ℝ) (hc : 0 < c)
    (hsym : ∀ x y, a x y = a y x)
    (hb : ∀ x, c * ‖x‖ ^ 2 ≤ a x x ∧ a x x ≤ C * ‖x‖ ^ 2) (hex : ∀ w, a u w = load w)
    (V : ℕ → Submodule ℝ E) (uh v : ℕ → E) (hg : ∀ n, IsGalerkin a load (V n) (uh n))
    (hv : ∀ n, v n ∈ V n)
    (ht : Filter.Tendsto (fun n => ‖u - v n‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => capacity load (uh n)) Filter.atTop (nhds (capacity load u)) := by
  have hpi : 0 < 4 * Real.pi := by positivity
  have hsq : Filter.Tendsto (fun n => C * ‖u - v n‖ ^ 2 / (4 * Real.pi)) Filter.atTop
      (nhds 0) := by
    have := ((ht.pow 2).const_mul C).div_const (4 * Real.pi)
    simpa using this
  have hlow : Filter.Tendsto (fun n => capacity load u - C * ‖u - v n‖ ^ 2 / (4 * Real.pi))
      Filter.atTop (nhds (capacity load u)) := by
    simpa using (tendsto_const_nhds (x := capacity load u)).sub hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => (part1 a load u c C hc hsym hb hex (V n) (uh n) (v n) (hg n) (hv n)).1)
  obtain ⟨-, h2⟩ := part1 a load u c C hc hsym hb hex (V n) (uh n) (v n) (hg n) (hv n)
  have : capacity load u - capacity load (uh n) ≤ C * ‖u - v n‖ ^ 2 / (4 * Real.pi) := by
    rw [le_div_iff₀ hpi]; linarith
  simp only
  linarith

end W1901c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393_c2.main := by
  intro E _ _ a load u c C hc hsym hb hex
  exact ⟨W1901c2.part1 a load u c C hc hsym hb hex,
    W1901c2.part2 a load u c C hc hsym hb hex,
    W1901c2.part3 a load u c C hc hsym hb hex⟩
