import OMAStatements.S_arxiv_2501_12865_c2
import Mathlib

namespace KN25
open OMA.S_arxiv_2501_12865_c2 MeasureTheory InnerProductSpace
open scoped Laplacian

lemma lap_scale {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ) (x : R3) :
    Δ (fun y => u (c • y)) x = c ^ 2 * Δ u (c • x) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_comp_const_smul c (i := 2) (by exact_mod_cast hu)]
  simp [Finset.mul_sum]

lemma fd_scale (u : R3 → ℝ) (c : ℝ) (x : R3) :
    ‖fderiv ℝ (fun y => u (c • y)) x‖ ^ 2 = c ^ 2 * ‖fderiv ℝ u (c • x)‖ ^ 2 := by
  have : fderiv ℝ (fun y => u (c • y)) x = c • fderiv ℝ u (c • x) := fderiv_comp_smul (f := u) c
  rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma dir_scale (u : R3 → ℝ) {c : ℝ} (hc : 0 < c) :
    dirichlet (fun y => u (c • y)) = c⁻¹ * dirichlet u := by
  unfold dirichlet
  simp_rw [fd_scale]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => ‖fderiv ℝ u x‖ ^ 2) c]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  field_simp

lemma sol_scale {a b a' b' V₀ p c : ℝ} {u : R3 → ℝ} (hc : 0 < c)
    (h : IsRadialSolution a b V₀ p u)
    (hab : (a' + b' * (c⁻¹ * dirichlet u)) * c ^ 2 = a + b * dirichlet u) :
    IsRadialSolution a' b' V₀ p (fun x => u (c • x)) := by
  obtain ⟨h1, h2, h0, h3, h4⟩ := h
  refine ⟨h1.comp (contDiff_const_smul c), fun x y hxy => h2 _ _ (by rw [norm_smul, norm_smul, hxy]),
    h0.comp_smul hc.ne', ?_,
    fun x => ?_⟩
  · simp_rw [fd_scale]
    exact (h3.comp_smul hc.ne').const_mul _
  · rw [dir_scale u hc, lap_scale h1, ← h4 (c • x), ← hab]
    ring

lemma nodes_scale {k : ℕ} {c : ℝ} {u : R3 → ℝ} (hc : 0 < c) (h : HasNodes k u) :
    HasNodes k (fun x => u (c • x)) := by
  obtain ⟨r, r1, r2, r3, σ, hσ, r4⟩ := h
  have hn : ∀ x : R3, ‖c • x‖ = c * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  refine ⟨fun i => r i / c, fun i j hij => div_lt_div_of_pos_right (r1 hij) hc,
    fun i => div_pos (r2 i) hc, fun x => ?_, σ, hσ, fun x hx => ?_⟩
  · rw [r3, hn]
    refine exists_congr fun i => ?_
    rw [eq_div_iff hc.ne', mul_comm]
  · have := r4 (c • x) hx
    have e : ∀ i, (r i / c < ‖x‖) = (r i < ‖c • x‖) := fun i => by
      rw [hn, div_lt_iff₀ hc, mul_comm]
    simp only [e]
    exact this

lemma root {a β : ℝ} (ha : 0 < a) : ∃ t : ℝ, 0 < t ∧ t ^ 2 = a + β * t := by
  have h0 : 0 ≤ β ^ 2 + 4 * a := by positivity
  have h1 := Real.sq_sqrt h0
  have h2 : |β| < Real.sqrt (β ^ 2 + 4 * a) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h3 := neg_abs_le β
  exact ⟨(β + Real.sqrt (β ^ 2 + 4 * a)) / 2, by linarith, by linear_combination h1 / 4⟩

lemma root_unique {a β s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t)
    (h1 : s ^ 2 = a + β * s) (h2 : t ^ 2 = a + β * t) : s = t := by
  have : (s - t) * (s * t + a) = 0 := by linear_combination t * h1 - s * h2
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith [mul_pos hs ht]

lemma forth {a b V₀ p t : ℝ} {v : R3 → ℝ} (ht : 0 < t) (h : IsRadialSolution 1 0 V₀ p v)
    (h2 : t ^ 2 = a + b * (t * dirichlet v)) : IsRadialSolution a b V₀ p (fun x => v (t⁻¹ • x)) := by
  refine sol_scale (inv_pos.2 ht) h ?_
  rw [inv_inv, ← h2]; field_simp; ring

end KN25

open KN25 OMA.S_arxiv_2501_12865_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12865_c2.main := by
  intro a b V₀ p k ha hb
  have F : ∀ v, IsRadialSolution 1 0 V₀ p v → HasNodes k v →
      ∃! t : ℝ, 0 < t ∧ t ^ 2 = a + b * (t * dirichlet v) ∧
        IsRadialSolution a b V₀ p (fun x => v (t⁻¹ • x)) ∧ HasNodes k (fun x => v (t⁻¹ • x)) := by
    intro v hv hn
    obtain ⟨t, ht, h2⟩ := root (β := b * dirichlet v) ha
    have h2' : t ^ 2 = a + b * (t * dirichlet v) := by rw [h2]; ring
    refine ⟨t, ⟨ht, h2', forth ht hv h2', nodes_scale (inv_pos.2 ht) hn⟩, fun s ⟨hs, h3, _⟩ => ?_⟩
    exact root_unique (β := b * dirichlet v) ha hs ht (by rw [h3]; ring) h2
  refine ⟨⟨fun ⟨u, hu, hn⟩ => ?_, fun ⟨v, hv, hn⟩ => ?_⟩, F⟩
  · have hD : 0 ≤ dirichlet u := MeasureTheory.integral_nonneg fun x => sq_nonneg _
    have hA : 0 < a + b * dirichlet u := by positivity
    refine ⟨fun x => u (Real.sqrt (a + b * dirichlet u) • x),
      sol_scale (Real.sqrt_pos.2 hA) hu ?_, nodes_scale (Real.sqrt_pos.2 hA) hn⟩
    rw [Real.sq_sqrt hA.le]; ring
  · obtain ⟨t, ⟨_, _, h3, h4⟩, _⟩ := F v hv hn
    exact ⟨_, h3, h4⟩
