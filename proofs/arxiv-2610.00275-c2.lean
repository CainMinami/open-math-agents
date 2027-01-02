import OMAStatements.S_arxiv_2610_00275_c2
import Mathlib

/-
Route: the least-norm element v of the closed convex Goldstein set satisfies inner w v at least
the square of its norm for every w in the set (projection onto a closed convex set); the mean
value theorem along the step of length delta against v finds such a w, so f drops by at least
delta times the norm of v. Iterating at most floor of Delta over delta epsilon plus one steps from
x0 would push the gap past Delta inside the ball of radius Delta over epsilon plus delta.
-/

namespace L3KC00275

open OMA.S_arxiv_2610_00275_c2

theorem mvt_dir {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Differentiable ℝ f)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, f (x + v) - f x = inner ℝ (gradient f (x + c • v)) v := by
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have hg : ∀ t : ℝ, HasDerivAt g (inner ℝ (gradient f (x + t • v)) v) t := by
    intro t
    have h1 : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) := (hf _).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h3 := h1.comp_hasDerivAt t h2
    have h4 : inner ℝ (gradient f (x + t • v)) v = fderiv ℝ f (x + t • v) v := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h4]
    exact h3
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t => inner ℝ (gradient f (x + t • v)) v) zero_lt_one hcont (fun t _ => hg t)
  refine ⟨c, hc, ?_⟩
  rw [hslope]
  simp [g]

theorem descent {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Differentiable ℝ f)
    (δ ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hres : ε < goldsteinResidual f δ x) : ∃ y, ‖y - x‖ ≤ δ ∧ f y ≤ f x - δ * ε := by
  set G := goldstein f δ x with hGdef
  have hGc : Convex ℝ G := (convex_convexHull ℝ _).closure
  have hGcl : IsClosed G := isClosed_closure
  have hGne : G.Nonempty := ⟨gradient f x, subset_closure (subset_convexHull ℝ _
    ⟨x, Metric.mem_closedBall_self hδ.le, rfl⟩)⟩
  obtain ⟨v, hvG, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hGne hGcl.isComplete hGc 0
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hGc hvG).mp hvmin
  have hnorm : goldsteinResidual f δ x ≤ ‖v‖ := by
    have := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin d))) hvG
    rw [dist_comm, dist_zero_right] at this
    exact this
  have hvpos : 0 < ‖v‖ := by linarith
  set u : EuclideanSpace ℝ (Fin d) := (δ / ‖v‖) • v with hu
  have hunorm : ‖u‖ = δ := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hvpos)]
    field_simp
  obtain ⟨c, hc, hmv⟩ := mvt_dir f hf x (-u)
  refine ⟨x + -u, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_neg, hunorm]
  · have hcu : ‖c • -u‖ ≤ δ := by
      rw [norm_smul, norm_neg, hunorm, Real.norm_eq_abs, abs_of_pos hc.1]
      nlinarith [hc.2]
    have hw : gradient f (x + c • -u) ∈ G := subset_closure (subset_convexHull ℝ _
      ⟨x + c • -u, by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hcu,
        rfl⟩)
    set w := gradient f (x + c • -u) with hwdef
    have h1 := hvar w hw
    have h2 : ‖v‖ ^ 2 ≤ inner ℝ w v := by
      have : inner ℝ ((0 : EuclideanSpace ℝ (Fin d)) - v) (w - v) =
          ‖v‖ ^ 2 - inner ℝ w v := by
        rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm]
        ring
      linarith
    have h3 : inner ℝ w (-u) = -(δ / ‖v‖) * inner ℝ w v := by
      rw [hu, inner_neg_right, inner_smul_right]
      ring
    have h4 : (δ / ‖v‖) * ‖v‖ ^ 2 = δ * ‖v‖ := by
      field_simp
    have h5 : 0 < δ / ‖v‖ := div_pos hδ hvpos
    have h6 : f (x + -u) - f x ≤ -(δ * ‖v‖) := by
      rw [hmv, h3]
      nlinarith
    nlinarith

theorem existence {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Differentiable ℝ f)
    (δ ε Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (hδ : 0 < δ) (hε : 0 < ε) (hΔ : 0 ≤ Δ)
    (hgap : ∀ x ∈ Metric.closedBall x₀ (Δ / ε + δ), f x₀ - f x ≤ Δ) :
    ∃ x ∈ Metric.closedBall x₀ (Δ / ε), goldsteinResidual f δ x ≤ ε := by
  by_contra hcon
  push_neg at hcon
  set t : ℝ := Δ / (δ * ε) with ht
  have ht0 : 0 ≤ t := div_nonneg hΔ (mul_pos hδ hε).le
  set M : ℕ := ⌊t⌋₊ + 1 with hM
  have htδ : t * δ = Δ / ε := by
    rw [ht]; field_simp
  have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hlt : t < (M : ℝ) := by
    rw [hM]; push_cast; exact Nat.lt_floor_add_one t
  have claim : ∀ k : ℕ, k ≤ M → ∃ y, dist y x₀ ≤ k * δ ∧ f y ≤ f x₀ - k * δ * ε := by
    intro k
    induction k with
    | zero => intro _; exact ⟨x₀, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, hy1, hy2⟩ := ih (by omega)
      have hkle : (k : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (show k ≤ ⌊t⌋₊ by omega)
      have hyball : y ∈ Metric.closedBall x₀ (Δ / ε) := by
        rw [Metric.mem_closedBall, ← htδ]
        calc dist y x₀ ≤ k * δ := hy1
          _ ≤ t * δ := by nlinarith
      obtain ⟨y', hy'1, hy'2⟩ := L3KC00275.descent f hf δ ε y hδ hε.le (hcon y hyball)
      refine ⟨y', ?_, ?_⟩
      · calc dist y' x₀ ≤ dist y' y + dist y x₀ := dist_triangle _ _ _
          _ ≤ δ + k * δ := by rw [dist_eq_norm]; linarith
          _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
      · have : ((k + 1 : ℕ) : ℝ) * δ * ε = k * δ * ε + δ * ε := by push_cast; ring
        rw [this]
        linarith
  obtain ⟨y, hy1, hy2⟩ := claim M le_rfl
  have hyball : y ∈ Metric.closedBall x₀ (Δ / ε + δ) := by
    rw [Metric.mem_closedBall, ← htδ]
    have : (M : ℝ) ≤ t + 1 := by rw [hM]; push_cast; linarith
    calc dist y x₀ ≤ M * δ := hy1
      _ ≤ (t + 1) * δ := by nlinarith
      _ = t * δ + δ := by ring
  have hg := hgap y hyball
  have h1 : Δ < M * δ * ε := by
    have : t * (δ * ε) = Δ := by rw [ht]; field_simp
    have hpos : 0 < δ * ε := mul_pos hδ hε
    nlinarith
  linarith

end L3KC00275

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_00275_c2.main := by
  refine ⟨?_, ?_⟩
  · intro d f δ ε x hf hδ hε hres
    exact L3KC00275.descent f hf δ ε x hδ hε hres
  · intro d f δ ε Δ x₀ hf hδ hε hΔ hgap
    exact L3KC00275.existence f hf δ ε Δ x₀ hδ hε hΔ hgap
