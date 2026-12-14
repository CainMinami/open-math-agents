import OMAStatements.S_arxiv_2206_01697

/-!
# Boundary estimates for the covering radius

The lower bound uses compactness of the closed disk and connectedness
of the target ball. For sharpness, an open map injective on the disk
cannot send a boundary point back into the open image. Thus only a
single boundary evaluation is needed from the extremal construction.
-/

namespace OMA.R_arxiv_2206_01697_R1

open Metric OMA.S_arxiv_2206_01697

/-- Open mapping for the normalized polynomials. -/
def H1 : Prop := ∀ N a, InS N a → IsOpenMap (poly N a)

/-- Uniform polynomial inequality on the circle. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a, InS N a → ∀ z : ℂ, ‖z‖ = 1 →
    1 ≤ 4 * Real.cos (Real.pi / (N + 2)) ^ 2 * ‖poly N a z‖

/-- Sharpness at the left endpoint for a suitable coefficient vector. -/
def H3 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ a, InS N a ∧
    ‖poly N a (-1)‖ = 1 / 4 * (1 / Real.cos (Real.pi / (N + 2)) ^ 2)

lemma exclude_boundary (f : ℂ → ℂ) (hc : Continuous f) (ho : IsOpenMap f)
    (hi : Set.InjOn f (ball 0 1)) (z : ℂ) (hz : ‖z‖ = 1) :
    f z ∉ f '' ball 0 1 := by
  rintro ⟨x, hx, eq⟩
  have hn : z ≠ x := by
    rintro rfl
    simp [mem_ball, hz] at hx
  obtain ⟨U, V, hu, hv, zu, xv, dis⟩ := t2_separation hn
  have hz' : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    simp [mem_closedBall, hz]
  have hm : z ∈ U ∩ f ⁻¹' (f '' (V ∩ ball 0 1)) := ⟨zu, x, ⟨xv, hx⟩, eq⟩
  obtain ⟨y, ⟨yu, w, ⟨wv, wb⟩, hy⟩, yb⟩ :=
    mem_closure_iff.mp hz' _ (hu.inter ((ho _ (hv.inter isOpen_ball)).preimage hc)) hm
  exact Set.disjoint_left.mp dis yu (hi wb yb hy ▸ wv)

lemma cover (f : ℂ → ℂ) (hc : Continuous f) (ho : IsOpenMap f) (hf : f 0 = 0)
    (r : ℝ) (lower : ∀ z : ℂ, ‖z‖ = 1 → r ≤ ‖f z‖) :
    ball 0 r ⊆ f '' ball 0 1 := by
  intro y hy
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.mp hy)
  apply (convex_ball (0 : ℂ) r).isPreconnected.subset_of_closure_inter_subset
    (ho _ isOpen_ball) ⟨0, mem_ball_self hr, 0, mem_ball_self one_pos, hf⟩ _ hy
  rintro w ⟨hw, hwr⟩
  have hcl := (isCompact_closedBall (0 : ℂ) 1).image hc
  obtain ⟨z, hz, rfl⟩ := closure_minimal (Set.image_mono ball_subset_closedBall) hcl.isClosed hw
  simp only [mem_closedBall, dist_zero_right] at hz
  rcases hz.lt_or_eq with h | h
  · exact ⟨z, by simpa [mem_ball] using h, rfl⟩
  · exact ((lower z h).not_gt (by simpa [mem_ball] using hwr)).elim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2206_01697.main := by
  intro op lower sharp N hN
  have cont : ∀ a, Continuous (poly N a) := by
    intro a
    unfold poly
    fun_prop
  unfold koebeRadius
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨by positivity, fun a ha => cover _ (cont a) (op N a ha) ?_ _ ?_⟩
    · simp only [poly, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      rw [zero_pow (by omega : j ≠ 0), mul_zero]
    · intro z hz
      have h := lower N hN a ha z hz
      have hp : 0 < Real.cos (Real.pi / (N + 2)) ^ 2 := by
        by_contra! hn
        rw [le_antisymm hn (sq_nonneg _)] at h
        norm_num at h
      rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity), mul_comm ‖poly N a z‖]
      exact h
  · rintro r ⟨_, sub⟩
    obtain ⟨a, ha, he⟩ := sharp N hN
    by_contra! h
    apply exclude_boundary _ (cont a) (op N a ha) ha (-1) (by simp)
    apply sub a ha
    simpa [mem_ball, he] using h

end OMA.R_arxiv_2206_01697_R1
