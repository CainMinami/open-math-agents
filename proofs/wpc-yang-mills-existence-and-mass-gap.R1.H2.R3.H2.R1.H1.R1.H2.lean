-- Credit: @charlesbreeze with GPT-6
import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1_H1_R1
import Mathlib
open Filter Set Metric
open scoped Topology

private lemma extension (R : ℝ) (F : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hR : 1 < R) (hd : ∀ N, DifferentiableOn ℂ (F N) (ball 0 R))
    (hc : ∀ r : ℝ, 0 < r → r < R → UniformCauchySeqOn F atTop (closedBall 0 r))
    (hg : ∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun N => F N z) atTop (𝓝 (g z))) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 R) ∧ ∀ z : ℂ, ‖z‖ < 1 → f z = g z := by
  classical
  have hex (z : ℂ) (hz : z ∈ ball 0 R) : ∃ w, Tendsto (fun N => F N z) atTop (𝓝 w) := by
    have hz' : dist z 0 < R := mem_ball.mp hz
    let r := (dist z 0 + R) / 2
    have hr : 0 < r := by dsimp [r]; have := dist_nonneg (x := z) (y := 0); linarith
    have hr' : r < R := by dsimp [r]; linarith
    have hzr : z ∈ closedBall 0 r := mem_closedBall.mpr (by dsimp [r]; linarith)
    exact cauchySeq_tendsto_of_complete ((hc r hr hr').cauchySeq hzr)
  let f : ℂ → ℂ := fun z => if h : z ∈ ball 0 R then (hex z h).choose else 0
  have hf (z : ℂ) (hz : z ∈ ball 0 R) : Tendsto (fun N => F N z) atTop (𝓝 (f z)) := by
    dsimp only [f]
    rw [dif_pos hz]
    exact (hex z hz).choose_spec
  have hloc : TendstoLocallyUniformlyOn F f atTop (ball 0 R) := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
    intro K hK hKc
    obtain ⟨r, hr, hrK⟩ := exists_lt_subset_ball hKc.isClosed hK
    let s := max r (R / 2)
    have hs : 0 < s := by dsimp [s]; have := le_max_right r (R / 2); linarith
    have hsR : s < R := max_lt hr (by linarith)
    have hKs : K ⊆ closedBall 0 s :=
      (hrK.trans (ball_subset_ball (le_max_left _ _))).trans ball_subset_closedBall
    have hsB : closedBall (0 : ℂ) s ⊆ ball 0 R := closedBall_subset_ball hsR
    exact ((hc s hs hsR).tendstoUniformlyOn_of_tendsto
      (fun z hz => hf z (hsB hz))).mono hKs
  refine ⟨f, hloc.differentiableOn (Filter.Eventually.of_forall hd) isOpen_ball, ?_⟩
  intro z hz
  have hz' : z ∈ ball 0 R := mem_ball.mpr (by simpa using hz.trans hR)
  exact tendsto_nhds_unique (hf z hz') (hg z hz)

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1_H1_R1.H2 := by
  exact extension
