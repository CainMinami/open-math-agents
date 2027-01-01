import OMAStatements.S_mo_506822_c2
import Mathlib

open MeasureTheory

namespace W15Cousin

lemma sum_le (t : Finset ℚ) :
    ∑ q ∈ t, (1 / 2 : ℝ) ^ (Encodable.encode q + 2) ≤ 1 / 2 := by
  have hinj : Set.InjOn (Encodable.encode : ℚ → ℕ) t :=
    fun x _ y _ h => Encodable.encode_injective h
  rw [← Finset.sum_image (f := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) hinj]
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) := by
    have := summable_geometric_two.mul_left (1 / 4 : ℝ)
    refine this.congr fun n => ?_
    rw [pow_add]; ring
  have htsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) = 1 / 2 := by
    have : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) = fun n => (1 / 4 : ℝ) * (1 / 2) ^ n := by
      funext n; rw [pow_add]; ring
    rw [this, tsum_mul_left, tsum_geometric_two]; norm_num
  calc _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) :=
        hs.sum_le_tsum _ (fun n _ => by positivity)
    _ = 1 / 2 := htsum

noncomputable def Ψ (q : ℚ) : ℚ := (1 / 2 : ℚ) ^ (Encodable.encode q + 3)

lemma vol_closed (t : Finset ℚ) :
    volume (⋃ q ∈ t, Metric.closedBall (q : ℝ) (Ψ q)) ≤ ENNReal.ofReal (1 / 2) := by
  refine (measure_biUnion_finset_le t _).trans ?_
  simp only [Real.volume_closedBall]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => by unfold Ψ; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans (le_of_eq ?_) (sum_le t)
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold Ψ; push_cast; ring

end W15Cousin

open W15Cousin in
theorem OMA.solution : type_of% @OMA.S_mo_506822_c2.main := by
  refine ⟨Ψ, fun q => by unfold Ψ; positivity, fun t => ⟨?_, ?_⟩⟩
  · refine le_trans (measure_mono ?_) (vol_closed t)
    exact Set.iUnion₂_mono fun q _ => Metric.ball_subset_closedBall
  · set V := ⋃ q ∈ t, Metric.closedBall (q : ℝ) (Ψ q) with hV
    have hVc : IsClosed V := isClosed_biUnion_finset fun q _ => Metric.isClosed_closedBall
    have hSo : IsOpen (Set.Ioo (0 : ℝ) 1 \ V) := isOpen_Ioo.sdiff hVc
    have hne : (Set.Ioo (0 : ℝ) 1 \ V).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      have h1 := (measure_mono h).trans (vol_closed t)
      rw [Real.volume_Ioo] at h1
      have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1
      norm_num at this
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSo x hx
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hrS : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 \ V := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨⟨h0, h1⟩, hnV⟩ := hrS
    refine ⟨r, by exact_mod_cast h0, by exact_mod_cast h1, fun q hq => ?_⟩
    by_contra hle
    push Not at hle
    apply hnV
    rw [hV]
    refine Set.mem_biUnion hq ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hle
