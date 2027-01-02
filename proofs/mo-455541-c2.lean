import OMAStatements.S_mo_455541_c2
open scoped Manifold ContDiff Topology
open OMA.S_mo_455541_c2 Set Filter
noncomputable section
namespace Transverse
variable {n : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (E n) X] [IsManifold 𝓘(ℂ, E n) ∞ X]
include n in
lemma smoothChange {a b y : X} (ha : y ∈ (chartAt (E n) a).source) (hb : y ∈ (chartAt (E n) b).source) :
    ContDiffAt ℂ ∞ (change (n := n) a b) (chartAt (E n) a y) := by
  have h := ((contDiffGroupoid ∞ 𝓘(ℂ, E n)).compatible
    (chart_mem_atlas (E n) a) (chart_mem_atlas (E n) b)).1
  change ContDiffOn ℂ ∞ (change (n := n) a b)
    (((chartAt (E n) a).symm.trans (chartAt (E n) b)).source ∩ Set.range (@id (E n))) at h
  rw [Set.range_id, Set.inter_univ] at h
  apply h.contDiffAt
  apply ((chartAt (E n) a).symm.trans (chartAt (E n) b)).open_source.mem_nhds
  refine ⟨(chartAt (E n) a).map_source ha, ?_⟩
  change (chartAt (E n) a).symm (chartAt (E n) a y) ∈ (chartAt (E n) b).source
  rw [(chartAt (E n) a).left_inv ha]
  exact hb

lemma chain {a b d y : X} (ha : y ∈ (chartAt (E n) a).source) (hb : y ∈ (chartAt (E n) b).source)
    (hd : y ∈ (chartAt (E n) d).source) :
    (jac (n := n) b d y).comp (jac a b y) = jac a d y := by
  have hab : change (n := n) a b (chartAt (E n) a y) = chartAt (E n) b y := by
    simp only [change, Function.comp_apply, (chartAt (E n) a).left_inv ha]
  have h : change (n := n) b d ∘ change (n := n) a b =ᶠ[𝓝 (chartAt (E n) a y)]
      change (n := n) a d := by
    have ht := (chartAt (E n) a).continuousAt_symm ((chartAt (E n) a).map_source ha)
    have hs : ∀ᶠ z in 𝓝 (chartAt (E n) a y), (chartAt (E n) a).symm z ∈ (chartAt (E n) b).source :=
      ht.preimage_mem_nhds ((chartAt (E n) b).open_source.mem_nhds (by rwa [(chartAt (E n) a).left_inv ha]))
    filter_upwards [hs] with z hz
    simp only [change, Function.comp_apply, (chartAt (E n) b).left_inv hz]
  have hbd : DifferentiableAt ℂ (change (n := n) b d) (change (n := n) a b (chartAt (E n) a y)) := by
    rw [hab]
    exact (smoothChange hb hd).differentiableAt (by simp)
  have he := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hbd ((smoothChange ha hb).differentiableAt (by simp)), hab] at he
  exact he

lemma extend [T2Space X] (x : X) (t : Dual n) :
    ∃ s : X → Dual n, SmoothSection s ∧ s x = t := by
  classical
  have hx := mem_chart_source (E n) x
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt (E n) x).open_target.mem_nhds ((chartAt (E n) x).map_source hx))
  let f : ContDiffBump (chartAt (E n) x x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let s : X → Dual n := fun y => if y ∈ (chartAt (E n) x).source then
    f (chartAt (E n) x y) • t.comp (jac y x y) else 0
  refine ⟨s, ?_, ?_⟩
  · intro a z hz
    apply ContDiffAt.contDiffWithinAt
    have ht := (chartAt (E n) a).continuousAt_symm hz
    by_cases h : (chartAt (E n) a).symm z ∈ (chartAt (E n) x).source
    · have hg := smoothChange ((chartAt (E n) a).map_target hz) h
      rw [(chartAt (E n) a).right_inv hz] at hg
      have hd : ContDiffAt ℂ ∞ (fun w => t.comp (fderiv ℂ (change (n := n) a x) w)) z :=
        contDiffAt_const.clm_comp (hg.fderiv_right (by simp))
      have hf : ContDiffAt ℝ ∞ (fun w => f (change (n := n) a x w)) z :=
        f.contDiffAt.comp z (hg.restrict_scalars ℝ)
      apply (hf.smul (hd.restrict_scalars ℝ)).congr_of_eventuallyEq
      filter_upwards [(chartAt (E n) a).open_target.eventually_mem hz,
        ht.preimage_mem_nhds ((chartAt (E n) x).open_source.mem_nhds h)] with w hw hwx
      let y := (chartAt (E n) a).symm w
      change (s y).comp (jac a y y) = f (chartAt (E n) x y) • t.comp (fderiv ℂ (change (n := n) a x) w)
      have he := chain ((chartAt (E n) a).map_target hw) (mem_chart_source (E n) y) hwx
      change (jac (n := n) y x y).comp (jac a y y) = jac a x y at he
      have hy : chartAt (E n) a y = w := (chartAt (E n) a).right_inv hw
      have hj : jac (n := n) a x y = fderiv ℂ (change (n := n) a x) w := by
        unfold jac
        rw [hy]
      rw [← hj, ← he]
      simp only [s, if_pos (show y ∈ (chartAt (E n) x).source from hwx)]
      rfl
    · let K := (chartAt (E n) x).symm '' Metric.closedBall (chartAt (E n) x x) r
      have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt (E n) x).symm.continuousOn.mono hsub)
      have hn : (chartAt (E n) a).symm z ∈ Kᶜ := by
        rintro ⟨u, hu, he⟩
        exact h (he ▸ (chartAt (E n) x).map_target (hsub hu))
      apply (show ContDiffAt ℝ ∞ (fun _ : E n => (0 : Dual n)) z from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [ht.preimage_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hn)] with w hw
      let y := (chartAt (E n) a).symm w
      have hs : s y = 0 := by
        unfold s
        split
        next hy =>
          have hout : r ≤ dist (chartAt (E n) x y) (chartAt (E n) x x) := by
            by_contra! hlt
            exact hw ⟨chartAt (E n) x y, Metric.mem_closedBall.mpr hlt.le, (chartAt (E n) x).left_inv hy⟩
          ext v
          simp [f.zero_of_le_dist hout]
        next => rfl
      change (s y).comp (jac a y y) = 0
      rw [hs]
      rfl
  · have hj : jac (n := n) x x x = ContinuousLinearMap.id ℂ (E n) := by
      have hi : change (n := n) x x =ᶠ[𝓝 (chartAt (E n) x x)] id :=
        (chartAt (E n) x).eventually_right_inverse' hx
      unfold jac
      rw [hi.fderiv_eq, fderiv_id]
    have hf : f (chartAt (E n) x x) = 1 := f.eventuallyEq_one.eq_of_nhds
    simp [s, hx, hf, hj]

end Transverse

theorem OMA.solution : type_of% @OMA.S_mo_455541_c2.main := by
  intro p q _ _ X _ _ _ _
  refine ⟨Transverse.extend, ?_⟩
  intro A _
  constructor
  · exact fun h s _ x hi => h x _ hi
  · intro h x t hi
    choose s hs he using fun j => Transverse.extend x (t j)
    have ht : (fun j => s j x) = t := funext he
    rw [← ht] at hi ⊢
    exact h s hs x hi
end
