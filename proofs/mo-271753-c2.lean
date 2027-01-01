import OMAStatements.S_mo_271753_c2
import Mathlib

namespace HA271753

open OMA.S_mo_271753_c2 unitInterval Topology

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The shrinking factor: `0` on the ball of radius `3/2` from time `1/2` on, and `1` outside radius `2`. -/
noncomputable def sc (t : ℝ) (v : E n) : ℝ := max 0 (1 - 2 * t * max 0 (min 1 (4 - 2 * ‖v‖)))

open Classical in
/-- The homotopy in one chart: shrink a ball to its centre, then move the value along `γ`. -/
noncomputable def K (h : E n → N) {y : N} (γ : Path (h 0) y) (p : ℝ × E n) : N :=
  if max (1 / 2 - p.1) (‖p.2‖ - 3 / 2) ≤ 0 then γ.extend ((2 * p.1 - 1) * (3 - 2 * ‖p.2‖))
  else h (sc p.1 p.2 • p.2)

lemma K_cont {h : E n → N} (hh : Continuous h) {y : N} (γ : Path (h 0) y) : Continuous (K h γ) := by
  classical
  unfold K
  refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
  · exact γ.continuous_extend.comp (by fun_prop)
  · refine hh.comp ?_
    unfold sc
    fun_prop
  · rintro ⟨t, v⟩ h0
    simp only at h0 ⊢
    have h1 : 1 / 2 - t ≤ 0 := h0 ▸ le_max_left _ _
    have h2 : ‖v‖ - 3 / 2 ≤ 0 := h0 ▸ le_max_right _ _
    have h3 : (2 * t - 1) * (3 - 2 * ‖v‖) = 0 := by
      rcases max_choice (1 / 2 - t) (‖v‖ - 3 / 2) with h | h <;> rw [h] at h0
      · rw [show 2 * t - 1 = 0 by linarith, zero_mul]
      · rw [show 3 - 2 * ‖v‖ = 0 by linarith, mul_zero]
    have h4 : sc t v = 0 := by
      unfold sc
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left (by linarith)]
    rw [h3, h4, zero_smul, Path.extend_zero]

lemma K_zero (h : E n → N) {y : N} (γ : Path (h 0) y) (v) : K h γ (0, v) = h v := by
  have : ¬ max (1 / 2 - (0 : ℝ)) (‖v‖ - 3 / 2) ≤ 0 := fun h => by
    have := (le_max_left _ _).trans h; norm_num at this
  simp only [K, if_neg this, sc]
  simp

lemma K_far (h : E n → N) {y : N} (γ : Path (h 0) y) (t) {v : E n} (hv : 2 ≤ ‖v‖) :
    K h γ (t, v) = h v := by
  have : ¬ max (1 / 2 - t) (‖v‖ - 3 / 2) ≤ 0 := fun h => by
    have := (le_max_right _ _).trans h; linarith
  simp only [K, if_neg this, sc]
  rw [max_eq_left (a := (0 : ℝ)) ((min_le_right _ _).trans (by linarith))]
  simp

lemma K_one (h : E n → N) {y : N} (γ : Path (h 0) y) {v : E n} (hv : ‖v‖ ≤ 1) :
    K h γ (1, v) = y := by
  have : max (1 / 2 - (1 : ℝ)) (‖v‖ - 3 / 2) ≤ 0 := max_le (by norm_num) (by linarith)
  simp only [K, if_pos this]
  exact γ.extend_of_one_le (by linarith)

open Classical in
/-- The glued homotopy. -/
noncomputable def G (D : ZeroHandles n M) (f : M → N) {y : Fin D.count → N}
    (γ : ∀ j, Path (f (D.chart j 0)) (y j)) (p : I × M) : N :=
  if h : ∃ j v, D.chart j v = p.2 then
    K (fun v => f (D.chart h.choose v)) (γ h.choose) (p.1, h.choose_spec.choose)
  else f p.2

lemma G_chart (D : ZeroHandles n M) (f : M → N) {y : Fin D.count → N}
    (γ : ∀ j, Path (f (D.chart j 0)) (y j)) (t : I) (j) (v) :
    G D f γ (t, D.chart j v) = K (fun v => f (D.chart j v)) (γ j) (t, v) := by
  have h : ∃ j' v', D.chart j' v' = (t, D.chart j v).2 := ⟨j, v, rfl⟩
  unfold G
  rw [dif_pos h]
  have h1 := h.choose_spec.choose_spec
  have hj : h.choose = j := by
    by_contra hne
    exact Set.disjoint_left.1 (D.disjoint _ _ hne) ⟨_, h1⟩ ⟨v, rfl⟩
  have key : ∀ (i) (w), i = j → D.chart i w = D.chart j v →
      K (fun v => f (D.chart i v)) (γ i) ((t : ℝ), w) = K (fun v => f (D.chart j v)) (γ j) (t, v) := by
    rintro i w rfl hw
    rw [(D.isOpenEmbedding i).injective hw]
  exact key _ _ hj h1

lemma G_out (D : ZeroHandles n M) (f : M → N) {y : Fin D.count → N}
    (γ : ∀ j, Path (f (D.chart j 0)) (y j)) (t : I) {x : M}
    (hx : ∀ j, x ∉ D.chart j '' Metric.ball 0 2) : G D f γ (t, x) = f x := by
  by_cases h : ∃ j v, D.chart j v = x
  · obtain ⟨j, v, rfl⟩ := h
    rw [G_chart]
    refine K_far _ _ _ (not_lt.1 fun hv => hx j ⟨v, by simpa using hv, rfl⟩)
  · unfold G; rw [dif_neg h]

lemma G_cont [T2Space M] (D : ZeroHandles n M) (f : C(M, N)) {y : Fin D.count → N}
    (γ : ∀ j, Path (f (D.chart j 0)) (y j)) : Continuous (G D f γ) := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t, x⟩
  by_cases h : ∃ j v, D.chart j v = x
  · obtain ⟨j, v, rfl⟩ := h
    have ho : IsOpenEmbedding (Prod.map (id : I → I) (D.chart j)) :=
      IsOpenEmbedding.id.prodMap (D.isOpenEmbedding j)
    refine (ho.continuousAt_iff (x := (t, v))).1 ?_
    have : G D f γ ∘ Prod.map id (D.chart j) =
        fun p : I × E n => K (fun v => f (D.chart j v)) (γ j) ((p.1 : ℝ), p.2) := by
      funext p; exact G_chart D f γ p.1 j p.2
    rw [this]
    have hK := K_cont (f.continuous.comp (D.isOpenEmbedding j).continuous) (γ j)
    exact (hK.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousAt
  · have hc : IsClosed (⋃ j, D.chart j '' Metric.closedBall 0 2) :=
      isClosed_iUnion_of_finite fun j =>
        ((isCompact_closedBall 0 2).image (D.isOpenEmbedding j).continuous).isClosed
    have hx : x ∈ (⋃ j, D.chart j '' Metric.closedBall 0 2)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      rintro j ⟨v, -, hv⟩; exact h ⟨j, v, hv⟩
    have hU : Prod.snd ⁻¹' (⋃ j, D.chart j '' Metric.closedBall 0 2)ᶜ ∈ 𝓝 (t, x) :=
      (hc.isOpen_compl.preimage continuous_snd).mem_nhds hx
    refine ((f.continuous.comp continuous_snd).continuousAt (x := (t, x))).congr ?_
    filter_upwards [hU] with p hp
    refine (G_out D f γ p.1 fun j hj => hp ?_).symm
    exact Set.mem_iUnion.2 ⟨j, Set.image_mono Metric.ball_subset_closedBall hj⟩

lemma forward [T2Space M] (D : ZeroHandles n M) (N₀ : Set N) (f : C(M, N))
    (h : ∀ j, ∃ y ∈ N₀, Joined (f (D.chart j 0)) y) :
    ∃ g : C(M, N), f.Homotopic g ∧ Set.MapsTo g D.stage0 N₀ ∧ ∀ x ∉ D.nbhd, g x = f x := by
  choose y hy hj using h
  let γ := fun j => (hj j).somePath
  have hc := G_cont D f γ
  refine ⟨⟨fun x => G D f γ (1, x), hc.comp (by fun_prop)⟩,
    ⟨⟨⟨G D f γ, hc⟩, fun x => ?_, fun x => rfl⟩⟩, ?_, fun x hx => ?_⟩
  · show G D f γ (0, x) = f x
    by_cases h : ∃ j v, D.chart j v = x
    · obtain ⟨j, v, rfl⟩ := h
      rw [G_chart]; exact K_zero _ _ _
    · unfold G; rw [dif_neg h]
  · intro x hx
    obtain ⟨j, v, hv, rfl⟩ := Set.mem_iUnion.1 hx
    show G D f γ (1, _) ∈ N₀
    rw [G_chart]
    have := K_one (fun v => f (D.chart j v)) (γ j) (v := v) (by simpa using hv)
    rw [show ((1 : I) : ℝ) = 1 from rfl, this]; exact hy j
  · exact G_out D f γ 1 fun j hj => hx (Set.mem_iUnion.2 ⟨j, hj⟩)

end HA271753

open HA271753 in
theorem OMA.solution : type_of% @OMA.S_mo_271753_c2.main := by
  intro n M N _ _ _ D N₀ f
  refine ⟨⟨?_, fun h => ?_⟩, forward D N₀ f⟩
  · rintro ⟨g, ⟨F⟩, hg⟩ j
    refine ⟨g (D.chart j 0), hg (Set.mem_iUnion.2 ⟨j, 0, by simp, rfl⟩), ⟨F.evalAt _⟩⟩
  · obtain ⟨g, h1, h2, -⟩ := forward D N₀ f h
    exact ⟨g, h1, h2⟩
