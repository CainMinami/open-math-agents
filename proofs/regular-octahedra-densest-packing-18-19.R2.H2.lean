import OMAReductions.R_regular_octahedra_densest_packing_18_19_R2
import Mathlib

-- Proof of regular-octahedra-densest-packing-18-19.R2.H2:
-- A packing density strictly above c forces arbitrarily large finite subpackings inside a cube of side L + 4
-- covering volume strictly greater than c * L^3, by tiling space with half-open cubes of side L.

namespace OMA.P_regular_octahedra_densest_packing_18_19_R2_H2

open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory Set
open scoped ENNReal

/-- Half-open axis-parallel cube of side L at integer lattice index k. -/
def tile (L : ℝ) (k : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i : Fin 3, (k i : ℝ) * L ≤ x i ∧ x i < ((k i : ℝ) + 1) * L}

lemma tile_eq_pi (L : ℝ) (k : Fin 3 → ℤ) :
    tile L k = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ''
      Set.univ.pi (fun i : Fin 3 => Set.Ico ((k i : ℝ) * L) (((k i : ℝ) + 1) * L)) := by
  ext x
  simp only [tile, mem_ofPred_eq, mem_image, mem_univ_pi, mem_Ico]
  constructor
  · intro h
    exact ⟨fun i => x i, h, by ext i; rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i

lemma volume_tile (L : ℝ) (hL : 0 < L) (k : Fin 3 → ℤ) :
    volume (tile L k) = ENNReal.ofReal (L ^ 3) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [tile_eq_pi,
    ← hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding _,
    Set.preimage_image_eq _ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).injective,
    MeasureTheory.volume_pi_pi]
  have hsub : ∀ i : Fin 3, ((k i : ℝ) + 1) * L - (k i : ℝ) * L = L := fun i => by ring
  simp only [Real.volume_Ico, hsub, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow hL.le]

lemma measurableSet_tile (L : ℝ) (k : Fin 3 → ℤ) : MeasurableSet (tile L k) := by
  rw [tile_eq_pi]
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableSet_image.mpr
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma tile_cover (L : ℝ) (hL : 0 < L) (x : E3) :
    x ∈ tile L (fun i => ⌊x i / L⌋) := by
  intro i
  constructor
  · have := Int.floor_le (x i / L)
    exact (le_div_iff₀ hL).mp this
  · have := Int.lt_floor_add_one (x i / L)
    exact (div_lt_iff₀ hL).mp this

lemma tile_pairwiseDisjoint (L : ℝ) (hL : 0 < L) :
    Pairwise (fun k1 k2 : Fin 3 → ℤ => Disjoint (tile L k1) (tile L k2)) := by
  intro k1 k2 hne
  rw [Set.disjoint_left]
  intro x h1 h2
  apply hne
  funext i
  have h1i := h1 i
  have h2i := h2 i
  have hl1 : (k1 i : ℝ) ≤ x i / L := (le_div_iff₀ hL).mpr h1i.1
  have hu1 : x i / L < (k1 i : ℝ) + 1 := (div_lt_iff₀ hL).mpr h1i.2
  have hl2 : (k2 i : ℝ) ≤ x i / L := (le_div_iff₀ hL).mpr h2i.1
  have hu2 : x i / L < (k2 i : ℝ) + 1 := (div_lt_iff₀ hL).mpr h2i.2
  have hk1 : k1 i = ⌊x i / L⌋ := (Int.floor_eq_iff.mpr ⟨hl1, hu1⟩).symm
  have hk2 : k2 i = ⌊x i / L⌋ := (Int.floor_eq_iff.mpr ⟨hl2, hu2⟩).symm
  exact hk1.trans hk2.symm

lemma norm_le_one_of_mem_octahedron {p : E3} (hp : p ∈ octahedron) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 3, ‖p i‖ ^ 2 ≤ (∑ i : Fin 3, ‖p i‖) ^ 2 := by
      have hfin : ∑ i : Fin 3, ‖p i‖ = |p 0| + |p 1| + |p 2| := by
        simp [Fin.sum_univ_three, Real.norm_eq_abs]
      have hsq3 : ∑ i : Fin 3, ‖p i‖ ^ 2 = |p 0| ^ 2 + |p 1| ^ 2 + |p 2| ^ 2 := by
        simp [Fin.sum_univ_three, Real.norm_eq_abs]
      rw [hfin, hsq3]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
    have hle1 : ∑ i : Fin 3, ‖p i‖ ≤ 1 := by
      change |p 0| + |p 1| + |p 2| ≤ 1 at hp
      simpa [Fin.sum_univ_three, Real.norm_eq_abs] using hp
    have hnn : 0 ≤ ∑ i : Fin 3, ‖p i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  nlinarith [norm_nonneg p]

lemma diam_pair_octahedron (f : E3 ≃ᵢ E3) {y z : E3}
    (hy : y ∈ f '' octahedron) (hz : z ∈ f '' octahedron) :
    ‖y - z‖ ≤ 2 := by
  obtain ⟨py, hpy, rfl⟩ := hy
  obtain ⟨pz, hpz, rfl⟩ := hz
  rw [← dist_eq_norm, f.dist_eq, dist_eq_norm]
  calc ‖py - pz‖ ≤ ‖py‖ + ‖pz‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_le_one_of_mem_octahedron hpy) (norm_le_one_of_mem_octahedron hpz)
    _ = 2 := by norm_num

lemma coord_le_norm (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma ball_subset_octahedron : Metric.ball (0 : E3) (1 / 3) ⊆ octahedron := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right] at hp
  have h0 : |p 0| ≤ 1 / 3 := (coord_le_norm p 0).trans hp.le
  have h1 : |p 1| ≤ 1 / 3 := (coord_le_norm p 1).trans hp.le
  have h2 : |p 2| ≤ 1 / 3 := (coord_le_norm p 2).trans hp.le
  change |p 0| + |p 1| + |p 2| ≤ 1
  linarith

lemma interior_octahedron_pos : 0 < volume (interior (octahedron : Set E3)) := by
  have hsub : Metric.ball (0 : E3) (1 / 3) ⊆ interior octahedron :=
    Metric.isOpen_ball.subset_interior_iff.mpr ball_subset_octahedron
  exact (Metric.measure_ball_pos volume (0 : E3) (by norm_num)).trans_le (measure_mono hsub)

lemma isOpen_interior_image (f : E3 ≃ᵢ E3) : IsOpen (interior (f '' octahedron)) :=
  isOpen_interior

lemma volume_interior_image (f : E3 ≃ᵢ E3) :
    volume (interior (f '' octahedron)) = volume (interior octahedron) := by
  have heq : interior (f '' octahedron) = f '' interior octahedron :=
    (f.toHomeomorph.image_interior octahedron).symm
  rw [heq]
  let g : E3 ≃ᵃⁱ[ℝ] E3 := f.toRealAffineIsometryEquiv
  have hfeq : (f : E3 → E3) = (fun y => f 0 + y) ∘ g.linearIsometryEquiv := by
    funext x
    change f x = f 0 + g.linearIsometryEquiv x
    have hx := g.map_vadd (0 : E3) x
    simpa [g, vadd_eq_add, add_comm] using hx
  rw [hfeq, Set.image_comp]
  have hmp1 : MeasurePreserving (fun y : E3 => f 0 + y) volume volume :=
    measurePreserving_add_left volume (f 0)
  have hmp2 : MeasurePreserving g.linearIsometryEquiv volume volume :=
    g.linearIsometryEquiv.measurePreserving
  rw [← hmp1.measure_preimage_emb (measurableEmbedding_addLeft (f 0)) _,
    Set.preimage_image_eq _ (add_right_injective (f 0))]
  rw [← hmp2.measure_preimage_emb g.linearIsometryEquiv.toHomeomorph.measurableEmbedding _,
    Set.preimage_image_eq _ g.linearIsometryEquiv.injective]

lemma finite_of_packing_in_box {u : E3} {S : ℝ} (hS : 0 < S) {G : Set (E3 ≃ᵢ E3)}
    (hpack : IsPacking G)
    (hbox : ∀ f ∈ G, ∀ x ∈ f '' octahedron, ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + S) :
    G.Finite := by
  by_contra hinf
  have hpos : 0 < volume (interior (octahedron : Set E3)) := interior_octahedron_pos
  have hbox_set_fin : volume {x : E3 | ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + S} < ⊤ := by
    have hcc : volume {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (u i) (u i + S)} =
        ENNReal.ofReal (S ^ 3) := by
      have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
      have heq : {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (u i) (u i + S)} =
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ''
          Set.univ.pi (fun i : Fin 3 => Set.Icc (u i) (u i + S)) := by
        ext x; simp only [mem_ofPred_eq, mem_image, mem_univ_pi]
        exact ⟨fun h => ⟨fun i => x i, h, by ext i; rfl⟩,
          fun ⟨y, hy, hx⟩ i => by rw [← hx]; exact hy i⟩
      rw [heq,
        ← hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding _,
        Set.preimage_image_eq _ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).injective,
        MeasureTheory.volume_pi_pi]
      simp [Real.volume_Icc, Finset.prod_const, ← ENNReal.ofReal_pow hS.le]
    rw [show {x : E3 | ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + S} =
        {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (u i) (u i + S)} by rfl, hcc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (hpos.ne') hbox_set_fin.ne
  obtain ⟨T, hTG, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hle : ∑ f ∈ T, volume (interior (f '' octahedron)) ≤
      volume {x : E3 | ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + S} := by
    have hpw : Set.Pairwise (T : Set (E3 ≃ᵢ E3))
        (fun f g => Disjoint (interior (f '' octahedron)) (interior (g '' octahedron))) :=
      fun f hf g hg hfg => hpack f (hTG hf) g (hTG hg) hfg
    rw [← measure_biUnion_finset hpw (fun _ _ => isOpen_interior.measurableSet)]
    refine measure_mono ?_
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨f, hf, hxf⟩ := hx
    exact hbox f (hTG hf) x (interior_subset hxf)
  have hsum : ∑ f ∈ T, volume (interior (f '' octahedron)) =
      (N : ℝ≥0∞) * volume (interior octahedron) := by
    simp_rw [volume_interior_image]
    rw [Finset.sum_const, hTcard, nsmul_eq_mul]
  rw [hsum] at hle
  exact (not_lt_of_ge hle) hN

lemma volume_ball_eq_pow_mul (ρ : ℝ) (hρ : 0 < ρ) :
    volume (Metric.ball (0 : E3) ρ) =
      ENNReal.ofReal (ρ ^ 3) * volume (Metric.ball (0 : E3) 1) := by
  rw [Measure.addHaar_ball_of_pos volume (0 : E3) hρ]
  simp

lemma tile_subset_ball_of_inter {L ρ : ℝ} (hL : 0 < L) {k : Fin 3 → ℤ}
    (h : (tile L k ∩ Metric.ball (0 : E3) ρ).Nonempty) :
    tile L k ⊆ Metric.ball (0 : E3) (ρ + 2 * L) := by
  obtain ⟨y, hy_t, hy_b⟩ := h
  intro x hx_t
  rw [Metric.mem_ball, dist_zero_right] at hy_b ⊢
  have hsq : ‖x - y‖ ^ 2 ≤ 3 * L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin 3, ‖(x - y) i‖ ≤ L := by
      intro i
      have hx := hx_t i
      have hy := hy_t i
      change |x i - y i| ≤ L
      rw [abs_le]; constructor <;> linarith
    have : ∑ i : Fin 3, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin 3, L ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    simpa [Finset.sum_const] using this
  have hxy : ‖x - y‖ ≤ 2 * L := by nlinarith [norm_nonneg (x - y)]
  calc ‖x‖ = ‖(x - y) + y‖ := by simp
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ < 2 * L + ρ := by linarith
    _ = ρ + 2 * L := by ring

end OMA.P_regular_octahedra_densest_packing_18_19_R2_H2

theorem OMA.solution : OMA.R_regular_octahedra_densest_packing_18_19_R2.H2 := by
  classical
  open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory in
  intro F hF c hc hlt M
  set U : Set OMA.S_regular_octahedra_densest_packing_18_19.E3 :=
    ⋃ f ∈ F, f '' OMA.S_regular_octahedra_densest_packing_18_19.octahedron
  set L : ℝ := max 1 M
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left 1 M)
  have hML : M ≤ L := le_max_right 1 M
  -- Choose c' strictly between c and density U
  have hfin_dens : ENNReal.ofReal c < OMA.S_regular_octahedra_densest_packing_18_19.density U := hlt
  obtain ⟨C', hCC', hC'D⟩ := exists_between hfin_dens
  have hC'_ne_top : C' ≠ ⊤ := ne_top_of_lt hC'D
  set c' : ℝ := C'.toReal
  have hc'_eq : ENNReal.ofReal c' = C' := ENNReal.ofReal_toReal hC'_ne_top
  have hcc' : c < c' := by
    by_contra! hle
    have := ENNReal.ofReal_le_ofReal hle
    rw [hc'_eq] at this
    exact (not_le_of_gt hCC') this
  have hc'_pos : 0 < c' := lt_of_le_of_lt hc hcc'
  -- Pick R0 large enough so that c * (ρ + 2L)^3 ≤ c' * ρ^3 for all ρ ≥ R0
  set R0 : ℝ := max (max 1 (2 * L)) (24 * L * c / (c' - c))
  have hfreq : ∃ᶠ ρ : ℝ in Filter.atTop,
      ENNReal.ofReal c' < volume (Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ ∩ U) /
        volume (Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ) :=
    Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) (hc'_eq ▸ hC'D)
  obtain ⟨ρ, hρ_gt, hρ_ge⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop R0)).exists
  have hρ_pos : 0 < ρ :=
    lt_of_lt_of_le (by norm_num) (((le_max_left 1 (2 * L)).trans (le_max_left _ _)).trans hρ_ge)
  have hball_pos : 0 < volume (Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ) :=
    Metric.measure_ball_pos volume 0 hρ_pos
  have hball_ne_top : volume (Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ) ≠ ⊤ :=
    (measure_ball_lt_top).ne
  have hvol_U : ENNReal.ofReal c' * volume (Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ) <
      volume (Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ ∩ U) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hball_pos.ne') (Or.inl hball_ne_top)).mp hρ_gt
  -- Finite index set K of tiles meeting ball 0 ρ
  let B : ℤ := ⌈ρ / L⌉ + 1
  let K_box : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-B) B)
  let K : Finset (Fin 3 → ℤ) :=
    K_box.filter (fun k => (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k ∩
      Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ).Nonempty)
  have hcover : Metric.ball (0 : OMA.S_regular_octahedra_densest_packing_18_19.E3) ρ ⊆
      ⋃ k ∈ K, OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k := by
    intro x hx
    refine Set.mem_biUnion ?_ (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile_cover L hL x)
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ⟨x, OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile_cover L hL x, hx⟩⟩
    simp only [K_box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hxi : |x i| ≤ ρ :=
      (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.coord_le_norm x i).trans hx.le
    have hdiv_le : x i / L ≤ ρ / L := div_le_div_of_nonneg_right (abs_le.mp hxi).2 hL.le
    have hdiv_ge : -(ρ / L) ≤ x i / L := by
      have := (abs_le.mp hxi).1
      rw [← neg_div]
      exact div_le_div_of_nonneg_right this hL.le
    have hceil : ρ / L ≤ (⌈ρ / L⌉ : ℝ) := Int.le_ceil _
    have hfl_le : ⌊x i / L⌋ ≤ ⌈ρ / L⌉ + 1 := by
      have h1 : ⌊x i / L⌋ < ⌈ρ / L⌉ + 1 :=
        Int.floor_lt.mpr (by push_cast; linarith)
      omega
    have hfl_ge : -(⌈ρ / L⌉ + 1) ≤ ⌊x i / L⌋ := by
      have h1 : -((⌈ρ / L⌉ : ℝ) + 1) ≤ x i / L := by linarith
      exact Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨hfl_ge, hfl_le⟩
  -- Volume of union of tiles in K is bounded by volume (ball 0 (ρ + 2L))
  have htiles_vol : ∑ k ∈ K, volume (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k) ≤
      volume (Metric.ball (0 : E3) (ρ + 2 * L)) := by
    have hpw : Set.Pairwise (K : Set (Fin 3 → ℤ))
        (fun k1 k2 => Disjoint (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k1)
          (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k2)) :=
      fun k1 _ k2 _ hne =>
        OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile_pairwiseDisjoint L hL hne
    rw [← measure_biUnion_finset hpw (fun k _ =>
      OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.measurableSet_tile L k)]
    refine measure_mono (Set.iUnion₂_subset fun k hk => ?_)
    exact OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile_subset_ball_of_inter hL
      (Finset.mem_filter.mp hk).2
  -- Ratio bound: c * (ρ + 2L)^3 ≤ c' * ρ^3
  have hratio : c * (ρ + 2 * L) ^ 3 ≤ c' * ρ ^ 3 := by
    have h2L_le_ρ : 2 * L ≤ ρ := ((le_max_right 1 (2 * L)).trans (le_max_left _ _)).trans hρ_ge
    have hq : 24 * L * c / (c' - c) ≤ ρ := (le_max_right _ _).trans hρ_ge
    have hm : 24 * L * c ≤ (c' - c) * ρ := by
      have hpos : 0 < c' - c := sub_pos.mpr hcc'
      have := (div_le_iff₀ hpos).mp hq
      linarith
    have hcube : (ρ + 2 * L) ^ 3 ≤ ρ ^ 3 + 24 * L * ρ ^ 2 := by
      have h1 : 2 * L * ρ ≤ ρ ^ 2 := by nlinarith
      have h2 : (2 * L) ^ 2 ≤ ρ ^ 2 := by nlinarith
      have h3 : (2 * L) ^ 3 ≤ 2 * L * ρ ^ 2 := by nlinarith
      have h4 : 3 * ρ * (2 * L) ^ 2 ≤ 6 * L * ρ ^ 2 := by nlinarith
      nlinarith
    have hscaled : 24 * L * c * ρ ^ 2 ≤ (c' - c) * ρ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hm (sq_nonneg ρ)
      nlinarith
    calc c * (ρ + 2 * L) ^ 3
        ≤ c * (ρ ^ 3 + 24 * L * ρ ^ 2) := mul_le_mul_of_nonneg_left hcube hc
      _ = c * ρ ^ 3 + 24 * L * c * ρ ^ 2 := by ring
      _ ≤ c * ρ ^ 3 + (c' - c) * ρ ^ 3 := by linarith
      _ = c' * ρ ^ 3 := by ring
  have hsum_lt : ∑ k ∈ K, ENNReal.ofReal (c * L ^ 3) <
      ∑ k ∈ K, volume (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k ∩ U) := by
    have hlhs : ∑ k ∈ K, ENNReal.ofReal (c * L ^ 3) ≤
        ENNReal.ofReal c * volume (Metric.ball (0 : E3) (ρ + 2 * L)) := by
      calc ∑ k ∈ K, ENNReal.ofReal (c * L ^ 3)
          = ∑ k ∈ K, ENNReal.ofReal c *
              volume (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.volume_tile L hL k,
              ENNReal.ofReal_mul hc]
        _ = ENNReal.ofReal c *
              ∑ k ∈ K, volume (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k) := by
            rw [Finset.mul_sum]
        _ ≤ ENNReal.ofReal c * volume (Metric.ball (0 : E3) (ρ + 2 * L)) :=
            mul_le_mul_of_nonneg_left htiles_vol zero_le
    have hmid : ENNReal.ofReal c * volume (Metric.ball (0 : E3) (ρ + 2 * L)) ≤
        ENNReal.ofReal c' * volume (Metric.ball (0 : E3) ρ) := by
      rw [OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.volume_ball_eq_pow_mul (ρ + 2 * L) (by linarith),
        OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.volume_ball_eq_pow_mul ρ hρ_pos,
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hc'_pos.le]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hratio) zero_le
    have hrhs : volume (Metric.ball (0 : E3) ρ ∩ U) ≤
        ∑ k ∈ K, volume (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k ∩ U) := by
      have hsub : Metric.ball (0 : E3) ρ ∩ U ⊆
          ⋃ k ∈ K, OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k ∩ U := by
        intro x ⟨hxb, hxU⟩
        obtain ⟨k, hk, hxt⟩ := Set.mem_iUnion₂.mp (hcover hxb)
        exact Set.mem_iUnion₂.mpr ⟨k, hk, hxt, hxU⟩
      exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    exact (hlhs.trans hmid).trans_lt (hvol_U.trans_le hrhs)
  -- Pigeonhole: pick one tile k with volume (tile L k ∩ U) > c * L^3
  obtain ⟨k, _hk, hk_gt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  let u : E3 := WithLp.equiv 2 (Fin 3 → ℝ) |>.symm (fun i => (k i : ℝ) * L - 2)
  let G : Set (E3 ≃ᵢ E3) :=
    {f ∈ F | (f '' OMA.S_regular_octahedra_densest_packing_18_19.octahedron ∩
      OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k).Nonempty}
  have hbox : ∀ f ∈ G, ∀ x ∈ f '' OMA.S_regular_octahedra_densest_packing_18_19.octahedron,
      ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + (L + 4) := by
    intro f hf x hx i
    obtain ⟨z, hzf, hzt⟩ := hf.2
    have hdiam : ‖x - z‖ ≤ 2 :=
      OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.diam_pair_octahedron f hx hzf
    have hcoord : |x i - z i| ≤ 2 :=
      (OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.coord_le_norm (x - z) i).trans hdiam
    have hzi := hzt i
    have hui : u i = (k i : ℝ) * L - 2 := rfl
    rw [hui]
    constructor <;> linarith [(abs_le.mp hcoord).1, (abs_le.mp hcoord).2]
  have hGpack : OMA.S_regular_octahedra_densest_packing_18_19.IsPacking G :=
    fun f hf g hg hfg => hF f hf.1 g hg.1 hfg
  have hGfin : G.Finite :=
    OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.finite_of_packing_in_box
      (by linarith : 0 < L + 4) hGpack hbox
  have hsubU : OMA.P_regular_octahedra_densest_packing_18_19_R2_H2.tile L k ∩ U ⊆
      ⋃ f ∈ G, f '' OMA.S_regular_octahedra_densest_packing_18_19.octahedron := by
    intro x ⟨hxt, hxU⟩
    obtain ⟨f, hfF, hxf⟩ := Set.mem_iUnion₂.mp hxU
    exact Set.mem_iUnion₂.mpr ⟨f, ⟨hfF, ⟨x, hxf, hxt⟩⟩, hxf⟩
  exact ⟨L, hL, hML, u, G, fun _ hf => hf.1, hGfin, hbox, hk_gt.trans_le (measure_mono hsubU)⟩
