import OMAStatements.S_mo_491814_c2

open Set MeasureTheory OMA.S_mo_491814_c2
open scoped Topology
namespace Geometry491814
variable {d : ℕ} {K L : Set (Space d)}

private lemma cont (u : Directions d) : Continuous (coord u) :=
  (coord u).continuous_of_finiteDimensional

private lemma sight (hK : IsCompact K) (u : Directions d) (v : Space d)
    (hv : v ≠ 0) (hu : coord u v = 0) :
    visible K v ⊆ frontier K ∧ coord u '' visible K v = coord u '' K := by
  constructor
  · rintro x ⟨hx, hout⟩
    refine ⟨subset_closure hx, fun hi => ?_⟩
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    have ht : {t : ℝ | x + t • v ∈ K} ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨t, ht0, htx⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ht) :
        Ioi (0 : ℝ) ∩ {t : ℝ | x + t • v ∈ K} ∈ 𝓝[>] (0 : ℝ))
    exact hout t ht0 htx
  refine Set.Subset.antisymm (image_mono fun _ hx => hx.1) ?_
  rintro _ ⟨x, hx, rfl⟩
  let F := K ∩ (coord u ⁻¹' {coord u x})
  have hF : IsCompact F := hK.inter_right (isClosed_singleton.preimage (cont u))
  let f := innerₗ (Space d) v
  obtain ⟨y, hy, hmax⟩ := hF.exists_isMaxOn ⟨x, hx, rfl⟩
    f.continuous_of_finiteDimensional.continuousOn
  have he : coord u y = coord u x := hy.2
  refine ⟨y, ⟨hy.1, ?_⟩, he⟩
  intro t ht hmem
  have hm : y + t • v ∈ F := by
    refine ⟨hmem, ?_⟩
    change coord u (y + t • v) = coord u x
    simp [hu, he]
  have hf : 0 < f v := real_inner_self_pos.mpr hv
  have hle : f (y + t • v) ≤ f y := hmax hm
  rw [map_add, map_smul, smul_eq_mul] at hle
  exact (lt_add_of_pos_right _ (mul_pos ht hf)).not_ge hle

private lemma integrableLength (hK : IsCompact K) (cK : Convex ℝ K) :
    Integrable (projectedLength K) (volume : Measure (Space d)).toSphere := by
  suffices Continuous (projectedLength K) from
    this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rcases K.eq_empty_or_nonempty with rfl | hn
  · have he : projectedLength (∅ : Set (Space d)) = fun _ => 0 := by
      funext u
      simp [projectedLength]
    rw [he]
    exact continuous_const
  let f := fun u : Directions d => fun x : Space d => coord u x
  have hc : Continuous ↿f := by
    change Continuous (fun p : Directions d × Space d => inner ℝ p.1.val p.2)
    fun_prop
  have he : projectedLength K = fun u : Directions d =>
      max (sSup (f u '' K) - sInf (f u '' K)) 0 := by
    funext u
    have hi := eq_Icc_of_connected_compact
      ((show IsConnected K from ⟨hn, cK.isPreconnected⟩).image _ (cont u).continuousOn)
      (hK.image (cont u))
    exact (congrArg (fun S : Set ℝ => volume.real S) hi).trans Real.volume_real_Icc
  rw [he]
  exact ((hK.continuous_sSup (f := f) hc).sub
    (hK.continuous_sInf (f := f) hc)).max continuous_const

private lemma valuation (hK : IsCompact K) (hL : IsCompact L)
    (hc : Convex ℝ (K ∪ L)) (u : Directions d) :
    projectedLength (K ∪ L) u + projectedLength (K ∩ L) u =
      projectedLength K u + projectedLength L u := by
  have he : coord u '' (K ∩ L) = coord u '' K ∩ coord u '' L := by
    refine Subset.antisymm (image_inter_subset _ _ _) ?_
    rintro t ⟨⟨x, hx, ex⟩, y, hy, ey⟩
    let F := (K ∪ L) ∩ (coord u ⁻¹' {t})
    have hF : Convex ℝ F := hc.inter ((convex_singleton t).linear_preimage (coord u))
    obtain ⟨z, hz, hkl⟩ := isPreconnected_closed_iff.mp hF.isPreconnected K L
      hK.isClosed hL.isClosed inter_subset_left
      ⟨x, ⟨Or.inl hx, ex⟩, hx⟩ ⟨y, ⟨Or.inr hy, ey⟩, hy⟩
    exact ⟨z, hkl, hz.2⟩
  unfold projectedLength
  rw [image_union, he]
  exact measureReal_union_add_inter (hL.image (cont u)).measurableSet
    (hK.image (cont u)).measure_ne_top (hL.image (cont u)).measure_ne_top

end Geometry491814
open Geometry491814

theorem OMA.solution : type_of% @OMA.S_mo_491814_c2.main := by
  intro d hd K hK cK
  refine ⟨sight hK, ?_, ?_⟩
  · have he : projectedLength (frontier K) = projectedLength K := by
      funext u
      have hk : (coord u).ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
        simp [Space]
        omega)
      obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
      obtain ⟨hs, hi⟩ := sight hK u v hn hv
      have e : coord u '' frontier K = coord u '' K :=
        Subset.antisymm (image_mono hK.isClosed.frontier_subset)
          (hi ▸ image_mono hs)
      unfold projectedLength
      rw [e]
    unfold firstIntrinsicVolume
    rw [he]
  · intro L hL cL hc
    unfold firstIntrinsicVolume
    rw [← add_div, ← add_div, ← integral_add (integrableLength (hK.union hL) hc)
      (integrableLength (hK.inter hL) (cK.inter cL)),
      ← integral_add (integrableLength hK cK) (integrableLength hL cL)]
    exact congrArg (fun a : ℝ => a / kubotaFactor d)
      (integral_congr_ae (Filter.Eventually.of_forall (valuation hK hL hc)))
