import OMAStatements.S_mo_451689_c2
import Mathlib

namespace W451689
open Filter Topology

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- the fibre product -/
abbrev Z (f : C(X, Y)) (p : E → Y) := {z : X × E // f z.1 = p z.2}

lemma proper_snd (f : C(X, Y)) (p : E → Y) (hp : Continuous p) (hf : IsProperMap f) :
    IsProperMap (fun z : Z f p => z.1.2) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨by fun_prop, fun U e hU => ?_⟩
  have h1 : Tendsto f (U.map (fun z : Z f p => z.1.1)) (𝓝 (p e)) := by
    have h2 : Tendsto (fun z : Z f p => p z.1.2) U (𝓝 (p e)) := (hp.tendsto e).comp hU
    have h3 : (fun z : Z f p => p z.1.2) = f ∘ (fun z : Z f p => z.1.1) := by
      funext z; exact z.2.symm
    rw [h3] at h2
    exact tendsto_map'_iff.2 h2
  obtain ⟨x, hx, hle⟩ := hf.ultrafilter_le_nhds_of_tendsto h1
  refine ⟨⟨(x, e), hx⟩, rfl, ?_⟩
  rw [nhds_subtype_eq_comap, ← map_le_iff_le_comap, nhds_prod_eq]
  exact Tendsto.prodMk (f := (U : Filter (Z f p))) (show Tendsto (fun z : Z f p => z.1.1) U (𝓝 x) from hle) hU

lemma conn (f : C(X, Y)) (p : E → Y) (hp : Continuous p) (hf : IsProperMap f)
    (hfib : ∀ y : Y, IsConnected (f ⁻¹' {y})) [ConnectedSpace E] : ConnectedSpace (Z f p) := by
  have hpr := proper_snd f p hp hf
  have hs : Function.Surjective (fun z : Z f p => z.1.2) := fun e => by
    obtain ⟨x, hx⟩ := (hfib (p e)).1
    exact ⟨⟨(x, e), hx⟩, rfl⟩
  have hfz : ∀ e : E, IsConnected ((fun z : Z f p => z.1.2) ⁻¹' {e}) := by
    intro e
    have : ((fun z : Z f p => z.1.2) ⁻¹' {e}) =
        Set.range (fun x : f ⁻¹' {p e} => (⟨(x.1, e), x.2⟩ : Z f p)) := by
      ext z
      constructor
      · rintro rfl
        exact ⟨⟨z.1.1, z.2⟩, rfl⟩
      · rintro ⟨x, rfl⟩; rfl
    rw [this]
    haveI := isConnected_iff_connectedSpace.1 (hfib (p e))
    exact isConnected_range (by fun_prop)
  have hq := hpr.isClosedMap.isQuotientMap hpr.continuous hs
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨z, -⟩ := hs e
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨z, ?_⟩
  rw [← hq.isCoinducing.preimage_connectedComponent hfz z,
    Set.eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (Set.mem_univ _)),
    Set.preimage_univ]

lemma loc (f : C(X, Y)) (p : E → Y) (hp : IsLocalHomeomorph p) [LocallyPathConnectedSpace X]
    (z : Z f p) : ∀ᶠ w in 𝓝 z, Joined z w := by
  obtain ⟨φ, hφ, rfl⟩ := hp z.1.2
  have hV : f ⁻¹' φ.target ∈ 𝓝 z.1.1 := by
    refine f.continuous.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds ?_)
    rw [z.2]; exact φ.map_source hφ
  obtain ⟨N, ⟨hN, hNp⟩, hNV⟩ := (path_connected_basis z.1.1).mem_iff.1 hV
  have h1 : ∀ᶠ w : Z f φ in 𝓝 z, w.1.1 ∈ N :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hN
  have h2 : ∀ᶠ w : Z f φ in 𝓝 z, w.1.2 ∈ φ.source :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hφ)
  filter_upwards [h1, h2] with w hw1 hw2
  obtain ⟨γ, hγ⟩ := hNp.joinedIn _ (mem_of_mem_nhds hN) _ hw1
  have hc : Continuous (fun t => φ.symm (f (γ t))) :=
    φ.continuousOn_symm.comp_continuous (f.continuous.comp γ.continuous) (fun t => hNV (hγ t))
  refine ⟨⟨⟨fun t => ⟨(γ t, φ.symm (f (γ t))), (φ.right_inv (hNV (hγ t))).symm⟩,
    (γ.continuous.prodMk hc).subtype_mk _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    refine Prod.ext γ.source ?_
    show φ.symm (f (γ 0)) = z.1.2
    rw [γ.source, z.2, φ.left_inv hφ]
  · apply Subtype.ext
    refine Prod.ext γ.target ?_
    show φ.symm (f (γ 1)) = w.1.2
    rw [γ.target, w.2, φ.left_inv hw2]

lemma joined_all {W : Type} [TopologicalSpace W] [ConnectedSpace W]
    (h : ∀ z : W, ∀ᶠ w in 𝓝 z, Joined z w) (a b : W) : Joined a b := by
  have hcl : IsClopen {w | Joined a w} := by
    refine ⟨⟨?_⟩, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [h w] with v hv hav
      exact hw (Joined.trans hav hv.symm)
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [h w] with v hv
      exact Joined.trans hw hv
  have := hcl.eq_univ ⟨a, Joined.refl a⟩
  exact (this ▸ Set.mem_univ b : b ∈ {w | Joined a w})

lemma cast_hom {a b a' b' : Y} (ha : a' = a) (hb : b' = b) (q r : Path a b)
    (h : Path.Homotopic q r) : Path.Homotopic (q.cast ha hb) (r.cast ha hb) := by
  subst ha; subst hb; exact h

end W451689

open W451689 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_451689_c2.main := by
  intro X Y E _ _ _ _ _ p hp hps f hf hfib x
  have key : Function.Surjective (FundamentalGroup.map f x) := by
    intro g
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep g
    obtain ⟨e, he⟩ := hps (f x)
    obtain ⟨Γ, hΓ, hΓ0⟩ := hp.exists_path_lifts γ e (by simp [he])
    have hΓ1 : p (Γ 1) = f x := by
      have := congrFun hΓ 1
      simpa using this
    haveI := conn f p hp.continuous hf hfib
    obtain ⟨ζ⟩ := joined_all (loc f p hp.isLocalHomeomorph)
      (⟨(x, e), he.symm⟩ : Z f p) ⟨(x, Γ 1), hΓ1.symm⟩
    let δ : Path x x := ζ.map (f := fun z : Z f p => z.1.1) (by fun_prop)
    let q : Path e (Γ 1) := ζ.map (f := fun z : Z f p => z.1.2) (by fun_prop)
    let r : Path e (Γ 1) := ⟨Γ, hΓ0, rfl⟩
    have h1 : Path.Homotopic q r := SimplyConnectedSpace.paths_homotopic q r
    have h2 := cast_hom he.symm hΓ1.symm _ _ (h1.map ⟨p, hp.continuous⟩)
    refine ⟨FundamentalGroup.fromPath (Quotient.mk _ δ), ?_⟩
    have e1 : (q.map (ContinuousMap.mk p hp.continuous).continuous).cast he.symm hΓ1.symm
        = δ.map f.continuous := by
      ext t; exact (ζ t).2.symm
    have e2 : (r.map (ContinuousMap.mk p hp.continuous).continuous).cast he.symm hΓ1.symm = γ := by
      ext t; exact congrFun hΓ t
    rw [e1, e2] at h2
    exact Quotient.sound h2
  refine ⟨key, ?_⟩
  rw [MonoidHom.range_eq_top.2 key]
  infer_instance
