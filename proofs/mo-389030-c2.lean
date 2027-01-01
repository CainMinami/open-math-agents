import OMAStatements.S_mo_389030_c2

open OMA.S_mo_389030_c2 Filter Topology

private theorem assemble {X Y : Type} {R : X → X → Y → Y → Prop}
    {K : X → Set Y} (hK : ∀ x, (K x).Finite) (h : Fits R K) :
    ∃ F : X → Y, ∀ x t, R x t (F x) (F t) := by
  classical
  unfold Fits at h
  choose g hg using h
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have stable (x : X) : ∃ y : K x, ∀ᶠ s in (U : Filter (Finset X)),
      ∃ hx : x ∈ s, g s ⟨x, hx⟩ = y := by
    let : Finite (K x) := (hK x).to_subtype
    have he : ∀ᶠ s in (U : Filter (Finset X)), ∃ y : K x,
        ∃ hx : x ∈ s, g s ⟨x, hx⟩ = y := by
      filter_upwards [(eventually_ge_atTop ({x} : Finset X)).filter_mono
        (Ultrafilter.of_le atTop)] with s hs
      have hx : x ∈ s := hs (Finset.mem_singleton_self x)
      exact ⟨_, hx, rfl⟩
    obtain ⟨y, hy⟩ := frequently_exists.mp he.frequently
    exact ⟨y, Ultrafilter.frequently_iff_eventually.mp hy⟩
  choose v hv using stable
  refine ⟨fun x => (v x).val, fun x t => ?_⟩
  obtain ⟨s, ⟨hx, ex⟩, ht, et⟩ := ((hv x).and (hv t)).exists
  have hr := hg s ⟨x, hx⟩ ⟨t, ht⟩
  rw [ex, et] at hr
  exact hr

private theorem triangle (f : ℝ → ℝ → ℝ) (hf : ∀ x, Continuous (f x)) :
    Translates f ↔ ∀ x t u, f x t + f t u = f x u := by
  constructor
  · rintro ⟨F, _, h⟩ x t u
    rw [← h, ← h, ← h]
    ring
  · intro h
    exact ⟨f 0, hf 0, fun x t => by linarith [h 0 x t]⟩

theorem OMA.solution : type_of% @OMA.S_mo_389030_c2.main := by
  refine ⟨?_, triangle, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro X Y _ _ n m φ ψ hφ hψ f hf R D G
    have glue (K : X → Set Y) (hk : ∀ x, (K x).Finite) (hs : Fits R K) : G := by
      obtain ⟨F, hF⟩ := assemble hk hs
      refine ⟨F, continuous_iff_continuousAt.mpr (fun x => ?_), hF⟩
      have ha := (φ x).continuousAt (hφ x)
      have hb := (hf x).continuousAt
        ((φ x).open_target.mem_nhds ((φ x).map_source (hφ x)))
      have hc : f x (φ x x) ∈ (ψ (F x)).target := by
        rw [← (hF x x (hφ x)).2]
        exact (ψ (F x)).map_source (hψ _)
      apply ((((ψ (F x)).symm.continuousAt hc).comp hb).comp ha).congr
      filter_upwards [(φ x).open_source.mem_nhds (hφ x)] with t ht
      change (ψ (F x)).symm (f x (φ x t)) = F t
      rw [← (hF x t ht).2, (ψ (F x)).left_inv (hF x t ht).1]
    have diag (F : X → Y) (h : ∀ x t, R x t (F x) (F t)) (x : X) :
        F x ∈ D x := (h x x (hφ x)).2
    constructor
    · constructor
      · rintro ⟨F, _, h⟩
        refine ⟨fun x => {F x}, fun x => ⟨Set.finite_singleton _, ?_⟩, ?_⟩
        · exact Set.singleton_subset_iff.mpr (diag F h x)
        · exact fun s => ⟨fun x => ⟨F x.val, rfl⟩, fun x t => h x.val t.val⟩
      · rintro ⟨K, hk, hs⟩
        exact glue K (fun x => (hk x).1) hs
    · intro hd
      refine ⟨?_, glue D hd⟩
      rintro ⟨F, _, h⟩ s
      exact ⟨fun x => ⟨F x.val, diag F h _⟩, fun x t => h x.val t.val⟩
  · intro x
    fun_prop
  · simp
  · intro h
    have bad := (triangle (fun x t => (t - x)^2) (by intro x; fun_prop)).mp h 0 1 0
    norm_num at bad
  · exact ⟨⟨id, continuous_id, fun _ _ => rfl⟩, 0, 1, 0, by norm_num⟩
