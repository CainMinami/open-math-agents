import OMAStatements.S_mo_203155_c2

theorem OMA.solution : type_of% @OMA.S_mo_203155_c2.main := by
  intro X instM instC f
  let F := fun (n : ℕ) (x : X) => f (2*n + 2) (f (2*n + 1) x)
  constructor
  · intro h
    let A := closure (Set.range F)
    have ha : Equicontinuous ((↑) : A → X → X) :=
      Set.Equicontinuous.closure (equicontinuous_iff_range.mp h.equicontinuous)
    let K : Set C(X, X) := {g | g.toFun ∈ A}
    have he : ContinuousMap.toFun '' K = A := by
      ext g
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hg
        exact ⟨⟨g, ha.continuous ⟨g, hg⟩⟩, hg, rfl⟩
    refine ⟨K, ArzelaAscoli.isCompact_of_equicontinuous K ?_ ?_, ?_⟩
    · rw [he]
      exact isClosed_closure.isCompact
    · exact ha.comp (fun g : K => (⟨g.val.toFun, g.property⟩ : A))
    · intro n
      refine ⟨⟨F n, h.equicontinuous.continuous n⟩,
        subset_closure (Set.mem_range_self n), ?_⟩
      intro y
      change f (2*n + 2) y = F n _
      simp [F]
  · rintro ⟨K, hk, hf⟩
    let : CompactSpace K := isCompact_iff_compactSpace.mp hk
    have hc : Continuous (fun p : K × X => p.1.val p.2) :=
      (continuous_subtype_val.comp continuous_fst).eval continuous_snd
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hc) ε hε
    refine ⟨δ, hδ, fun x y hxy n => ?_⟩
    obtain ⟨g, hg, eg⟩ := hf n
    rw [eg, eg, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    exact hd (a := (⟨g, hg⟩, x)) (b := (⟨g, hg⟩, y)) (by
      simpa [Prod.dist_eq, hδ] using hxy)
