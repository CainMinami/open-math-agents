import OMAStatements.S_mo_324703_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_324703_c2
open scoped ENNReal

private theorem extendPlan {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (p : Measure A) [IsProbabilityMeasure p] (f : A → B) (hf : Measurable f)
    (q : Measure (B × C)) [IsProbabilityMeasure q] (h : p.map f = q.fst) :
    ∃ r : Measure (A × C), IsProbabilityMeasure r ∧ r.map Prod.fst = p ∧
      r.map (fun z => (f z.1, z.2)) = q := by
  refine ⟨p ⊗ₘ (q.condKernel.comap f hf), inferInstance, Measure.fst_compProd _ _, ?_⟩
  ext s hs
  have hg : Measurable (fun z : A × C => (f z.1, z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs)]
  have hm : Measurable (fun b => q.condKernel b (Prod.mk b ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  exact (lintegral_map hm hf).symm.trans (by rw [h]; exact Measure.lintegral_condKernel_mem hs)

private theorem project {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {p : Measure A} {q : Measure B} {f : A → B} {g : B → C}
    (h : p.map f = q) (hf : Measurable f) (hg : Measurable g) :
    p.map (g ∘ f) = q.map g := (Measure.map_map hg hf).symm.trans (by rw [h])

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
  {μ μ' : Measure S} {ν ν' : Measure T} {π : Measure (S × T)}
  {a : Measure (S × S)} {b : Measure (T × T)}

private theorem liftPlan [StandardBorelSpace S] [StandardBorelSpace T] [Nonempty S] [Nonempty T]
    (hp : Couples π μ ν) (ha : Couples a μ μ') (hb : Couples b ν ν') :
    ∃ γ Γ, Couples γ μ' ν' ∧ Couples Γ π γ ∧
      Γ.map (fun z => (z.1.1, z.2.1)) = a ∧ Γ.map (fun z => (z.1.2, z.2.2)) = b := by
  let := hp.1
  let := ha.1
  let := hb.1
  obtain ⟨r, hr, hrp, hra⟩ := extendPlan π Prod.fst measurable_fst a
    (hp.2.1.trans ha.2.1.symm)
  let f : (S × T) × S → T := Prod.snd ∘ Prod.fst
  have hf : Measurable f := measurable_snd.comp measurable_fst
  obtain ⟨w, hw, hwr, hwb⟩ := extendPlan r f hf b
    ((project hrp measurable_fst measurable_snd).trans (hp.2.2.trans hb.2.1.symm))
  let k : ((S × T) × S) × T → (S × T) × (S × T) := fun z => (z.1.1, z.1.2, z.2)
  have hk : Measurable k := by unfold k; fun_prop
  let Γ := w.map k
  have : IsProbabilityMeasure Γ := Measure.isProbabilityMeasure_map hk.aemeasurable
  have hΓ : w.map k = Γ := rfl
  have h₁ : Γ.map Prod.fst = π :=
    (project hΓ hk measurable_fst).symm.trans
      ((project hwr measurable_fst measurable_fst).trans hrp)
  have h₂ : Γ.map (fun z => (z.1.1, z.2.1)) = a :=
    (project hΓ hk (show Measurable (fun z : (S × T) × (S × T) => (z.1.1, z.2.1))
      from by fun_prop)).symm.trans
      ((project hwr measurable_fst (show Measurable (fun z : (S × T) × S => (z.1.1, z.2))
        from by fun_prop)).trans hra)
  have h₃ : Γ.map (fun z => (z.1.2, z.2.2)) = b :=
    (project hΓ hk (show Measurable (fun z : (S × T) × (S × T) => (z.1.2, z.2.2))
      from by fun_prop)).symm.trans hwb
  refine ⟨Γ.map Prod.snd, Γ, ⟨Measure.isProbabilityMeasure_map measurable_snd.aemeasurable,
    ?_, ?_⟩, ⟨inferInstance, h₁, rfl⟩, h₂, h₃⟩
  · rw [Measure.map_map measurable_fst measurable_snd]
    exact (project h₂ (by fun_prop) measurable_snd).trans ha.2.2
  · rw [Measure.map_map measurable_snd measurable_snd]
    exact (project h₃ (by fun_prop) measurable_snd).trans hb.2.2

private theorem reversePlan (hp : Couples π μ ν) : Couples (π.map Prod.swap) ν μ := by
  let := hp.1
  refine ⟨Measure.isProbabilityMeasure_map measurable_swap.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact hp.2.2
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact hp.2.1

private theorem costBound {γ q : Measure (S × T)} {Γ : Measure ((S × T) × (S × T))}
    {c : S × T → ℝ≥0∞} {d : S × S → ℝ≥0∞} {e : T × T → ℝ≥0∞}
    (hc : Measurable c) (hd : Measurable d) (he : Measurable e)
    (h : ∀ u v, c v ≤ c u + (d (u.1, v.1) + e (u.2, v.2)))
    (hγ : Optimal c μ' ν' γ) (hq : Couples q μ' ν') (hΓ : Couples Γ π q)
    (ha : Γ.map (fun z => (z.1.1, z.2.1)) = a)
    (hb : Γ.map (fun z => (z.1.2, z.2.2)) = b) :
    (∫⁻ z, c z ∂γ) ≤ (∫⁻ z, c z ∂π) + ((∫⁻ z, d z ∂a) + (∫⁻ z, e z ∂b)) := by
  apply (hγ.2 q hq).trans
  have hx : Measurable (fun z : (S × T) × (S × T) => (z.1.1, z.2.1)) := by fun_prop
  have hy : Measurable (fun z : (S × T) × (S × T) => (z.1.2, z.2.2)) := by fun_prop
  rw [← hΓ.2.2, ← hΓ.2.1, ← ha, ← hb, lintegral_map hc measurable_snd,
    lintegral_map hc measurable_fst, lintegral_map hd hx, lintegral_map he hy,
    ← lintegral_add_left (show Measurable (fun z : (S × T) × (S × T) =>
      d (z.1.1, z.2.1)) from hd.comp hx),
    ← lintegral_add_left (show Measurable (fun z : (S × T) × (S × T) =>
      c z.1) from hc.comp measurable_fst)]
  exact lintegral_mono (fun z => h z.1 z.2)

theorem OMA.solution : type_of% @OMA.S_mo_324703_c2.main := by
  intro S T _ _ _ _ μ ν _ _ π hp n m _ _ x y a b ha hb
  let : Nonempty S := ⟨x 0⟩
  let : Nonempty T := ⟨y 0⟩
  have forward := liftPlan hp ha hb
  refine ⟨forward, ?_⟩
  intro c d e hc hd he h₁ h₂ hπ γ hγ
  constructor
  · obtain ⟨q, Γ, hq, hΓ, hx, hy⟩ := forward
    exact costBound hc hd he h₁ hγ hq hΓ hx hy
  · obtain ⟨q, Γ, hq, hΓ, hx, hy⟩ := liftPlan hγ.1 (reversePlan ha) (reversePlan hb)
    have H := costBound hc (hd.comp measurable_swap) (he.comp measurable_swap)
      (fun u v => h₂ v u) hπ hq hΓ hx hy
    rw [lintegral_map (hd.comp measurable_swap) measurable_swap,
        lintegral_map (he.comp measurable_swap) measurable_swap] at H
    exact H
