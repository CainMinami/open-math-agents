import OMAStatements.S_mo_232650_c2

open Set Topology Filter TopologicalSpace
open OMA.S_mo_232650_c2

namespace ComplexCharts

private theorem analytic_compact {X : Type} [TopologicalSpace X]
    (h : HasAnalyticCharts X) : LocallyCompactSpace X := by
  constructor
  intro x W hW
  obtain ⟨n, U, Z, F, hU, ha, hZ, e, he, y, rfl⟩ := h x
  have hc : IsClosed ((Subtype.val : U → _) ⁻¹' Z) := by
    have eq : (Subtype.val : U → _) ⁻¹' Z =
        ⋂ g ∈ F, {u : U | g u = 0} := by
      ext u
      simp [hZ]
    rw [eq]
    refine isClosed_iInter fun g => isClosed_iInter fun hg => ?_
    exact isClosed_eq (continuousOn_iff_continuous_domRestrict.mp
      (ha g hg).continuousOn) continuous_const
  obtain ⟨C, hC, hpre⟩ := isClosed_induced_iff.mp hc
  have hl : IsLocallyClosed Z := by
    refine ⟨U, C, hU, hC, ?_⟩
    ext z
    have hz : z ∈ Z → z ∈ U := by rw [hZ]; exact fun h => h.1
    by_cases hu : z ∈ U
    · have hm : z ∈ C ↔ z ∈ Z := Set.ext_iff.mp hpre ⟨z, hu⟩
      simp [hu, hm]
    · simp [hu, mt hz hu]
  let : LocallyCompactSpace Z := hl.locallyCompactSpace
  obtain ⟨K, hy, hsub, hK⟩ := local_compact_nhds (he.continuous.continuousAt hW)
  exact ⟨e '' K, he.isOpenMap.image_mem_nhds hy, image_subset_iff.mpr hsub,
    hK.image he.continuous⟩

variable {B : Type} [CommRing B] [Algebra ℂ B]

noncomputable section

local instance : TopologicalSpace (B →ₐ[ℂ] ℂ) := pointTopology B

private theorem ev_cont (a : B) : Continuous (fun p : B →ₐ[ℂ] ℂ => p a) :=
  (continuous_apply a).comp (continuous_induced_dom (f := fun p : B →ₐ[ℂ] ℂ => (p : B → ℂ)))

private theorem affine_open {U : Set (B →ₐ[ℂ] ℂ)} (h : AffineOpen U) : IsOpen U := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨d, hd, hu⟩ := h p hp
  exact mem_of_superset ((isOpen_ne_fun (ev_cont d) continuous_const).mem_nhds hd)
    (fun q hq => hu q hq)

open MvPolynomial in
private theorem affine_model [hB : Algebra.FiniteType ℂ B] :
    ∃ (n : ℕ) (v : (B →ₐ[ℂ] ℂ) → Fin n → ℂ) (F : Set ((Fin n → ℂ) → ℂ)),
      IsEmbedding v ∧ (∀ g ∈ F, AnalyticOnNhd ℂ g univ) ∧
      range v = {z | z ∈ univ ∧ ∀ g ∈ F, g z = 0} := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hB
  let v := fun (p : B →ₐ[ℂ] ℂ) (i : Fin n) => p (f (X i))
  have eval_v (p : B →ₐ[ℂ] ℂ) (P : MvPolynomial (Fin n) ℂ) :
      eval (v p) P = p (f P) := by
    have he : aeval (v p) = p.comp f := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      rfl
    change aeval (v p) P = _
    rw [he]
    rfl
  let F : Set ((Fin n → ℂ) → ℂ) := {g | ∃ P, f P = 0 ∧ g = fun z => eval z P}
  refine ⟨n, v, F, ?_, ?_, ?_⟩
  · choose repr hr using hf
    let back := fun (z : Fin n → ℂ) (b : B) => eval z (repr b)
    have hc : Continuous v := continuous_pi fun i => ev_cont _
    have hb : Continuous back := continuous_pi fun b => (repr b).continuous_eval
    have eq : back ∘ v = fun p : B →ₐ[ℂ] ℂ => (p : B → ℂ) := by
      funext p b
      exact (eval_v p (repr b)).trans (congrArg p (hr b))
    refine ⟨IsInducing.of_comp hc hb ?_, ?_⟩
    · rw [eq]
      exact ⟨rfl⟩
    · intro p q hp
      apply DFunLike.ext'
      change (fun p : B →ₐ[ℂ] ℂ => (p : B → ℂ)) p =
        (fun p : B →ₐ[ℂ] ℂ => (p : B → ℂ)) q
      rw [← eq, Function.comp_apply, Function.comp_apply, hp]
  · rintro g ⟨P, _, rfl⟩
    exact AnalyticOnNhd.eval_mvPolynomial P
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      rintro g ⟨P, hP, rfl⟩
      change eval (v p) P = 0
      rw [eval_v, hP, map_zero]
    · rintro ⟨_, hz⟩
      have hker : RingHom.ker f.toRingHom ≤ RingHom.ker (eval z) := by
        intro P hp
        exact RingHom.mem_ker.mpr (hz _ ⟨P, RingHom.mem_ker.mp hp, rfl⟩)
      let l := f.toRingHom.liftOfSurjective hf ⟨eval z, hker⟩
      have hl (P) : l (f P) = eval z P :=
        RingHom.liftOfSurjective_comp_apply f.toRingHom hf ⟨eval z, hker⟩ P
      have hcomm (r : ℂ) : l (algebraMap ℂ B r) = algebraMap ℂ ℂ r := by
        rw [← f.commutes, hl]
        exact (aeval z).commutes r
      let p : B →ₐ[ℂ] ℂ := { l with commutes' := hcomm }
      refine ⟨p, ?_⟩
      funext i
      exact (hl (X i)).trans (eval_X _)

variable {X I : Type} {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
  {c : ∀ i, (A i →ₐ[ℂ] ℂ) → X}

private theorem ordinary_open {U : Set X} (h : ZariskiOpen c U) :
    IsOpen[classicalTopology c] U :=
  isOpen_iSup_iff.mpr fun i => affine_open (h i)

private theorem chart_open (hc : RegularAtlas c) (j : I) :
    letI := classicalTopology c
    IsOpenEmbedding (c j) := by
  classical
  let := classicalTopology c
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (hc.1 j) ?_
  · exact continuous_def.mpr fun s hs => isOpen_iSup_iff.mp hs j
  intro W hW
  apply isOpen_iSup_iff.mpr
  intro i
  change IsOpen (c i ⁻¹' (c j '' W))
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨q, hq, heq⟩ := hp
  have hopen : IsOpen (c i ⁻¹' range (c j)) := affine_open (hc.2.2.1 j i)
  have near : ∀ᶠ r in 𝓝 p, ∃ s, c j s = c i r := hopen.mem_nhds ⟨q, heq⟩
  let : Nonempty (A j →ₐ[ℂ] ℂ) := ⟨q⟩
  choose! t ht using (show ∀ r, (∃ s, c j s = c i r) → ∃ s, c j s = c i r from
    fun _ h => h)
  have ht' : ∀ᶠ r in 𝓝 p, c i r = c j (t r) :=
    near.mono fun r hr => (ht r hr).symm
  have htp : t p = q := hc.1 j (ht'.self_of_nhds.symm.trans heq.symm)
  have hcont : ContinuousAt t p := by
    have hind : IsInducing (fun s : A j →ₐ[ℂ] ℂ => (s : A j → ℂ)) := ⟨rfl⟩
    apply hind.continuousAt_iff.mpr
    apply continuousAt_pi.mpr
    intro b
    obtain ⟨a, d, hd, hfrac⟩ := hc.2.2.2 i j p q heq.symm b
    apply ((ev_cont a).continuousAt.div (ev_cont d).continuousAt hd).congr_of_eventuallyEq
    filter_upwards [ht', (ev_cont d).continuousAt.eventually_ne hd] with r hr hn
    exact hfrac r (t r) hr hn
  have hw : ∀ᶠ r in 𝓝 p, t r ∈ W :=
    hcont (hW.mem_nhds (htp.symm ▸ hq))
  filter_upwards [ht', hw] with r hr hrw
  exact ⟨t r, hrw, hr.symm⟩

private theorem algebraic_charts [∀ i, Algebra.FiniteType ℂ (A i)] (hc : RegularAtlas c) :
    letI := classicalTopology c
    HasAnalyticCharts X := by
  let := classicalTopology c
  intro x
  obtain ⟨i, p, rfl⟩ := hc.2.1 x
  obtain ⟨n, v, F, hv, ha, he⟩ := affine_model (B := A i)
  let e := hv.toHomeomorph.symm
  refine ⟨n, univ, range v, F, isOpen_univ, ha, he, c i ∘ e,
    (chart_open hc i).comp e.isOpenEmbedding, e.symm p, ?_⟩
  exact congrArg (c i) (e.apply_symm_apply p)

end

end ComplexCharts

open ComplexCharts in
theorem OMA.solution : type_of% @OMA.S_mo_232650_c2.main := by
  refine ⟨fun _ _ h => analytic_compact h, ?_⟩
  intro X I A _ _ _ c hc
  let := classicalTopology c
  have h := algebraic_charts hc
  let : LocallyCompactSpace X := analytic_compact h
  refine ⟨h, inferInstance, ?_⟩
  intro U V hU hV
  have hl : IsLocallyClosed (U \ V) :=
    ⟨U, Vᶜ, ordinary_open hU, (ordinary_open hV).isClosed_compl, rfl⟩
  exact hl.locallyCompactSpace

