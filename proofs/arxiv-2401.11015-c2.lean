import OMAStatements.S_arxiv_2401_11015_c2
import Mathlib

namespace TC24
open Set OMA.S_arxiv_2401_11015_c2

lemma down {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (s : Y → X)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ y, f (s y) = y) (k : ℕ)
    (H : HasPlanners f k) : HasPlanners (id : Y → Y) k := by
  obtain ⟨U, hU, hcov, hpl⟩ := H
  have hm : Continuous fun q : Y × Y => (s q.1, q.2) := by fun_prop
  refine ⟨fun i => (fun q : Y × Y => (s q.1, q.2)) ⁻¹' U i, fun i => (hU i).preimage hm, ?_, fun i => ?_⟩
  · rw [← preimage_iUnion, hcov, preimage_univ]
  · obtain ⟨σ, hσ, h0, h1⟩ := hpl i
    refine ⟨fun q t => f (σ ⟨(s q.1.1, q.1.2), q.2⟩ t), ?_, fun q => ?_, fun q => ?_⟩
    · refine hf.comp (hσ.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd))
      fun_prop
    · simp only [h0, hfs]
    · simp only [h1, id]

lemma up {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (s : Y → X)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ y, f (s y) = y)
    (h : X × unitInterval → X) (hh : Continuous h) (hh0 : ∀ x, h (x, 0) = x)
    (hh1 : ∀ x, h (x, 1) = s (f x)) (k : ℕ)
    (H : HasPlanners (id : Y → Y) k) : HasPlanners f k := by
  obtain ⟨V, hV, hcov, hpl⟩ := H
  have hm : Continuous fun q : X × Y => (f q.1, q.2) := by fun_prop
  refine ⟨fun i => (fun q : X × Y => (f q.1, q.2)) ⁻¹' V i, fun i => (hV i).preimage hm, ?_, fun i => ?_⟩
  · rw [← preimage_iUnion, hcov, preimage_univ]
  · obtain ⟨τ, hτ, h0, h1⟩ := hpl i
    refine ⟨fun q t => if (t : ℝ) ≤ 1 / 2
      then h (q.1.1, projIcc 0 1 zero_le_one (2 * (t : ℝ)))
      else s (τ ⟨(f q.1.1, q.1.2), q.2⟩ (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))), ?_, fun q => ?_, fun q => ?_⟩
    · refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
      · refine hh.comp (Continuous.prodMk (by fun_prop) (continuous_projIcc.comp (by fun_prop)))
      · have c1 : Continuous fun q : ((fun q : X × Y => (f q.1, q.2)) ⁻¹' V i) × unitInterval =>
            (⟨(f q.1.1.1, q.1.1.2), q.1.2⟩ : V i) := Continuous.subtype_mk (by fun_prop) _
        have c2 : Continuous fun q : ((fun q : X × Y => (f q.1, q.2)) ⁻¹' V i) × unitInterval =>
            projIcc (0 : ℝ) 1 zero_le_one (2 * (q.2 : ℝ) - 1) := continuous_projIcc.comp (by fun_prop)
        exact hs.comp (hτ.comp (c1.prodMk c2))
      · rintro ⟨q, t⟩ ht
        simp only at ht
        simp only [ht]
        have e1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = 1 := by
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact projIcc_right _
        have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2) - 1) = 0 := by
          rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]; exact projIcc_left _
        rw [e1, e2, hh1, h0]
    · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
        simpa using projIcc_left (zero_le_one : (0 : ℝ) ≤ 1)
      have c : (((0 : unitInterval) : ℝ) ≤ 1 / 2) := by simp
      simp only [if_pos c, e, hh0]
    · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
        have : 2 * ((1 : unitInterval) : ℝ) - 1 = 1 := by simp; norm_num
        rw [this]; exact projIcc_right _
      have c : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by simp; norm_num
      simp only [if_neg c, e, hfs]; exact h1 _

end TC24

open TC24 OMA.S_arxiv_2401_11015_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_11015_c2.main := by
  refine ⟨fun X Y _ _ f s hf hs hfs => ⟨down f s hf hs hfs, fun ⟨h, hh, hh0, hh1⟩ k =>
    ⟨down f s hf hs hfs k, up f s hf hs hfs h hh hh0 hh1 k⟩⟩, ?_⟩
  intro E B _ _ _ _ _ _ f hsurj ε hε
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hfg : ∀ b, f (g b) = b := fun b => LinearMap.congr_fun hg b
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  have hgc : Continuous g := g.continuous_of_finiteDimensional
  set G := LinearMap.toContinuousLinearMap g with hG
  have hGb : ∀ b, ‖g b‖ ≤ ‖G‖ * ‖b‖ := fun b => G.le_opNorm b
  refine ⟨ε / (‖G‖ + 1), by positivity, fun η hη hη0 k => ?_⟩
  have bd : ∀ b : B, ‖b‖ = η → ‖g b‖ ≤ ε := fun b hb => by
    rw [le_div_iff₀ (by positivity)] at hη0
    have := hGb b
    rw [hb] at this
    nlinarith
  have hT : Continuous (TubeMap f ε η) := Continuous.subtype_mk (hfc.comp continuous_subtype_val) _
  let s : Metric.sphere (0 : B) η → Tube f ε η := fun b =>
    ⟨g b, bd b (by simpa using b.2), by rw [hfg]; simpa using b.2⟩
  have hs : Continuous s := Continuous.subtype_mk (hgc.comp continuous_subtype_val) _
  have hfs : ∀ b, TubeMap f ε η (s b) = b := fun b => Subtype.ext (hfg b)
  refine ⟨down _ s hT hs hfs k, up _ s hT hs hfs
    (fun p => ⟨(1 - (p.2 : ℝ)) • (p.1 : E) + (p.2 : ℝ) • g (f p.1), ?_, ?_⟩) ?_ ?_ ?_ k⟩
  · have t0 := p.2.2.1
    have t1 := p.2.2.2
    have b1 := bd _ p.1.2.2
    have b2 := p.1.2.1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg t0, Real.norm_of_nonneg (by linarith)]
    nlinarith
  · rw [map_add, map_smul, map_smul, hfg, ← add_smul]
    simpa using p.1.2.2
  · refine Continuous.subtype_mk ?_ _
    have : Continuous fun p : Tube f ε η × unitInterval => g (f p.1) :=
      hgc.comp (hfc.comp (by fun_prop))
    fun_prop
  · intro x; apply Subtype.ext; simp
  · intro x; apply Subtype.ext; simp [s, TubeMap]
