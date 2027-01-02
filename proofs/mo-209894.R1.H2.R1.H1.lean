import OMAReductions.R_mo_209894_R1_H2_R1
import Mathlib

/-!
# Grzegorek's theorem: a universally null set as large as a non-null set

Step mo-209894.R1.H2.R1.H1 asks for a set S of reals that is not Lebesgue null, and an injection
of S into a set U that is null for every atomless Borel probability measure on the line.

This is a known theorem of ZFC. Source: E. Grzegorek, Solution of a problem of Banach on
sigma-fields without continuous measures, Bull. Acad. Polon. Sci. Ser. Sci. Math. 28 (1980), 7-10.
It is quoted as Theorem 2(1) in https://shelah.logic.at/files/181438/732.pdf, in the form
"there is a universally null set of cardinality non(N)". The proof below was written out for this
file; the original article was not consulted. No novelty is claimed.

Proof. Let S be a non-null set of least cardinality, well-ordered with initial segments of smaller
size. Each closed initial segment N a is null, so it lies in a null G-delta set. Code that set by a
real g a, with g injective, so that all these sets are sections of one planar Borel set D
(`codes`). Put U = range g. Given an atomless law on the line, Fubini's theorem for its trace on U
and the trace of Lebesgue measure on S gives b in S such that the points u of U with b in the section
of D at u form a null set. This set contains g a for every a at or after b. The codes g a for a
before b form a set of size less than that of S. Such a set is null for every atomless law, because
the distribution function carries that law to Lebesgue measure on [0,1] (`small_null`).

What this does not show: it does not settle the question mo-209894. The extraction step H2 of the same
reduction is not touched.
-/

namespace OMA.Grz

open MeasureTheory Set

/-- The distribution function of an atomless law on the line is continuous. -/
theorem cdf_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ r : ℝ, μ {r} = 0) :
    Continuous (ProbabilityTheory.cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have mono := ProbabilityTheory.monotone_cdf μ
  have e : (ProbabilityTheory.cdf μ).measure {x} = 0 := by
    rw [ProbabilityTheory.measure_cdf, h]
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at e
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨mono.continuousWithinAt_Iio_iff_leftLim_eq.mpr (le_antisymm (mono.leftLim_le le_rfl) e), ?_⟩
  exact ((ProbabilityTheory.cdf μ).right_continuous x).mono Ioi_subset_Ici_self

/-- Sets below a level of the distribution function have the expected mass. -/
theorem level (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ r : ℝ, μ {r} = 0) (t : ℝ) :
    μ {x | ProbabilityTheory.cdf μ x ≤ t} ≤ ENNReal.ofReal t := by
  set F := ProbabilityTheory.cdf μ
  have cont : Continuous F := cdf_cont μ h
  have mono : Monotone F := ProbabilityTheory.monotone_cdf μ
  rcases le_or_gt 1 t with ht | ht
  · exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal ht)
  rcases eq_empty_or_nonempty {x | F x ≤ t} with he | hne
  · rw [he, measure_empty]; exact bot_le
  have bdd : BddAbove {x | F x ≤ t} := by
    obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht)).exists
    exact ⟨b, fun x hx => le_of_not_gt fun hlt => (hb.trans_le (mono hlt.le)).not_ge hx⟩
  have closed : IsClosed {x | F x ≤ t} := isClosed_le cont continuous_const
  have hs := closed.csSup_mem hne bdd
  calc
    _ ≤ μ (Iic (sSup {x | F x ≤ t})) := measure_mono fun x hx => le_csSup bdd hx
    _ = ENNReal.ofReal (F (sSup {x | F x ≤ t})) := (ProbabilityTheory.ofReal_cdf μ _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hs

/-- The distribution function transports an atomless law to Lebesgue measure on the unit interval. -/
theorem map_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ r : ℝ, μ {r} = 0) :
    μ.map (ProbabilityTheory.cdf μ) = volume.restrict (Icc 0 1) := by
  have cont := cdf_cont μ h
  have mono := ProbabilityTheory.monotone_cdf μ
  have : IsProbabilityMeasure (μ.map (ProbabilityTheory.cdf μ)) :=
    Measure.isProbabilityMeasure_map cont.measurable.aemeasurable
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply cont.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have e : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 (min t 1) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [e, Real.volume_Icc, sub_zero]
  apply le_antisymm
  · rcases le_total t 1 with ht | ht
    · rw [min_eq_left ht]; exact level μ h t
    · rw [min_eq_right ht]; simpa using prob_le_one
  · rcases le_or_gt (min t 1) 0 with h0 | h0
    · rw [ENNReal.ofReal_eq_zero.mpr h0]; exact bot_le
    apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    obtain ⟨r, hr0, hcr, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
    have hrt : r < min t 1 := (ENNReal.ofReal_lt_ofReal_iff h0).mp hr
    rcases hr0.eq_or_lt with rfl | hr0
    · simp at hcr
    obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (gt_mem_nhds hr0)).exists
    obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually
      (lt_mem_nhds (hrt.trans_le (min_le_right _ _)))).exists
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨a, ha.le⟩ ⟨b, hb.le⟩
    refine hcr.le.trans ?_
    rw [← hx, ProbabilityTheory.ofReal_cdf]
    refine measure_mono fun y hy => ?_
    exact (mono hy).trans (hx.le.trans (hrt.le.trans (min_le_left _ _)))

/-- If every set of reals of size below `κ` is Lebesgue null, then it is null for
every atomless law. -/
theorem small_null (κ : Cardinal.{0}) (hκ : ∀ A : Set ℝ, Cardinal.mk A < κ → volume A = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ r : ℝ, μ {r} = 0)
    (T : Set ℝ) (hT : Cardinal.mk T < κ) : μ T = 0 := by
  have z : volume (ProbabilityTheory.cdf μ '' T) = 0 := hκ _ (Cardinal.mk_image_le.trans_lt hT)
  obtain ⟨B, sub, hB, zB⟩ := exists_measurable_superset_of_null z
  refine measure_mono_null (image_subset_iff.mp sub) ?_
  rw [← Measure.map_apply (cdf_cont μ h).measurable hB, map_cdf μ h]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self zB

/-- Every family of null sets can be enlarged to the sections of one Borel set,
with real codes that are different for different indices `a`. -/
theorem codes (S : Set ℝ) (N : S → Set ℝ) (hN : ∀ a, volume (N a) = 0) :
    ∃ (g : S → ℝ) (D : Set (ℝ × ℝ)), Function.Injective g ∧ MeasurableSet D ∧
      ∀ a, N a ⊆ Prod.mk (g a) ⁻¹' D ∧ volume (Prod.mk (g a) ⁻¹' D) = 0 := by
  classical
  obtain ⟨I, hI⟩ := (TopologicalSpace.countable_countableBasis ℝ).exists_eq_range
    (by
      obtain ⟨V, hV, -⟩ := (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open
        (mem_univ (0 : ℝ)) isOpen_univ
      exact ⟨V, hV⟩)
  have basis := TopologicalSpace.isBasis_countableBasis ℝ
  have openI (k : ℕ) : IsOpen (I k) := basis.isOpen (by rw [hI]; exact mem_range_self k)
  have cover (a : S) (n : ℕ) : ∃ O ⊇ N a, IsOpen O ∧ volume O < ((n : ENNReal) + 1)⁻¹ :=
    (N a).exists_isOpen_lt_of_lt _ (by rw [hN]; simp)
  choose O hO openO volO using cover
  let C := ℕ → ℕ → Bool
  let code : S → C := fun a n k => decide (I k ⊆ O a n)
  let E : Set (C × ℝ) := ⋂ n, ⋃ k, {p | p.1 n k = true ∧ p.2 ∈ I k}
  have mE : MeasurableSet E := by
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
    · have m : Measurable fun p : C × ℝ => p.1 n k :=
        (measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_fst)
      exact m (measurableSet_singleton true)
    · exact measurable_snd (openI k).measurableSet
  have sect (a : S) : Prod.mk (code a) ⁻¹' E = ⋂ n, O a n := by
    ext y
    simp only [E, code, mem_preimage, mem_iInter, mem_iUnion, mem_ofPred_eq, decide_eq_true_eq]
    refine forall_congr' fun n => ⟨fun ⟨k, hk, hy⟩ => hk hy, fun hy => ?_⟩
    obtain ⟨V, hV, hyV, sub⟩ := basis.exists_subset_of_mem_open hy (openO a n)
    rw [hI] at hV
    obtain ⟨k, rfl⟩ := hV
    exact ⟨k, sub, hyV⟩
  obtain ⟨h, hh⟩ := exists_measurableEmbedding_real (C × ℝ)
  obtain ⟨p, mp, hp⟩ := hh.exists_measurable_extend (g := Prod.fst) measurable_fst
    (fun _ => ⟨fun _ _ => true⟩)
  have sec' (a : S) : Prod.mk (h (code a, (a : ℝ))) ⁻¹' (Prod.map p id ⁻¹' E) = ⋂ n, O a n := by
    rw [← sect]
    have := congrFun hp (code a, (a : ℝ))
    simp only [Function.comp_apply] at this
    ext y
    simp [this]
  refine ⟨fun a => h (code a, a), Prod.map p id ⁻¹' E, ?_, (mp.prodMap measurable_id) mE, ?_⟩
  · intro a b e
    exact Subtype.ext (congrArg Prod.snd (hh.injective e))
  · intro a
    rw [sec']
    refine ⟨subset_iInter (hO a), ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
    have h1 : volume (⋂ n, O a n) ≤ ((n : ENNReal) + 1)⁻¹ :=
      (measure_mono (iInter_subset _ n)).trans (volO a n).le
    exact (h1.trans (ENNReal.inv_le_inv.mpr le_self_add)).not_gt hn

theorem grzegorek : ∃ S U : Set ℝ, volume S ≠ 0 ∧ Nonempty (S ↪ U) ∧
    ∀ μ : Measure ℝ, μ univ = 1 → (∀ r : ℝ, μ {r} = 0) → μ U = 0 := by
  -- a non-null set of least cardinality
  obtain ⟨κ, ⟨S, hS, rfl⟩, least⟩ := Cardinal.lt_wf.has_min
    {κ : Cardinal.{0} | ∃ S : Set ℝ, volume S ≠ 0 ∧ Cardinal.mk S = κ}
    ⟨_, univ, by simp, rfl⟩
  have small (A : Set ℝ) (hA : Cardinal.mk A < Cardinal.mk S) : volume A = 0 := by
    by_contra hne
    exact least _ ⟨A, hne, rfl⟩ hA
  -- well-order it with small initial segments
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq S
  have seg (a : S) : Cardinal.mk {b : S // r b a} < Cardinal.mk S := Cardinal.card_typein_lt a hr
  let N : S → Set ℝ := fun a => Subtype.val '' {b : S | ¬ r a b}
  have hN (a : S) : volume (N a) = 0 := by
    have sub : N a ⊆ Subtype.val '' {b : S | r b a} ∪ {(a : ℝ)} := by
      rintro _ ⟨b, hb, rfl⟩
      rcases trichotomous_of r a b with h | rfl | h
      · exact (hb h).elim
      · exact Or.inr rfl
      · exact Or.inl ⟨b, h, rfl⟩
    refine measure_mono_null sub (measure_union_null (small _ ?_) (by simp))
    exact Cardinal.mk_image_le.trans_lt (seg a)
  obtain ⟨g, D, inj, mD, hD⟩ := codes S N hN
  refine ⟨S, range g, hS, ⟨⟨fun a => ⟨g a, a, rfl⟩, fun a b e => inj (congrArg Subtype.val e)⟩⟩, ?_⟩
  intro μ hμ atom
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  -- Fubini for the traces of `μ` on the codes and of Lebesgue measure on `S`
  let ν := μ.restrict (range g)
  have z : (volume.prod ν) (Prod.swap ⁻¹' D) = 0 := by
    have m0 : MeasurableSet {u : ℝ | volume (Prod.mk u ⁻¹' D) = 0}ᶜ :=
      ((measurable_measure_prodMk_left mD) (measurableSet_singleton 0)).compl
    have z1 : (ν.prod volume) D = 0 := by
      rw [Measure.measure_prod_null mD]
      change ν {u : ℝ | volume (Prod.mk u ⁻¹' D) = 0}ᶜ = 0
      rw [Measure.restrict_apply m0]
      convert measure_empty (μ := μ)
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨hu, a, rfl⟩
      exact hu (hD a).2
    rw [← Measure.map_apply measurable_swap mD, Measure.prod_swap]
    exact z1
  have ae := Measure.measure_ae_null_of_prod_null z
  have ex : ∃ b : S, ν (Prod.mk (b : ℝ) ⁻¹' (Prod.swap ⁻¹' D)) = 0 := by
    by_contra! hb
    exact hS (measure_mono_null (fun x hx => hb ⟨x, hx⟩) ae)
  obtain ⟨b, hb⟩ := ex
  have mb : MeasurableSet (Prod.mk (b : ℝ) ⁻¹' (Prod.swap ⁻¹' D)) :=
    measurable_prodMk_left (measurable_swap mD)
  rw [Measure.restrict_apply mb] at hb
  have sub : range g ⊆ (Prod.mk (b : ℝ) ⁻¹' (Prod.swap ⁻¹' D) ∩ range g) ∪ g '' {a | r a b} := by
    rintro _ ⟨a, rfl⟩
    by_cases h : r a b
    · exact Or.inr ⟨a, h, rfl⟩
    · exact Or.inl ⟨(hD a).1 ⟨b, h, rfl⟩, a, rfl⟩
  exact measure_mono_null sub (measure_union_null hb
    (small_null _ small μ atom _ (Cardinal.mk_image_le.trans_lt (seg b))))

end OMA.Grz

theorem OMA.solution : OMA.R_mo_209894_R1_H2_R1.H1 :=
  OMA.Grz.grzegorek
