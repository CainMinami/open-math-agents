import OMAStatements.S_arxiv_2611_02859_c2

namespace OMA_P_2611_02859_c2

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
open OMA.S_arxiv_2611_02859_c2

/-! ### Helpers: FTC, last zero, and basic continuity -/

private lemma hasDerivAt_intSol {g S : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0))
    (hScont : ContinuousOn S (Set.Ici 0))
    (hSnn : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hSeq : ∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt S (g (S t)) t := by
  have hgS : ContinuousOn (fun r => g (S r)) (Set.Ici 0) :=
    hg.comp hScont (fun r hr => hSnn r hr)
  have hint : IntervalIntegrable (fun r => g (S r)) volume 0 t :=
    (hgS.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
  have hcontAt : ContinuousAt (fun r => g (S r)) t :=
    (hgS.mono Set.Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds ht)
  have hmeas : StronglyMeasurableAtFilter (fun r => g (S r)) (𝓝 t) volume :=
    (hgS.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hd : HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, g (S r)) (g (S t)) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  exact hd.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    exact hSeq x hx.le

private lemma exists_last_zero {S : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hS0 : S 0 = 0) (hSt₀ : 0 < S t₀)
    (hSnn : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hScont : ContinuousOn S (Set.Ici 0)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < t₀ ∧ S a = 0 ∧ ∀ r, a < r → r ≤ t₀ → 0 < S r := by
  let Z : Set ℝ := Set.Icc 0 t₀ ∩ S ⁻¹' {0}
  have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, ht₀.le⟩, hS0⟩
  have hZ_bdd : BddAbove Z := ⟨t₀, fun x hx => hx.1.2⟩
  have hZ_closed : IsClosed Z :=
    (hScont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  let a : ℝ := sSup Z
  have ha_mem : a ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
  have ha0 : 0 ≤ a := ha_mem.1.1
  have ha_le : a ≤ t₀ := ha_mem.1.2
  have hSa : S a = 0 := ha_mem.2
  have ha_lt : a < t₀ := lt_of_le_of_ne ha_le (fun h => by rw [h] at hSa; linarith)
  refine ⟨a, ha0, ha_lt, hSa, fun r har hrt => ?_⟩
  have hnn : 0 ≤ S r := hSnn r (by linarith)
  refine lt_of_le_of_ne hnn (fun h0 => ?_)
  have hr_mem : r ∈ Z := ⟨⟨by linarith, hrt⟩, h0.symm⟩
  exact not_lt_of_ge (le_csSup hZ_bdd hr_mem) har

/-! ### Part 1: Parent Osgood uniqueness step verbatim -/

private lemma part1 (g S : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici 0))
    (hbound : (∃ M : ℝ, ∀ v, 0 ≤ v → g v ≤ M * v) ∨
      (∃ C v₀ : ℝ, 0 < v₀ ∧ ∀ v, 0 < v → v ≤ v₀ → g v ≤ C * v * Real.log (1 / v)))
    (hScont : ContinuousOn S (Set.Ici 0))
    (hSnn : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hSeq : ∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r)) :
    ∀ t, 0 ≤ t → S t = 0 := by
  have hS0 : S 0 = 0 := by simpa using hSeq 0 le_rfl
  intro t₀ ht₀
  by_contra hne
  have hSt₀ : 0 < S t₀ := lt_of_le_of_ne (hSnn t₀ ht₀) (Ne.symm hne)
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (fun h => by rw [← h] at hSt₀; linarith)
  rcases hbound with ⟨M, hM⟩ | ⟨C, v₀, hv₀, hC⟩
  · let M₁ : ℝ := max M 0
    let F : ℝ → ℝ := fun t => Real.exp (-M₁ * t) * S t
    have hF_cont : ContinuousOn F (Set.Icc 0 t₀) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hScont.mono Set.Icc_subset_Ici_self)
    have hF_deriv : ∀ t ∈ Set.Ioo 0 t₀,
        HasDerivAt F (Real.exp (-M₁ * t) * (g (S t) - M₁ * S t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-M₁ * x)) (Real.exp (-M₁ * t) * (-M₁)) t :=
        ((hasDerivAt_id t).const_mul (-M₁)).exp.congr_deriv (by dsimp [id]; ring)
      have h2 : HasDerivAt S (g (S t)) t := hasDerivAt_intSol hg hScont hSnn hSeq ht.1
      exact (h1.mul h2).congr_deriv (by ring)
    have hF_anti : AntitoneOn F (Set.Icc 0 t₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀) hF_cont
        (fun t ht => (hF_deriv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht' : t ∈ Set.Ioo 0 t₀ := by simpa [interior_Icc] using ht
      have hnn := hSnn t ht'.1.le
      have hle : g (S t) ≤ M₁ * S t :=
        le_trans (hM (S t) hnn) (mul_le_mul_of_nonneg_right (le_max_left M 0) hnn)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)
    have hle : F t₀ ≤ F 0 := hF_anti ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
    have hF0 : F 0 = 0 := by simp [F, hS0]
    have hFt₀ : 0 < F t₀ := mul_pos (Real.exp_pos _) hSt₀
    linarith
  · obtain ⟨a, ha0, ha_lt, hSa, hpos_on⟩ :=
      exists_last_zero ht₀_pos hS0 hSt₀ hSnn hScont
    let r : ℝ := min v₀ (1 / 2)
    have hr_pos : 0 < r := lt_min hv₀ (by norm_num)
    have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hnear : ∃ δ : ℝ, 0 < δ ∧ ∀ t, a ≤ t → t ≤ a + δ → S t ≤ r := by
      have hcw := hScont.continuousWithinAt ha0
      rw [Metric.continuousWithinAt_iff] at hcw
      obtain ⟨δ', hδ', hball⟩ := hcw r hr_pos
      refine ⟨δ' / 2, by linarith, fun t hat htδ => ?_⟩
      have hdist : dist t a < δ' := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have hd := hball (show 0 ≤ t by linarith) hdist
      rw [Real.dist_eq, hSa, sub_zero, abs_of_nonneg (hSnn t (by linarith))] at hd
      exact hd.le
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hnear
    let t₁ : ℝ := min t₀ (a + δ)
    have ha_lt_t1 : a < t₁ := lt_min ha_lt (by linarith)
    let C₁ : ℝ := max C 0
    let H : ℝ → ℝ := fun t => Real.log (Real.log (1 / S t)) + C₁ * t
    have hH_mono : ∀ ε : ℝ, a < ε → ε ≤ t₁ → H ε ≤ H t₁ := by
      intro ε hεa hεt1
      have hH_cont : ContinuousOn H (Set.Icc ε t₁) := by
        intro t ht
        have ht_pos : 0 < S t := hpos_on t (by linarith [ht.1]) (le_trans ht.2 (min_le_left _ _))
        have ht_ler : S t ≤ r := hδ_le t (by linarith [ht.1]) (le_trans ht.2 (min_le_right _ _))
        have hlog_pos : 0 < Real.log (1 / S t) :=
          Real.log_pos ((one_lt_div ht_pos).mpr (lt_of_le_of_lt ht_ler hr_lt1))
        have h1 : ContinuousAt (fun x => Real.log (Real.log (1 / S x))) t := by
          have hSt : ContinuousAt S t :=
            (hScont.mono Set.Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds (show 0 < t by linarith [ht.1]))
          exact (((continuousAt_const.div hSt ht_pos.ne').log
            (div_pos one_pos ht_pos).ne').log hlog_pos.ne')
        exact (h1.add (continuousAt_const.mul continuousAt_id)).continuousWithinAt
      have hH_deriv : ∀ t ∈ Set.Ioo ε t₁,
          HasDerivAt H (C₁ - g (S t) / (S t * Real.log (1 / S t))) t := by
        intro t ht
        have ht_pos : 0 < S t := hpos_on t (by linarith [ht.1]) (le_trans ht.2.le (min_le_left _ _))
        have ht_ler : S t ≤ r := hδ_le t (by linarith [ht.1]) (le_trans ht.2.le (min_le_right _ _))
        have hlog_pos : 0 < Real.log (1 / S t) :=
          Real.log_pos ((one_lt_div ht_pos).mpr (lt_of_le_of_lt ht_ler hr_lt1))
        have hS_d : HasDerivAt S (g (S t)) t :=
          hasDerivAt_intSol hg hScont hSnn hSeq (by linarith [ht.1])
        have hinv_d : HasDerivAt (fun x => 1 / S x) (-g (S t) / (S t) ^ 2) t :=
          ((hasDerivAt_const t (1 : ℝ)).div hS_d ht_pos.ne').congr_deriv (by ring)
        have hlog1_d : HasDerivAt (fun x => Real.log (1 / S x))
            (-g (S t) / S t) t := by
          have h := hinv_d.log (div_pos one_pos ht_pos).ne'
          refine h.congr_deriv ?_
          field_simp [ht_pos.ne']
        have hlog2_d : HasDerivAt (fun x => Real.log (Real.log (1 / S x)))
            (-g (S t) / (S t * Real.log (1 / S t))) t := by
          have h := hlog1_d.log hlog_pos.ne'
          refine h.congr_deriv ?_
          field_simp [ht_pos.ne', hlog_pos.ne']
        have hlin_d : HasDerivAt (fun x : ℝ => C₁ * x) C₁ t := by
          simpa using (hasDerivAt_id t).const_mul C₁
        exact (hlog2_d.add hlin_d).congr_deriv (by ring)
      have hmono : MonotoneOn H (Set.Icc ε t₁) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ε t₁) hH_cont
          (fun t ht => (hH_deriv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
          (fun t ht => ?_)
        have ht' : t ∈ Set.Ioo ε t₁ := by simpa [interior_Icc] using ht
        have ht_pos : 0 < S t := hpos_on t (by linarith [ht'.1]) (le_trans ht'.2.le (min_le_left _ _))
        have ht_ler : S t ≤ r := hδ_le t (by linarith [ht'.1]) (le_trans ht'.2.le (min_le_right _ _))
        have hlog_pos : 0 < Real.log (1 / S t) :=
          Real.log_pos ((one_lt_div ht_pos).mpr (lt_of_le_of_lt ht_ler hr_lt1))
        have hgv : g (S t) ≤ C₁ * (S t * Real.log (1 / S t)) := by
          have h1 := hC (S t) ht_pos (le_trans ht_ler (min_le_left _ _))
          have h2 : C * S t * Real.log (1 / S t) ≤ C₁ * (S t * Real.log (1 / S t)) := by
            have := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_pos ht_pos hlog_pos).le
            linarith
          linarith
        have hdiv : g (S t) / (S t * Real.log (1 / S t)) ≤ C₁ :=
          (div_le_iff₀ (mul_pos ht_pos hlog_pos)).mpr hgv
        linarith
      exact hmono ⟨le_rfl, hεt1⟩ ⟨hεt1, le_rfl⟩ hεt1
    -- Pick ε ∈ (a, t₁) with S ε small enough that log (log (1 / S ε)) > H t₁ - C₁ * a
    let B : ℝ := H t₁ - C₁ * a + 1
    let η : ℝ := Real.exp (-Real.exp (max B 1))
    have hη_pos : 0 < η := Real.exp_pos _
    let η' : ℝ := min η (S t₁ / 2)
    have hη'_pos : 0 < η' := lt_min hη_pos (half_pos (hpos_on t₁ ha_lt_t1 (min_le_left _ _)))
    have hη'_lt : η' < S t₁ :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hpos_on t₁ ha_lt_t1 (min_le_left _ _)))
    have hmem : η' ∈ Set.Icc (S a) (S t₁) := ⟨by rw [hSa]; exact hη'_pos.le, hη'_lt.le⟩
    obtain ⟨ε, hε_mem, hSε⟩ := intermediate_value_Icc ha_lt_t1.le
      (hScont.mono (fun x hx => show 0 ≤ x by linarith [hx.1])) hmem
    have hεa : a < ε := lt_of_le_of_ne hε_mem.1 (fun h => by rw [← h, hSa] at hSε; linarith)
    have hle := hH_mono ε hεa hε_mem.2
    have hlog_lb : Real.exp (max B 1) ≤ Real.log (1 / S ε) := by
      have h1 : 1 / S ε ≥ 1 / η := by
        rw [hSε]; exact one_div_le_one_div_of_le hη'_pos (min_le_left _ _)
      have h2 : 1 / η = Real.exp (Real.exp (max B 1)) := by
        dsimp only [η]; rw [one_div, ← Real.exp_neg, neg_neg]
      rw [h2] at h1
      calc Real.exp (max B 1) = Real.log (Real.exp (Real.exp (max B 1))) := (Real.log_exp _).symm
        _ ≤ Real.log (1 / S ε) := Real.log_le_log (Real.exp_pos _) h1
    have hll_lb : B ≤ Real.log (Real.log (1 / S ε)) := by
      calc B ≤ max B 1 := le_max_left _ _
        _ = Real.log (Real.exp (max B 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.log (1 / S ε)) := Real.log_le_log (Real.exp_pos _) hlog_lb
    have hC1_nn : 0 ≤ C₁ := le_max_right _ _
    have hH_gt : H t₁ < H ε := by dsimp only [H, B] at hll_lb ⊢; nlinarith [hεa]
    linarith

/-! ### Part 2: Full Osgood characterization -/

private lemma osgood_exists {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ v, 0 < v → 0 < g v)
    {B : ℝ} (hB_pos : 0 < B) (hg_bdd : ∀ v, 0 ≤ v → g v ≤ B)
    (hint_half : IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume) :
    ∃ S : ℝ → ℝ,
      IsNonnegIntSol g S ∧
      S 0 = 0 ∧
      StrictMonoOn S (Set.Ici 0) ∧
      (∀ t, 0 < t → 0 < S t) ∧
      (∀ t, 0 < t → HasDerivAt S (g (S t)) t) := by
  have hinv_cont : ContinuousOn (fun u : ℝ => (g u)⁻¹) (Set.Ioi 0) :=
    (hg.mono Set.Ioi_subset_Ici_self).inv₀ (fun u hu => (hg_pos u hu).ne')
  have hint_all : ∀ v : ℝ, 0 ≤ v →
      IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 v) volume := by
    intro v hv
    by_cases h : v ≤ 1 / 2
    · exact hint_half.mono_set (Set.Ioc_subset_Ioc_right h)
    · have hsub : Set.Ioc (0 : ℝ) v = Set.Ioc 0 (1 / 2) ∪ Set.Ioc (1 / 2) v :=
        (Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)).symm
      rw [hsub]
      refine hint_half.union ?_
      have hc : ContinuousOn (fun u : ℝ => (g u)⁻¹) (Set.Icc (1 / 2) v) :=
        hinv_cont.mono (fun u hu => show 0 < u by linarith [hu.1])
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let G : ℝ → ℝ := fun v => ∫ u in Set.Ioc 0 v, (g u)⁻¹
  have hG0 : G 0 = 0 := by simp [G]
  have hG_add : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      G b - G a = ∫ u in Set.Ioc a b, (g u)⁻¹ := by
    intro a b ha hab
    have hsub : Set.Ioc (0 : ℝ) b = Set.Ioc 0 a ∪ Set.Ioc a b :=
      (Set.Ioc_union_Ioc_eq_Ioc ha hab).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a b) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hsplit : G b = G a + ∫ u in Set.Ioc a b, (g u)⁻¹ := by
      dsimp only [G]
      rw [hsub, setIntegral_union hdisj measurableSet_Ioc (hint_all a ha)
        ((hint_all b (le_trans ha hab)).mono_set (Set.Ioc_subset_Ioc_left ha))]
    linarith
  have hG_strict : StrictMonoOn G (Set.Ici 0) := by
    intro a ha b hb hab
    change 0 ≤ a at ha; change 0 ≤ b at hb
    have hdiff := hG_add ha hab.le
    have hpos : 0 < ∫ u in Set.Ioc a b, (g u)⁻¹ := by
      rw [← intervalIntegral.integral_of_le hab.le]
      let mid : ℝ := (a + b) / 2
      have hmid_gt : a < mid := by dsimp only [mid]; linarith
      have hmid_lt : mid < b := by dsimp only [mid]; linarith
      have h1 : 0 ≤ ∫ u in a..mid, (g u)⁻¹ := by
        rw [intervalIntegral.integral_of_le hmid_gt.le]
        exact setIntegral_nonneg measurableSet_Ioc (fun u hu =>
          inv_nonneg.mpr (hg_pos u (lt_of_le_of_lt ha hu.1)).le)
      have h2 : 0 < ∫ u in mid..b, (g u)⁻¹ := by
        apply intervalIntegral.integral_pos hmid_lt
          (hinv_cont.mono (fun u hu => show 0 < u by linarith [hu.1, ha]))
          (fun u hu => inv_nonneg.mpr (hg_pos u (by linarith [hu.1, ha])).le)
          ⟨mid, ⟨le_rfl, hmid_lt.le⟩, inv_pos.mpr (hg_pos mid (by linarith [ha]))⟩
      have hi1 : IntervalIntegrable (fun u : ℝ => (g u)⁻¹) volume a mid :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hmid_gt.le).mpr
          ((hint_all mid (by linarith)).mono_set (Set.Ioc_subset_Ioc_left ha))
      have hi2 : IntervalIntegrable (fun u : ℝ => (g u)⁻¹) volume mid b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hmid_lt.le).mpr
          ((hint_all b hb).mono_set (Set.Ioc_subset_Ioc_left (by linarith)))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      linarith
    linarith
  have hG_deriv : ∀ v : ℝ, 0 < v → HasDerivAt G (g v)⁻¹ v := by
    intro v hv
    have heq : ∀ᶠ x in 𝓝 v, G x = G (v / 2) + ∫ u in (v / 2)..x, (g u)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self hv)] with x hx
      have hsub := hG_add (half_pos hv).le hx.le
      rw [← intervalIntegral.integral_of_le hx.le] at hsub
      linarith
    have hcontAt : ContinuousAt (fun u : ℝ => (g u)⁻¹) v :=
      hinv_cont.continuousAt (isOpen_Ioi.mem_nhds hv)
    have hint : IntervalIntegrable (fun u : ℝ => (g u)⁻¹) volume (v / 2) v :=
      (hinv_cont.mono (fun u hu => show 0 < u by
        have := Set.mem_uIcc.mp hu; rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => (g u)⁻¹) (𝓝 v) volume :=
      hinv_cont.stronglyMeasurableAtFilter isOpen_Ioi v hv
    have hd := (intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt).const_add (G (v / 2))
    exact hd.congr_of_eventuallyEq heq
  have hG_cont0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => ∫ u in Set.Ioc 0 (1 / 2),
        (Set.Ioc 0 v).indicator (fun w : ℝ => (g w)⁻¹) u) (𝓝[>] 0)
        (𝓝 (∫ _ in Set.Ioc (0 : ℝ) (1 / 2), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => (g u)⁻¹) ?_ ?_
        hint_half ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with v _
        exact ((hinv_cont.mono (fun u hu => hu.1)).aestronglyMeasurable measurableSet_Ioc).indicator
          measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with v _
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        by_cases hmem : u ∈ Set.Ioc 0 v
        · rw [Set.indicator_of_mem hmem, abs_of_nonneg (inv_nonneg.mpr (hg_pos u hu.1).le)]
        · rw [Set.indicator_of_notMem hmem, abs_zero]
          exact inv_nonneg.mpr (hg_pos u hu.1).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hu.1] with v hv
        exact (Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 v => not_lt_of_ge h.2 hv.2) _).symm
    rw [integral_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
    dsimp only [G]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
      (Set.Ioc_subset_Ioc_right hv.2.le)]
  have hG_cont : ContinuousOn G (Set.Ici 0) := by
    intro v hv
    change 0 ≤ v at hv
    rcases eq_or_lt_of_le hv with rfl | hpos
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hG0]
      exact hG_cont0
    · exact (hG_deriv v hpos).continuousAt.continuousWithinAt
  have hG_lb : ∀ v : ℝ, 0 ≤ v → v / B ≤ G v := by
    intro v hv
    calc v / B = ∫ _ in Set.Ioc (0 : ℝ) v, B⁻¹ := by
          simp [Real.volume_Ioc, hv, div_eq_mul_inv]
      _ ≤ ∫ u in Set.Ioc (0 : ℝ) v, (g u)⁻¹ := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_all v hv)
            measurableSet_Ioc (fun u hu => ?_)
          exact inv_anti₀ (hg_pos u hu.1) (hg_bdd u hu.1.le)
  have hG_surj : ∀ t : ℝ, 0 ≤ t → ∃ v : ℝ, 0 ≤ v ∧ G v = t := by
    intro t ht
    have hV : t ≤ G (B * t) := by
      have := hG_lb (B * t) (mul_nonneg hB_pos.le ht)
      rwa [mul_div_cancel_left₀ t hB_pos.ne'] at this
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc (mul_nonneg hB_pos.le ht)
      (hG_cont.mono Set.Icc_subset_Ici_self) ⟨by rwa [hG0], hV⟩
    exact ⟨v, hv_mem.1, hv_eq⟩
  let S : ℝ → ℝ := fun t => if 0 ≤ t then Function.invFunOn G (Set.Ici 0) t else 0
  have hS_spec : ∀ t : ℝ, 0 ≤ t → 0 ≤ S t ∧ G (S t) = t := by
    intro t ht
    have hmem : t ∈ G '' Set.Ici 0 := by
      obtain ⟨v, hv, hGv⟩ := hG_surj t ht
      exact ⟨v, hv, hGv⟩
    have h1 := Function.invFunOn_mem hmem
    have h2 := Function.invFunOn_eq hmem
    simpa [S, ht] using And.intro h1 h2
  have hS0 : S 0 = 0 := by
    have ⟨hnn, heq⟩ := hS_spec 0 le_rfl
    exact hG_strict.injOn hnn (Set.mem_Ici.mpr le_rfl) (by rwa [hG0])
  have hS_strict : StrictMonoOn S (Set.Ici 0) := by
    intro a ha b hb hab
    by_contra hle
    push_neg at hle
    have := hG_strict.monotoneOn (hS_spec b hb).1 (hS_spec a ha).1 hle
    rw [(hS_spec a ha).2, (hS_spec b hb).2] at this
    linarith
  have hS_pos : ∀ t : ℝ, 0 < t → 0 < S t := fun t ht => by
    rw [← hS0]; exact hS_strict (Set.mem_Ici.mpr le_rfl) ht.le ht
  have hSG : ∀ v : ℝ, 0 ≤ v → S (G v) = v := by
    intro v hv
    have hGv : 0 ≤ G v := by
      rw [← hG0]; exact hG_strict.monotoneOn (Set.mem_Ici.mpr le_rfl) hv hv
    exact hG_strict.injOn (hS_spec (G v) hGv).1 hv (hS_spec (G v) hGv).2
  have hS_cont : ContinuousOn S (Set.Ici 0) := by
    intro t₀ ht₀
    change 0 ≤ t₀ at ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hSt0 : 0 ≤ S t₀ := (hS_spec t₀ ht₀).1
    have hadd_nn : 0 ≤ S t₀ + ε := by linarith
    have hδ1_pos : 0 < G (S t₀ + ε) - t₀ := by
      have := hG_strict hSt0 hadd_nn (lt_add_of_pos_right (S t₀) hε)
      rw [(hS_spec t₀ ht₀).2] at this
      linarith
    have hGadd_nn : 0 ≤ G (S t₀ + ε) := by linarith
    by_cases hlow : S t₀ < ε
    · refine ⟨G (S t₀ + ε) - t₀, hδ1_pos, fun t ht hdist => ?_⟩
      change 0 ≤ t at ht
      rw [Real.dist_eq] at hdist ⊢
      have hlt : t < G (S t₀ + ε) := by linarith [(abs_lt.mp hdist).2]
      have hup : S t < S t₀ + ε := by
        have := hS_strict ht hGadd_nn hlt
        rwa [hSG (S t₀ + ε) hadd_nn] at this
      have hdn : 0 ≤ S t := (hS_spec t ht).1
      rw [abs_lt]; constructor <;> linarith
    · push_neg at hlow
      have hsub_nn : 0 ≤ S t₀ - ε := by linarith
      have hδ2_pos : 0 < t₀ - G (S t₀ - ε) := by
        have := hG_strict hsub_nn hSt0 (sub_lt_self (S t₀) hε)
        rw [(hS_spec t₀ ht₀).2] at this
        linarith
      refine ⟨min (G (S t₀ + ε) - t₀) (t₀ - G (S t₀ - ε)), lt_min hδ1_pos hδ2_pos,
        fun t ht hdist => ?_⟩
      change 0 ≤ t at ht
      rw [Real.dist_eq] at hdist ⊢
      have hlt1 : t < G (S t₀ + ε) := by
        linarith [(abs_lt.mp hdist).2, min_le_left (G (S t₀ + ε) - t₀) (t₀ - G (S t₀ - ε))]
      have hlt2 : G (S t₀ - ε) < t := by
        linarith [(abs_lt.mp hdist).1, min_le_right (G (S t₀ + ε) - t₀) (t₀ - G (S t₀ - ε))]
      have hG_nn : 0 ≤ G (S t₀ - ε) := by
        rw [← hG0]; exact hG_strict.monotoneOn (Set.mem_Ici.mpr le_rfl) hsub_nn hsub_nn
      have hup : S t < S t₀ + ε := by
        have := hS_strict ht hGadd_nn hlt1
        rwa [hSG (S t₀ + ε) hadd_nn] at this
      have hdn : S t₀ - ε < S t := by
        have := hS_strict hG_nn ht hlt2
        rwa [hSG (S t₀ - ε) hsub_nn] at this
      rw [abs_lt]; constructor <;> linarith
  have hS_deriv : ∀ t : ℝ, 0 < t → HasDerivAt S (g (S t)) t := by
    intro t ht
    have hSt_pos : 0 < S t := hS_pos t ht
    have hG_d : HasDerivAt G (g (S t))⁻¹ (S t) := hG_deriv (S t) hSt_pos
    have hSc : ContinuousAt S t :=
      (hS_cont.mono Set.Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds ht)
    have hcomp : ∀ᶠ x in 𝓝 t, G (S x) = x := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact (hS_spec x hx.le).2
    simpa [inv_inv] using hG_d.of_local_left_inverse hSc (inv_ne_zero (hg_pos (S t) hSt_pos).ne') hcomp
  have hS_eq : ∀ t : ℝ, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r) := by
    intro t ht
    have hgS : ContinuousOn (fun r => g (S r)) (Set.Icc 0 t) :=
      hg.comp (hS_cont.mono Set.Icc_subset_Ici_self) (fun r hr => (hS_spec r hr.1).1)
    have hint : IntervalIntegrable (fun r => g (S r)) volume 0 t :=
      hgS.intervalIntegrable_of_Icc ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hS_cont.mono Set.Icc_subset_Ici_self) (fun r hr => hS_deriv r hr.1) hint
    linarith [hS0]
  exact ⟨S, ⟨hS_cont, fun t ht => (hS_spec t ht).1, hS_eq⟩, hS0, hS_strict, hS_pos, hS_deriv⟩

private lemma part2 (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici 0))
    (hg0 : g 0 = 0)
    (hg_pos : ∀ v, 0 < v → 0 < g v)
    (hB : ∃ B : ℝ, 0 < B ∧ ∀ v, 0 ≤ v → g v ≤ B) :
    ((∀ S : ℝ → ℝ, IsNonnegIntSol g S → ∀ t, 0 ≤ t → S t = 0) ↔
      ¬ IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume) ∧
    (IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume →
      ∃ S : ℝ → ℝ,
        IsNonnegIntSol g S ∧
        S 0 = 0 ∧
        StrictMonoOn S (Set.Ici 0) ∧
        (∀ t, 0 < t → 0 < S t) ∧
        (∀ t, 0 < t → HasDerivAt S (g (S t)) t)) := by
  obtain ⟨B, hB_pos, hg_bdd⟩ := hB
  have hex : IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume →
      ∃ S : ℝ → ℝ,
        IsNonnegIntSol g S ∧
        S 0 = 0 ∧
        StrictMonoOn S (Set.Ici 0) ∧
        (∀ t, 0 < t → 0 < S t) ∧
        (∀ t, 0 < t → HasDerivAt S (g (S t)) t) :=
    osgood_exists hg hg_pos hB_pos hg_bdd
  refine ⟨⟨?_, ?_⟩, hex⟩
  · intro huniq hint
    obtain ⟨S, hSsol, _, _, hSpos, _⟩ := hex hint
    linarith [huniq S hSsol 1 zero_le_one, hSpos 1 zero_lt_one]
  · intro hnotint S ⟨hScont, hSnn, hSeq⟩ t₀ ht₀
    by_contra hne
    have hS0 : S 0 = 0 := by simpa using hSeq 0 le_rfl
    have hSt₀ : 0 < S t₀ := lt_of_le_of_ne (hSnn t₀ ht₀) (Ne.symm hne)
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (fun h => by rw [← h] at hSt₀; linarith)
    obtain ⟨a, ha0, ha_lt, hSa, hpos_on⟩ := exists_last_zero ht₀_pos hS0 hSt₀ hSnn hScont
    have hinv_cont : ContinuousOn (fun u : ℝ => (g u)⁻¹) (Set.Ioi 0) :=
      (hg.mono Set.Ioi_subset_Ici_self).inv₀ (fun u hu => (hg_pos u hu).ne')
    let c : ℝ := min (S t₀) (1 / 2)
    have hc_pos : 0 < c := lt_min hSt₀ (by norm_num)
    have hbound_int : ∀ η : ℝ, 0 < η → η < c →
        ∫ u in Set.Ioc η c, (g u)⁻¹ ≤ t₀ := by
      intro η hη_pos hη_lt
      have hη_lt_St0 : η < S t₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
      obtain ⟨ε, hε_mem, hSε⟩ := intermediate_value_Icc ha_lt.le
        (hScont.mono (fun x hx => show 0 ≤ x by linarith [hx.1])) ⟨by rw [hSa]; exact hη_pos.le, hη_lt_St0.le⟩
      have hεa : a < ε := lt_of_le_of_ne hε_mem.1 (fun h => by rw [← h, hSa] at hSε; linarith)
      let F : ℝ → ℝ := fun v => ∫ u in η..v, (g u)⁻¹
      have hF_deriv : ∀ v : ℝ, 0 < v → HasDerivAt F (g v)⁻¹ v := by
        intro v hv
        have hcontAt : ContinuousAt (fun u : ℝ => (g u)⁻¹) v :=
          hinv_cont.continuousAt (isOpen_Ioi.mem_nhds hv)
        have hint : IntervalIntegrable (fun u : ℝ => (g u)⁻¹) volume η v :=
          (hinv_cont.mono (fun u hu => show 0 < u by
            rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)).intervalIntegrable
        exact intervalIntegral.integral_hasDerivAt_right hint
          (hinv_cont.stronglyMeasurableAtFilter isOpen_Ioi v hv) hcontAt
      have hcomp_deriv : ∀ r ∈ Set.Icc ε t₀, HasDerivAt (fun x => F (S x)) 1 r := by
        intro r hr
        have hSr_pos : 0 < S r := hpos_on r (by linarith [hr.1]) hr.2
        have h := (hF_deriv (S r) hSr_pos).comp r
          (hasDerivAt_intSol hg hScont hSnn hSeq (by linarith [hr.1]))
        refine h.congr_deriv ?_
        exact inv_mul_cancel₀ (hg_pos (S r) hSr_pos).ne'
      have hftc : ∫ _ in ε..t₀, (1 : ℝ) = F (S t₀) - F (S ε) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r hr => hcomp_deriv r (by rwa [Set.uIcc_of_le hε_mem.2] at hr))
          intervalIntegrable_const
      have hFeps : F (S ε) = 0 := by simp [F, hSε]
      have hFt0 : ∫ u in Set.Ioc η (S t₀), (g u)⁻¹ = t₀ - ε := by
        rw [← intervalIntegral.integral_of_le hη_lt_St0.le]
        simpa [F, hFeps] using hftc.symm
      have hsub_le : ∫ u in Set.Ioc η c, (g u)⁻¹ ≤ ∫ u in Set.Ioc η (S t₀), (g u)⁻¹ := by
        refine setIntegral_mono_set ?_ ?_ (Set.Ioc_subset_Ioc_right (min_le_left _ _)).eventuallyLE
        · exact (hinv_cont.mono (fun u hu => show 0 < u by linarith [hu.1])).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact inv_nonneg.mpr (hg_pos u (by linarith [hu.1])).le
      linarith
    -- Monotone convergence along η_n = c / (n + 2) → 0⁺
    let η : ℕ → ℝ := fun n => c / ((n : ℝ) + 2)
    have hη_pos : ∀ n, 0 < η n := fun n => by dsimp only [η]; positivity
    have hη_lt : ∀ n, η n < c := fun n => by
      dsimp only [η]; exact div_lt_self hc_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hη_anti : Antitone η := fun i j hij => by
      dsimp only [η]
      exact div_le_div_of_nonneg_left hc_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n u =>
      (Set.Ioc (η n) c).indicator (fun w => ENNReal.ofReal (g w)⁻¹) u
    have hfn_aem : ∀ n, AEMeasurable (fn n) volume := fun n => by
      have hsub : ContinuousOn (fun w : ℝ => (g w)⁻¹) (Set.Ioc (η n) c) :=
        hinv_cont.mono (fun u hu => lt_trans (hη_pos n) hu.1)
      have h1 : AEMeasurable (fun w : ℝ => ENNReal.ofReal (g w)⁻¹) (volume.restrict (Set.Ioc (η n) c)) :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hsub.aestronglyMeasurable measurableSet_Ioc).aemeasurable
      exact aemeasurable_indicator_iff measurableSet_Ioc |>.mpr h1
    have hfn_mono : ∀ᵐ u ∂volume, Monotone (fun n => fn n u) := by
      filter_upwards with u i j hij
      dsimp only [fn]
      by_cases hi : u ∈ Set.Ioc (η i) c
      · have hj : u ∈ Set.Ioc (η j) c := ⟨lt_of_le_of_lt (hη_anti hij) hi.1, hi.2⟩
        rw [Set.indicator_of_mem hi, Set.indicator_of_mem hj]
      · rw [Set.indicator_of_notMem hi]; exact bot_le
    have hfn_sup : ∀ u : ℝ, (⨆ n, fn n u) =
        (Set.Ioc 0 c).indicator (fun w => ENNReal.ofReal (g w)⁻¹) u := by
      intro u
      by_cases hu : u ∈ Set.Ioc 0 c
      · rw [Set.indicator_of_mem hu]
        refine le_antisymm ?_ ?_
        · refine iSup_le fun n => ?_
          dsimp only [fn]
          by_cases hn : u ∈ Set.Ioc (η n) c
          · rw [Set.indicator_of_mem hn]
          · rw [Set.indicator_of_notMem hn]; exact bot_le
        · obtain ⟨n, hn⟩ := exists_nat_gt (c / u)
          have hηu : η n < u := by
            dsimp only [η]
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
            have h1 : c < (n : ℝ) * u := (div_lt_iff₀ hu.1).mp hn
            nlinarith [hu.1]
          have hmem : u ∈ Set.Ioc (η n) c := ⟨hηu, hu.2⟩
          exact le_iSup_of_le n (by simp [fn, hmem])
      · rw [Set.indicator_of_notMem hu]
        refine le_antisymm ?_ bot_le
        refine iSup_le fun n => ?_
        have hnot : u ∉ Set.Ioc (η n) c := fun h => hu ⟨lt_trans (hη_pos n) h.1, h.2⟩
        simp [fn, hnot]
    have hlint_le : ∫⁻ u in Set.Ioc 0 c, ENNReal.ofReal (g u)⁻¹ ≤ ENNReal.ofReal t₀ := by
      have heq : ∫⁻ u in Set.Ioc 0 c, ENNReal.ofReal (g u)⁻¹ = ∫⁻ u, (⨆ n, fn n u) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        exact lintegral_congr fun u => (hfn_sup u).symm
      rw [heq, lintegral_iSup' hfn_aem hfn_mono]
      refine iSup_le fun n => ?_
      rw [show ∫⁻ u, fn n u = ∫⁻ u in Set.Ioc (η n) c, ENNReal.ofReal (g u)⁻¹ from
        lintegral_indicator measurableSet_Ioc _]
      have hint_n : IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc (η n) c) volume :=
        (hinv_cont.mono (fun u hu => lt_of_lt_of_le (hη_pos n) hu.1)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact inv_nonneg.mpr (hg_pos u (lt_trans (hη_pos n) hu.1)).le)]
      exact ENNReal.ofReal_le_ofReal (hbound_int (η n) (hη_pos n) (hη_lt n))
    have hint_c : IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 c) volume := by
      refine ⟨(hinv_cont.mono (fun u hu => hu.1)).aestronglyMeasurable measurableSet_Ioc, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact inv_nonneg.mpr (hg_pos u hu.1).le)]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hint_half : IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume := by
      have hsub : Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc 0 c ∪ Set.Ioc c (1 / 2) :=
        (Set.Ioc_union_Ioc_eq_Ioc hc_pos.le (min_le_right _ _)).symm
      rw [hsub]
      exact hint_c.union ((hinv_cont.mono (fun u hu => show 0 < u by linarith [hu.1])).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
    exact hnotint hint_half

/-! ### Part 3: Threshold integrability, s < 1/2 existence, and m(v)/g(v) bounds -/

private lemma part3_rpow_half (α : ℝ) (_hα : 0 < α) :
    IntegrableOn (fun u : ℝ => (u ^ α)⁻¹) (Set.Ioc 0 (1 / 2)) volume ↔ α < 1 := by
  have heq : Set.EqOn (fun u : ℝ => (u ^ α)⁻¹) (fun u : ℝ => u ^ (-α)) (Set.Ioc 0 (1 / 2)) :=
    fun u hu => (Real.rpow_neg hu.1.le α).symm
  rw [integrableOn_congr_fun heq measurableSet_Ioc,
    integrableOn_Ioc_iff_integrableOn_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  constructor <;> intro h <;> linarith

private lemma part3_slog_not_int :
    ¬ IntegrableOn (fun u : ℝ => (u * Real.log (1 / u))⁻¹) (Set.Ioc 0 (1 / 2)) volume := by
  intro hint
  let M : ℝ := ∫ u in Set.Ioc (0 : ℝ) (1 / 2), (u * Real.log (1 / u))⁻¹
  let B : ℝ := max M 0 + Real.log (Real.log 2) + 1
  let η : ℝ := Real.exp (-Real.exp B)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt : η < 1 / 2 := by
    have h2 : Real.log 2 < Real.exp B := by
      have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log 2 < Real.exp (Real.log (Real.log 2) + 1) := by
        rw [Real.exp_add, Real.exp_log hp]
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      exact lt_of_lt_of_le h1 (Real.exp_le_exp.mpr (by linarith [le_max_right M 0]))
    dsimp only [η]
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hsub : ∫ u in Set.Ioc η (1 / 2), (u * Real.log (1 / u))⁻¹ ≤ M := by
    refine setIntegral_mono_set hint ?_ (Set.Ioc_subset_Ioc_left hη_pos.le).eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hlog : 0 < Real.log (1 / u) :=
      Real.log_pos ((one_lt_div hu.1).mpr (by linarith [hu.2]))
    exact inv_nonneg.mpr (mul_pos hu.1 hlog).le
  have hderiv : ∀ u ∈ Set.Icc η (1 / 2),
      HasDerivAt (fun x => -Real.log (Real.log (1 / x))) (u * Real.log (1 / u))⁻¹ u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hη_pos hu.1
    have hlog_pos : 0 < Real.log (1 / u) :=
      Real.log_pos ((one_lt_div hu_pos).mpr (by linarith [hu.2]))
    have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / u ^ 2)) u :=
      ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu_pos.ne').congr_deriv
        (by dsimp [id]; field_simp [hu_pos.ne']; ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 / x)) (-u⁻¹) u := by
      refine (h1.log (div_pos one_pos hu_pos).ne').congr_deriv ?_
      field_simp [hu_pos.ne']
    refine ((h2.log hlog_pos.ne').neg).congr_deriv ?_
    field_simp [hu_pos.ne', hlog_pos.ne']
  have hftc : ∫ u in η..(1 / 2), (u * Real.log (1 / u))⁻¹ =
      Real.log (Real.log (1 / η)) - Real.log (Real.log 2) := by
    have hint_η : IntervalIntegrable (fun u : ℝ => (u * Real.log (1 / u))⁻¹) volume η (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_lt.le).mpr
        (hint.mono_set (Set.Ioc_subset_Ioc_left hη_pos.le))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hderiv u (by rwa [Set.uIcc_of_le hη_lt.le] at hu)) hint_η
    calc ∫ u in η..(1 / 2), (u * Real.log (1 / u))⁻¹
        = -Real.log (Real.log (1 / (1 / 2))) - -Real.log (Real.log (1 / η)) := h
      _ = Real.log (Real.log (1 / η)) - Real.log (Real.log 2) := by norm_num; ring
  rw [← intervalIntegral.integral_of_le hη_lt.le, hftc] at hsub
  have hval : Real.log (Real.log (1 / η)) = B := by
    dsimp only [η]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.log_exp]
  rw [hval] at hsub
  dsimp only [B] at hsub
  linarith [le_max_left M 0]

private lemma part3_s_lt_half (g : ℝ → ℝ) (α c v₀ : ℝ)
    (hg : ContinuousOn g (Set.Ici 0))
    (_hg0 : g 0 = 0)
    (hg_pos : ∀ v, 0 < v → 0 < g v)
    (hg_le1 : ∀ v, 0 ≤ v → g v ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hv₀ : 0 < v₀)
    (hlb : ∀ v, 0 < v → v ≤ v₀ → c * v ^ α ≤ g v) :
    ∃ S : ℝ → ℝ,
      IsNonnegIntSol g S ∧
      S 0 = 0 ∧
      StrictMonoOn S (Set.Ici 0) ∧
      (∀ t, 0 < t → 0 < S t) ∧
      (∀ t, 0 < t → HasDerivAt S (g (S t)) t) := by
  let r : ℝ := min v₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hv₀ (by norm_num)
  have hinv_cont : ContinuousOn (fun u : ℝ => (g u)⁻¹) (Set.Ioi 0) :=
    (hg.mono Set.Ioi_subset_Ici_self).inv₀ (fun u hu => (hg_pos u hu).ne')
  have hint_r : IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 r) volume := by
    have hdom : IntegrableOn (fun u : ℝ => c⁻¹ * (u ^ α)⁻¹) (Set.Ioc 0 r) volume :=
      (((part3_rpow_half α hα0).mpr hα1).mono_set
        (Set.Ioc_subset_Ioc_right (min_le_right _ _))).const_mul c⁻¹
    refine hdom.mono' ((hinv_cont.mono (fun u hu => hu.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hg_pos u hu.1).le)]
    calc (g u)⁻¹ ≤ (c * u ^ α)⁻¹ :=
          inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hu.1 α))
            (hlb u hu.1 (le_trans hu.2 (min_le_left _ _)))
      _ = c⁻¹ * (u ^ α)⁻¹ := mul_inv c (u ^ α)
  have hint_half : IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume := by
    have hsub : Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc 0 r ∪ Set.Ioc r (1 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc hr_pos.le (min_le_right _ _)).symm
    rw [hsub]
    exact hint_r.union ((hinv_cont.mono (fun u hu => show 0 < u by linarith [hu.1])).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  exact osgood_exists hg hg_pos one_pos hg_le1 hint_half

private lemma part3_m_gt_half (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    (hint : Integrable (fun x : ℝ => |x|) μ) (v : ℝ) (hv : 0 ≤ v) :
    truncMoment μ α v ≤ v ^ (1 / α) * ∫ x : ℝ, |x| ∂μ ∧
    counterG μ α v ≤ (∫ x : ℝ, |x| ∂μ) ^ α * v := by
  have hm_nn : 0 ≤ truncMoment μ α v :=
    integral_nonneg (fun x => le_min (mul_nonneg (Real.rpow_nonneg hv _) (abs_nonneg x)) zero_le_one)
  have hm_int : Integrable (fun x : ℝ => min (v ^ (1 / α) * |x|) 1) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((continuous_const.mul continuous_abs).min continuous_const).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (mul_nonneg (Real.rpow_nonneg hv _) (abs_nonneg x)) zero_le_one)]
      exact min_le_right _ _
  have hm_le : truncMoment μ α v ≤ v ^ (1 / α) * ∫ x : ℝ, |x| ∂μ := by
    dsimp only [truncMoment]
    calc ∫ x : ℝ, min (v ^ (1 / α) * |x|) 1 ∂μ
        ≤ ∫ x : ℝ, v ^ (1 / α) * |x| ∂μ :=
          integral_mono hm_int (hint.const_mul _) (fun x => min_le_left _ _)
      _ = v ^ (1 / α) * ∫ x : ℝ, |x| ∂μ := integral_const_mul _ _
  have hI_nn : 0 ≤ ∫ x : ℝ, |x| ∂μ := integral_nonneg (fun x => abs_nonneg x)
  have hg_le : counterG μ α v ≤ (∫ x : ℝ, |x| ∂μ) ^ α * v := by
    dsimp only [counterG]
    calc (truncMoment μ α v) ^ α
        ≤ (v ^ (1 / α) * ∫ x : ℝ, |x| ∂μ) ^ α :=
          Real.rpow_le_rpow hm_nn hm_le hα.le
      _ = (v ^ (1 / α)) ^ α * (∫ x : ℝ, |x| ∂μ) ^ α :=
          Real.mul_rpow (Real.rpow_nonneg hv _) hI_nn
      _ = (∫ x : ℝ, |x| ∂μ) ^ α * v := by
          rw [← Real.rpow_mul hv, one_div_mul_cancel hα.ne', Real.rpow_one, mul_comm]
  exact ⟨hm_le, hg_le⟩

private lemma part3_m_eq_half (μ : Measure ℝ) [IsProbabilityMeasure μ] (C : ℝ) (hC : 0 ≤ C)
    (htail : ∀ u : ℝ, 0 < u → (μ {x : ℝ | u < |x|}).toReal ≤ C / u)
    (v : ℝ) (hv : 0 < v) (hve : v ≤ Real.exp (-1)) :
    truncMoment μ 1 v ≤ (C + 1) * v * Real.log (1 / v) := by
  have hv_lt1 : v < 1 := lt_of_le_of_lt hve (by rw [Real.exp_lt_one_iff]; norm_num)
  have hlog_ge1 : 1 ≤ Real.log (1 / v) := by
    rw [Real.le_log_iff_exp_le (div_pos one_pos hv)]
    rw [le_div_iff₀ hv]
    have h1 : Real.exp 1 * v ≤ Real.exp 1 * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left hve (Real.exp_pos 1).le
    rw [← Real.exp_add] at h1
    simpa using h1
  -- Layer cake via Tonelli on μ × volume.restrict (Ioc 0 1)
  have hlc : ENNReal.ofReal (truncMoment μ 1 v) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {x : ℝ | t / v < |x|} := by
    have hm_int : Integrable (fun x : ℝ => min (v * |x|) 1) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_const.mul continuous_abs).min continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (mul_nonneg hv.le (abs_nonneg x)) zero_le_one)]
          exact min_le_right _ _)
    have hnn : ∀ x : ℝ, 0 ≤ min (v * |x|) 1 := fun x =>
      le_min (mul_nonneg hv.le (abs_nonneg x)) zero_le_one
    have htm : truncMoment μ 1 v = ∫ x : ℝ, min (v * |x|) 1 ∂μ := by
      simp [truncMoment]
    rw [htm, ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall hnn)]
    let φ : ℝ × ℝ → ℝ≥0∞ := fun p => if p.2 < v * |p.1| then 1 else 0
    have hφ_meas : Measurable φ :=
      measurable_const.ite (measurableSet_lt measurable_snd (measurable_const.mul (measurable_abs.comp measurable_fst)))
        measurable_const
    have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (min (v * |x|) 1) ∂μ =
        ∫⁻ x : ℝ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, φ (x, t) ∂volume ∂μ := by
      refine lintegral_congr fun x => ?_
      have hset : {t : ℝ | t < v * |x|} ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo 0 (min (v * |x|) 1) ∪
          (if v * |x| ≤ 1 then ∅ else {1}) := by
        ext t
        by_cases h : v * |x| ≤ 1
        · rw [if_pos h, Set.union_empty, min_eq_left h]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2.le h⟩
        · push_neg at h
          rw [if_neg (not_le_of_gt h), min_eq_right h.le]
          constructor
          · rintro ⟨_, h2, h3⟩
            rcases eq_or_lt_of_le h3 with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨h2, hlt⟩
          · rintro (⟨h1, h2⟩ | h1)
            · exact ⟨lt_trans h2 h, h1, h2.le⟩
            · rw [Set.mem_singleton_iff.mp h1]
              exact ⟨h, zero_lt_one, le_rfl⟩
      have hsub : ∫⁻ t in Set.Ioc (0 : ℝ) 1, φ (x, t) =
          volume ({t : ℝ | t < v * |x|} ∩ Set.Ioc 0 1) := by
        have hind : (fun t : ℝ => φ (x, t)) =
            Set.indicator {t : ℝ | t < v * |x|} (1 : ℝ → ℝ≥0∞) := by
          ext t; simp [φ, Set.indicator]
        have hS1 : MeasurableSet {t : ℝ | t < v * |x|} :=
          measurableSet_lt measurable_id measurable_const
        rw [lintegral_congr (fun t => congrFun hind t), lintegral_indicator_one hS1]
        simp [Measure.restrict_apply, hS1]
      rw [hsub, hset]
      have hvol : volume (Set.Ioo (0 : ℝ) (min (v * |x|) 1) ∪ if v * |x| ≤ 1 then ∅ else {1}) =
          volume (Set.Ioo (0 : ℝ) (min (v * |x|) 1)) := by
        split_ifs
        · simp
        · refine le_antisymm ?_ (measure_mono Set.subset_union_left)
          calc volume (Set.Ioo (0 : ℝ) (min (v * |x|) 1) ∪ {1})
              ≤ volume (Set.Ioo (0 : ℝ) (min (v * |x|) 1)) + volume ({1} : Set ℝ) :=
                measure_union_le _ _
            _ = volume (Set.Ioo (0 : ℝ) (min (v * |x|) 1)) := by simp [Real.volume_singleton]
      rw [hvol, Real.volume_Ioo, sub_zero]
    rw [h1, lintegral_lintegral_swap hφ_meas.aemeasurable]
    refine lintegral_congr fun t => ?_
    have hind : (fun x : ℝ => φ (x, t)) =
        Set.indicator {x : ℝ | t < v * |x|} (1 : ℝ → ℝ≥0∞) := by
      ext x; simp [φ, Set.indicator]
    have hS2 : MeasurableSet {x : ℝ | t < v * |x|} :=
      measurableSet_lt measurable_const (measurable_const.mul measurable_abs)
    rw [lintegral_congr (fun x => congrFun hind x), lintegral_indicator_one hS2]
    have hset : {x : ℝ | t < v * |x|} = {x : ℝ | t / v < |x|} := by
      ext x; simp [div_lt_iff₀ hv, mul_comm]
    simp [hset]
  have hrhs_le : ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {x : ℝ | t / v < |x|} ≤
      ENNReal.ofReal ((C + 1) * v * Real.log (1 / v)) := by
    have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 v ∪ Set.Ioc v 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hv.le hv_lt1.le).symm
    rw [hunion, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
    have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) v, μ {x : ℝ | t / v < |x|} ≤ ENNReal.ofReal v := by
      calc ∫⁻ t in Set.Ioc (0 : ℝ) v, μ {x : ℝ | t / v < |x|}
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) v, (1 : ℝ≥0∞) :=
            lintegral_mono fun t => prob_le_one
        _ = volume (Set.Ioc (0 : ℝ) v) := by simp
        _ = ENNReal.ofReal v := by rw [Real.volume_Ioc, sub_zero]
    have hpart2 : ∫⁻ t in Set.Ioc v 1, μ {x : ℝ | t / v < |x|} ≤
        ENNReal.ofReal (C * v * Real.log (1 / v)) := by
      have hpoint : ∀ t ∈ Set.Ioc v 1, μ {x : ℝ | t / v < |x|} ≤ ENNReal.ofReal (C * v / t) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hv ht.1
        have hlt := htail (t / v) (div_pos ht_pos hv)
        have hfin : μ {x : ℝ | t / v < |x|} ≠ ∞ := measure_ne_top _ _
        rw [← ENNReal.ofReal_toReal hfin]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (μ {x : ℝ | t / v < |x|}).toReal ≤ C / (t / v) := hlt
          _ = C * v / t := by field_simp [hv.ne', ht_pos.ne']
      calc ∫⁻ t in Set.Ioc v 1, μ {x : ℝ | t / v < |x|}
          ≤ ∫⁻ t in Set.Ioc v 1, ENNReal.ofReal (C * v / t) :=
            setLIntegral_mono_ae (by measurability) (Eventually.of_forall hpoint)
        _ = ENNReal.ofReal (∫ t in Set.Ioc v 1, C * v / t) := by
            refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
            · exact ((continuousOn_const.div continuousOn_id
                (fun t ht => (show t ≠ 0 by
                  have h1 : v ≤ t := ht.1; linarith))).integrableOn_Icc.mono_set
                Set.Ioc_subset_Icc_self)
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact div_nonneg (mul_nonneg hC hv.le) (lt_trans hv ht.1).le
        _ = ENNReal.ofReal (C * v * Real.log (1 / v)) := by
            congr 1
            rw [← intervalIntegral.integral_of_le hv_lt1.le,
              show (fun t : ℝ => C * v / t) = (fun t : ℝ => (C * v) * t⁻¹) by
                ext t; ring,
              intervalIntegral.integral_const_mul,
              integral_inv_of_pos hv one_pos, one_div]
    calc (∫⁻ t in Set.Ioc (0 : ℝ) v, μ {x : ℝ | t / v < |x|}) +
          ∫⁻ t in Set.Ioc v 1, μ {x : ℝ | t / v < |x|}
        ≤ ENNReal.ofReal v + ENNReal.ofReal (C * v * Real.log (1 / v)) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (v + C * v * Real.log (1 / v)) :=
          (ENNReal.ofReal_add hv.le (mul_nonneg (mul_nonneg hC hv.le) (by linarith))).symm
      _ ≤ ENNReal.ofReal ((C + 1) * v * Real.log (1 / v)) :=
          ENNReal.ofReal_le_ofReal (by
            have : v ≤ v * Real.log (1 / v) := le_mul_of_one_le_right hv.le hlog_ge1
            linarith)
  rw [← hlc] at hrhs_le
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have hlog_nn : 0 ≤ Real.log (1 / v) := by linarith
    positivity)).mp hrhs_le

private lemma part3_m_lt_half (μ : Measure ℝ) [IsProbabilityMeasure μ] (α c u₀ : ℝ)
    (hα : 0 < α) (hc : 0 < c) (hu₀ : 0 < u₀)
    (htail : ∀ u : ℝ, u₀ ≤ u → c * u ^ (-α) ≤ (μ {x : ℝ | u < |x|}).toReal)
    (v : ℝ) (hv : 0 < v) (hvu : v ≤ u₀ ^ (-α)) :
    c * v ≤ truncMoment μ α v ∧ c ^ α * v ^ α ≤ counterG μ α v := by
  let u : ℝ := v ^ (-(1 / α))
  have hu_ge : u₀ ≤ u := by
    dsimp only [u]
    calc u₀ = (u₀ ^ (-α)) ^ (-(1 / α)) := by
          rw [← Real.rpow_mul hu₀.le, show (-α) * -(1 / α) = 1 by field_simp [hα.ne'], Real.rpow_one]
      _ ≤ v ^ (-(1 / α)) :=
          Real.rpow_le_rpow_of_nonpos hv hvu (by have := div_pos one_pos hα; linarith)
  have hcv : c * v ≤ (μ {x : ℝ | u < |x|}).toReal := by
    have := htail u hu_ge
    have hp : u ^ (-α) = v := by
      dsimp only [u]
      rw [← Real.rpow_mul hv.le, show -(1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one]
    rwa [hp] at this
  have hm_ge : (μ {x : ℝ | u < |x|}).toReal ≤ truncMoment μ α v := by
    let S := {x : ℝ | u < |x|}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const measurable_abs
    have hm_int : Integrable (fun x : ℝ => min (v ^ (1 / α) * |x|) 1) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_const.mul continuous_abs).min continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (mul_nonneg (Real.rpow_nonneg hv.le _) (abs_nonneg x)) zero_le_one)]
          exact min_le_right _ _)
    have hind_int : Integrable (S.indicator (fun _ : ℝ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hpt : ∀ x : ℝ, S.indicator (fun _ : ℝ => (1 : ℝ)) x ≤ min (v ^ (1 / α) * |x|) 1 := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hgt : u < |x| := hx
        have hmul : 1 ≤ v ^ (1 / α) * |x| := by
          have h1 : v ^ (1 / α) * u = 1 := by
            dsimp only [u]; rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero]
          calc (1 : ℝ) = v ^ (1 / α) * u := h1.symm
            _ ≤ v ^ (1 / α) * |x| := mul_le_mul_of_nonneg_left hgt.le (Real.rpow_nonneg hv.le _)
        exact le_min hmul le_rfl
      · rw [Set.indicator_of_notMem hx]
        exact le_min (mul_nonneg (Real.rpow_nonneg hv.le _) (abs_nonneg x)) zero_le_one
    have hval : ∫ x : ℝ, S.indicator (fun _ : ℝ => (1 : ℝ)) x ∂μ = (μ S).toReal := by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]; rfl
    rw [← hval]
    exact integral_mono hind_int hm_int hpt
  have hm_lb : c * v ≤ truncMoment μ α v := le_trans hcv hm_ge
  have hg_lb : c ^ α * v ^ α ≤ counterG μ α v := by
    dsimp only [counterG]
    rw [← Real.mul_rpow hc.le hv.le]
    exact Real.rpow_le_rpow (mul_nonneg hc.le hv.le) hm_lb hα.le
  exact ⟨hm_lb, hg_lb⟩

/-! ### Part 4: Truncated metric, coupling inequalities (lem:Wrho), Frobenius norm -/

private lemma part4_metric {E : Type} [NormedAddCommGroup E] (x y z : E) :
    0 ≤ truncDist x y ∧
    truncDist x y ≤ 1 ∧
    (truncDist x y = 0 ↔ x = y) ∧
    truncDist x y = truncDist y x ∧
    truncDist x z ≤ truncDist x y + truncDist y z ∧
    |min ‖x‖ 1 - min ‖y‖ 1| ≤ truncDist x y := by
  refine ⟨le_min (norm_nonneg _) zero_le_one, min_le_right _ _, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      dsimp only [truncDist] at h
      rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact sub_eq_zero.mp (norm_eq_zero.mp h1)
      · norm_num at h1
    · rintro rfl; simp [truncDist]
  · simp [truncDist, norm_sub_rev]
  · dsimp only [truncDist]
    rcases le_total ‖x - y‖ 1 with h1 | h1 <;> rcases le_total ‖y - z‖ 1 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact le_trans (min_le_left _ _) (norm_sub_le_norm_sub_add_norm_sub x y z)
    · rw [min_eq_left h1, min_eq_right h2]
      exact le_trans (min_le_right _ _) (by linarith [norm_nonneg (x - y)])
    · rw [min_eq_right h1, min_eq_left h2]
      exact le_trans (min_le_right _ _) (by linarith [norm_nonneg (y - z)])
    · rw [min_eq_right h1, min_eq_right h2]
      exact le_trans (min_le_right _ _) (by norm_num)
  · dsimp only [truncDist]
    have htri1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := (abs_le.mp (abs_norm_sub_norm_le x y)).2
    have htri2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      have := (abs_le.mp (abs_norm_sub_norm_le y x)).2
      rwa [norm_sub_rev] at this
    rw [abs_le]
    constructor
    · rcases le_total ‖x‖ 1 with hx | hx <;> rcases le_total ‖y‖ 1 with hy | hy
      · rw [min_eq_left hx, min_eq_left hy]
        have : ‖y‖ - ‖x‖ ≤ 1 := by linarith [norm_nonneg x]
        linarith [le_min htri2 this]
      · rw [min_eq_left hx, min_eq_right hy]
        have : 1 - ‖x‖ ≤ ‖x - y‖ := by linarith
        have : 1 - ‖x‖ ≤ 1 := by linarith [norm_nonneg x]
        linarith [le_min ‹1 - ‖x‖ ≤ ‖x - y‖› ‹1 - ‖x‖ ≤ 1›]
      · rw [min_eq_right hx, min_eq_left hy]
        linarith [le_min (norm_nonneg (x - y)) zero_le_one]
      · rw [min_eq_right hx, min_eq_right hy]
        linarith [le_min (norm_nonneg (x - y)) zero_le_one]
    · rcases le_total ‖x‖ 1 with hx | hx <;> rcases le_total ‖y‖ 1 with hy | hy
      · rw [min_eq_left hx, min_eq_left hy]
        have : ‖x‖ - ‖y‖ ≤ 1 := by linarith [norm_nonneg y]
        exact le_min htri1 this
      · rw [min_eq_left hx, min_eq_right hy]
        linarith [le_min (norm_nonneg (x - y)) zero_le_one]
      · rw [min_eq_right hx, min_eq_left hy]
        have : 1 - ‖y‖ ≤ ‖x - y‖ := by linarith
        have : 1 - ‖y‖ ≤ 1 := by linarith [norm_nonneg y]
        exact le_min ‹1 - ‖y‖ ≤ ‖x - y‖› ‹1 - ‖y‖ ≤ 1›
      · rw [min_eq_right hx, min_eq_right hy, sub_self]
        exact le_min (norm_nonneg (x - y)) zero_le_one

private lemma part4_lip {E : Type} [NormedAddCommGroup E] (f : E → ℝ) (L M : ℝ)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hbd : ∀ x, |f x| ≤ M)
    (hlip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (x y : E) :
    |f x - f y| ≤ max L (2 * M) * truncDist x y := by
  dsimp only [truncDist]
  rcases le_total ‖x - y‖ 1 with h | h
  · rw [min_eq_left h]
    exact le_trans (hlip x y) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_right h, mul_one]
    have h2 : |f x - f y| ≤ 2 * M :=
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hbd x) (hbd y)
        _ = 2 * M := by ring
    exact le_trans h2 (le_max_right _ _)

private lemma part4_coupling {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (η : Measure (E × E)) [IsProbabilityMeasure η] :
    (Integrable (fun p : E × E => truncDist p.1 p.2) η →
      |∫ p : E × E, min ‖p.1‖ 1 ∂η - ∫ p : E × E, min ‖p.2‖ 1 ∂η| ≤
        ∫ p : E × E, truncDist p.1 p.2 ∂η ∧
      ∫ p : E × E, truncDist p.1 p.2 ∂η ≤ 1) ∧
    (∀ (f : E → ℝ) (L M : ℝ),
      0 ≤ L → 0 ≤ M →
      (∀ x, |f x| ≤ M) →
      (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
      AEStronglyMeasurable (fun p : E × E => f p.1) η →
      AEStronglyMeasurable (fun p : E × E => f p.2) η →
      Integrable (fun p : E × E => truncDist p.1 p.2) η →
      |∫ p : E × E, f p.1 ∂η - ∫ p : E × E, f p.2 ∂η| ≤
        max L (2 * M) * ∫ p : E × E, truncDist p.1 p.2 ∂η) ∧
    (Integrable (fun p : E × E => truncDist p.1 p.2) η →
      Integrable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) η →
      Integrable (fun p : E × E => ‖p.1 - p.2‖) η →
      ∫ p : E × E, truncDist p.1 p.2 ∂η ≤
        Real.sqrt (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂η)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro htd
    have hi1 : Integrable (fun p : E × E => min ‖p.1‖ 1) η :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_norm.measurable.comp measurable_fst).min measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
          exact min_le_right _ _)
    have hi2 : Integrable (fun p : E × E => min ‖p.2‖ 1) η :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_norm.measurable.comp measurable_snd).min measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
          exact min_le_right _ _)
    refine ⟨?_, ?_⟩
    · rw [← integral_sub hi1 hi2]
      calc |∫ p : E × E, (min ‖p.1‖ 1 - min ‖p.2‖ 1) ∂η|
          ≤ ∫ p : E × E, |min ‖p.1‖ 1 - min ‖p.2‖ 1| ∂η := abs_integral_le_integral_abs
        _ ≤ ∫ p : E × E, truncDist p.1 p.2 ∂η :=
            integral_mono (hi1.sub hi2).abs htd (fun p => (part4_metric p.1 p.2 p.1).2.2.2.2.2)
    · calc ∫ p : E × E, truncDist p.1 p.2 ∂η
          ≤ ∫ _ : E × E, (1 : ℝ) ∂η := integral_mono htd (integrable_const 1)
            (fun p => (part4_metric p.1 p.2 p.1).2.1)
        _ = 1 := by simp
  · intro f L M hL hM hbd hlip hm1 hm2 htd
    have hi1 : Integrable (fun p : E × E => f p.1) η :=
      (integrable_const M).mono' hm1 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hbd p.1)
    have hi2 : Integrable (fun p : E × E => f p.2) η :=
      (integrable_const M).mono' hm2 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hbd p.2)
    rw [← integral_sub hi1 hi2]
    calc |∫ p : E × E, (f p.1 - f p.2) ∂η|
        ≤ ∫ p : E × E, |f p.1 - f p.2| ∂η := abs_integral_le_integral_abs
      _ ≤ ∫ p : E × E, max L (2 * M) * truncDist p.1 p.2 ∂η :=
          integral_mono (hi1.sub hi2).abs (htd.const_mul _)
            (fun p => part4_lip f L M hL hM hbd hlip p.1 p.2)
      _ = max L (2 * M) * ∫ p : E × E, truncDist p.1 p.2 ∂η := integral_const_mul _ _
  · intro htd hsq h1
    have hle1 : ∫ p : E × E, truncDist p.1 p.2 ∂η ≤ ∫ p : E × E, ‖p.1 - p.2‖ ∂η :=
      integral_mono htd h1 (fun p => min_le_left _ _)
    let c : ℝ := ∫ p : E × E, ‖p.1 - p.2‖ ∂η
    have hcs : c ^ 2 ≤ ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂η := by
      have hvar_nn : 0 ≤ ∫ p : E × E, (‖p.1 - p.2‖ - c) ^ 2 ∂η :=
        integral_nonneg (fun p => sq_nonneg _)
      have hexp : ∫ p : E × E, (‖p.1 - p.2‖ - c) ^ 2 ∂η =
          (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂η) - c ^ 2 := by
        have hrew : (fun p : E × E => (‖p.1 - p.2‖ - c) ^ 2) =
            (fun p : E × E => ‖p.1 - p.2‖ ^ 2 - 2 * c * ‖p.1 - p.2‖ + c ^ 2) := by ext p; ring
        have h1' : Integrable (fun p : E × E => ‖p.1 - p.2‖ ^ 2 - 2 * c * ‖p.1 - p.2‖) η :=
          hsq.sub (h1.const_mul (2 * c))
        rw [hrew, integral_add h1' (integrable_const _),
          integral_sub hsq (h1.const_mul (2 * c)), integral_const_mul]
        simp [c]; ring
      linarith
    calc ∫ p : E × E, truncDist p.1 p.2 ∂η
        ≤ c := hle1
      _ = Real.sqrt (c ^ 2) := (Real.sqrt_sq (integral_nonneg fun p => norm_nonneg _)).symm
      _ ≤ Real.sqrt (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂η) := Real.sqrt_le_sqrt hcs

private lemma part4_frob (d : ℕ) (a : ℝ) :
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (if i = j then a else 0) ^ 2) =
      Real.sqrt (d : ℝ) * |a| := by
  have hinner : ∀ i : Fin d, ∑ j : Fin d, (if i = j then a else 0) ^ 2 = a ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs]

/-! ### Part 5: Stable-tail radial moments and discrete L^p bounds -/

private lemma part5_rad_inf (s p : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ p * r ^ (-1 - 2 * s)) (Set.Ici 1) volume ↔ p < 2 * s := by
  have heq : Set.EqOn (fun r : ℝ => r ^ p * r ^ (-1 - 2 * s))
      (fun r : ℝ => r ^ (p - 1 - 2 * s)) (Set.Ici 1) := fun r hr => by
    dsimp only
    have hpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [← Real.rpow_add hpos]; ring_nf
  rw [integrableOn_congr_fun heq measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi,
    integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

private lemma part5_rad_zero (s : ℝ) (hs : s < 1) :
    IntegrableOn (fun r : ℝ => r ^ (2 : ℝ) * r ^ (-1 - 2 * s)) (Set.Ioc 0 1) volume := by
  have heq : Set.EqOn (fun r : ℝ => r ^ (2 : ℝ) * r ^ (-1 - 2 * s))
      (fun r : ℝ => r ^ (1 - 2 * s)) (Set.Ioc 0 1) := fun r hr => by
    dsimp only
    rw [← Real.rpow_add hr.1]; ring_nf
  rw [integrableOn_congr_fun heq measurableSet_Ioc,
    integrableOn_Ioc_iff_integrableOn_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  linarith

private lemma part5_fin5_rpow (p : ℝ) (a : Fin 5 → ℝ) (hp : 1 ≤ p) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin 5, a i) ^ p ≤ (5 : ℝ) ^ (p - 1) * ∑ i : Fin 5, (a i) ^ p := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ p) := convexOn_rpow hp
  have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin 5 => (1 / 5 : ℝ))
    (p := a) (fun _ _ => by norm_num) (by simp) (fun i _ => ha i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have h5_pos : (0 : ℝ) < 5 := by norm_num
  have hL : ((1 / 5 : ℝ) * ∑ i : Fin 5, a i) ^ p =
      (5 : ℝ) ^ (-p) * (∑ i : Fin 5, a i) ^ p := by
    rw [Real.mul_rpow (by norm_num) (Finset.sum_nonneg fun i _ => ha i),
      one_div, Real.inv_rpow h5_pos.le, ← Real.rpow_neg h5_pos.le]
  rw [hL] at hj
  have hm := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg h5_pos.le p)
  calc (∑ i : Fin 5, a i) ^ p
      = (5 : ℝ) ^ p * ((5 : ℝ) ^ (-p) * (∑ i : Fin 5, a i) ^ p) := by
          rw [← mul_assoc, ← Real.rpow_add h5_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (5 : ℝ) ^ p * ((1 / 5 : ℝ) * ∑ i : Fin 5, (a i) ^ p) := hm
    _ = (5 : ℝ) ^ (p - 1) * ∑ i : Fin 5, (a i) ^ p := by
          rw [← mul_assoc, one_div, show (5 : ℝ)⁻¹ = (5 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
            ← Real.rpow_add h5_pos, sub_eq_add_neg]

private lemma part5_subadd_rpow {ι : Type} (t : Finset ι) (p : ℝ) (a : ι → ℝ)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (ha : ∀ i ∈ t, 0 ≤ a i) :
    (∑ i ∈ t, a i) ^ (p / 2) ≤ ∑ i ∈ t, (a i) ^ (p / 2) := by
  let q : ℝ := p / 2
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  have hbin : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ q ≤ x ^ q + y ^ q := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      simp [hx0, hy0, Real.zero_rpow hq0.ne']
    · have hpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
      have hterm : ∀ z : ℝ, 0 ≤ z → z ≤ x + y → z / (x + y) ≤ (z / (x + y)) ^ q := by
        intro z hz hle
        by_cases hz0 : z = 0
        · simp [hz0, Real.zero_rpow hq0.ne']
        · have hz_pos : 0 < z / (x + y) := div_pos (lt_of_le_of_ne hz (Ne.symm hz0)) hpos
          have hz_le1 : z / (x + y) ≤ 1 := (div_le_one hpos).mpr hle
          calc z / (x + y) = (z / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (z / (x + y)) ^ q := Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 hq1
      have h1 : 1 ≤ (x / (x + y)) ^ q + (y / (x + y)) ^ q := by
        have hs : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
        linarith [hterm x hx (by linarith), hterm y hy (by linarith)]
      rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div,
        one_le_div (Real.rpow_pos_of_pos hpos q)] at h1
      exact h1
  classical
  induction t using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show p / 2 ≠ 0 by linarith)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    calc (a i + ∑ j ∈ s, a j) ^ q
        ≤ (a i) ^ q + (∑ j ∈ s, a j) ^ q := hbin _ _ hai (Finset.sum_nonneg has)
      _ ≤ (a i) ^ q + ∑ j ∈ s, (a j) ^ q := add_le_add le_rfl (ih has)

end OMA_P_2611_02859_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859_c2.main :=
  ⟨OMA_P_2611_02859_c2.part1,
   OMA_P_2611_02859_c2.part2,
   ⟨OMA_P_2611_02859_c2.part3_rpow_half,
    OMA_P_2611_02859_c2.part3_slog_not_int,
    OMA_P_2611_02859_c2.part3_s_lt_half,
    OMA_P_2611_02859_c2.part3_m_gt_half,
    OMA_P_2611_02859_c2.part3_m_eq_half,
    OMA_P_2611_02859_c2.part3_m_lt_half⟩,
   ⟨OMA_P_2611_02859_c2.part4_metric,
    OMA_P_2611_02859_c2.part4_lip,
    OMA_P_2611_02859_c2.part4_coupling,
    OMA_P_2611_02859_c2.part4_frob⟩,
   ⟨OMA_P_2611_02859_c2.part5_rad_inf,
    OMA_P_2611_02859_c2.part5_rad_zero,
    OMA_P_2611_02859_c2.part5_fin5_rpow,
    OMA_P_2611_02859_c2.part5_subadd_rpow⟩⟩
