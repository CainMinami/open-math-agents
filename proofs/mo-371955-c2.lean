import OMAStatements.S_mo_371955_c2

open MeasureTheory Set OMA.S_mo_371955_c2
open scoped ENNReal

namespace StairProof

variable {Φ : Young} {u g : ℝ → ℝ≥0∞}

lemma budget (Φ : Young) (u : ℝ → ℝ≥0∞) (s : SimpleFunc ℝ ℝ≥0∞) :
    modular Φ u s = ∑ a ∈ s.range, Φ a * weighted u (s ⁻¹' {a}) := by
  change (∫⁻ x, (s.map Φ) x ∂weighted u) = _
  rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_lintegral]

lemma average (s : SimpleFunc ℝ ℝ≥0∞) (t : ℝ) :
    hardy s t = (∑ a ∈ s.range, a * (volume.restrict (Ioc 0 t)) (s ⁻¹' {a})) /
      ENNReal.ofReal t := by
  rw [hardy, SimpleFunc.lintegral_eq_lintegral]
  rfl

lemma necessary (h : BoundedHardy Φ u) : StaircaseTest Φ u := by
  obtain ⟨C, hC, hfin, h⟩ := h
  have hlt := ENNReal.lt_add_right hfin.ne (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
  refine ⟨C + 1, hC.trans hlt, ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩, ?_⟩
  intro s hs _ _ hb
  rw [← budget] at hb
  have h1 : gauge Φ u s ≤ 1 := by
    unfold OMA.S_mo_371955_c2.gauge
    exact iInf_le_of_le ⟨1, zero_lt_one, ENNReal.one_lt_top, by simpa using hb⟩ le_rfl
  have h2 := h s s s.measurable ⟨s.measurable, hs, fun _ => rfl⟩
  have h3 : gauge Φ u (hardy s) < C + 1 :=
    h2.trans_lt ((mul_le_of_le_one_right' h1).trans_lt hlt)
  unfold OMA.S_mo_371955_c2.gauge at h3
  obtain ⟨r, hr⟩ := iInf_lt_iff.mp h3
  refine le_trans ?_ r.property.2.2
  unfold modular
  apply lintegral_mono
  intro t
  simp only [average]
  exact Φ.monotone (ENNReal.div_le_div_left hr.le _)

lemma hardy_meas (g : ℝ → ℝ≥0∞) : Measurable (hardy g) := by
  have hm : Monotone (fun t : ℝ => ∫⁻ x in Ioc 0 t, g x) := by
    intro a b hab
    exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right hab) le_rfl) le_rfl
  exact hm.measurable.div ENNReal.measurable_ofReal

open SimpleFunc

noncomputable def stair (g : ℝ → ℝ≥0∞) (n : ℕ) :=
  (eapprox g n).restrict (Iic (n : ℝ))

lemma stair_at (g : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) :
    stair g n x = if x ≤ n then eapprox g n x else 0 := by
  simp [stair, SimpleFunc.restrict_apply _ measurableSet_Iic, indicator_apply]

lemma stair_anti (hg : Measurable g) (ha : AntitoneOn g (Ioi 0)) (n : ℕ) :
    AntitoneOn (stair g n) (Ioi 0) := by
  intro x hx y hy hxy
  rw [stair_at, stair_at]
  by_cases h : y ≤ n
  · rw [if_pos h, if_pos (hxy.trans h)]
    unfold eapprox
    rw [approx_apply y hg, approx_apply x hg]
    apply Finset.sup_mono_fun
    intro k hk
    split_ifs with he he'
    · exact le_rfl
    · exact (he' (he.trans (ha hx hy hxy))).elim
    all_goals exact bot_le
  · rw [if_neg h]
    exact bot_le

lemma stair_mono (g : ℝ → ℝ≥0∞) : Monotone (fun n => ⇑(stair g n)) := by
  intro n m h x
  change stair g n x ≤ stair g m x
  rw [stair_at, stair_at]
  by_cases hx : x ≤ n
  · rw [if_pos hx, if_pos (hx.trans (by exact_mod_cast h))]
    exact monotone_eapprox g h x
  · rw [if_neg hx]
    exact bot_le

lemma exhaust (hg : Measurable g) (x : ℝ) : (⨆ n, stair g n x) = g x := by
  conv_rhs => rw [← iSup_eapprox_apply hg x]
  apply le_antisymm
  · refine iSup_le fun n => le_iSup_of_le n ?_
    rw [stair_at]
    split
    · exact le_rfl
    · exact bot_le
  · obtain ⟨m, hm⟩ := exists_nat_gt x
    refine iSup_le fun n => le_iSup_of_le (max n m) ?_
    rw [stair_at, if_pos (hm.le.trans (by exact_mod_cast le_max_right n m))]
    exact monotone_eapprox g (le_max_left n m) x

lemma pass_average (hg : Measurable g) (t : ℝ) :
    hardy g t = ⨆ n, hardy (stair g n) t := by
  unfold hardy
  have he : g = fun x => ⨆ n, stair g n x := funext fun x => (exhaust hg x).symm
  conv_lhs => rw [he]
  rw [lintegral_iSup (f := fun n => ⇑(stair g n)) (fun n => (stair g n).measurable)
    (stair_mono g), ENNReal.iSup_div]

lemma unit_bound {D : ℝ≥0∞}
    (test : ∀ s : SimpleFunc ℝ ℝ≥0∞, AntitoneOn s (Ioi 0) →
      (∀ x, s x < ∞) → (∃ b : ℝ, ∀ x > b, s x = 0) →
      modular Φ u s ≤ 1 → modular Φ u (fun t => hardy s t / D) ≤ 1)
    (hg : Measurable g) (ha : AntitoneOn g (Ioi 0)) (hb : modular Φ u g ≤ 1) :
    modular Φ u (fun t => hardy g t / D) ≤ 1 := by
  let F := fun (n : ℕ) (t : ℝ) => Φ (hardy (stair g n) t / D)
  have hm : Monotone F := by
    intro n m h t
    exact Φ.monotone (ENNReal.div_le_div_right
      (ENNReal.div_le_div_right (lintegral_mono (stair_mono g h)) _) _)
  have hmeas : ∀ n, Measurable (F n) := fun n =>
    Φ.continuous.measurable.comp ((hardy_meas _).div measurable_const)
  have he : (fun t => Φ (hardy g t / D)) = fun t => ⨆ n, F n t := by
    funext t
    simp only [pass_average hg, ENNReal.iSup_div, Φ.map_iSup, F]
  unfold modular
  rw [he, lintegral_iSup hmeas hm]
  apply iSup_le
  intro n
  apply test (stair g n) (stair_anti hg ha n)
  · intro x
    rw [stair_at]
    split
    · exact eapprox_lt_top _ _ _
    · exact ENNReal.zero_lt_top
  · exact ⟨n, fun x hx => by rw [stair_at, if_neg hx.not_ge]⟩
  · refine le_trans ?_ hb
    apply MeasureTheory.lintegral_mono
    intro x
    exact Φ.monotone ((le_iSup (fun k => stair g k x) n).trans_eq (exhaust hg x))

lemma sufficient (h : StaircaseTest Φ u) : BoundedHardy Φ u := by
  obtain ⟨D, hD, hfin, ht⟩ := h
  refine ⟨D, hD, hfin, ?_⟩
  intro f g _ hg
  unfold OMA.S_mo_371955_c2.gauge
  rw [ENNReal.mul_iInf_of_ne hD.ne' hfin.ne]
  apply le_iInf
  rintro ⟨r, hr, hrf, hb⟩
  have htest : ∀ s : SimpleFunc ℝ ℝ≥0∞, AntitoneOn s (Ioi 0) →
      (∀ x, s x < ∞) → (∃ b : ℝ, ∀ x > b, s x = 0) →
      modular Φ u s ≤ 1 → modular Φ u (fun t => hardy s t / D) ≤ 1 := by
    intro s hs hsfin hcut hbudget
    rw [budget] at hbudget
    unfold modular
    simp only [average]
    exact ht s hs hsfin hcut hbudget
  have hu := unit_bound (g := fun x => g x / r) htest
    (hg.1.div measurable_const)
    (fun _ hx _ hy hxy => ENNReal.div_le_div_right (hg.2.1 hx hy hxy) r) hb
  have he : (fun t => hardy (fun x => g x / r) t / D) =
      fun t => hardy g t / (D * r) := by
    funext t
    simp only [hardy, div_eq_mul_inv, lintegral_mul_const _ hg.1,
      ENNReal.mul_inv (Or.inl hD.ne') (Or.inl hfin.ne)]
    ac_rfl
  rw [he] at hu
  exact iInf_le_of_le ⟨D * r, pos_iff_ne_zero.mpr (mul_ne_zero hD.ne' hr.ne'), ENNReal.mul_lt_top hfin hrf, hu⟩ le_rfl

end StairProof

theorem OMA.solution : type_of% @OMA.S_mo_371955_c2.main := by
  intro Φ u _ _ _
  exact ⟨StairProof.necessary, StairProof.sufficient⟩
