import OMAStatements.S_arxiv_2302_14588_c2
import Mathlib

open OMA.S_arxiv_2302_14588_c2

namespace KornLocal

open MeasureTheory
open scoped ENNReal

variable {n : ℕ}

lemma normP_mono (p : ℝ) {D D' : Set (E n)} (h : D ⊆ D') (u : E n → E n) :
    normP p D u ≤ normP p D' u := lintegral_mono_set h

lemma semiW_mono (s p : ℝ) {D D' : Set (E n)} (h : D ⊆ D') (u : E n → E n) :
    semiW s p D u ≤ semiW s p D' u := lintegral_mono_set (Set.prod_mono h h)

lemma semiX_mono (s p : ℝ) {D D' : Set (E n)} (h : D ⊆ D') (u : E n → E n) :
    semiX s p D u ≤ semiX s p D' u := lintegral_mono_set (Set.prod_mono h h)

lemma semiX_le (s p : ℝ) (hp : 0 ≤ p) (D : Set (E n)) (u : E n → E n) :
    semiX s p D u ≤ semiW s p D u := by
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  refine div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ?_
  exact abs_real_inner_le_norm _ _

lemma pow_sum_le {p : ℝ} (hp : 0 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h2 : (0 : ℝ) ≤ 2 ^ p := by positivity
  have hap : 0 ≤ a ^ p := by positivity
  have hbp : 0 ≤ b ^ p := by positivity
  rcases le_total a b with h | h
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow (by norm_num) hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow (by norm_num) ha
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2

/-- The part of the double integral away from the diagonal is controlled by the `L^p` norm. -/
lemma far_bound (s p δ : ℝ) (hs : 0 < s) (hp : 1 ≤ p) (hδ : 0 < δ) (D : Set (E n)) (u : E n → E n)
    (hu : Measurable u) :
    ∫⁻ z in {z ∈ D ×ˢ D | δ ≤ ‖z.1 - z.2‖},
      ENNReal.ofReal (‖u z.1 - u z.2‖ ^ p / ‖z.1 - z.2‖ ^ (n + s * p)) ∂(volume.prod volume)
    ≤ ENNReal.ofReal (2 ^ p / δ ^ (n + s * p)) * (2 * volume D) * normP p D u := by
  have hp0 : 0 ≤ p := by linarith
  have he : 0 ≤ (n : ℝ) + s * p := by positivity
  let g : E n → ℝ≥0∞ := fun x => ENNReal.ofReal (‖u x‖ ^ p)
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (hu.norm).pow_const p
  let K : ℝ≥0∞ := ENNReal.ofReal (2 ^ p / δ ^ (n + s * p))
  have h1 : ∀ z ∈ {z ∈ D ×ˢ D | δ ≤ ‖z.1 - z.2‖},
      ENNReal.ofReal (‖u z.1 - u z.2‖ ^ p / ‖z.1 - z.2‖ ^ (n + s * p))
        ≤ K * (g z.1 * 1 + 1 * g z.2) := by
    intro z hz
    have hz2 : δ ≤ ‖z.1 - z.2‖ := hz.2
    rw [mul_one, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : ‖u z.1 - u z.2‖ ^ p ≤ 2 ^ p * (‖u z.1‖ ^ p + ‖u z.2‖ ^ p) :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0).trans
        (pow_sum_le hp0 (norm_nonneg _) (norm_nonneg _))
    have a2 : δ ^ (n + s * p) ≤ ‖z.1 - z.2‖ ^ (n + s * p) := Real.rpow_le_rpow hδ.le hz2 he
    have a3 : 0 < δ ^ (n + s * p) := by positivity
    calc _ ≤ (2 ^ p * (‖u z.1‖ ^ p + ‖u z.2‖ ^ p)) / δ ^ (n + s * p) :=
          div_le_div₀ (by positivity) a1 a3 a2
      _ = _ := by ring
  have hmeas : Measurable fun z : E n × E n => K * (g z.1 * 1 + 1 * g z.2) := by fun_prop
  calc _ ≤ ∫⁻ z in {z ∈ D ×ˢ D | δ ≤ ‖z.1 - z.2‖}, K * (g z.1 * 1 + 1 * g z.2)
        ∂(volume.prod volume) := setLIntegral_mono hmeas h1
    _ ≤ ∫⁻ z in D ×ˢ D, K * (g z.1 * 1 + 1 * g z.2) ∂(volume.prod volume) :=
        lintegral_mono_set fun z hz => hz.1
    _ = K * (normP p D u * volume D + volume D * normP p D u) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
          ← Measure.prod_restrict,
          lintegral_prod_mul (g := fun _ => 1) hg.aemeasurable aemeasurable_const,
          lintegral_prod_mul (f := fun _ => 1) aemeasurable_const hg.aemeasurable]
        simp [normP, g]
    _ = _ := by ring

lemma glue (s p : ℝ) (hs : 0 < s) (hp : 1 ≤ p) (D : Set (E n)) (hD : Bornology.IsBounded D)
    (h : ∀ x ∈ closure D, ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧ KornSecond s p (D ∩ U)) :
    KornSecond s p D := by
  choose! U hUo hxU hUK using h
  have hcomp : IsCompact (closure D) := hD.isCompact_closure
  obtain ⟨t, ht, hcov⟩ := hcomp.elim_nhds_subcover U fun x hx => (hUo x hx).mem_nhds (hxU x hx)
  let c : t → Set (E n) := fun i => U i
  have hco : ∀ i, IsOpen (c i) := fun i => hUo _ (ht _ i.2)
  have hcc : closure D ⊆ ⋃ i, c i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hcomp hco hcc
  have hK : ∀ i : t, KornSecond s p (D ∩ c i) := fun i => hUK _ (ht _ i.2)
  choose C hC hCK using hK
  have hvol : volume D ≠ ∞ := hD.measure_lt_top.ne
  let K : ℝ≥0∞ := ENNReal.ofReal (2 ^ p / δ ^ (n + s * p)) * (2 * volume D)
  refine ⟨∑ i, C i + K, ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ => hC i, ?_⟩
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hvol)
  · intro u hu hW hN
    have hsub : D ×ˢ D ⊆ (⋃ i, (D ∩ c i) ×ˢ (D ∩ c i)) ∪ {z ∈ D ×ˢ D | δ ≤ ‖z.1 - z.2‖} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hxy : δ ≤ ‖x - y‖
      · exact Or.inr ⟨⟨hx, hy⟩, hxy⟩
      · left
        obtain ⟨i, hi⟩ := hball x (subset_closure hx)
        refine Set.mem_iUnion.2 ⟨i, ⟨hx, hi (Metric.mem_ball_self hδ)⟩, hy, hi ?_⟩
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
        exact not_le.1 hxy
    have hloc : ∀ i, semiW s p (D ∩ c i) u ≤ C i * (semiX s p D u + normP p D u) := by
      intro i
      have hi : D ∩ c i ⊆ D := Set.inter_subset_left
      refine (hCK i u hu (ne_top_of_le_ne_top hW (semiW_mono s p hi u))
        (ne_top_of_le_ne_top hN (normP_mono p hi u))).trans ?_
      exact mul_le_mul_right (add_le_add (semiX_mono s p hi u) (normP_mono p hi u)) _
    calc semiW s p D u
        ≤ ∑ i, semiW s p (D ∩ c i) u + K * normP p D u := by
          refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
          refine add_le_add ?_ (far_bound s p δ hs hp hδ D u hu)
          refine (lintegral_iUnion_le _ _).trans ?_
          rw [tsum_fintype]
          rfl
      _ ≤ ∑ i, C i * (semiX s p D u + normP p D u) + K * (semiX s p D u + normP p D u) :=
          add_le_add (Finset.sum_le_sum fun i _ => hloc i)
            (mul_le_mul_right le_add_self _)
      _ = _ := by rw [← Finset.sum_mul, ← add_mul]

end KornLocal

open KornLocal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588_c2.main := by
  intro n s p hs _ hp D hD
  refine ⟨⟨fun h x _ => ⟨Set.univ, isOpen_univ, Set.mem_univ _, by rwa [Set.inter_univ]⟩,
    glue s p hs hp D hD⟩, semiX_le s p (by linarith) D⟩
