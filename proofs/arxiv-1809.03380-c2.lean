import OMAStatements.S_arxiv_1809_03380_c2
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_1809_03380_c2
open scoped NNReal

namespace CovSteer

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}

lemma var_nonneg (s : Sys) (K : ℕ → ℝ) : ∀ k, 0 ≤ s.var K k
  | 0 => sq_nonneg _
  | k + 1 => by
    have := var_nonneg s K k
    simp only [Sys.var]
    positivity

/-- The error `x_k - mean_k` is a measurable function of the first `k + 1` noise variables. -/
lemma err_fun (s : Sys) (K v : ℕ → ℝ) : ∀ k, ∃ g : ((Finset.range (k + 1)) → ℝ) → ℝ, Measurable g ∧
    ∀ ω, s.state ξ K v k ω - s.mean v k = g (fun i => ξ i ω)
  | 0 => by
    refine ⟨fun x => s.sd₀ * x ⟨0, by simp⟩, by fun_prop, fun ω => ?_⟩
    simp [Sys.state, Sys.mean]
  | k + 1 => by
    obtain ⟨g, hg, h⟩ := err_fun s K v k
    refine ⟨fun x => (s.a k + s.b k * K k) * g (fun i => x ⟨i.1, by
      have := Finset.mem_range.1 i.2
      exact Finset.mem_range.2 (by omega)⟩) + s.d k * x ⟨k + 1, by simp⟩, by fun_prop, fun ω => ?_⟩
    have := h ω
    simp only [Sys.state, Sys.mean]
    rw [← this]
    ring

lemma err_law (hm : ∀ k, Measurable (ξ k)) (hi : iIndepFun ξ P)
    (hg : ∀ k, P.map (ξ k) = gaussianReal 0 1) (s : Sys) (K v : ℕ → ℝ) : ∀ k,
    HasLaw (fun ω => s.state ξ K v k ω - s.mean v k) (gaussianReal 0 (s.var K k).toNNReal) P
  | 0 => by
    have h : HasLaw (ξ 0) (gaussianReal 0 1) P := ⟨(hm 0).aemeasurable, hg 0⟩
    have h1 := gaussianReal_const_mul h s.sd₀
    convert h1 using 2
    · simp [Sys.state, Sys.mean]
    · simp
    · ext
      simp [Sys.var, sq_nonneg]
  | k + 1 => by
    have ih := err_law hm hi hg s K v k
    have h : HasLaw (ξ (k + 1)) (gaussianReal 0 1) P := ⟨(hm (k + 1)).aemeasurable, hg (k + 1)⟩
    have h1 := gaussianReal_const_mul ih (s.a k + s.b k * K k)
    have h2 := gaussianReal_const_mul h (s.d k)
    have hind : IndepFun (fun ω => (s.a k + s.b k * K k) * (s.state ξ K v k ω - s.mean v k))
        (fun ω => s.d k * ξ (k + 1) ω) P := by
      obtain ⟨g, hg', hgω⟩ := err_fun (ξ := ξ) s K v k
      have h3 := hi.indepFun_finset (Finset.range (k + 1)) {k + 1} (by simp) hm
      have h4 := h3.comp (φ := fun x => (s.a k + s.b k * K k) * g x)
        (ψ := fun x : ((({k + 1} : Finset ℕ)) → ℝ) => s.d k * x ⟨k + 1, by simp⟩)
        (by fun_prop) (by fun_prop)
      convert h4 using 2 with ω
      · simp [hgω]
      · rfl
    have h5 := gaussianReal_add_gaussianReal_of_indepFun hind h1.map_eq h2.map_eq
    have e : (fun ω => s.state ξ K v (k + 1) ω - s.mean v (k + 1))
        = (fun ω => (s.a k + s.b k * K k) * (s.state ξ K v k ω - s.mean v k))
          + fun ω => s.d k * ξ (k + 1) ω := by
      ext ω
      simp only [Sys.state, Sys.mean, Pi.add_apply]
      ring
    refine ⟨?_, ?_⟩
    · rw [e]; exact h1.aemeasurable.add h2.aemeasurable
    · rw [e, h5]
      congr 1
      · simp
      · ext
        have := var_nonneg s K k
        have h6 : 0 ≤ (s.a k + s.b k * K k) ^ 2 * s.var K k + s.d k ^ 2 := by positivity
        simp [Sys.var, this, h6]

lemma state_law (hm : ∀ k, Measurable (ξ k)) (hi : iIndepFun ξ P)
    (hg : ∀ k, P.map (ξ k) = gaussianReal 0 1) (s : Sys) (K v : ℕ → ℝ) (k : ℕ) :
    HasLaw (s.state ξ K v k) (gaussianReal (s.mean v k) (s.var K k).toNNReal) P := by
  have := gaussianReal_add_const (err_law hm hi hg s K v k) (s.mean v k)
  simpa using this

/-- A Gaussian written through the standard one. -/
lemma gauss_apply (m V : ℝ) (hV : 0 ≤ V) {S : Set ℝ} (hS : MeasurableSet S) :
    gaussianReal m V.toNNReal S = gaussianReal 0 1 {z | m + √V * z ∈ S} := by
  have h : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨aemeasurable_id, by simp⟩
  have h1 := gaussianReal_const_add (gaussianReal_const_mul h √V) m
  have e : gaussianReal (√V * 0 + m) (.mk (√V ^ 2) (sq_nonneg _) * 1) = gaussianReal m V.toNNReal := by
    congr 1
    · simp
    · ext
      simp [hV]
  rw [← e, ← h1.map_eq, Measure.map_apply_of_aemeasurable h1.aemeasurable hS]
  rfl

lemma prob_eq (hm : ∀ k, Measurable (ξ k)) (hi : iIndepFun ξ P)
    (hg : ∀ k, P.map (ξ k) = gaussianReal 0 1) (s : Sys) (K v : ℕ → ℝ) (k : ℕ) {S : Set ℝ}
    (hS : MeasurableSet S) : P.real {ω | s.state ξ K v k ω ∈ S}
      = (gaussianReal 0 1).real {z | s.mean v k + √(s.var K k) * z ∈ S} := by
  have h := state_law hm hi hg s K v k
  rw [measureReal_def, measureReal_def, ← gauss_apply _ _ (var_nonneg s K k) hS, ← h.map_eq,
    Measure.map_apply_of_aemeasurable h.aemeasurable hS]
  rfl

/-- Less variance, more mass in an interval around the mean. -/
lemma mono_set {S : Set ℝ} (hS : S.OrdConnected) {m a b : ℝ} (hm : m ∈ S) (ha : 0 ≤ a) (hab : a ≤ b) :
    {z : ℝ | m + b * z ∈ S} ⊆ {z | m + a * z ∈ S} := by
  intro z hz
  rcases le_total 0 z with h | h
  · refine hS.out hm hz ⟨by nlinarith, by nlinarith⟩
  · refine hS.out hz hm ⟨by nlinarith, by nlinarith⟩

lemma corridor (m r σ : ℝ) (hσ : 0 < σ) :
    {z : ℝ | |m + σ * z - m| ≤ r} = Set.Icc (-(r / σ)) (r / σ) := by
  ext z
  rw [Set.mem_setOf_eq, add_sub_cancel_left, abs_mul, abs_of_pos hσ, mul_comm, ← le_div_iff₀ hσ, abs_le]
  rfl

lemma gauss_pos {x y : ℝ} (h : x < y) : 0 < gaussianReal 0 1 (Set.Ioo x y) := by
  rw [pos_iff_ne_zero]
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  simp at this
  linarith

lemma gauss_strict {x y : ℝ} (h : x < y) (h0 : 0 < x) :
    (gaussianReal 0 1).real (Set.Icc (-x) x) < (gaussianReal 0 1).real (Set.Icc (-y) y) := by
  have h1 : Disjoint (Set.Icc (-x) x) (Set.Ioo x y) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact absurd hz.2 (not_le.2 hz'.1)
  have h2 : Set.Icc (-x) x ∪ Set.Ioo x y ⊆ Set.Icc (-y) y := by
    rintro z (hz | hz)
    · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · exact ⟨by linarith [hz.1], hz.2.le⟩
  have h3 := measureReal_mono (μ := gaussianReal 0 1) h2
  rw [measureReal_union h1 measurableSet_Ioo] at h3
  have h4 : 0 < (gaussianReal 0 1).real (Set.Ioo x y) :=
    ENNReal.toReal_pos (gauss_pos h).ne' (measure_ne_top _ _)
  linarith

end CovSteer

open CovSteer in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380_c2.main := by
  intro Ω _ P _ ξ hm hi hg s hb
  have hdb : ∀ k, s.var (fun k => -s.a k / s.b k) (k + 1) = s.d k ^ 2 := by
    intro k
    have := hb k
    have e : s.a k + s.b k * (-s.a k / s.b k) = 0 := by field_simp; ring
    simp [Sys.var, e]
  have hle : ∀ K k, s.d k ^ 2 ≤ s.var K (k + 1) := by
    intro K k
    have := var_nonneg s K k
    simp only [Sys.var]
    have : 0 ≤ (s.a k + s.b k * K k) ^ 2 * s.var K k := by positivity
    linarith
  refine ⟨fun K v k => (state_law hm hi hg s K v k).map_eq, fun K k => ⟨hdb k, hle K k⟩, ?_, ?_⟩
  · intro S p N K v hS hF k h1 hN
    refine (hF k h1 hN).trans ?_
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hmS := (hS (k + 1)).1.measurableSet
    rw [prob_eq hm hi hg s _ _ _ hmS, prob_eq hm hi hg s _ _ _ hmS]
    refine measureReal_mono (mono_set (hS (k + 1)).1 (hS (k + 1)).2 (Real.sqrt_nonneg _) ?_)
    exact Real.sqrt_le_sqrt ((hdb k).trans_le (hle K k))
  · intro v r j N hr hN ha hd hd'
    have hmS : MeasurableSet {x : ℝ | |x - s.mean v (j + 2)| ≤ r} :=
      measurableSet_le (by fun_prop) measurable_const
    have hv1 : 0 < s.var (fun k => -s.a k / s.b k) (j + 2) := by rw [hdb]; positivity
    have hv2 : s.var (fun k => -s.a k / s.b k) (j + 2) < s.var 0 (j + 2) := by
      rw [hdb]
      have h1 : 0 < s.var 0 (j + 1) := lt_of_lt_of_le (by positivity) (hle 0 j)
      have h2 : 0 < s.a (j + 1) ^ 2 * s.var 0 (j + 1) := by positivity
      change _ < (s.a (j + 1) + s.b (j + 1) * 0) ^ 2 * s.var 0 (j + 1) + s.d (j + 1) ^ 2
      simp only [mul_zero, add_zero]
      linarith
    have e : ∀ K, 0 < s.var K (j + 2) →
        P.real {ω | |s.state ξ K v (j + 2) ω - s.mean v (j + 2)| ≤ r}
          = (gaussianReal 0 1).real (Set.Icc (-(r / √(s.var K (j + 2)))) (r / √(s.var K (j + 2)))) := by
      intro K hK
      have := prob_eq hm hi hg s K v (j + 2) hmS
      rw [← corridor (s.mean v (j + 2)) r _ (Real.sqrt_pos.2 hK)]
      exact this
    have s1 := Real.sqrt_pos.2 hv1
    have s2 := Real.sqrt_lt_sqrt hv1.le hv2
    have hlt := gauss_strict (div_lt_div_of_pos_left hr s1 s2) (div_pos hr (s1.trans s2))
    have hlt1 := gauss_strict (lt_add_one (r / √(s.var (fun k => -s.a k / s.b k) (j + 2)))) (div_pos hr s1)
    rw [← e _ hv1, ← e _ (hv1.trans hv2)] at hlt
    rw [← e _ hv1] at hlt1
    have hle1 : (gaussianReal 0 1).real (Set.Icc
      (-(r / √(s.var (fun k => -s.a k / s.b k) (j + 2)) + 1))
      (r / √(s.var (fun k => -s.a k / s.b k) (j + 2)) + 1)) ≤ 1 := measureReal_le_one
    have h0 : 0 ≤ P.real {ω | |s.state ξ 0 v (j + 2) ω - s.mean v (j + 2)| ≤ r} := measureReal_nonneg
    refine ⟨1 - P.real {ω | |s.state ξ (fun k => -s.a k / s.b k) v (j + 2) ω - s.mean v (j + 2)| ≤ r},
      by linarith, by linarith, fun k _ _ => ?_, fun hF => ?_⟩
    · by_cases hk : k = j + 2
      · subst hk
        simp
      · simp [hk]
    · have := hF (j + 2) (by omega) hN
      simp only [Set.mem_setOf_eq, forall_const, true_implies] at this
      linarith
