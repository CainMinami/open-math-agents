import OMAStatements.S_mo_179242_c2

open OMA.S_mo_179242_c2 MeasureTheory Filter
open scoped Topology

namespace PrimeSetDistance

variable {s : ℝ}

private lemma base_pos (hs : 1 < s) (p : RationalPrime) :
    0 < 1 - (p.val : ℝ) ^ (-s) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))

private lemma weight_pos (hs : 1 < s) (p : RationalPrime) : 0 < weight s p := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  exact neg_pos.mpr (Real.log_neg (base_pos hs p)
    (sub_lt_self _ (Real.rpow_pos_of_pos hp _)))

private lemma cast_weight (hs : 1 < s) (p : RationalPrime) :
    (weight s p : ℂ) = -Complex.log (1 - (p.val : ℂ) ^ (-(s : ℂ))) := by
  rw [weight, Complex.ofReal_neg, Complex.ofReal_log (base_pos hs p).le,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_natCast, Complex.ofReal_neg]

private lemma total (hs : 1 < s) :
    Summable (weight s) ∧
    ∑' p, weight s p = Real.log (riemannZeta (s : ℂ)).re := by
  have hc : 1 < (s : ℂ).re := hs
  constructor
  · apply Complex.summable_ofReal.mp
    simp_rw [cast_weight hs]
    exact (summable_riemannZetaSummand hc).of_norm.clog_one_sub.neg.subtype Nat.Prime
  · have he : Complex.exp ((∑' p, weight s p : ℝ) : ℂ) = riemannZeta (s : ℂ) := by
      rw [Complex.ofReal_tsum]
      simp_rw [cast_weight hs]
      exact riemannZeta_eulerProduct_exp_log hc
    rw [← he, ← Complex.ofReal_exp, Complex.ofReal_re, Real.log_exp]

private lemma ind_nonneg (hs : 1 < s) (A : Set RationalPrime) (p : RationalPrime) :
    0 ≤ A.indicator (weight s) p := by
  by_cases h : p ∈ A <;> simp [h, (weight_pos hs p).le]

private lemma measure_model (hs : 1 < s) (hw : Summable (weight s)) :
    ∃ μ : Measure RationalPrime, IsFiniteMeasure μ ∧
      (∀ p, μ {p} = ENNReal.ofReal (weight s p)) ∧
      ∀ P Q, d s P Q = μ.real (symmDiff P Q) := by
  let μ : Measure RationalPrime :=
    Measure.sum fun p => ENNReal.ofReal (weight s p) • Measure.dirac p
  have mass (A : Set RationalPrime) :
      μ A = ENNReal.ofReal (∑' p, A.indicator (weight s) p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (ind_nonneg hs A) (hw.indicator A)]
    unfold μ
    rw [Measure.sum_apply_of_countable]
    apply tsum_congr
    intro p
    by_cases h : p ∈ A <;> simp [Measure.smul_apply, Measure.dirac_apply, h]
  refine ⟨μ, ⟨?_⟩, fun p => Measure.sum_smul_dirac_singleton, ?_⟩
  · rw [mass]
    exact ENNReal.ofReal_lt_top
  · intro P Q
    rw [d, tsum_subtype, Measure.real, mass, ENNReal.toReal_ofReal
      (tsum_nonneg (ind_nonneg hs _))]

private lemma sequence_model (hs : 1 < s) (hw : Summable (weight s)) :
    ∃ F : Set RationalPrime → lp (fun _ : RationalPrime => ℝ) 1,
      Function.Injective F ∧ (∀ P p, F P p = P.indicator (weight s) p) ∧
      ∀ P Q, d s P Q = dist (F P) (F Q) := by
  have mem (P : Set RationalPrime) : Memℓp (P.indicator (weight s)) 1 := by
    apply memℓp_gen
    simpa using (hw.indicator P).norm
  let F : Set RationalPrime → lp (fun _ : RationalPrime => ℝ) 1 :=
    fun P => ⟨P.indicator (weight s), mem P⟩
  have coord (P : Set RationalPrime) (p : RationalPrime) :
      F P p = P.indicator (weight s) p := rfl
  refine ⟨F, ?_, coord, ?_⟩
  · intro P Q h
    ext p
    have he : F P p = F Q p := by rw [h]
    by_cases a : p ∈ P <;> by_cases b : p ∈ Q <;>
      simp [coord, a, b, (weight_pos hs p).ne', (weight_pos hs p).ne] at he ⊢
  · intro P Q
    rw [d, tsum_subtype, dist_eq_norm, lp.norm_eq_tsum_rpow (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one, lp.coeFn_sub, Pi.sub_apply, coord]
    apply tsum_congr
    intro p
    by_cases a : p ∈ P <;> by_cases b : p ∈ Q <;>
      simp [Set.indicator, Set.mem_symmDiff, a, b, Real.norm_eq_abs,
        abs_of_pos (weight_pos hs p)]

private lemma convergence (hs : 1 < s) (hw : Summable (weight s))
    (ι : Type) (l : Filter ι) (A : ι → Set RationalPrime) (P : Set RationalPrime) :
    Tendsto (fun i => d s (A i) P) l (𝓝 0) ↔
      ∀ p, ∀ᶠ i in l, p ∈ A i ↔ p ∈ P := by
  simp only [d, tsum_subtype]
  constructor
  · intro h p
    filter_upwards [h.eventually (gt_mem_nhds (weight_pos hs p))] with i hi
    by_contra hne
    have hm : p ∈ symmDiff (A i) P := Set.mem_symmDiff.mpr (by tauto)
    have hle := (hw.indicator (symmDiff (A i) P)).le_tsum p (fun j _ => ind_nonneg hs _ j)
    rw [Set.indicator_of_mem hm] at hle
    exact (not_lt_of_ge hle) hi
  · intro h
    have lim (p : RationalPrime) :
        Tendsto (fun i => (symmDiff (A i) P).indicator (weight s) p) l (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [h p] with i hi
      exact (Set.indicator_of_notMem (by rw [Set.mem_symmDiff]; tauto) _).symm
    simpa using tendsto_tsum_of_dominated_convergence
      (f := fun i => (symmDiff (A i) P).indicator (weight s))
      (g := fun _ => 0) hw lim (Eventually.of_forall fun i p => by
        by_cases hp : p ∈ symmDiff (A i) P <;>
          simp [hp, Real.norm_eq_abs, abs_of_pos (weight_pos hs p), (weight_pos hs p).le])

private lemma pullback {X Y : Type} [MetricSpace Y] (f : X → Y) :
    GivesMetric (fun x y => dist (f x) (f y)) ↔ Function.Injective f := by
  constructor
  · rintro ⟨m, hm⟩ x y h
    exact dist_eq_zero.mp ((hm x y).trans (dist_eq_zero.mpr h))
  · exact fun hf => ⟨MetricSpace.induced f hf inferInstance, fun _ _ => rfl⟩

end PrimeSetDistance

open PrimeSetDistance

theorem OMA.solution : type_of% @OMA.S_mo_179242_c2.main := by
  intro s hs
  obtain ⟨hw, hz⟩ := total hs
  obtain ⟨F, inj, coord, hdist⟩ := sequence_model hs hw
  have metric : GivesMetric (d s) := by
    have e : d s = fun P Q => dist (F P) (F Q) := funext fun P => funext (hdist P)
    rw [e]
    exact (pullback F).mpr inj
  have lift (X : Type) (f : X → Set RationalPrime) :
      GivesMetric (fun x y => d s (f x) (f y)) ↔ Function.Injective f := by
    obtain ⟨m, hm⟩ := metric
    simp_rw [← hm]
    exact pullback f
  refine ⟨hw, weight_pos hs, measure_model hs hw, ⟨F, inj, coord, hdist⟩,
    metric, ?_, convergence hs hw, ?_, lift, lift _ spl⟩
  · intro S T h hST
    have he : symmDiff S T = Set.univ := h.symmDiff_eq_sup.trans hST
    rw [d, he, tsum_subtype, Set.indicator_univ]
    exact hz
  · apply (convergence hs hw _ _ _ _).mpr
    intro q
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop q.val)] with p hp
    have hne : q ≠ p := fun h => (ne_of_lt hp) (congrArg Subtype.val h)
    simp [hne]
