import OMAStatements.S_mo_238894_c2

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_238894_c2
open scoped Topology

namespace PathAverage
variable {Ω : Type}
  {T : Ω → Ω} {g : Ω → ℝ}

-- Maximum of the first n partial sums, including the empty sum.
noncomputable def peak (T : Ω → Ω) (g : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (g x + peak T g n (T x))

lemma peak_nonneg (n : ℕ) (x : Ω) : 0 ≤ peak T g n x := by
  cases n with
  | zero => exact le_rfl
  | succ => exact le_max_left _ _

lemma increasing (x : Ω) : Monotone (fun n => peak T g n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact peak_nonneg _ _
  | succ n ih => exact max_le_max le_rfl (add_le_add le_rfl (ih (T x)))

lemma sum_le (n : ℕ) (x : Ω) : birkhoffSum T g n x ≤ peak T g n x := by
  induction n generalizing x with
  | zero => simp [peak]
  | succ n ih =>
    rw [birkhoffSum_succ', peak]
    exact le_max_of_le_right (add_le_add le_rfl (ih _))

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma bounded (h : Ergodic T μ) (hm : Measurable g) (hi : Integrable g μ)
    (hn : (∫ x, g x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, ∀ n, peak T g n x ≤ (k : ℝ) := by
  have pm (n : ℕ) : Measurable (peak T g n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_const.max (hm.add (ih.comp h.measurable))
  have pi' (n : ℕ) : Integrable (peak T g n) μ := by
    induction n with
    | zero => exact integrable_const _
    | succ n ih =>
      exact (integrable_const (0 : ℝ)).sup
        (hi.add (h.toMeasurePreserving.integrable_comp_of_integrable ih))
  let S := {x | ∃ k : ℕ, ∀ n, peak T g n x ≤ (k : ℝ)}
  have ms : MeasurableSet S := by
    simp only [S, Set.ofPred_exists, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      measurableSet_le (pm n) measurable_const
  have inv : T ⁻¹' S = S := by
    ext x
    change (∃ k : ℕ, ∀ n, peak T g n (T x) ≤ (k : ℝ)) ↔
      (∃ k : ℕ, ∀ n, peak T g n x ≤ (k : ℝ))
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := exists_nat_gt (g x + k)
      refine ⟨j, ?_⟩
      rintro (_ | n)
      · exact Nat.cast_nonneg _
      · rw [peak]
        exact max_le (Nat.cast_nonneg _) ((add_le_add le_rfl (hk n)).trans hj.le)
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := exists_nat_gt ((k : ℝ) - g x)
      refine ⟨j, fun n => ?_⟩
      have hkn := hk (n+1)
      rw [peak, max_le_iff] at hkn
      linarith [hkn.2]
  rcases h.toPreErgodic.ae_mem_or_ae_notMem ms inv with good | bad
  · exact good
  -- If the maxima diverged almost everywhere, the following differences
  -- would converge to g, yet each has nonnegative integral.
  let D := fun n x => peak T g (n+1) x - peak T g n (T x)
  have di (n : ℕ) := (pi' (n+1)).sub
    (h.toMeasurePreserving.integrable_comp_of_integrable (pi' n))
  have lim : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (F := D) (fun x => ‖g x‖)
      (fun n => (di n).aestronglyMeasurable) hi.norm
    · intro n
      apply Eventually.of_forall
      intro x
      simp only [D, peak, Real.norm_eq_abs]
      have hx : 0 ≤ peak T g n (T x) := peak_nonneg _ _
      rw [abs_le]
      constructor
      · linarith [le_abs_self (-(g x)), abs_neg (g x),
          le_max_right (0 : ℝ) (g x + peak T g n (T x))]
      · rw [sub_le_iff_le_add]
        exact max_le (add_nonneg (abs_nonneg _) hx) (add_le_add (le_abs_self _) le_rfl)
    · filter_upwards [bad] with x hx
      have hx' : ¬ ∃ k : ℕ, ∀ n, peak T g n x ≤ (k : ℝ) := hx
      push Not at hx'
      obtain ⟨m, hm'⟩ := hx' 0
      rw [Nat.cast_zero] at hm'
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn'
      have hp := hm'.trans_le (increasing (T := T) (g := g) x (hn'.trans (Nat.le_succ n)))
      change 0 < peak T g (n+1) x at hp
      rw [peak, lt_max_iff] at hp
      simp [D, peak, max_eq_right (hp.resolve_left (lt_irrefl _)).le]
  apply False.elim
  apply hn.not_ge
  apply ge_of_tendsto lim
  apply Eventually.of_forall
  intro n
  have eq : (∫ x, peak T g n (T x) ∂μ) = ∫ x, peak T g n x ∂μ := by
    rw [← integral_map h.measurable.aemeasurable (pm n).aestronglyMeasurable, h.map_eq]
  dsimp only [D]
  have ic : Integrable (fun x => peak T g n (T x)) μ :=
    h.toMeasurePreserving.integrable_comp_of_integrable (pi' n)
  rw [integral_sub (pi' (n+1)) ic,
    eq, sub_nonneg]
  exact integral_mono (pi' n) (pi' (n+1)) (fun x => increasing x (Nat.le_succ n))

lemma upper (h : Ergodic T μ) (hm : Measurable g) (hi : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ b : ℝ, (∫ y, g y ∂μ) < b →
      ∀ᶠ n : ℕ in atTop, birkhoffSum T g n x / (n : ℝ) < b := by
  have aux : ∀ᵐ x ∂μ, ∀ q : ℚ, (∫ y, g y ∂μ) < (q : ℝ) →
      ∃ k : ℕ, ∀ n, peak T (fun y => g y - (q : ℝ)) n x ≤ (k : ℝ) := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : (∫ y, g y ∂μ) < (q : ℝ)
    · have neg : (∫ y, g y - (q : ℝ) ∂μ) < 0 := by
        rw [integral_sub hi (integrable_const _)]
        simpa using sub_neg.mpr hq
      filter_upwards [bounded h (hm.sub measurable_const) (hi.sub (integrable_const _)) neg]
        with x hx using fun _ => hx
    · exact Eventually.of_forall fun _ h' => (hq h').elim
  filter_upwards [aux] with x hx
  intro b hb
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
  obtain ⟨k, hk⟩ := hx q hq
  have lim : Tendsto (fun n : ℕ => (k : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr hqb)), eventually_gt_atTop 0]
    with n hn hp
  have pos : (0 : ℝ) < n := by exact_mod_cast hp
  have hs := (sum_le (T := T) (g := fun y => g y - (q : ℝ)) n x).trans (hk n)
  simp only [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hs
  rw [div_lt_iff₀ pos] at hn ⊢
  unfold birkhoffSum
  linarith

lemma pointwise (h : Ergodic T μ) (hm : Measurable g) (hi : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum T g n x / (n : ℝ))
      atTop (𝓝 (∫ y, g y ∂μ)) := by
  filter_upwards [upper h hm hi, upper h hm.neg hi.neg] with x hu hl
  refine tendsto_order.mpr ⟨?_, hu⟩
  intro a ha
  have hneg : (∫ y, -g y ∂μ) < -a := by rw [integral_neg]; exact neg_lt_neg ha
  simpa [birkhoffSum, Finset.sum_neg_distrib, neg_div] using hl (-a) hneg

lemma shift_iter {E : Type} (x : ℕ → E) (n i : ℕ) :
    shift^[n] x i = x (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift, ih]
    congr 1
    omega

end PathAverage

open PathAverage

theorem OMA.solution : type_of% @OMA.S_mo_238894_c2.main := by
  intro E m P Q _ _ h hQ
  constructor
  · intro L f hf hi
    have hw : Measurable (window (E := E) L) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.val
    have conv := pointwise h (hf.comp hw) hi
    apply hQ.ae_le
    filter_upwards [conv] with x hx
    have hwit (t : ℕ) : window L (shift^[t] x) = fun i => x (i.val + t) :=
      funext fun i => shift_iter x t i.val
    simpa only [birkhoffSum, Function.comp_apply, hwit] using hx
  · intro ν _ p hp _ K _ hP _ _ hi
    let F := fun z : E × E => Real.log (p z.1 z.2)
    let pair := fun x : ℕ → E => (x 0, x 1)
    have mf : Measurable F := hp.log
    have mp : Measurable pair := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have law : P.map pair = (P.map (fun x => x 0)) ⊗ₘ K := by
      simpa [pair] using hP 0 Set.univ MeasurableSet.univ
    have mean : (∫ z, F z ∂((P.map (fun x => x 0)) ⊗ₘ K)) =
        ∫ x, (F ∘ pair) x ∂P := by
      rw [← law, integral_map mp.aemeasurable mf.aestronglyMeasurable]
      rfl
    have conv := pointwise h (mf.comp mp) hi
    apply hQ.ae_le
    filter_upwards [conv] with x hx
    change Tendsto _ _ (𝓝 (∫ z, F z ∂((P.map (fun x => x 0)) ⊗ₘ K)))
    rw [mean]
    simpa only [birkhoffSum, Function.comp_apply, F, pair, shift_iter, zero_add,
      Nat.add_comm 1] using hx
