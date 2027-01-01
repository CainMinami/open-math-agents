import OMAStatements.S_mo_326864_c2

/-!
# Proof for mo-326864-c2

Write `Φ(c, k) = (c + k^(1/θ))^θ`, so that `A g = Φ(ξ, K g)`.

Part 1 (`L¹`).
1. For either sign of `θ`, `Φ` is increasing in `k` (two increasing or two decreasing powers), and
   it is continuous in `k` where the power is defined. Since `K` is positive, `A` is increasing
   (`phi_mono`, `phi_cont`).
2. Monotone iteration (`fixed_between`): let `0 ≤ u ≤ U` in `L¹` with `u ≤ A u` and `A U ≤ U`, and
   `K u > 0` a.e. if `θ < 0`. Then `u ≤ A u ≤ A² u ≤ ... ≤ U`. A bounded increasing sequence in `L¹`
   converges in norm (`int_mono_cauchy`), say to `g`, and `K Aⁿu → K g` in norm. By monotonicity
   `g ≤ A g`. Along a subsequence `K Aⁿu → K g` a.e., so `A g ≤ g` by continuity of `Φ`.
3. Scaling (`scale`): if `g` is a fixed point for `ξ₀` and `s > 0`, then `s^θ g` is a fixed point for
   `s ξ₀`, because `Φ(s c, s^θ k) = s^θ Φ(c, k)`.
4. Transfer (`transfer`): if `s ξ₀ ≤ ξ ≤ t ξ₀` with `0 < s ≤ t` and `g` is a fixed point for `ξ₀`,
   then `s^θ g` and `t^θ g` are, in the order given by the sign of `θ`, a pair `u ≤ U` as in step 2
   for `ξ`. This gives (a) and both directions of (b): a function with values in a compact subset of
   `(0, ∞)` is bounded above and below by positive multiples of any positive constant.
5. Spectral condition (`spectral`), `θ > 0`: for `e > 1` there is a `D` with
   `(a + b)^θ ≤ D a^θ + e b^θ` for all `a, b ≥ 0` (`pow_add_le`). If `r(K) < 1`, choose `e > 1` with
   `e r(K) < 1`. The series `U = ∑ (e K)ⁿ (D M^θ)`, `M` an upper bound of `ξ`, converges in `L¹`, and
   `U = D M^θ + e K U ≥ A U`. Apply step 2 with `u = 0`.

Part 2 (`C¹`). Let `φ(x) = 2x - x²`, which maps `[0,1]` to itself with `φ(0) = 0`, `φ'(0) = 2`. Take
`K g = (g ∘ φ) / 4`, `θ = 2`, `ξ(x) = 1 + x`. In `C¹([0,1])` one has `‖K‖ ≤ 1/2`, so `r(K) ≤ 1/2`. For
a constant `C` the constant function `(2C)²` is a fixed point. If `g` is a `C¹` fixed point for `ξ`,
then `h = √g` satisfies `h(x) = 1 + x + h(φ(x))/2` and is differentiable at `0`, as `g > 0`. Taking
the derivative at `0` gives `h'(0) = 1 + h'(0)`, a contradiction.

Prior work. Step 2 is a case of a classical theorem of M. A. Krasnosel'skii on monotone operators on an
order interval of a regular cone; it is proved here directly.
For special `K` the criterion "a fixed point exists if and only if `r(K)^(1/θ) < 1`" was known. For
constant `ξ` it is due to J. Borovička and J. Stachurski (https://arxiv.org/abs/1710.06526). For the
operator of the source with a function `ξ` it is due to F. O'Neil (https://arxiv.org/abs/2005.07067),
in `L^p`, `p ≥ 1`, with `K` an integral operator with a continuous, eventually positive transition
density: Theorem 3.2.2 for compact `X`, which includes `L¹(X)`, and Theorem 3.4.1 for possibly
unbounded `X` and `K` bounded and eventually compact. In the space of continuous functions on a
compact space, with `K` irreducible and eventually compact, it is due to J. Stachurski, O. Wilms and
J. Zhang (https://arxiv.org/abs/2212.00275, Theorem 3.1). New here are general positive `K` on `L¹`,
the transfer from constants without any spectral condition, and the `C¹` example. The proof below
does not use the results of these papers.

Statement and proof: @mjkang-estrella with Claude Opus 5.6.
-/

open MeasureTheory Filter Set Topology

namespace OMA_mo_326864_c2_aux
open OMA.S_mo_326864_c2

lemma phi_mono {θ c a b : ℝ} (hθ : θ ≠ 0) (hc : 0 < c) (ha : 0 ≤ a) (ha' : θ < 0 → a ≠ 0)
    (hab : a ≤ b) : (c + a ^ (1 / θ)) ^ θ ≤ (c + b ^ (1 / θ)) ^ θ := by
  rcases lt_or_gt_of_ne hθ with h | h
  · have ha0 : 0 < a := lt_of_le_of_ne ha (Ne.symm (ha' h))
    have h1 : b ^ (1 / θ) ≤ a ^ (1 / θ) :=
      Real.rpow_le_rpow_of_nonpos ha0 hab (one_div_neg.2 h).le
    have h2 : 0 < b ^ (1 / θ) := Real.rpow_pos_of_pos (ha0.trans_le hab) _
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) h.le
  · have h1 : a ^ (1 / θ) ≤ b ^ (1 / θ) := Real.rpow_le_rpow ha hab (one_div_pos.2 h).le
    have h2 : 0 ≤ a ^ (1 / θ) := Real.rpow_nonneg ha _
    exact Real.rpow_le_rpow (by linarith) (by linarith) h.le

lemma phi_pos {θ c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) : 0 < (c + a ^ (1 / θ)) ^ θ :=
  Real.rpow_pos_of_pos (by have := Real.rpow_nonneg ha (1 / θ); linarith) _

lemma phi_cont {θ c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (ha' : θ < 0 → a ≠ 0) :
    ContinuousAt (fun a : ℝ => (c + a ^ (1 / θ)) ^ θ) a := by
  have h1 : ContinuousAt (fun a : ℝ => a ^ (1 / θ)) a := by
    refine Real.continuousAt_rpow_const _ _ ?_
    by_cases h : θ < 0
    · exact Or.inl (ha' h)
    · exact Or.inr (one_div_nonneg.2 (not_lt.1 h))
  have h2 : 0 < c + a ^ (1 / θ) := by have := Real.rpow_nonneg ha (1 / θ); linarith
  exact (continuousAt_const.add h1).rpow_const (Or.inl h2.ne')

section L1

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma int_mono_cauchy (s : ℕ → Lp ℝ 1 μ) (U : Lp ℝ 1 μ) (hm : Monotone s) (hU : ∀ n, s n ≤ U) :
    ∃ g, Tendsto s atTop (𝓝 g) := by
  have hi : ∀ f : Lp ℝ 1 μ, Integrable f μ := fun f => L1.integrable_coeFn f
  let a : ℕ → ℝ := fun n => ∫ x, s n x ∂μ
  have hmono : ∀ f g : Lp ℝ 1 μ, f ≤ g → ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := fun f g h =>
    integral_mono_ae (hi f) (hi g) ((Lp.coeFn_le f g).2 h)
  have ha : Monotone a := fun m n h => hmono _ _ (hm h)
  have hb : BddAbove (range a) := ⟨∫ x, U x ∂μ, by rintro _ ⟨n, rfl⟩; exact hmono _ _ (hU n)⟩
  have hc : CauchySeq a := (tendsto_atTop_ciSup ha hb).cauchySeq
  have hd1 : ∀ f g : Lp ℝ 1 μ, f ≤ g → dist f g = dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) := by
    intro f g h
    have h' := (Lp.coeFn_le f g).2 h
    rw [L1.dist_eq_integral_dist, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (hmono _ _ h)), ← integral_sub (hi g) (hi f)]
    refine integral_congr_ae ?_
    filter_upwards [h'] with x hx
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx)]
  have hd : ∀ m n, dist (s m) (s n) = dist (a m) (a n) := by
    intro m n
    rcases le_total m n with h | h
    · exact hd1 _ _ (hm h)
    · rw [dist_comm, dist_comm (a m)]; exact hd1 _ _ (hm h)
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff'] at hc ⊢
  simpa only [hd] using hc

lemma fixed_between (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f, 0 ≤ f → 0 ≤ K f)
    {θ : ℝ} (hθ : θ ≠ 0) (ξ : X → ℝ) (hξm : Measurable ξ) (hξ : ∀ x, 0 < ξ x)
    (u U : Lp ℝ 1 μ) (hu : 0 ≤ u) (huU : u ≤ U) (hKu : θ < 0 → ∀ᵐ x ∂μ, K u x ≠ 0)
    (hsub : ∀ᵐ x ∂μ, u x ≤ (ξ x + K u x ^ (1 / θ)) ^ θ)
    (hsup : ∀ᵐ x ∂μ, (ξ x + K U x ^ (1 / θ)) ^ θ ≤ U x) :
    ∃ g : Lp ℝ 1 μ, ∀ᵐ x ∂μ, 0 ≤ K g x ∧ (θ < 0 → K g x ≠ 0) ∧
      g x = (ξ x + K g x ^ (1 / θ)) ^ θ := by
  have hKm : ∀ f g : Lp ℝ 1 μ, f ≤ g → K f ≤ K g := by
    intro f g h
    have := hK (g - f) (sub_nonneg.2 h)
    rwa [map_sub, sub_nonneg] at this
  have hKu0 : 0 ≤ K u := hK u hu
  -- facts about `K g` for `g ≥ u`
  have hdom : ∀ g : Lp ℝ 1 μ, u ≤ g → ∀ᵐ x ∂μ, 0 ≤ K g x ∧ (θ < 0 → K g x ≠ 0) := by
    intro g hg
    have h1 := (Lp.coeFn_le _ _).2 (hKm _ _ hg)
    have h0 := (Lp.coeFn_nonneg _).2 hKu0
    by_cases hneg : θ < 0
    · filter_upwards [h1, h0, hKu hneg] with x h1 h0 h2
      have h0' : 0 ≤ K u x := h0
      have h3 : 0 < K u x := lt_of_le_of_ne h0' (Ne.symm h2)
      exact ⟨h0'.trans h1, fun _ => (h3.trans_le h1).ne'⟩
    · filter_upwards [h1, h0] with x h1 h0
      have h0' : 0 ≤ K u x := h0
      exact ⟨h0'.trans h1, fun h => absurd h hneg⟩
  -- pointwise monotonicity of `A`
  have hAm : ∀ f g : Lp ℝ 1 μ, u ≤ f → f ≤ g →
      ∀ᵐ x ∂μ, (ξ x + K f x ^ (1 / θ)) ^ θ ≤ (ξ x + K g x ^ (1 / θ)) ^ θ := by
    intro f g huf hfg
    filter_upwards [hdom f huf, (Lp.coeFn_le _ _).2 (hKm _ _ hfg)] with x h1 h2
    exact phi_mono hθ (hξ x) h1.1 h1.2 h2
  -- `A` as an operation on `L¹`
  have hop : ∀ g : Lp ℝ 1 μ, ∃ g' : Lp ℝ 1 μ, u ≤ g → g ≤ U →
      ∀ᵐ x ∂μ, g' x = (ξ x + K g x ^ (1 / θ)) ^ θ := by
    intro g
    by_cases h : u ≤ g ∧ g ≤ U
    · obtain ⟨h1, h2⟩ := h
      have hmeas : AEStronglyMeasurable (fun x => (ξ x + K g x ^ (1 / θ)) ^ θ) μ := by
        have : AEMeasurable (fun x => K g x) μ := (Lp.aestronglyMeasurable (K g)).aemeasurable
        exact ((hξm.aemeasurable.add (this.pow_const _)).pow_const _).aestronglyMeasurable
      have hint : Integrable (fun x => (ξ x + K g x ^ (1 / θ)) ^ θ) μ := by
        refine (L1.integrable_coeFn U).mono' hmeas ?_
        filter_upwards [hdom g h1, hAm g U h1 h2, hsup] with x h3 h4 h5
        rw [Real.norm_of_nonneg (phi_pos (hξ x) h3.1).le]
        exact h4.trans h5
      exact ⟨hint.toL1 _, fun _ _ => hint.coeFn_toL1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose op hop using hop
  have hopm : ∀ f g, u ≤ f → f ≤ g → g ≤ U → op f ≤ op g := by
    intro f g h1 h2 h3
    rw [← Lp.coeFn_le]
    filter_upwards [hop f h1 (h2.trans h3), hop g (h1.trans h2) h3, hAm f g h1 h2] with x a b c
    rw [a, b]; exact c
  have hopU : op U ≤ U := by
    rw [← Lp.coeFn_le]
    filter_upwards [hop U huU le_rfl, hsup] with x a b
    rw [a]; exact b
  have hopu : u ≤ op u := by
    rw [← Lp.coeFn_le]
    filter_upwards [hop u le_rfl huU, hsub] with x a b
    rw [a]; exact b
  let s : ℕ → Lp ℝ 1 μ := fun n => op^[n] u
  have hs : ∀ n, s (n + 1) = op (s n) := fun n => Function.iterate_succ_apply' op n u
  have hinv : ∀ n, u ≤ s n ∧ s n ≤ U ∧ s n ≤ op (s n) := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, huU, hopu⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have h4 : op (s n) ≤ U := (hopm _ _ h1 h2 le_rfl).trans hopU
      rw [hs]
      exact ⟨h1.trans h3, h4, hopm _ _ h1 h3 h4⟩
  have hmono : Monotone s := monotone_nat_of_le_succ fun n => by rw [hs]; exact (hinv n).2.2
  obtain ⟨g, hg⟩ := int_mono_cauchy s U hmono fun n => (hinv n).2.1
  have hsg : ∀ n, s n ≤ g := fun n => hmono.ge_of_tendsto hg n
  have hug : u ≤ g := hsg 0
  have hgU : g ≤ U := le_of_tendsto' hg fun n => (hinv n).2.1
  have hKg : Tendsto (fun n => K (s n)) atTop (𝓝 (K g)) := (K.continuous.tendsto g).comp hg
  have h1 : g ≤ op g := by
    refine le_of_tendsto' hg fun n => (hinv n).2.2.trans ?_
    exact hopm _ _ (hinv n).1 (hsg n) hgU
  have h2 : op g ≤ g := by
    obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hKg).exists_seq_tendsto_ae
    rw [← Lp.coeFn_le]
    have hall : ∀ᵐ x ∂μ, ∀ n, (ξ x + K (s n) x ^ (1 / θ)) ^ θ ≤ g x := by
      rw [ae_all_iff]
      intro n
      filter_upwards [hop (s n) (hinv n).1 (hinv n).2.1, (Lp.coeFn_le _ _).2 (hsg (n + 1))]
        with x a b
      rw [← a, ← hs]; exact b
    filter_upwards [hop g hug hgU, hns, hall, hdom g hug] with x a b c d
    rw [a]
    exact le_of_tendsto' ((phi_cont (hξ x) d.1 d.2).tendsto.comp b) fun n => c (ns n)
  have h3 : op g = g := le_antisymm h2 h1
  refine ⟨g, ?_⟩
  filter_upwards [hop g hug hgU, hdom g hug] with x a b
  rw [h3] at a
  exact ⟨b.1, b.2, a⟩


lemma scale {θ s k c : ℝ} (hθ : θ ≠ 0) (hs : 0 < s) (hk : 0 ≤ k) (hc : 0 < c) :
    (s * c + (s ^ θ * k) ^ (1 / θ)) ^ θ = s ^ θ * (c + k ^ (1 / θ)) ^ θ := by
  rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hk, ← Real.rpow_mul hs.le, mul_one_div_cancel hθ,
    Real.rpow_one, ← mul_add, Real.mul_rpow hs.le]
  have := Real.rpow_nonneg hk (1 / θ); linarith

lemma transfer (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f, 0 ≤ f → 0 ≤ K f)
    {θ : ℝ} (hθ : θ ≠ 0) (ξ₀ ξ : X → ℝ) (hξm : Measurable ξ) (hξ₀ : ∀ x, 0 < ξ₀ x)
    (hξ : ∀ x, 0 < ξ x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsξ : ∀ x, s * ξ₀ x ≤ ξ x) (htξ : ∀ x, ξ x ≤ t * ξ₀ x) (hst : s ≤ t)
    (h : ∃ g : Lp ℝ 1 μ, ∀ᵐ x ∂μ, 0 ≤ K g x ∧ (θ < 0 → K g x ≠ 0) ∧
      g x = (ξ₀ x + K g x ^ (1 / θ)) ^ θ) :
    ∃ g : Lp ℝ 1 μ, ∀ᵐ x ∂μ, 0 ≤ K g x ∧ (θ < 0 → K g x ≠ 0) ∧
      g x = (ξ x + K g x ^ (1 / θ)) ^ θ := by
  obtain ⟨g, hg⟩ := h
  have hg0 : 0 ≤ g := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hg] with x hx
    rw [hx.2.2]; exact (phi_pos (hξ₀ x) hx.1).le
  have hco : ∀ r : ℝ, ∀ᵐ x ∂μ, (r ^ θ • g : Lp ℝ 1 μ) x = r ^ θ * g x ∧
      K (r ^ θ • g) x = r ^ θ * K g x := by
    intro r
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (r ^ θ) g, Lp.coeFn_smul (r ^ θ) (K g)] with x a b
    exact ⟨a, b⟩
  have hle : ∀ a b : ℝ, a ≤ b → a • g ≤ b • g := fun a b hab =>
    by rw [← Lp.coeFn_le]
       filter_upwards [Lp.coeFn_smul a g, Lp.coeFn_smul b g, (Lp.coeFn_nonneg g).2 hg0] with x p q r
       rw [p, q]; exact mul_le_mul_of_nonneg_right hab r
  have hnn : ∀ r : ℝ, 0 < r → 0 ≤ (r ^ θ • g : Lp ℝ 1 μ) := by
    intro r hr
    have := hle 0 (r ^ θ) (Real.rpow_nonneg hr.le _)
    rwa [zero_smul] at this
  have hne : ∀ r : ℝ, 0 < r → θ < 0 → ∀ᵐ x ∂μ, K (r ^ θ • g) x ≠ 0 := by
    intro r hr h
    filter_upwards [hco r, hg] with x a b
    rw [a.2]; exact mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' (b.2.1 h)
  -- comparison of the two outer sums
  have hval : ∀ r : ℝ, 0 < r → ∀ᵐ x ∂μ,
      (r ^ θ • g : Lp ℝ 1 μ) x = (r * ξ₀ x + K (r ^ θ • g) x ^ (1 / θ)) ^ θ ∧
      0 ≤ K (r ^ θ • g) x := by
    intro r hr
    filter_upwards [hco r, hg] with x a b
    rw [a.1, a.2, scale hθ hr b.1 (hξ₀ x), ← b.2.2]
    exact ⟨rfl, mul_nonneg (Real.rpow_nonneg hr.le _) b.1⟩
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · refine fixed_between K hK hθ ξ hξm hξ (t ^ θ • g) (s ^ θ • g) (hnn t ht)
      (hle _ _ (Real.rpow_le_rpow_of_nonpos hs hst hneg.le)) (hne t ht) ?_ ?_
    · filter_upwards [hval t ht] with x a
      have h0 := Real.rpow_nonneg a.2 (1 / θ)
      refine a.1.le.trans (Real.rpow_le_rpow_of_nonpos ?_ ?_ hneg.le)
      · have := hξ x; linarith
      · have := htξ x; linarith
    · filter_upwards [hval s hs] with x a
      have h0 := Real.rpow_nonneg a.2 (1 / θ)
      refine (Real.rpow_le_rpow_of_nonpos ?_ ?_ hneg.le).trans a.1.ge
      · have := mul_pos hs (hξ₀ x); linarith
      · have := hsξ x; linarith
  · refine fixed_between K hK hθ ξ hξm hξ (s ^ θ • g) (t ^ θ • g) (hnn s hs)
      (hle _ _ (Real.rpow_le_rpow hs.le hst hpos.le)) (hne s hs) ?_ ?_
    · filter_upwards [hval s hs] with x a
      have h0 := Real.rpow_nonneg a.2 (1 / θ)
      refine a.1.le.trans (Real.rpow_le_rpow ?_ ?_ hpos.le)
      · have := mul_pos hs (hξ₀ x); linarith
      · have := hsξ x; linarith
    · filter_upwards [hval t ht] with x a
      have h0 := Real.rpow_nonneg a.2 (1 / θ)
      refine (Real.rpow_le_rpow ?_ ?_ hpos.le).trans a.1.ge
      · have := hξ x; linarith
      · have := htξ x; linarith

lemma pow_add_le {θ e : ℝ} (hθ : 0 < θ) (he : 1 < e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ θ ≤ D * a ^ θ + e * b ^ θ := by
  obtain ⟨d, hd, hde⟩ : ∃ d : ℝ, 0 < d ∧ (1 + d) ^ θ = e := by
    refine ⟨e ^ (1 / θ) - 1, sub_pos.2 (Real.one_lt_rpow he (one_div_pos.2 hθ)), ?_⟩
    rw [add_sub_cancel, ← Real.rpow_mul (by linarith), one_div_mul_cancel hθ.ne', Real.rpow_one]
  refine ⟨(1 + 1 / d) ^ θ, by positivity, fun a b ha hb => ?_⟩
  have ha' := Real.rpow_nonneg ha θ
  have hb' := Real.rpow_nonneg hb θ
  have hD : 0 ≤ (1 + 1 / d) ^ θ := by positivity
  rcases le_total a (d * b) with h | h
  · calc (a + b) ^ θ ≤ ((1 + d) * b) ^ θ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
      _ = e * b ^ θ := by rw [Real.mul_rpow (by linarith) hb, hde]
      _ ≤ _ := by have := mul_nonneg hD ha'; linarith
  · have h2 : b ≤ 1 / d * a := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd]; linarith
    calc (a + b) ^ θ ≤ ((1 + 1 / d) * a) ^ θ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
      _ = (1 + 1 / d) ^ θ * a ^ θ := by rw [Real.mul_rpow (by positivity) ha]
      _ ≤ _ := by have := mul_nonneg (by linarith : 0 ≤ e) hb'; linarith

lemma root_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E) (n : ℕ)
    (hn : 1 ≤ n) : ‖K ^ n‖ ^ (1 / (n : ℝ)) ≤ ‖K‖ := by
  have h1 : ‖K ^ n‖ ≤ ‖K‖ ^ n := norm_pow_le' K hn
  calc ‖K ^ n‖ ^ (1 / (n : ℝ)) ≤ (‖K‖ ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
    _ = ‖K‖ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)

lemma pow_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E) {q : ℝ}
    (h : specRadius K < q) : ∀ᶠ n : ℕ in atTop, ‖K ^ n‖ ≤ q ^ n := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖K ^ n‖ ^ (1 / (n : ℝ))) :=
    ⟨‖K‖, by
      rw [eventually_map]
      filter_upwards [eventually_ge_atTop 1] with n hn using root_bdd K n hn⟩
  filter_upwards [eventually_lt_of_limsup_lt h hb, eventually_ge_atTop 1] with n h1 h2
  have h3 : ((‖K ^ n‖ ^ (1 / (n : ℝ))) ^ n) ≤ q ^ n :=
    pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h1.le n
  rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)] at h3

lemma smul_nn {e : ℝ} (he : 0 ≤ e) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) : 0 ≤ e • f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_smul e f, (Lp.coeFn_nonneg f).2 hf] with x a b
  rw [a]; exact mul_nonneg he b

lemma exists_super [IsFiniteMeasure μ] (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : ∀ f, 0 ≤ f → 0 ≤ K f) (hr : specRadius K < 1) :
    ∃ e : ℝ, 1 < e ∧ ∀ c : Lp ℝ 1 μ, 0 ≤ c → ∃ U : Lp ℝ 1 μ, 0 ≤ U ∧ U = c + e • K U := by
  obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt hr one_pos)
  have hq0 : 0 < q := (le_max_right _ _).trans_lt hq1
  obtain ⟨e, he1, he2⟩ := exists_between (one_lt_one_div hq0 hq2)
  have he0 : 0 < e := by linarith
  have heq : e * q < 1 := by rwa [lt_div_iff₀ hq0] at he2
  refine ⟨e, he1, fun c hc => ?_⟩
  let T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ := e • K
  have hT : ∀ᶠ n : ℕ in atTop, ‖(T ^ n) c‖ ≤ (e * q) ^ n * ‖c‖ := by
    filter_upwards [pow_bound K ((le_max_left _ _).trans_lt hq1)] with n hn
    refine ((T ^ n).le_opNorm c).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [show T ^ n = e ^ n • K ^ n from smul_pow e K n, norm_smul, mul_pow,
      Real.norm_of_nonneg (pow_nonneg he0.le _)]
    exact mul_le_mul_of_nonneg_left hn (pow_nonneg he0.le _)
  have hsum : Summable fun n : ℕ => (T ^ n) c := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (by positivity) heq).mul_right ‖c‖) hT
  have hpos : ∀ n : ℕ, 0 ≤ (T ^ n) c := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [pow_succ']
      exact smul_nn he0.le (hK _ ih)
  refine ⟨∑' n, (T ^ n) c, tsum_nonneg hpos, ?_⟩
  have h2 : e • K (∑' n, (T ^ n) c) = ∑' n, (T ^ (n + 1)) c := by
    change T _ = _
    rw [T.map_tsum hsum]
    exact tsum_congr fun n => by rw [pow_succ']; rfl
  rw [h2]
  simpa using hsum.tsum_eq_zero_add

lemma spectral [IsFiniteMeasure μ] (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : ∀ f, 0 ≤ f → 0 ≤ K f) {θ : ℝ} (hθ : 0 < θ) (hr : specRadius K < 1)
    (ξ : X → ℝ) (hξm : Measurable ξ) (hξ : ∀ x, 0 < ξ x) {M : ℝ} (hM : ∀ x, ξ x ≤ M) :
    ∃ g : Lp ℝ 1 μ, ∀ᵐ x ∂μ, 0 ≤ K g x ∧ (θ < 0 → K g x ≠ 0) ∧
      g x = (ξ x + K g x ^ (1 / θ)) ^ θ := by
  obtain ⟨e, he, hU⟩ := exists_super K hK hr
  obtain ⟨D, hD, hDle⟩ := pow_add_le hθ he
  have hci : Integrable (fun _ : X => D * M ^ θ) μ := integrable_const _
  let c : Lp ℝ 1 μ := hci.toL1 _
  have hcx : ∀ᵐ x ∂μ, c x = D * M ^ θ ∧ 0 < M := by
    filter_upwards [hci.coeFn_toL1] with x hx using ⟨hx, (hξ x).trans_le (hM x)⟩
  have hc : 0 ≤ c := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hcx] with x hx
    rw [hx.1]; exact mul_nonneg hD (Real.rpow_nonneg hx.2.le _)
  obtain ⟨U, hU0, hUeq⟩ := hU c hc
  have hUx : ∀ᵐ x ∂μ, U x = D * M ^ θ + e * K U x := by
    have h1 : ∀ᵐ x ∂μ, U x = (c + e • K U : Lp ℝ 1 μ) x := by rw [← hUeq]; simp
    filter_upwards [h1, hcx, Lp.coeFn_add c (e • K U), Lp.coeFn_smul e (K U)] with x a b p q
    rw [a, p, Pi.add_apply, q, b.1]; rfl
  refine fixed_between K hK hθ.ne' ξ hξm hξ 0 U le_rfl hU0 (fun h => absurd h hθ.not_gt) ?_ ?_
  · have h0 : ∀ᵐ x ∂μ, 0 ≤ K 0 x := (Lp.coeFn_nonneg _).2 (hK 0 le_rfl)
    filter_upwards [Lp.coeFn_zero ℝ 1 μ, h0] with x a b
    rw [a]; exact (phi_pos (hξ x) b).le
  · filter_upwards [hUx, (Lp.coeFn_nonneg _).2 (hK U hU0)] with x a b
    have b' : 0 ≤ K U x := b
    rw [a]
    refine (hDle _ _ (hξ x).le (Real.rpow_nonneg b' _)).trans ?_
    rw [← Real.rpow_mul b', one_div_mul_cancel hθ.ne', Real.rpow_one]
    gcongr
    · exact (hξ x).le
    · exact hM x

end L1

lemma bounds {X : Type} (ξ : X → ℝ) (hS : ∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioi 0 ∧ ∀ x, ξ x ∈ S) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧ ∀ x, c ≤ ξ x ∧ ξ x ≤ M := by
  obtain ⟨S, hSc, hS0, hS⟩ := hS
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨1, 1, one_pos, le_rfl, fun x => hX.elim x⟩
  · have hne : S.Nonempty := ⟨_, hS x₀⟩
    obtain ⟨c, hc⟩ := hSc.exists_isLeast hne
    obtain ⟨M, hM⟩ := hSc.exists_isGreatest hne
    exact ⟨c, M, hS0 hc.1, hc.2 hM.1, fun x => ⟨hc.2 (hS x), hM.2 (hS x)⟩⟩


lemma phi_mem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 2 * x - x ^ 2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  constructor <;> nlinarith

/-- the substitution `x ↦ 2x - x²` of `[0,1]` -/
def ph : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) where
  toFun x := ⟨2 * (x : ℝ) - (x : ℝ) ^ 2, phi_mem x x.2⟩
  continuous_toFun := by fun_prop

/-- builds an element of `C1` from a function on `ℝ` -/
lemma mkC1 (F F' : ℝ → ℝ) (hF' : ContinuousOn F' (Icc 0 1))
    (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc 0 1) x) :
    ∃ f : C1, (∀ x, f x = F x) ∧ ∀ x, f.1.2 x = F' x := by
  have hF : ContinuousOn F (Icc 0 1) := fun x hx => (h x hx).continuousWithinAt
  refine ⟨(⟨(⟨fun x => F x, continuousOn_iff_continuous_domRestrict.1 hF⟩,
    ⟨fun x => F' x, continuousOn_iff_continuous_domRestrict.1 hF'⟩), fun x => ?_⟩ : C1Pairs),
    fun x => rfl, fun x => rfl⟩
  refine (h x x.2).congr_of_mem (fun y hy => ?_) x.2
  exact IccExtend_of_mem _ _ hy

lemma deriv_ext (f : C1) (x : Icc (0 : ℝ) 1) :
    HasDerivWithinAt (IccExtend (zero_le_one' ℝ) f.1.1) (f.1.2 x) (Icc 0 1) x := f.2 x

lemma ext_val (f : C1) (x : Icc (0 : ℝ) 1) : IccExtend (zero_le_one' ℝ) f.1.1 x = f x :=
  IccExtend_val _ _ x

lemma deriv_comp (f : C1) (x : Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y : ℝ => IccExtend (zero_le_one' ℝ) f.1.1 (2 * y - y ^ 2))
      (f.1.2 (ph x) * (2 - 2 * (x : ℝ))) (Icc 0 1) x := by
  have h1 : HasDerivWithinAt (fun y : ℝ => 2 * y - y ^ 2) (2 - 2 * (x : ℝ)) (Icc 0 1) x := by
    have h : HasDerivAt (fun y : ℝ => 2 * y - y ^ 2)
        (2 * 1 - ((2 : ℕ) : ℝ) * (x : ℝ) ^ (2 - 1)) x :=
      ((hasDerivAt_id (x : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (x : ℝ))
    exact (h.congr_deriv (by norm_num)).hasDerivWithinAt
  exact HasDerivWithinAt.comp (x : ℝ) (deriv_ext f (ph x)) h1 fun y hy => phi_mem y hy

/-- `K g (x) = g (2x - x²) / 4` on `C¹([0,1])` -/
noncomputable def Klin : C1 →ₗ[ℝ] C1 where
  toFun f := (⟨((1 / 4 : ℝ) • f.1.1.comp ph,
    (⟨fun x => (1 / 4 : ℝ) * (2 - 2 * (x : ℝ)), by fun_prop⟩ : C(Icc (0 : ℝ) 1, ℝ)) *
      f.1.2.comp ph), fun x => by
    have h := (deriv_comp f x).const_mul (1 / 4 : ℝ)
    have h2 : (1 / 4 : ℝ) * (f.1.2 (ph x) * (2 - 2 * (x : ℝ))) =
        (1 / 4 : ℝ) * (2 - 2 * (x : ℝ)) * f.1.2 (ph x) := by ring
    rw [h2] at h
    refine h.congr_of_mem (fun y hy => ?_) x.2
    rw [IccExtend_of_mem _ _ hy, IccExtend_of_mem _ _ (phi_mem y hy)]
    rfl⟩ : C1Pairs)
  map_add' f g := by
    apply Subtype.ext
    refine Prod.ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_)
    · exact mul_add (1 / 4 : ℝ) (f.1.1 (ph x)) (g.1.1 (ph x))
    · exact mul_add ((1 / 4 : ℝ) * (2 - 2 * (x : ℝ))) (f.1.2 (ph x)) (g.1.2 (ph x))
  map_smul' r f := by
    apply Subtype.ext
    refine Prod.ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_)
    · exact mul_left_comm (1 / 4 : ℝ) r (f.1.1 (ph x))
    · exact mul_left_comm ((1 / 4 : ℝ) * (2 - 2 * (x : ℝ))) r (f.1.2 (ph x))

lemma Klin_bound (f : C1) : ‖Klin f‖ ≤ 1 / 2 * ‖f‖ := by
  have h1 : ∀ x, |f.1.1 x| ≤ ‖f‖ := fun x =>
    (f.1.1.norm_coe_le_norm x).trans (norm_fst_le f.1)
  have h2 : ∀ x, |f.1.2 x| ≤ ‖f‖ := fun x =>
    (f.1.2.norm_coe_le_norm x).trans (norm_snd_le f.1)
  have h0 : 0 ≤ ‖f‖ := norm_nonneg _
  refine max_le ?_ ?_
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    change |(1 / 4 : ℝ) * f.1.1 (ph x)| ≤ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have := h1 (ph x); linarith
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    change |(1 / 4 : ℝ) * (2 - 2 * (x : ℝ)) * f.1.2 (ph x)| ≤ _
    obtain ⟨hx0, hx1⟩ := x.2
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (1 / 4 : ℝ) * (2 - 2 * (x : ℝ)))]
    have h3 := h2 (ph x)
    exact mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)

noncomputable def Kc : C1 →L[ℝ] C1 := Klin.mkContinuous (1 / 2) Klin_bound

lemma Kc_apply (f : C1) (x : Icc (0 : ℝ) 1) : Kc f x = 1 / 4 * f (ph x) := rfl

lemma spec_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E) :
    0 ≤ specRadius K ∧ specRadius K ≤ ‖K‖ := by
  have hev : ∀ᶠ n : ℕ in atTop, ‖K ^ n‖ ^ (1 / (n : ℝ)) ≤ ‖K‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn using root_bdd K n hn
  have hnn : ∀ n : ℕ, 0 ≤ ‖K ^ n‖ ^ (1 / (n : ℝ)) := fun n =>
    Real.rpow_nonneg (norm_nonneg _) _
  constructor
  · exact le_limsup_of_frequently_le (Frequently.of_forall hnn) ⟨‖K‖, hev⟩
  · exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := 0)
      (Frequently.of_forall hnn)) hev

lemma spec_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ f, ‖K f‖ ≤ c * ‖f‖) : 0 ≤ specRadius K ∧ specRadius K ≤ c :=
  ⟨(spec_le K).1, (spec_le K).2.trans (K.opNorm_le_bound hc h)⟩

lemma Kc_spec : 0 ≤ specRadius (E := C1) Kc ∧ specRadius (E := C1) Kc ≤ 1 / 2 := by
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h : ∀ f : C1, ‖Kc f‖ ≤ 1 / 2 * ‖f‖ := Klin_bound
  exact spec_le_of_bound (E := C1) Kc hc h

lemma half_sqrt {y : ℝ} (_hy : 0 ≤ y) :
    (1 / 4 * y) ^ (1 / (2 : ℝ)) = 1 / 2 * √y := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- the main computation: there is no `C¹` fixed point for `ξ(x) = 1 + x` -/
lemma no_fix (g : C1) (hg : IsFixedC1 Kc 2 (fun x => 1 + (x : ℝ)) g) : False := by
  have hk : ∀ x, 0 ≤ g (ph x) := fun x => by
    have := (hg x).1; rw [Kc_apply] at this; linarith
  have hval : ∀ x : Icc (0 : ℝ) 1, g x = (1 + (x : ℝ) + 1 / 2 * √(g (ph x))) ^ 2 := by
    intro x
    have h := (hg x).2.2
    rw [Kc_apply, half_sqrt (hk x), Real.rpow_two] at h
    exact h
  have hroot : ∀ x : Icc (0 : ℝ) 1, √(g x) = 1 + (x : ℝ) + 1 / 2 * √(g (ph x)) := by
    intro x
    have h0 := x.2.1
    conv_lhs => rw [hval x]
    exact Real.sqrt_sq (by positivity)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let z : Icc (0 : ℝ) 1 := ⟨0, hz⟩
  have hphz : ph z = z := Subtype.ext (by change 2 * (0 : ℝ) - 0 ^ 2 = 0; norm_num)
  have hgz : g z ≠ 0 := by
    have h1 := hroot z
    intro h
    rw [hphz, h, Real.sqrt_zero] at h1
    change (0 : ℝ) = 1 + 0 + 1 / 2 * 0 at h1
    norm_num at h1
  let G : ℝ → ℝ := IccExtend (zero_le_one' ℝ) g.1.1
  let d : ℝ := g.1.2 z / (2 * √(g z))
  have hG0 : G 0 = g z := ext_val g z
  have d1 : HasDerivWithinAt (fun y => √(G y)) d (Icc 0 1) 0 := by
    have := (deriv_ext g z).sqrt (by rw [ext_val]; exact hgz)
    rw [ext_val] at this
    exact this
  have d2 : HasDerivWithinAt (fun y => √(G (2 * y - y ^ 2))) (d * 2) (Icc 0 1) 0 := by
    have h := (deriv_comp g z).sqrt (by
      change G (2 * 0 - 0 ^ 2) ≠ 0
      rw [show (2 * 0 - 0 ^ 2 : ℝ) = 0 by norm_num, hG0]; exact hgz)
    have e1 : G (2 * ((z : Icc (0 : ℝ) 1) : ℝ) - (z : ℝ) ^ 2) = g z := by
      change G (2 * 0 - 0 ^ 2) = _
      rw [show (2 * 0 - 0 ^ 2 : ℝ) = 0 by norm_num, hG0]
    change HasDerivWithinAt _ (g.1.2 (ph z) * (2 - 2 * (0 : ℝ)) / (2 * √(G (2 * z - z ^ 2)))) _ _ at h
    rw [e1, hphz] at h
    have e2 : g.1.2 z * (2 - 2 * (0 : ℝ)) / (2 * √(g z)) = d * 2 := by
      change _ = g.1.2 z / (2 * √(g z)) * 2; ring
    rw [e2] at h
    exact h
  have d3 : HasDerivWithinAt (fun y => 1 + y + 1 / 2 * √(G (2 * y - y ^ 2)))
      (1 + 1 / 2 * (d * 2)) (Icc 0 1) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).const_add 1).add (d2.const_mul (1 / 2))
  have d4 : HasDerivWithinAt (fun y => √(G y)) (1 + 1 / 2 * (d * 2)) (Icc 0 1) 0 := by
    refine d3.congr_of_mem (fun y hy => ?_) hz
    have h := hroot ⟨y, hy⟩
    have e1 : G y = g ⟨y, hy⟩ := IccExtend_of_mem _ _ hy
    have e2 : G (2 * y - y ^ 2) = g (ph ⟨y, hy⟩) := IccExtend_of_mem _ _ (phi_mem y hy)
    rw [e1, e2]; exact h
  have hu := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 hz).eq_deriv _ d1 d4
  linarith

/-- `A` maps positive `C¹` functions to positive `C¹` functions -/
lemma self_map (g : C1) (hg : ∀ x, 0 < g x) :
    ∃ h : C1, (∀ x, 0 < h x) ∧ ∀ x : Icc (0 : ℝ) 1, FixedEq 2 (1 + (x : ℝ)) (Kc g x) (h x) := by
  let G : ℝ → ℝ := IccExtend (zero_le_one' ℝ) g.1.1
  let G' : ℝ → ℝ := IccExtend (zero_le_one' ℝ) g.1.2
  have hGpos : ∀ y, 0 < G y := fun y => hg _
  have hGc : Continuous G := g.1.1.continuous.Icc_extend'
  have hG'c : Continuous G' := g.1.2.continuous.Icc_extend'
  let F : ℝ → ℝ := fun y => (1 + y + 1 / 2 * √(G (2 * y - y ^ 2))) ^ 2
  let F' : ℝ → ℝ := fun y => 2 * (1 + y + 1 / 2 * √(G (2 * y - y ^ 2))) *
    (1 + 1 / 2 * (G' (2 * y - y ^ 2) * (2 - 2 * y) / (2 * √(G (2 * y - y ^ 2)))))
  have hF'c : Continuous F' := by
    have h1 : Continuous fun y : ℝ => √(G (2 * y - y ^ 2)) :=
      Real.continuous_sqrt.comp (hGc.comp (by fun_prop))
    have h2 : Continuous fun y : ℝ => G' (2 * y - y ^ 2) := hG'c.comp (by fun_prop)
    have h3 : ∀ y : ℝ, 2 * √(G (2 * y - y ^ 2)) ≠ 0 := fun y =>
      (mul_pos two_pos (Real.sqrt_pos.2 (hGpos _))).ne'
    have h4 : Continuous fun y : ℝ =>
        G' (2 * y - y ^ 2) * (2 - 2 * y) / (2 * √(G (2 * y - y ^ 2))) :=
      (h2.mul (by fun_prop)).div (h1.const_mul 2) h3
    exact ((((continuous_const.add continuous_id).add (h1.const_mul _))).const_mul 2).mul
      (continuous_const.add (h4.const_mul _))
  obtain ⟨h, hh, -⟩ := mkC1 F F' hF'c.continuousOn (by
    intro x hx
    have a := (deriv_comp g ⟨x, hx⟩).sqrt (hGpos _).ne'
    have e : g.1.2 (ph ⟨x, hx⟩) = G' (2 * x - x ^ 2) := (IccExtend_of_mem _ _ (phi_mem x hx)).symm
    rw [e] at a
    have b := (((hasDerivWithinAt_id x (Icc 0 1)).const_add 1).add (a.const_mul (1 / 2))).pow 2
    have c : F' x = ((2 : ℕ) : ℝ) * (1 + x + 1 / 2 * √(G (2 * x - x ^ 2))) ^ (2 - 1) *
        (1 + 1 / 2 * (G' (2 * x - x ^ 2) * (2 - 2 * x) / (2 * √(G (2 * x - x ^ 2))))) := by
      simp only [F']; norm_num
    rw [c]
    exact b)
  have hFg : ∀ x : Icc (0 : ℝ) 1, h x = (1 + (x : ℝ) + 1 / 2 * √(g (ph x))) ^ 2 := by
    intro x
    have e : G (2 * (x : ℝ) - (x : ℝ) ^ 2) = g (ph x) := IccExtend_of_mem _ _ (phi_mem x x.2)
    rw [hh, ← e]
  refine ⟨h, fun x => ?_, fun x => ⟨?_, fun h => absurd h (by norm_num), ?_⟩⟩
  · have := x.2.1
    rw [hFg]; positivity
  · rw [Kc_apply]; have := hg (ph x); positivity
  · rw [Kc_apply, half_sqrt (hg _).le, Real.rpow_two, hFg]

lemma const_fix {C : ℝ} (hC : 0 < C) : ∃ g : C1, IsFixedC1 Kc 2 (fun _ => C) g := by
  obtain ⟨g, hg, -⟩ := mkC1 (fun _ => (2 * C) ^ 2) (fun _ => 0) continuousOn_const
    fun x _ => hasDerivWithinAt_const _ _ _
  refine ⟨g, fun x => ⟨?_, fun h => absurd h (by norm_num), ?_⟩⟩
  · rw [Kc_apply, hg]; positivity
  · rw [Kc_apply, hg, hg, half_sqrt (by positivity), Real.sqrt_sq (by positivity), Real.rpow_two]
    ring

end OMA_mo_326864_c2_aux

open OMA_mo_326864_c2_aux OMA.S_mo_326864_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_326864_c2.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ _ μ _ K hK ξ hξm hS
    obtain ⟨c, M, hc, hcM, hb⟩ := bounds ξ hS
    have hM : 0 < M := hc.trans_le hcM
    have hξ : ∀ x, 0 < ξ x := fun x => hc.trans_le (hb x).1
    refine ⟨?_, ?_, ?_⟩
    · intro θ hθ C C' hC hCC h₀ _
      refine transfer K hK hθ (fun _ => C) ξ hξm (fun _ => hC) hξ (s := 1) (t := max 1 (C' / C))
        one_pos (lt_max_of_lt_left one_pos) (fun x => ?_) (fun x => ?_) (le_max_left _ _) h₀
      · rw [one_mul]; exact (hCC x).1
      · calc ξ x ≤ C' := (hCC x).2
          _ = C' / C * C := (div_mul_cancel₀ _ hC.ne').symm
          _ ≤ max 1 (C' / C) * C := mul_le_mul_of_nonneg_right (le_max_right _ _) hC.le
    · intro θ hθ C hC
      constructor
      · refine transfer K hK hθ (fun _ => C) ξ hξm (fun _ => hC) hξ (s := c / C) (t := M / C)
          (div_pos hc hC) (div_pos hM hC) (fun x => ?_) (fun x => ?_)
          (div_le_div_of_nonneg_right hcM hC.le)
        · rw [div_mul_cancel₀ _ hC.ne']; exact (hb x).1
        · rw [div_mul_cancel₀ _ hC.ne']; exact (hb x).2
      · refine transfer K hK hθ ξ (fun _ => C) measurable_const hξ (fun _ => hC)
          (s := C / M) (t := C / c) (div_pos hC hM) (div_pos hC hc) (fun x => ?_) (fun x => ?_)
          (div_le_div_of_nonneg_left hC.le hc hcM)
        · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
          exact mul_le_mul_of_nonneg_left (hb x).2 hC.le
        · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          exact mul_le_mul_of_nonneg_left (hb x).1 hC.le
    · intro θ hθ hr
      have hr1 : specRadius K < 1 := by
        by_contra h
        exact absurd hr (not_lt.2 (Real.one_le_rpow (not_lt.1 h) (one_div_pos.2 hθ).le))
      exact spectral K hK hθ hr1 ξ hξm hξ fun x => (hb x).2
  · obtain ⟨ξ, hξ, -⟩ := mkC1 (fun x => 1 + x) (fun _ => 1) continuousOn_const
      fun x _ => (hasDerivWithinAt_id x _).const_add 1
    refine ⟨Kc, 2, ξ, ?_, two_pos, ?_, ?_, ?_, fun C hC => const_fix hC, ?_⟩
    · intro f hf x
      rw [Kc_apply]
      exact mul_nonneg (by norm_num) (hf _)
    · obtain ⟨h0, h1⟩ := Kc_spec
      exact Real.rpow_lt_one h0 (by linarith) (by norm_num)
    · intro x
      rw [hξ]
      have := x.2.1
      positivity
    · intro g hg
      obtain ⟨h, h1, h2⟩ := self_map g hg
      refine ⟨h, h1, fun x => ?_⟩
      rw [hξ]; exact h2 x
    · rintro ⟨g, hg⟩
      refine no_fix g fun x => ?_
      have := hg x
      rw [hξ] at this; exact this
