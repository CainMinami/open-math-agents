import OMAStatements.S_arxiv_2609_30235
/-!
# Finite approximation tests for rotated gaskets, arxiv-2609.30235.R2

Credit: @PythonProgrammer77
Source: https://arxiv.org/abs/2609.30235, Conjecture 4.1.

Both tests concern finite words, with the dimension of the original
gasket used only to specify the target exponent. A pair of length m
passes when the two truncated sums differ by at most twice the
geometric tail. We never ask whether the pair extends to a true
intersection. Spurious pairs are allowed at every depth.

Compactness implies eventual containment in any open neighborhood of
the overlap. This converts multiscale costs for finite tests to a lower
bound for the Hausdorff measure. Conversely, the one-sided approximation
of every intersection point at each depth gives the upper bound.
-/
namespace OMA.R_arxiv_2609_30235_R2

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

/-- Lower bound for finite covers. Each price r buys the open region where
the s-th power of distance is less than r. The minimum price η can be
arbitrarily small, and the depth is chosen after the price floor. -/
def H1 : Prop :=
  ∀ θ ∈ Set.Icc 0 (Real.pi / 3),
    let w := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    let ρ := Complex.exp ((θ : ℂ) * Complex.I)
    (¬∃ a b : ℚ, ρ = (a : ℂ) + (b : ℂ) * w) →
    let K : Set ℂ := Set.range fun u : ℕ → Fin 3 =>
      ∑' i : ℕ, w ^ (u i).val / (2 : ℂ) ^ (i + 1)
    let d := 2 * (dimH K).toReal - 2
    let P := fun m (u : Fin m → Fin 3) =>
      ∑ i : Fin m, w ^ (u i).val / (2 : ℂ) ^ (i.val + 1)
    let A := fun m => {x : ℂ | ∃ u v, x = P m u ∧ dist x (ρ * P m v) ≤ 2 * (1 / 2 : ℝ) ^ m}
    ∀ s : ℝ, 0 < s → s < d →
      ∃ b : ℝ≥0∞, 0 < b ∧ ∀ η : ℝ≥0∞, 0 < η → ∀ l : ℕ,
      ∃ m ≥ l, ∀ (I : Finset ℕ) (c : ℕ → ℂ) (r : ℕ → ℝ≥0∞),
        (∀ i ∈ I, η ≤ r i) →
        (∀ x ∈ A m, ∃ i ∈ I, edist x (c i) ^ s < r i) →
        b ≤ ∑ i ∈ I, r i

/-- Upper bound from one sufficiently deep finite test at each scale. -/
def H2 : Prop :=
  ∀ θ ∈ Set.Icc 0 (Real.pi / 3),
    let w := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    let ρ := Complex.exp ((θ : ℂ) * Complex.I)
    (¬∃ a b : ℚ, ρ = (a : ℂ) + (b : ℂ) * w) →
    let K : Set ℂ := Set.range fun u : ℕ → Fin 3 =>
      ∑' i : ℕ, w ^ (u i).val / (2 : ℂ) ^ (i + 1)
    let d := 2 * (dimH K).toReal - 2
    let P := fun m (u : Fin m → Fin 3) =>
      ∑ i : Fin m, w ^ (u i).val / (2 : ℂ) ^ (i.val + 1)
    let A := fun m => {x : ℂ | ∃ u v, x = P m u ∧ dist x (ρ * P m v) ≤ 2 * (1 / 2 : ℝ) ^ m}
    ∀ s : ℝ, d < s → ∀ᶠ k : ℕ in atTop,
      ∃ m > k, ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ ((2 : ℝ) ^ k) ^ s ∧
        ∃ c : Fin N → ℂ, ∀ x ∈ A m, ∃ i, dist x (c i) ≤ (1 / 2 : ℝ) ^ (k + 1)

/-- A continuous address map with uniform error at each truncation. -/
lemma approximation (w : ℂ) (hw : ‖w‖ = 1) :
    let F := fun u : ℕ → Fin 3 => ∑' i : ℕ, w ^ (u i).val / (2 : ℂ) ^ (i + 1)
    let P := fun m (u : Fin m → Fin 3) =>
      ∑ i : Fin m, w ^ (u i).val / (2 : ℂ) ^ (i.val + 1)
    Continuous F ∧ ∀ m (u : ℕ → Fin 3),
      dist (F u) (P m (fun i => u i.val)) ≤ (1 / 2 : ℝ) ^ m := by
  let t := fun (n : ℕ) (u : ℕ → Fin 3) => w ^ (u n).val / (2 : ℂ) ^ (n+1)
  let a := (1 / 2 : ℝ)
  have hlt : ‖a‖ < 1 := by norm_num [a]
  have hgeom := summable_geometric_of_norm_lt_one hlt
  have hsum : Summable (fun i : ℕ => a ^ (i + 1)) := (summable_nat_add_iff 1).mpr hgeom
  have hn (n) (u) : ‖t n u‖ = a ^ (n+1) := by simp [t, norm_pow, hw, a]
  constructor
  · apply continuous_tsum (f := t) _ hsum (fun i u => (hn i u).le)
    intro i
    exact ((continuous_of_discreteTopology (f := fun j : Fin 3 =>
      w ^ j.val / (2 : ℂ) ^ (i+1))).comp (continuous_apply i))
  intro m u
  have hs : Summable (fun n => t n u) :=
    .of_norm (by simpa only [hn] using hsum)
  change dist (∑' n : ℕ, t n u) (∑ i : Fin m, t i.val u) ≤ a ^ m
  rw [Fin.sum_univ_eq_sum_range (fun i => t i u), ← hs.sum_add_tsum_nat_add m,
    dist_eq_norm, add_sub_cancel_left]
  have htail : Summable (fun n => ‖t (n+m) u‖) :=
    (summable_nat_add_iff m).mpr hs.norm
  refine (norm_tsum_le_tsum_norm htail).trans ?_
  simp_rw [hn, Nat.add_assoc, pow_add]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hlt, pow_succ]
  unfold a
  linarith

private lemma extendWord (m : ℕ) (v : Fin m → Fin 3) :
    ∃ u : ℕ → Fin 3, (fun i : Fin m => u i.val) = v := by
  refine ⟨fun n => if h : n < m then v ⟨n, h⟩ else 0, ?_⟩
  funext i
  simp [i.isLt]

private lemma approach {K L : Set ℂ} (hk : IsCompact K) (hl : IsCompact L)
    (A : ℕ → Set ℂ)
    (h : ∀ m, ∀ z ∈ A m, ∃ x ∈ K, ∃ y ∈ L, dist z x ≤ (1/2 : ℝ)^m ∧
      dist z y ≤ 3 * (1/2 : ℝ)^m) (U : Set ℂ) (hu : IsOpen U) (hc : K ∩ L ⊆ U) :
    ∀ᶠ m in atTop, A m ⊆ U := by
  by_contra hn
  have hf : ∀ j : ℕ, ∃ m ≥ j, ∃ z ∈ A m, z ∉ U := by
    intro j
    by_contra! he
    exact hn (eventually_atTop.2 ⟨j, fun m hm => he m hm⟩)
  choose m hm z hz ho using hf
  choose x hx y hy hxy using fun n => h (m n) (z n) (hz n)
  obtain ⟨p, hp, φ, hφ, ht⟩ := (hk.prod hl).tendsto_subseq
    (x := fun n => (x n, y n)) (fun n => ⟨hx n, hy n⟩)
  have hm' : Tendsto (m ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hm tendsto_id).comp hφ.tendsto_atTop
  have hr : Tendsto (fun j => (1/2 : ℝ) ^ m (φ j)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hm'
  have hzx : Tendsto (fun j => dist (z (φ j)) (x (φ j))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hxy (φ i)).1) hr
  have hzy : Tendsto (fun j => dist (z (φ j)) (y (φ j))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hxy (φ i)).2)
      (by simpa using hr.const_mul 3)
  have aux (a : ℂ) (v : ℕ → ℂ) (hv : Tendsto (v ∘ φ) atTop (𝓝 a))
      (hd : Tendsto (fun j => dist (z (φ j)) (v (φ j))) atTop (𝓝 0)) :
      Tendsto (z ∘ φ) atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => dist_triangle _ (v (φ j)) _)
      (by simpa using hd.add hv)
  have h1 := aux p.1 x (continuous_fst.continuousAt.tendsto.comp ht) hzx
  have h2 := aux p.2 y (continuous_snd.continuousAt.tendsto.comp ht) hzy
  have he : p.1 = p.2 := tendsto_nhds_unique h1 h2
  have hu' := hu.mem_nhds (hc (show p.1 ∈ K ∩ L from ⟨hp.1, he.symm ▸ hp.2⟩))
  obtain ⟨i, hi⟩ := (h1.eventually hu').exists
  exact ho _ hi


/-- Transfer a positive lower bound from finite tests to the
Hausdorff measure. An arbitrary countable cover is made open by
increasing its prices by an arbitrarily small summable amount. -/
private lemma lowerCost (S : Set ℂ) (hs : IsCompact S) (A : ℕ → Set ℂ)
    (ha : ∀ U : Set ℂ, IsOpen U → S ⊆ U → ∀ᶠ m in atTop, A m ⊆ U)
    (s : ℝ) (hpos : 0 < s) (b : ℝ≥0∞) (hb : 0 < b)
    (test : ∀ η : ℝ≥0∞, 0 < η → ∀ l : ℕ,
      ∃ m ≥ l, ∀ (I : Finset ℕ) (c : ℕ → ℂ) (r : ℕ → ℝ≥0∞),
        (∀ i ∈ I, η ≤ r i) →
        (∀ x ∈ A m, ∃ i ∈ I, edist x (c i) ^ s < r i) →
        b ≤ ∑ i ∈ I, r i) :
    Measure.hausdorffMeasure s S ≠ 0 := by
  classical
  intro he
  obtain ⟨q, hq, hqb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  let ε := (q : ℝ≥0∞) / 2
  have hε : 0 < ε := ENNReal.div_pos hq.ne' (by simp)
  have hh : ε + ε < b := by simpa [ε, ENNReal.add_halves] using hqb
  rw [Measure.hausdorffMeasure_apply] at he
  have h := (le_iSup₂ (f := fun r (_ : (0 : ℝ≥0∞) < r) =>
    ⨅ (t : ℕ → Set ℂ) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) 1 zero_lt_one).trans_lt
        (he.trans_lt hε)
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp h
  obtain ⟨hts, ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨_, ht⟩ := iInf_lt_iff.mp ht
  let price := fun n => ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s
  change ∑' n, price n < ε at ht
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let r := fun i => price i + δ i
  have hr : ∑' i, r i < b := by
    unfold r
    rw [ENNReal.tsum_add]
    exact (add_le_add ht.le hsum.le).trans_lt hh
  have hri (i) : 0 < r i := (hδ i).trans_le le_add_self
  have hpoint (i) : ∃ c : ℂ, (t i).Nonempty → c ∈ t i := by
    by_cases h : (t i).Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose c hc using hpoint
  let U := fun i => {x | edist x (c i) ^ s < r i}
  have hu (i) : IsOpen (U i) :=
    isOpen_lt (ENNReal.continuous_rpow_const.comp (continuous_id.edist continuous_const))
      continuous_const
  have hcov : S ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hts hx)
    have hne : (t i).Nonempty := ⟨x, hi⟩
    have he' : edist x (c i) ^ s ≤ price i :=
      (ENNReal.rpow_le_rpow (Metric.edist_le_ediam_of_mem hi (hc i hne)) hpos.le).trans
        (le_iSup (fun _ : (t i).Nonempty => Metric.ediam (t i) ^ s) hne)
    have hp : price i ≠ ⊤ :=
      ((ENNReal.le_tsum (f := price) i).trans_lt (ht.trans_le le_top)).ne
    exact Set.mem_iUnion.mpr ⟨i, he'.trans_lt (ENNReal.lt_add_right hp (hδ i).ne')⟩
  obtain ⟨I, hI⟩ := hs.elim_finite_subcover U hu hcov
  obtain ⟨l, hl⟩ := eventually_atTop.mp
    (ha _ (isOpen_iUnion fun i => isOpen_iUnion fun _ => hu i) hI)
  have hmin : ∃ η : ℝ≥0∞, 0 < η ∧ ∀ i ∈ I, η ≤ r i := by
    by_cases h : I.Nonempty
    · exact ⟨I.inf' h r, (Finset.lt_inf'_iff h).mpr (fun i _ => hri i),
        fun i hi => Finset.inf'_le r hi⟩
    · exact ⟨1, zero_lt_one, fun i hi => (h ⟨i, hi⟩).elim⟩
  obtain ⟨η, hη, hle⟩ := hmin
  obtain ⟨m, hm, hh'⟩ := test η hη l
  apply hr.not_ge
  refine (hh' I c r hle ?_).trans (ENNReal.sum_le_tsum I)
  intro x hx
  obtain ⟨i, hi, hu'⟩ := Set.mem_iUnion₂.mp (hl m hm hx)
  exact ⟨i, hi, hu'⟩


private lemma costBound (k n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hn : (n : ℝ) ≤ ((2 : ℝ)^k)^s)
    (c : Fin n → ℂ) :
    ∑ i, Metric.ediam (Metric.closedBall (c i) ((1/2 : ℝ)^k)) ^ s ≤
      ENNReal.ofReal ((2 : ℝ)^s) := by
  have hd (i : Fin n) : Metric.ediam (Metric.closedBall (c i) ((1/2 : ℝ)^k)) ≤
      ENNReal.ofReal (2 * (1/2 : ℝ)^k) := by
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Metric.mem_closedBall.mp hx
    have h2 := Metric.mem_closedBall.mp hy
    linarith [dist_triangle_right x y (c i)]
  refine (Finset.sum_le_sum (fun i _ => ENNReal.rpow_le_rpow (hd i) hs)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((2 : ℝ)^k)^s * (2 * (1/2 : ℝ)^k)^s :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        mul_left_comm, ← mul_pow, show (2 : ℝ) * (1/2) = 1 by norm_num, one_pow, mul_one]

/-- A bound along any cofinal set of scales controls Hausdorff dimension. -/
private lemma cheapScales (S : Set ℂ) (N : ℕ → ℕ)
    (hcov : ∀ k, ∃ c : Fin (N k) → ℂ, S ⊆ ⋃ i, Metric.closedBall (c i) ((1/2 : ℝ)^k))
    (s : ℝ) (hs : 0 ≤ s) (h : ∃ᶠ k in atTop, (N k : ℝ) ≤ ((2 : ℝ)^k)^s) :
    dimH S ≤ ENNReal.ofReal s := by
  choose c hc using hcov
  let t := fun k (i : Fin (N k)) => Metric.closedBall (c k i) ((1/2 : ℝ)^k)
  let r := fun k : ℕ => ENNReal.ofReal (2 * (1/2 : ℝ)^k)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero, ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal (h0.const_mul 2))
  have ht (k) (i : Fin (N k)) : Metric.ediam (t k i) ≤ r k := by
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have h1 : dist x (c k i) ≤ (1/2 : ℝ)^k := Metric.mem_closedBall.mp hx
    have h2 : dist y (c k i) ≤ (1/2 : ℝ)^k := Metric.mem_closedBall.mp hy
    linarith [dist_triangle_right x y (c k i)]
  have hlim := Measure.hausdorffMeasure_le_liminf_sum s S r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hc)
  have hub : Measure.hausdorffMeasure s S ≤ ENNReal.ofReal ((2 : ℝ)^s) := by
    refine hlim.trans (liminf_le_of_le ?_ ?_)
    · isBoundedDefault
    intro b hb
    obtain ⟨k, hk, hk'⟩ := (h.and_eventually hb).exists
    exact hk'.trans (costBound k _ s hs hk (c k))
  have hne : Measure.hausdorffMeasure (↑(⟨s, hs⟩ : ℝ≥0) : ℝ) S ≠ ⊤ :=
    (hub.trans_lt ENNReal.ofReal_lt_top).ne
  let u : ℝ≥0 := ⟨s, hs⟩
  change dimH S ≤ ENNReal.ofReal (u : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact dimH_le_of_hausdorffMeasure_ne_top hne


private lemma expIdentity (s : ℝ) (k : ℕ) :
    ((2 : ℝ)^k)^s = Real.exp (s * ((k : ℝ) * Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, mul_comm]

private lemma logNonnegative (n k : ℕ) :
    0 ≤ Real.log (n : ℝ) / ((k : ℝ) * Real.log 2) := by
  have hl : 0 ≤ Real.log (n : ℝ) := by
    by_cases he : n = 0
    · simp [he]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)
  exact div_nonneg hl (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

private lemma dimensionLimits (S : Set ℂ) (N : ℕ → ℕ)
    (hcov : ∀ k, ∃ c : Fin (N k) → ℂ, S ⊆ ⋃ i, Metric.closedBall (c i) ((1/2 : ℝ)^k))
    (d : ℝ)
    (hlow : ∀ s : ℝ, 0 < s → s < d → Measure.hausdorffMeasure s S ≠ 0)
    (hupp : ∀ s : ℝ, d < s → ∀ᶠ k : ℕ in atTop,
      ∃ M : ℕ, 0 < M ∧ N k ≤ M ∧ (M : ℝ) ≤ ((2 : ℝ)^k)^s) :
    dimH S = ENNReal.ofReal d ∧
      Tendsto (fun k : ℕ => Real.log (N k : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 d) := by
  let f := fun k : ℕ => Real.log (N k : ℝ) / ((k : ℝ) * Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have upper (s : ℝ) (hs : d < s) : ∀ᶠ k in atTop, f k ≤ s := by
    filter_upwards [hupp s hs, eventually_gt_atTop 0] with k hk hk'
    obtain ⟨M, hm, hn, he⟩ := hk
    rw [expIdentity] at he
    have hpos : 0 < (M : ℝ) := by positivity
    have hh : Real.log (N k : ℝ) ≤ Real.log (M : ℝ) := by
      by_cases hz : N k = 0
      · rw [hz, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast hm)
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
    exact (div_le_iff₀ (by positivity : 0 < (k : ℝ) * Real.log 2)).mpr
      (hh.trans ((Real.log_le_iff_le_exp hpos).mpr he))
  have hd : 0 ≤ d := by
    by_contra! he
    obtain ⟨s, h1, h2⟩ := exists_between he
    obtain ⟨k, hk⟩ := (upper s h1).exists
    exact h2.not_ge ((logNonnegative (N k) k).trans hk)
  have hdim : ENNReal.ofReal d ≤ dimH S := by
    by_contra! he
    obtain ⟨s, hs, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
    have hs' : (0 : ℝ) < s := ENNReal.coe_pos.mp ((bot_le : (0 : ℝ≥0∞) ≤ dimH S).trans_lt hs)
    have ht' : (s : ℝ) < d := by
      simpa using (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp ht
    exact hlow s hs' ht' (hausdorffMeasure_of_dimH_lt hs)
  have hdim' : dimH S ≤ ENNReal.ofReal d := by
    by_contra! he
    obtain ⟨s, hs, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
    have he' : d < (s : ℝ) := by
      by_contra! h
      exact hs.not_ge (by simpa using ENNReal.ofReal_le_ofReal h)
    have hfreq : ∃ᶠ k in atTop, (N k : ℝ) ≤ ((2 : ℝ)^k)^(s : ℝ) := by
      apply Eventually.frequently
      filter_upwards [hupp s he'] with k hk
      obtain ⟨M, _, hM, hb⟩ := hk
      exact (Nat.cast_le.mpr hM).trans hb
    exact ht.not_ge (by simpa using cheapScales S N hcov s s.coe_nonneg hfreq)
  refine ⟨le_antisymm hdim' hdim, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro s hs
    by_cases hz : s < 0
    · exact Eventually.of_forall fun k => hz.trans_le (logNonnegative (N k) k)
    have hs' := not_lt.mp hz
    by_contra he
    have hbad : ∃ᶠ k in atTop, f k ≤ s := by
      simpa only [not_lt, f] using (not_eventually.mp he)
    have hfreq : ∃ᶠ k in atTop, (N k : ℝ) ≤ ((2 : ℝ)^k)^s := by
      apply (hbad.and_eventually (eventually_gt_atTop 0)).mono
      rintro k ⟨hk, hkp⟩
      by_cases h0 : N k = 0
      · rw [h0, Nat.cast_zero]
        positivity
      rw [expIdentity]
      exact (Real.log_le_iff_le_exp (by positivity)).mp
        ((div_le_iff₀ (by positivity : 0 < (k : ℝ) * Real.log 2)).mp hk)
    exact ((ENNReal.ofReal_lt_ofReal_iff (hs'.trans_lt hs)).mpr hs).not_ge
      (hdim.trans (cheapScales S N hcov s hs' hfreq))
  · intro s hs
    obtain ⟨t, ht, hts⟩ := exists_between hs
    exact (upper t ht).mono fun _ h => lt_of_le_of_lt h hts


private lemma coverExists (S : Set ℂ) (hs : IsCompact S) (k : ℕ) :
    ∃ n : ℕ, ∃ c : Fin n → ℂ, S ⊆ ⋃ i, Metric.closedBall (c i) (1 / (2 : ℝ)^k) := by
  classical
  obtain ⟨t, _, ht, hcov⟩ := hs.finite_cover_balls (by positivity : 0 < 1 / (2 : ℝ)^k)
  let e := ht.toFinset.equivFin
  refine ⟨ht.toFinset.card, fun i => (e.symm i).val, ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hcov hx)
  let z : ↥ht.toFinset := ⟨y, ht.mem_toFinset.mpr hy⟩
  refine Set.mem_iUnion.mpr ⟨e z, ?_⟩
  simpa only [Equiv.symm_apply_apply, z] using Metric.ball_subset_closedBall hyx

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_30235.main := by
  classical
  intro h₁ h₂ θ hi hθ
  let w := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
  let ρ := Complex.exp ((θ : ℂ) * Complex.I)
  let F := fun u : ℕ → Fin 3 => ∑' i : ℕ, w ^ (u i).val / (2 : ℂ) ^ (i+1)
  let K := Set.range F
  let L := (fun z => ρ * z) '' K
  let P := fun m (u : Fin m → Fin 3) =>
    ∑ i : Fin m, w ^ (u i).val / (2 : ℂ) ^ (i.val + 1)
  let A := fun m => {x : ℂ | ∃ u v, x = P m u ∧ dist x (ρ * P m v) ≤ 2 * (1/2 : ℝ)^m}
  let S := K ∩ L
  let d := 2 * (dimH K).toReal - 2
  let T := fun k : ℕ => {n : ℕ | ∃ c : Fin n → ℂ,
    S ⊆ ⋃ i, Metric.closedBall (c i) (1 / (2 : ℝ)^k)}
  let N := fun k => sInf (T k)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hρ : ‖ρ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr (x y : ℂ) : dist (ρ * x) (ρ * y) = dist x y := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, hρ, one_mul, dist_eq_norm]
  have hf : Continuous F := (approximation w hw).1
  have htail (m) (u : ℕ → Fin 3) :
      dist (F u) (P m (fun i => u i.val)) ≤ (1/2 : ℝ)^m := (approximation w hw).2 m u
  have hk : IsCompact K := isCompact_range hf
  have hl : IsCompact L := hk.image (continuous_const.mul continuous_id)
  have hs : IsCompact S := hk.inter hl
  have hcov : ∀ k, ∃ c : Fin (N k) → ℂ, S ⊆ ⋃ i, Metric.closedBall (c i) ((1/2 : ℝ)^k) := by
    intro k
    have he : N k ∈ T k := Nat.sInf_mem (show (T k).Nonempty from coverExists S hs k)
    simpa only [one_div, inv_pow] using (show ∃ c : Fin (N k) → ℂ,
      S ⊆ ⋃ i, Metric.closedBall (c i) (1 / (2 : ℝ)^k) from he)
  have hclose (m) (z) (hz : z ∈ A m) : ∃ x ∈ K, ∃ y ∈ L,
      dist z x ≤ (1/2 : ℝ)^m ∧ dist z y ≤ 3 * (1/2 : ℝ)^m := by
    obtain ⟨u, v, rfl, h⟩ := hz
    obtain ⟨u', hu⟩ := extendWord m u
    obtain ⟨v', hv⟩ := extendWord m v
    have hx := htail m u'
    have hy := htail m v'
    rw [hu, dist_comm] at hx
    rw [hv, dist_comm] at hy
    refine ⟨F u', ⟨u', rfl⟩, ρ * F v', ⟨F v', ⟨v', rfl⟩, rfl⟩, hx, ?_⟩
    exact (dist_triangle _ (ρ * P m v) _).trans (by rw [hr]; linarith)
  have hnear (m : ℕ) : ∀ z ∈ S, ∃ x ∈ A m, dist z x ≤ (1/2 : ℝ)^m := by
    rintro z ⟨⟨u, hu⟩, y, ⟨v, hv⟩, he⟩
    have hx := htail m u
    have hy := htail m v
    rw [hu] at hx
    change ρ * y = z at he
    rw [← hr, hv, he] at hy
    refine ⟨P m (fun i => u i.val), ⟨_, (fun i => v i.val), rfl, ?_⟩, hx⟩
    exact (dist_triangle _ z _).trans (by rw [dist_comm _ z]; linarith)
  apply dimensionLimits S N hcov d
  · intro s hpos hsd
    obtain ⟨b, hb, test⟩ := h₁ θ hi hθ s hpos hsd
    exact lowerCost S hs A (approach hk hl A hclose) s hpos b hb test
  · intro s hsd
    filter_upwards [h₂ θ hi hθ s hsd] with k htest
    obtain ⟨m, hm, M, hM, hsize, c, hc⟩ := htest
    refine ⟨M, hM, Nat.sInf_le (s := T k) ?_, hsize⟩
    refine ⟨c, ?_⟩
    intro z hz
    obtain ⟨x, hx, hxz⟩ := hnear m z hz
    obtain ⟨i, hxi⟩ := hc x hx
    have hsmall : (1/2 : ℝ)^m ≤ (1/2 : ℝ)^(k+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    refine Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr ?_⟩
    refine (dist_triangle z x _).trans ((add_le_add (hxz.trans hsmall) hxi).trans ?_)
    rw [pow_succ, one_div_pow]
    linarith

end OMA.R_arxiv_2609_30235_R2

