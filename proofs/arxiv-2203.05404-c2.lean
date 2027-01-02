import OMAStatements.S_arxiv_2203_05404_c2
import Mathlib

namespace KdvAux
open MeasureTheory ProbabilityTheory Filter Topology Set

/-- scalar map: first component; the second one is `S β α y x` -/
noncomputable def S (α β x y : ℝ) : ℝ := y * (1 + β * (x * y)) / (1 + α * (x * y))

lemma S_cont {α β : ℝ} (hα : 0 < α) :
    ContinuousOn (fun p : ℝ × ℝ => S α β p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  unfold S
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have : 0 ≤ α * (x * y) := by dsimp at hx hy; positivity
  dsimp only; linarith

/-- strictly increasing in the second variable -/
lemma S_y {α β x y y' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y < y') :
    S α β x y < S α β x y' := by
  have hy' : 0 < y' := hy.trans_lt h
  unfold S
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 < y' - y := sub_pos.2 h
  have h2 : y' * (1 + β * (x * y')) * (1 + α * (x * y)) - y * (1 + β * (x * y)) * (1 + α * (x * y')) =
      (y' - y) * (1 + β * x * (y' + y) + α * β * x ^ 2 * y * y') := by ring
  have h3 : 0 < (y' - y) * (1 + β * x * (y' + y) + α * β * x ^ 2 * y * y') := by positivity
  linarith

/-- monotone in the first variable, direction given by the sign of `β - α` -/
lemma S_x {α β x x' y : ℝ} (hα : 0 < α) (hab : α < β) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ x') :
    S α β x y ≤ S α β x' y := by
  have hx' : 0 ≤ x' := hx.trans h
  have hβ : 0 < β := hα.trans hab
  unfold S
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ x' - x := sub_nonneg.2 h
  have h0 : 0 ≤ β - α := by linarith
  have h2 : y * (1 + β * (x' * y)) * (1 + α * (x * y)) - y * (1 + β * (x * y)) * (1 + α * (x' * y)) =
      (β - α) * (x' - x) * y ^ 2 := by ring
  have h3 : 0 ≤ (β - α) * (x' - x) * y ^ 2 := by positivity
  linarith

/-- strictly decreasing in the first variable when `β < α` and the second variable is positive -/
lemma S_x' {α β x x' y : ℝ} (hβ : 0 < β) (hab : β < α) (hx : 0 ≤ x) (hy : 0 < y) (h : x < x') :
    S α β x' y < S α β x y := by
  have hx' : 0 ≤ x' := hx.trans h.le
  have hα : 0 < α := hβ.trans hab
  unfold S
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 < x' - x := sub_pos.2 h
  have h0 : 0 < α - β := by linarith
  have h2 : y * (1 + β * (x * y)) * (1 + α * (x' * y)) - y * (1 + β * (x' * y)) * (1 + α * (x * y)) =
      (α - β) * (x' - x) * y ^ 2 := by ring
  have h3 : 0 < (α - β) * (x' - x) * y ^ 2 := by positivity
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma esup (x : Ω → ℝ) {m M : ℝ} (hm : ∀ᵐ ω ∂P, m ≤ x ω) (hM : ∀ᵐ ω ∂P, x ω ≤ M) :
    ∃ X, m ≤ X ∧ (∀ᵐ ω ∂P, x ω ≤ X) ∧ ∀ c < X, P {ω | c < x ω} ≠ 0 := by
  let E := {c | ∀ᵐ ω ∂P, x ω ≤ c}
  have hne : E.Nonempty := ⟨M, hM⟩
  have hlb : ∀ c ∈ E, m ≤ c := by
    intro c hc
    obtain ⟨ω, h1, h2⟩ := (hm.and hc).exists
    exact h1.trans h2
  have hbdd : BddBelow E := ⟨m, hlb⟩
  refine ⟨sInf E, le_csInf hne hlb, ?_, ?_⟩
  · have : ∀ n : ℕ, ∀ᵐ ω ∂P, x ω ≤ sInf E + 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt hne
        (show sInf E < sInf E + 1 / ((n : ℝ) + 1) by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
      filter_upwards [hc] with ω h using h.trans hlt.le
    filter_upwards [ae_all_iff.2 this] with ω h
    have ht : Tendsto (fun n : ℕ => sInf E + 1 / ((n : ℝ) + 1)) atTop (𝓝 (sInf E + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_add _
    rw [add_zero] at ht
    exact ge_of_tendsto' ht h
  · intro c hc h0
    have : c ∈ E := by
      change ∀ᵐ ω ∂P, x ω ≤ c
      rw [ae_iff]; simpa using h0
    exact absurd (csInf_le hbdd this) (not_le.2 hc)

lemma einf (x : Ω → ℝ) {m M : ℝ} (hm : ∀ᵐ ω ∂P, m ≤ x ω) (hM : ∀ᵐ ω ∂P, x ω ≤ M) :
    ∃ X, m ≤ X ∧ (∀ᵐ ω ∂P, X ≤ x ω) ∧ ∀ c, X < c → P {ω | x ω < c} ≠ 0 := by
  obtain ⟨X, -, h1, h2⟩ := esup (P := P) (fun ω => - x ω) (m := -M) (M := -m)
    (by filter_upwards [hM] with ω h using neg_le_neg h) (by filter_upwards [hm] with ω h using neg_le_neg h)
  have h3 : ∀ᵐ ω ∂P, -X ≤ x ω := by filter_upwards [h1] with ω h using by linarith
  have h4 : ∀ c, -X < c → P {ω | x ω < c} ≠ 0 := by
    intro c hc
    have := h2 (-c) (by linarith)
    simpa using this
  refine ⟨-X, ?_, h3, h4⟩
  by_contra hlt
  push Not at hlt
  refine h4 m hlt (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hm))
  simpa using hω

omit [IsProbabilityMeasure P] in
/-- independent events of positive probability meet inside any almost sure event -/
lemma meet {s t : Ω → ℝ} (h : IndepFun s t P) {U V : Set ℝ} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (h1 : P (s ⁻¹' U) ≠ 0) (h2 : P (t ⁻¹' V) ≠ 0) {Q : Ω → Prop}
    (hQ : ∀ᵐ ω ∂P, Q ω) : ∃ ω, Q ω ∧ s ω ∈ U ∧ t ω ∈ V := by
  by_contra hcon
  push Not at hcon
  have h3 := h.measure_inter_preimage_eq_mul U V hU hV
  have h4 : P (s ⁻¹' U ∩ t ⁻¹' V) = 0 :=
    measure_mono_null (fun ω hω hq => hcon ω hq hω.1 hω.2) (ae_iff.1 hQ)
  rw [h4] at h3
  exact (mul_ne_zero h1 h2) h3.symm

/-- positive probability near a corner of the box, for independent variables -/
lemma corner {x y : Ω → ℝ} (h : IndepFun x y P) {U V : Set ℝ} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (h1 : P (x ⁻¹' U) ≠ 0) (h2 : P (y ⁻¹' V) ≠ 0) :
    P (x ⁻¹' U ∩ y ⁻¹' V) ≠ 0 := by
  rw [h.measure_inter_preimage_eq_mul U V hU hV]; exact mul_ne_zero h1 h2

lemma scalar {α β : ℝ} (hα : 0 < α) (hab : α < β) (x y : Ω → ℝ)
    (hpos : ∀ᵐ ω ∂P, 0 < x ω ∧ 0 < y ω) {M : ℝ} (hM : ∀ᵐ ω ∂P, x ω ≤ M ∧ y ω ≤ M)
    (hxy : IndepFun x y P)
    (hst : IndepFun (fun ω => S α β (x ω) (y ω)) (fun ω => S β α (y ω) (x ω)) P) :
    ∃ a b, (∀ᵐ ω ∂P, x ω = a) ∧ (∀ᵐ ω ∂P, y ω = b) := by
  have hβ : 0 < β := hα.trans hab
  have px : ∀ᵐ ω ∂P, 0 ≤ x ω := hpos.mono fun ω h => h.1.le
  have py : ∀ᵐ ω ∂P, 0 ≤ y ω := hpos.mono fun ω h => h.2.le
  have mx := hM.mono fun ω h => h.1
  have my := hM.mono fun ω h => h.2
  obtain ⟨X, hX0, hX, hX'⟩ := esup x px mx
  obtain ⟨Y, hY0, hY, hY'⟩ := esup y py my
  obtain ⟨y0, hy0, hy, hy'⟩ := einf y py my
  obtain ⟨x0, hx0, hx, hx'⟩ := einf x px mx
  have hXpos : 0 < X := by
    obtain ⟨ω, h1, h2⟩ := (hpos.and hX).exists
    exact h1.1.trans_le h2
  have hyY : y0 ≤ Y := by
    obtain ⟨ω, h1, h2⟩ := (hy.and hY).exists
    exact h1.trans h2
  have hxX : x0 ≤ X := by
    obtain ⟨ω, h1, h2⟩ := (hx.and hX).exists
    exact h1.trans h2
  -- first step: `y` is constant
  have hyeq : y0 = Y := by
    by_contra hne
    have hlt : y0 < Y := lt_of_le_of_ne hyY hne
    let K : Set (ℝ × ℝ) := Icc 0 X ×ˢ Icc y0 Y
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKsub : K ⊆ {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := fun p hp => ⟨hp.1.1, hy0.trans hp.2.1⟩
    have c1 := S_cont (β := β) hα
    have c2 : ContinuousOn (fun p : ℝ × ℝ => S β α p.2 p.1) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
      (S_cont (β := α) hβ).comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
    let G : ℝ × ℝ → ℝ := fun p => min (S α β p.1 p.2 - S α β X Y) (S β α p.2 p.1 - S β α y0 X)
    have hG : ContinuousOn G K :=
      ((c1.mono hKsub).sub continuousOn_const).inf ((c2.mono hKsub).sub continuousOn_const)
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨(X, Y), ⟨hX0, le_rfl⟩, ⟨hyY, le_rfl⟩⟩ hG
    have hGp : G p < 0 := by
      have hp1 := hp.1; have hp2 := hp.2
      rcases hp2.2.lt_or_eq with h | h
      · refine (min_le_left _ _).trans_lt (sub_neg.2 ?_)
        exact (S_y hα hβ hp1.1 (hy0.trans hp2.1) h).trans_le (S_x hα hab hp1.1 hY0 hp1.2)
      · refine (min_le_right _ _).trans_lt (sub_neg.2 ?_)
        rw [h]
        have h1 : S β α Y p.1 ≤ S β α Y X := by
          rcases hp1.2.lt_or_eq with h | h
          · exact (S_y hβ hα hY0 hp1.1 h).le
          · rw [h]
        exact h1.trans_lt (S_x' hα hab hy0 hXpos hlt)
    set ε := - G p with hε
    have hεpos : 0 < ε := by linarith
    -- both extreme events have positive probability
    have e1 : P ((fun ω => S α β (x ω) (y ω)) ⁻¹' Ioi (S α β X Y - ε)) ≠ 0 := by
      have hc : ContinuousWithinAt (fun p : ℝ × ℝ => S α β p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (X, Y) :=
        c1 _ ⟨hX0, hY0⟩
      have hev := hc.eventually (lt_mem_nhds (show S α β X Y - ε < S α β X Y by linarith))
      obtain ⟨η, hη, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have h2 := corner hxy measurableSet_Ioi measurableSet_Ioi (hX' (X - η) (by linarith))
        (hY' (Y - η) (by linarith))
      intro h0
      refine h2 (measure_mono_null (t := (fun ω => S α β (x ω) (y ω)) ⁻¹' Ioi (S α β X Y - ε) ∪
        {ω | ¬ (((0 < x ω ∧ 0 < y ω) ∧ x ω ≤ X) ∧ y ω ≤ Y)}) ?_
        (measure_union_null h0 (ae_iff.1 ((hpos.and hX).and hY))))
      intro ω hω
      by_cases hq : ((0 < x ω ∧ 0 < y ω) ∧ x ω ≤ X) ∧ y ω ≤ Y
      · left
        have a1 : X - η < x ω := hω.1
        have a2 : Y - η < y ω := hω.2
        refine @hb (x ω, y ω) ⟨?_, hq.1.1.1.le, hq.1.1.2.le⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith [hq.1.2]⟩,
          ⟨by dsimp only; linarith, by dsimp only; linarith [hq.2]⟩⟩
      · exact Or.inr hq
    have e2 : P ((fun ω => S β α (y ω) (x ω)) ⁻¹' Ioi (S β α y0 X - ε)) ≠ 0 := by
      have hc : ContinuousWithinAt (fun p : ℝ × ℝ => S β α p.2 p.1) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (X, y0) :=
        c2 _ ⟨hX0, hy0⟩
      have hev := hc.eventually (lt_mem_nhds (show S β α y0 X - ε < S β α y0 X by linarith))
      obtain ⟨η, hη, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have h2 := corner hxy measurableSet_Ioi measurableSet_Iio (hX' (X - η) (by linarith))
        (hy' (y0 + η) (by linarith))
      intro h0
      refine h2 (measure_mono_null (t := (fun ω => S β α (y ω) (x ω)) ⁻¹' Ioi (S β α y0 X - ε) ∪
        {ω | ¬ (((0 < x ω ∧ 0 < y ω) ∧ x ω ≤ X) ∧ y0 ≤ y ω)}) ?_
        (measure_union_null h0 (ae_iff.1 ((hpos.and hX).and hy))))
      intro ω hω
      by_cases hq : ((0 < x ω ∧ 0 < y ω) ∧ x ω ≤ X) ∧ y0 ≤ y ω
      · left
        have a1 : X - η < x ω := hω.1
        have a2 : y ω < y0 + η := hω.2
        refine @hb (x ω, y ω) ⟨?_, hq.1.1.1.le, hq.1.1.2.le⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith [hq.1.2]⟩,
          ⟨by dsimp only; linarith [hq.2], by dsimp only; linarith⟩⟩
      · exact Or.inr hq
    obtain ⟨ω, ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩, h1, h2⟩ := meet hst measurableSet_Ioi measurableSet_Ioi e1 e2
      (((hpos.and hX).and hY).and hy)
    have hmem : (x ω, y ω) ∈ K := ⟨⟨hq1.1.le, hq2⟩, ⟨hq4, hq3⟩⟩
    have h3 : G (x ω, y ω) ≤ G p := hmax hmem
    have h4 : G p < G (x ω, y ω) := by
      refine lt_min ?_ ?_
      · have : S α β X Y - ε < S α β (x ω) (y ω) := h1
        dsimp only; linarith
      · have : S β α y0 X - ε < S β α (y ω) (x ω) := h2
        dsimp only; linarith
    linarith
  have hyc : ∀ᵐ ω ∂P, y ω = Y := by
    filter_upwards [hy, hY] with ω h1 h2
    exact le_antisymm h2 (hyeq ▸ h1)
  -- second step: `x` is constant
  have hYpos : 0 < Y := by
    obtain ⟨ω, h1, h2⟩ := (hpos.and hY).exists
    exact h1.2.trans_le h2
  have hxeq : x0 = X := by
    by_contra hne
    have hlt : x0 < X := lt_of_le_of_ne hxX hne
    obtain ⟨q, hq1, hq2⟩ := exists_between hlt
    have hq0 : 0 < q := hx0.trans_lt hq1
    have mono1 : ∀ u, q < u → S α β q Y < S α β u Y := by
      intro u hu
      refine lt_of_le_of_ne (S_x hα hab hq0.le hY0 hu.le) ?_
      intro h
      unfold S at h
      have : 0 < u := hq0.trans hu
      rw [div_eq_div_iff (by positivity) (by positivity)] at h
      have h2 : (β - α) * (u - q) * Y ^ 2 = 0 := by linear_combination -h
      have : 0 < (β - α) * (u - q) * Y ^ 2 :=
        mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hu)) (by positivity)
      linarith
    have e1 : P ((fun ω => S α β (x ω) (y ω)) ⁻¹' Ioi (S α β q Y)) ≠ 0 := by
      intro h0
      refine hX' q hq2 (measure_mono_null (t := (fun ω => S α β (x ω) (y ω)) ⁻¹' Ioi (S α β q Y) ∪
        {ω | ¬ y ω = Y}) ?_ (measure_union_null h0 (ae_iff.1 hyc)))
      intro ω hω
      by_cases h : y ω = Y
      · left; change S α β q Y < S α β (x ω) (y ω); rw [h]; exact mono1 _ hω
      · exact Or.inr h
    have e2 : P ((fun ω => S β α (y ω) (x ω)) ⁻¹' Iio (S β α Y q)) ≠ 0 := by
      intro h0
      refine hx' q hq1 (measure_mono_null (t := (fun ω => S β α (y ω) (x ω)) ⁻¹' Iio (S β α Y q) ∪
        {ω | ¬ (y ω = Y ∧ 0 ≤ x ω)}) ?_ (measure_union_null h0 (ae_iff.1 (hyc.and px))))
      intro ω hω
      by_cases h : y ω = Y ∧ 0 ≤ x ω
      · left; change S β α (y ω) (x ω) < S β α Y q; rw [h.1]; exact S_y hβ hα hY0 h.2 hω
      · exact Or.inr h
    obtain ⟨ω, ⟨h3, h4⟩, h1, h2⟩ := meet hst measurableSet_Ioi measurableSet_Iio e1 e2 (hyc.and px)
    have h1' : S α β q Y < S α β (x ω) Y := by rw [← h3]; rw [← h3] at h1; exact h1
    have h2' : S β α Y (x ω) < S β α Y q := by rw [← h3]; rw [← h3] at h2; exact h2
    rcases le_or_gt (x ω) q with h | h
    · exact absurd (S_x hα hab h4 hY0 h) (not_le.2 h1')
    · exact absurd (S_y hβ hα hY0 hq0.le h) (not_lt.2 h2'.le)
  refine ⟨X, Y, ?_, hyc⟩
  filter_upwards [hx, hX] with ω h1 h2
  exact le_antisymm h2 (hxeq ▸ h1)

lemma F_diag {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (a b : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    OMA.S_arxiv_2203_05404_c2.F α β (Matrix.diagonal a) (Matrix.diagonal b) =
      (Matrix.diagonal fun i => S α β (a i) (b i), Matrix.diagonal fun i => S β α (b i) (a i)) := by
  have key : ∀ (γ δ : ℝ) (u v : Fin r → ℝ), 0 < γ → (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      Matrix.diagonal v * (1 + γ • (Matrix.diagonal u * Matrix.diagonal v))⁻¹ *
        (1 + δ • (Matrix.diagonal u * Matrix.diagonal v)) = Matrix.diagonal fun i => S γ δ (u i) (v i) := by
    intro γ δ u v hγ hu hv
    have h1 : ∀ c : ℝ, (1 : Matrix (Fin r) (Fin r) ℝ) + c • (Matrix.diagonal u * Matrix.diagonal v) =
        Matrix.diagonal fun i => 1 + c * (u i * v i) := by
      intro c
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
        Matrix.diagonal_add]
      rfl
    have hne : ∀ i, 1 + γ * (u i * v i) ≠ 0 := by
      intro i
      have := hu i; have := hv i
      positivity
    have h2 : (Matrix.diagonal fun i => 1 + γ * (u i * v i))⁻¹ =
        Matrix.diagonal fun i => (1 + γ * (u i * v i))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (hne i)
    rw [h1, h1, h2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; unfold S; rw [div_eq_mul_inv]; ring
  unfold OMA.S_arxiv_2203_05404_c2.F
  rw [key α β a b hα ha hb, key β α b a hβ hb ha]

end KdvAux

open MeasureTheory ProbabilityTheory KdvAux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404_c2.main := by
  intro r α β hα hβ hne Ω _ P _ A B hA hB hpd hdiag ⟨M, hM⟩ hAB hST
  have hent : ∀ i j : Fin r, Measurable (fun X : Matrix (Fin r) (Fin r) ℝ => X i j) := fun i j =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hF : ∀ᵐ ω ∂P, ∀ i, (OMA.S_arxiv_2203_05404_c2.F α β (A ω) (B ω)).1 i i = S α β (A ω i i) (B ω i i) ∧
      (OMA.S_arxiv_2203_05404_c2.F α β (A ω) (B ω)).2 i i = S β α (B ω i i) (A ω i i) := by
    filter_upwards [hpd, hdiag] with ω h1 h2 i
    have e := F_diag hα hβ (fun i => A ω i i) (fun i => B ω i i) (fun i => h1.1.diag_pos)
      (fun i => h1.2.diag_pos)
    have e1 : Matrix.diagonal (fun i => A ω i i) = A ω := h2.1.diagonal_diag
    have e2 : Matrix.diagonal (fun i => B ω i i) = B ω := h2.2.diagonal_diag
    rw [e1, e2] at e
    rw [e]; simp
  have key : ∀ i, ∃ a b, (∀ᵐ ω ∂P, A ω i i = a) ∧ (∀ᵐ ω ∂P, B ω i i = b) := by
    intro i
    have hpos : ∀ᵐ ω ∂P, 0 < A ω i i ∧ 0 < B ω i i := by
      filter_upwards [hpd] with ω h using ⟨h.1.diag_pos, h.2.diag_pos⟩
    have hM' : ∀ᵐ ω ∂P, A ω i i ≤ M ∧ B ω i i ≤ M := by filter_upwards [hM] with ω h using h i
    have hxy : IndepFun (fun ω => A ω i i) (fun ω => B ω i i) P := hAB.comp (hent i i) (hent i i)
    have hst : IndepFun (fun ω => S α β (A ω i i) (B ω i i)) (fun ω => S β α (B ω i i) (A ω i i)) P := by
      refine (hST.comp (hent i i) (hent i i)).congr ?_ ?_
      · filter_upwards [hF] with ω h using (h i).1
      · filter_upwards [hF] with ω h using (h i).2
    rcases lt_or_gt_of_ne hne with h | h
    · exact scalar hα h _ _ hpos hM' hxy hst
    · obtain ⟨a, b, h1, h2⟩ := scalar hβ h _ _ (hpos.mono fun _ h => h.symm)
        (hM'.mono fun _ h => h.symm) hxy.symm hst.symm
      exact ⟨b, a, h2, h1⟩
  choose a b ha hb using key
  refine ⟨Matrix.diagonal a, Matrix.diagonal b, ?_, ?_⟩
  · filter_upwards [hdiag, ae_all_iff.2 ha] with ω h1 h2
    rw [← h1.1.diagonal_diag]; congr 1; ext i; exact h2 i
  · filter_upwards [hdiag, ae_all_iff.2 hb] with ω h1 h2
    rw [← h1.2.diagonal_diag]; congr 1; ext i; exact h2 i
