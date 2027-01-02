import OMAStatements.S_arxiv_2110_09711_c2
import Mathlib

namespace SpongeAux
open OMA.S_arxiv_2110_09711_c2 Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-- Iterated covers by boxes: total volume `ρ ^ k`, sides at least `c ^ k * L`. -/
lemma boxes {d : ℕ} {A : Type} [Fintype A] (r t : A → Fin d → ℝ) (c : ℝ) (hc : 0 < c)
    (hr : ∀ a i, c ≤ r a i) (K : Set (Fin d → ℝ))
    (h : K ⊆ ⋃ a, (fun x i => t a i + r a i * x i) '' K) (p0 : Fin d → ℝ) (L : ℝ)
    (hK : ∀ x ∈ K, ∀ i, p0 i ≤ x i ∧ x i ≤ p0 i + L) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (p q : ι → Fin d → ℝ), (∀ j i, c ^ k ≤ q j i) ∧
      (∑ j, ∏ i, q j i) = (∑ a, ∏ i, r a i) ^ k ∧
      ∀ x ∈ K, ∃ j, ∀ i, p j i ≤ x i ∧ x i ≤ p j i + q j i * L := by
  induction k with
  | zero => exact ⟨Unit, inferInstance, fun _ => p0, fun _ _ => 1, by simp, by simp,
      fun x hx => ⟨(), by simpa using hK x hx⟩⟩
  | succ k ih =>
    obtain ⟨ι, hι, p, q, h1, h2, h3⟩ := ih
    refine ⟨A × ι, inferInstance, fun j i => t j.1 i + r j.1 i * p j.2 i,
      fun j i => r j.1 i * q j.2 i, ?_, ?_, ?_⟩
    · rintro ⟨a, j⟩ i
      rw [pow_succ']
      exact mul_le_mul (hr a i) (h1 j i) (by positivity) (hc.le.trans (hr a i))
    · simp_rw [Finset.prod_mul_distrib]
      rw [Fintype.sum_prod_type, pow_succ', ← h2, Finset.sum_mul_sum]
    · intro x hx
      obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 (h hx)
      obtain ⟨j, hj⟩ := h3 y hy
      refine ⟨(a, j), fun i => ?_⟩
      have hra : 0 < r a i := hc.trans_le (hr a i)
      have := hj i
      constructor
      · have := mul_le_mul_of_nonneg_left this.1 hra.le
        dsimp only; linarith
      · have := mul_le_mul_of_nonneg_left this.2 hra.le
        dsimp only; linarith

lemma upper {d : ℕ} {A : Type} [Fintype A] (r t : A → Fin d → ℝ) (c : ℝ) (hc : 0 < c)
    (hc1 : c < 1) (hr : ∀ a i, c ≤ r a i) (K : Set (Fin d → ℝ)) (hKc : IsCompact K)
    (h : K ⊆ ⋃ a, (fun x i => t a i + r a i * x i) '' K) (s : ℝ≥0)
    (hq : (∑ a, ∏ i, r a i) * c ^ ((s : ℝ) - d) < 1) : dimH K ≤ s := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ i, -R ≤ x i ∧ x i ≤ -R + 2 * R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    refine ⟨max R 1, by positivity, fun x hx i => ?_⟩
    have := (norm_le_pi_norm x i).trans ((hR x hx).trans (le_max_left R 1))
    rw [Real.norm_eq_abs, abs_le] at this
    constructor <;> linarith [this.1, this.2]
  set L := 2 * R with hL
  have hL0 : 0 < L := by positivity
  choose ι hι p q h1 h2 h3 using boxes r t c hc hr K h (fun _ => -R) L hR
  set ρ := ∑ a, ∏ i, r a i with hρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun a _ => Finset.prod_nonneg fun i _ => hc.le.trans (hr a i)
  have hqpos : ∀ k j i, 0 < q k j i := fun k j i => (pow_pos hc k).trans_le (h1 k j i)
  let J : ℕ → Type := fun k => Σ j : ι k, ∀ i, Fin (⌊q k j i / c ^ k⌋₊ + 1)
  let T : ∀ k, J k → Set (Fin d → ℝ) := fun k u =>
    Icc (fun i => p k u.1 i + (u.2 i : ℕ) * (c ^ k * L))
      (fun i => p k u.1 i + (u.2 i : ℕ) * (c ^ k * L) + c ^ k * L)
  have hdiam : ∀ k u, Metric.ediam (T k u) ≤ ENNReal.ofReal (c ^ k * L) := by
    intro k u
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff (by positivity)).2 fun i => ?_)
    rw [Real.dist_eq, abs_le]
    have a1 := hx.1 i; have a2 := hx.2 i; have a3 := hy.1 i; have a4 := hy.2 i
    dsimp only at a1 a2 a3 a4
    constructor <;> linarith
  have hcov : ∀ k, K ⊆ ⋃ u, T k u := by
    intro k x hx
    obtain ⟨j, hj⟩ := h3 k x hx
    have hck : 0 < c ^ k * L := by positivity
    have hnn : ∀ i, 0 ≤ (x i - p k j i) / (c ^ k * L) := fun i =>
      div_nonneg (by linarith [(hj i).1]) hck.le
    refine mem_iUnion.2 ⟨⟨j, fun i => ⟨⌊(x i - p k j i) / (c ^ k * L)⌋₊, ?_⟩⟩, ?_, ?_⟩
    · refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      rw [div_le_div_iff₀ hck (by positivity)]
      have := (hj i).2
      have h5 : 0 < c ^ k := by positivity
      nlinarith
    · intro i
      have := Nat.floor_le (hnn i)
      rw [le_div_iff₀ hck] at this
      dsimp only; linarith
    · intro i
      have := Nat.lt_floor_add_one ((x i - p k j i) / (c ^ k * L))
      rw [div_lt_iff₀ hck] at this
      dsimp only; linarith
  have hsum : ∀ k, ∑ u, Metric.ediam (T k u) ^ (s : ℝ) ≤
      ENNReal.ofReal ((2 ^ d * L ^ (s : ℝ)) * (ρ * c ^ ((s : ℝ) - d)) ^ k) := by
    intro k
    have hck : 0 < c ^ k := by positivity
    calc ∑ u, Metric.ediam (T k u) ^ (s : ℝ)
        ≤ ∑ u : J k, ENNReal.ofReal ((c ^ k * L) ^ (s : ℝ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (NNReal.coe_nonneg s)]
          exact ENNReal.rpow_le_rpow (hdiam k u) (NNReal.coe_nonneg s)
      _ = ENNReal.ofReal ((Fintype.card (J k) : ℝ) * (c ^ k * L) ^ (s : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (Fintype.card (J k) : ℝ) ≤ 2 ^ d * ρ ^ k * (c ^ k)⁻¹ ^ d := by
            have e : (Fintype.card (J k) : ℝ) =
                ∑ j : ι k, ∏ i, ((⌊q k j i / c ^ k⌋₊ : ℝ) + 1) := by
              simp only [J, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin]
              push_cast; rfl
            rw [e, ← h2 k, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ => ?_
            calc ∏ i, ((⌊q k j i / c ^ k⌋₊ : ℝ) + 1) ≤ ∏ i, (2 * q k j i * (c ^ k)⁻¹) := by
                  refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
                  have a1 := Nat.floor_le (div_nonneg (hqpos k j i).le hck.le)
                  have a2 : 1 ≤ q k j i / c ^ k := (one_le_div hck).2 (h1 k j i)
                  rw [mul_assoc, ← div_eq_mul_inv]; linarith
              _ = _ := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; simp
          have hpow : (c ^ k * L) ^ (s : ℝ) = (c ^ (s : ℝ)) ^ k * L ^ (s : ℝ) := by
            rw [Real.mul_rpow hck.le hL0.le, ← Real.rpow_natCast c k, ← Real.rpow_mul hc.le,
              mul_comm (k : ℝ), Real.rpow_mul hc.le, Real.rpow_natCast]
          have hsub : c ^ ((s : ℝ) - d) = c ^ (s : ℝ) * (c ^ d)⁻¹ := by
            rw [Real.rpow_sub hc, Real.rpow_natCast, div_eq_mul_inv]
          calc _ ≤ (2 ^ d * ρ ^ k * (c ^ k)⁻¹ ^ d) * (c ^ k * L) ^ (s : ℝ) := by gcongr
            _ = _ := by
              rw [hpow, hsub, mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k d]
              ring
  have hρc : 0 ≤ ρ * c ^ ((s : ℝ) - d) := mul_nonneg hρ0 (Real.rpow_nonneg hc.le _)
  have hlim : Tendsto (fun k => ENNReal.ofReal ((2 ^ d * L ^ (s : ℝ)) * (ρ * c ^ ((s : ℝ) - d)) ^ k))
      atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρc hq).const_mul (2 ^ d * L ^ (s : ℝ)))
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have hlim2 : Tendsto (fun k => ENNReal.ofReal (c ^ k * L)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1).mul_const L
    rw [zero_mul] at this
    simpa using ENNReal.tendsto_ofReal this
  have hH : μH[(s : ℝ)] K = 0 := by
    refine le_antisymm ?_ zero_le
    calc μH[(s : ℝ)] K ≤ liminf (fun k => ∑ u, Metric.ediam (T k u) ^ (s : ℝ)) atTop :=
          Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) K _ hlim2 T
            (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
      _ ≤ liminf (fun k => ENNReal.ofReal ((2 ^ d * L ^ (s : ℝ)) * (ρ * c ^ ((s : ℝ) - d)) ^ k)) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum)
      _ = 0 := hlim.liminf_eq
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [hH]; simp)

section basics
variable {d : ℕ} (B : Slicing d)

lemma len_pos (i : Fin d) (a : Fin (B.n i)) : 0 < B.len i a := by
  have := B.mono i (Fin.castSucc_lt_succ (i := a)); unfold Slicing.len; linarith

lemma sum_len (i : Fin d) : ∑ a, B.len i a = 1 := by
  have := Fin.sum_univ_succ (B.cut i)
  have h2 := Fin.sum_univ_castSucc (B.cut i)
  unfold Slicing.len
  rw [Finset.sum_sub_distrib]
  have h0 := B.cut_zero i; have h1 := B.cut_last i
  linarith

lemma len_lt_one (i : Fin d) (a : Fin (B.n i)) : B.len i a < 1 := by
  have h2 := B.two_le i
  obtain ⟨b, hb⟩ : ∃ b : Fin (B.n i), b ≠ a := by
    have : Nontrivial (Fin (B.n i)) := Fin.nontrivial_iff_two_le.2 h2
    exact exists_ne a
  have := Finset.sum_erase_add Finset.univ (B.len i) (Finset.mem_univ a)
  rw [sum_len] at this
  have h3 : B.len i b ≤ ∑ x ∈ Finset.univ.erase a, B.len i x :=
    Finset.single_le_sum (fun x _ => (len_pos B i x).le) (by simp [hb])
  have := len_pos B i b
  linarith

lemma sum_vol : ∑ a : B.Digit, ∏ i, B.len i (a i) = 1 := by
  have := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Fin (B.n i)))) (fun i a => B.len i a)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp [sum_len]

lemma exists_bounds [Nonempty (Fin d)] : ∃ c b : ℝ, 0 < c ∧ c < 1 ∧ b < 1 ∧ 0 ≤ b ∧
    ∀ i a, c ≤ B.len i a ∧ B.len i a ≤ b := by
  have : ∀ i, Nonempty (Fin (B.n i)) := fun i => ⟨⟨0, by have := B.two_le i; omega⟩⟩
  have : Nonempty (Σ i, Fin (B.n i)) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  let f : (Σ i, Fin (B.n i)) → ℝ := fun x => B.len x.1 x.2
  obtain ⟨x, hx⟩ := Finite.exists_min f
  obtain ⟨y, hy⟩ := Finite.exists_max f
  exact ⟨f x, f y, len_pos _ _ _, len_lt_one _ _ _, len_lt_one _ _ _, (len_pos _ _ _).le,
    fun i a => ⟨hx ⟨i, a⟩, hy ⟨i, a⟩⟩⟩

lemma cube_cover (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1) :
    ∃ a : B.Digit, ∃ y ∈ Icc (0 : Fin d → ℝ) 1, B.map a y = x := by
  have key : ∀ i, ∃ a : Fin (B.n i), B.cut i a.castSucc ≤ x i ∧ x i ≤ B.cut i a.succ := by
    intro i
    have h2 := B.two_le i
    let S := Finset.univ.filter (fun a : Fin (B.n i) => B.cut i a.castSucc ≤ x i)
    have hS : S.Nonempty := ⟨⟨0, by omega⟩, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (le_of_eq (B.cut_zero i)).trans (hx.1 i)⟩
    have hm := S.max'_mem hS
    refine ⟨S.max' hS, (Finset.mem_filter.1 hm).2, ?_⟩
    by_contra hlt
    push Not at hlt
    by_cases hlast : ((S.max' hS : Fin (B.n i)) : ℕ) + 1 = B.n i
    · have : (S.max' hS).succ = Fin.last (B.n i) := Fin.ext (by simpa using hlast)
      rw [this, B.cut_last] at hlt
      exact absurd (hx.2 i) (not_le.2 hlt)
    · have hl : ((S.max' hS : Fin (B.n i)) : ℕ) + 1 < B.n i := by
        have := (S.max' hS).2; omega
      have h3 : (⟨(S.max' hS : ℕ) + 1, hl⟩ : Fin (B.n i)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt.le
      have := S.le_max' _ h3
      rw [Fin.le_def] at this
      simp at this
  choose a ha using key
  refine ⟨a, fun i => (x i - B.cut i (a i).castSucc) / B.len i (a i), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [(ha i).1]) (len_pos B i _).le
  · refine (div_le_one (len_pos B i _)).2 ?_
    unfold Slicing.len; linarith [(ha i).2]
  · ext i
    have := (len_pos B i (a i)).ne'
    unfold Slicing.map; field_simp; ring

lemma full_cube [Nonempty (Fin d)] (K : Set (Fin d → ℝ)) (hK : IsSponge B univ K) :
    Icc (0 : Fin d → ℝ) 1 ⊆ K := by
  obtain ⟨hKc, hne, hinv⟩ := hK
  obtain ⟨c, b, -, -, hb1, hb0, hcb⟩ := exists_bounds B
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (Metric.continuous_infDist_pt K).continuousOn
  have hle : Metric.infDist z K ≤ b * Metric.infDist z K := by
    obtain ⟨a, y, hy, rfl⟩ := cube_cover B z hz
    obtain ⟨w, hw, hyw⟩ := hKc.exists_infDist_eq_dist hne y
    have h1 : B.map a w ∈ K := by
      rw [hinv]; exact mem_iUnion₂.2 ⟨a, mem_univ _, w, hw, rfl⟩
    calc Metric.infDist (B.map a y) K ≤ dist (B.map a y) (B.map a w) := Metric.infDist_le_dist_of_mem h1
      _ ≤ b * dist y w := by
        refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
        have : B.map a y i - B.map a w i = B.len i (a i) * (y i - w i) := by
          unfold Slicing.map; ring
        rw [Real.dist_eq, this, abs_mul, abs_of_pos (len_pos _ _ _), ← Real.dist_eq]
        exact mul_le_mul (hcb i (a i)).2 (dist_le_pi_dist y w i) dist_nonneg hb0
      _ = b * Metric.infDist y K := by rw [hyw]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmax hy) hb0
  have h0 : Metric.infDist z K ≤ 0 := by nlinarith [Metric.infDist_nonneg (x := z) (s := K)]
  intro x hx
  rw [hKc.isClosed.mem_iff_infDist_zero hne]
  exact le_antisymm ((hmax hx).trans h0) Metric.infDist_nonneg

lemma full_dim [Nonempty (Fin d)] (K : Set (Fin d → ℝ)) (hK : IsSponge B univ K) : (d : ℝ≥0∞) ≤ dimH K := by
  refine le_trans (le_of_eq ?_) (dimH_mono (full_cube B K hK))
  rw [Real.dimH_of_nonempty_interior]
  · simp
  · refine ⟨fun _ => 1/2, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    exact pi_Icc_mem_nhds' (fun i => by norm_num) (fun i => by norm_num)

end basics

section lower
variable {d N : ℕ} {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  (dig : A → Fin d → Fin N)

/-- the coding map -/
noncomputable def code (ω : ℕ → A) : Fin d → ℝ := fun i => Real.ofDigits (fun k => dig (ω k) i)

/-- the level-`k` cube of a code, as an integer vector -/
def cell : ℕ → (ℕ → A) → Fin d → ℕ
  | 0, _ => fun _ => 0
  | k + 1, ω => fun i => N * cell k ω i + dig (ω k) i

lemma cell_sum (hN : 0 < N) (k : ℕ) (ω : ℕ → A) (i : Fin d) :
    (N : ℝ) ^ k * ∑ j ∈ Finset.range k, Real.ofDigitsTerm (fun k => dig (ω k) i) j = cell dig k ω i := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [cell]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ', mul_assoc, ih]
    simp only [cell, Real.ofDigitsTerm]
    push_cast
    field_simp
    try ring

lemma cell_code (hN : 0 < N) (k : ℕ) (ω : ℕ → A) (i : Fin d) :
    (cell dig k ω i : ℝ) ≤ N ^ k * code dig ω i ∧ (N : ℝ) ^ k * code dig ω i ≤ cell dig k ω i + 1 := by
  have hN' : 0 < (N : ℝ) := by positivity
  unfold code
  rw [Real.ofDigits_eq_sum_add_ofDigits _ k, mul_add, cell_sum dig hN, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  constructor
  · linarith [Real.ofDigits_nonneg (fun j => dig (ω (j + k)) i)]
  · linarith [Real.ofDigits_le_one (fun j => dig (ω (j + k)) i)]

lemma cell_inj (hinj : Function.Injective dig) (k : ℕ) (ω ω' : ℕ → A)
    (h : cell dig k ω = cell dig k ω') : ∀ j < k, ω j = ω' j := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    have h1 : ∀ i, N * cell dig k ω i + dig (ω k) i = N * cell dig k ω' i + dig (ω' k) i :=
      fun i => congrFun h i
    have h2 : ∀ i, dig (ω k) i = dig (ω' k) i := by
      intro i
      have := congrArg (· % N) (h1 i)
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (dig (ω k) i).2,
        Nat.mod_eq_of_lt (dig (ω' k) i).2] at this
      exact Fin.ext this
    have h3 : cell dig k ω = cell dig k ω' := by
      ext i
      have := h1 i
      rw [h2 i] at this
      have hN : 0 < N := (Nat.zero_le _).trans_lt (dig (ω k) i).2
      exact Nat.eq_of_mul_eq_mul_left hN (by omega)
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih h3 j hj
    · exact hinj (funext h2)

lemma code_measurable : Measurable (code dig) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => ∑ j ∈ Finset.range n, Real.ofDigitsTerm (fun k => dig (ω k) i) j) ?_ ?_
  · intro n
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_of_finite (fun a : A => ((dig a i : ℕ) : ℝ) * ((N : ℝ) ^ (j + 1))⁻¹)).comp
      (measurable_pi_apply j)
  · rw [tendsto_pi_nhds]
    intro ω
    exact Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat

/-- the uniform Bernoulli measure -/
noncomputable def bern (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] : Measure (ℕ → A) :=
  Measure.infinitePi (fun _ => (PMF.uniformOfFintype A).toMeasure)

lemma bern_cyl (k : ℕ) (ω : ℕ → A) :
    bern A {ω' | ∀ j < k, ω' j = ω j} = ((Fintype.card A : ℝ≥0∞)⁻¹) ^ k := by
  have : {ω' : ℕ → A | ∀ j < k, ω' j = ω j} =
      Set.pi (Finset.range k : Finset ℕ) (fun j => ({ω j} : Set A)) := by
    ext ω'; simp [Set.mem_pi]
  rw [this, bern, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  have h1 : ∀ a : A, (PMF.uniformOfFintype A).toMeasure {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    intro a
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), PMF.uniformOfFintype_apply]
  simp_rw [h1]; simp

lemma bern_ball (hN : 0 < N) (hinj : Function.Injective dig) (k : ℕ) (U : Set (Fin d → ℝ))
    (hU : Metric.ediam U ≤ ENNReal.ofReal (((N : ℝ) ^ k)⁻¹)) :
    bern A (code dig ⁻¹' U) ≤ (5 : ℝ≥0∞) ^ d * ((Fintype.card A : ℝ≥0∞)⁻¹) ^ k := by
  classical
  have hN' : 0 < (N : ℝ) := by positivity
  rcases (code dig ⁻¹' U).eq_empty_or_nonempty with he | ⟨ω0, h0⟩
  · rw [he]; simp
  let V : Finset (Fin d → ℕ) := Fintype.piFinset
    (fun i => Finset.Icc (cell dig k ω0 i - 2) (cell dig k ω0 i + 2))
  have hV : (V.card : ℝ≥0∞) ≤ 5 ^ d := by
    have : V.card ≤ 5 ^ d := by
      rw [Fintype.card_piFinset]
      calc _ ≤ ∏ _i : Fin d, 5 := Finset.prod_le_prod' fun i _ => by rw [Nat.card_Icc]; omega
        _ = _ := by simp
    exact_mod_cast this
  have hsub : code dig ⁻¹' U ⊆ ⋃ v ∈ V, {ω | cell dig k ω = v} := by
    intro ω hω
    refine mem_iUnion₂.2 ⟨cell dig k ω, Fintype.mem_piFinset.2 fun i => ?_, rfl⟩
    have h1 : edist (code dig ω) (code dig ω0) ≤ ENNReal.ofReal (((N : ℝ) ^ k)⁻¹) :=
      (Metric.edist_le_ediam_of_mem (show code dig ω ∈ U from hω) (show code dig ω0 ∈ U from h0)).trans hU
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 := (dist_le_pi_dist (code dig ω) (code dig ω0) i).trans h1
    rw [Real.dist_eq, abs_le] at h2
    have hp : 0 < (N : ℝ) ^ k := by positivity
    have h3 : (N : ℝ) ^ k * (((N : ℝ) ^ k)⁻¹) = 1 := mul_inv_cancel₀ hp.ne'
    have h4 := mul_le_mul_of_nonneg_left h2.1 hp.le
    have h5 := mul_le_mul_of_nonneg_left h2.2 hp.le
    have a1 := cell_code dig hN k ω i
    have a2 := cell_code dig hN k ω0 i
    have b1 : (cell dig k ω i : ℝ) ≤ cell dig k ω0 i + 2 := by nlinarith
    have b2 : (cell dig k ω0 i : ℝ) ≤ cell dig k ω i + 2 := by nlinarith
    have c1 : cell dig k ω i ≤ cell dig k ω0 i + 2 := by exact_mod_cast b1
    have c2 : cell dig k ω0 i ≤ cell dig k ω i + 2 := by exact_mod_cast b2
    rw [Finset.mem_Icc]; omega
  calc bern A (code dig ⁻¹' U) ≤ ∑ v ∈ V, bern A {ω | cell dig k ω = v} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ v ∈ V, ((Fintype.card A : ℝ≥0∞)⁻¹) ^ k := by
        refine Finset.sum_le_sum fun v _ => ?_
        rcases {ω | cell dig k ω = v}.eq_empty_or_nonempty with he | ⟨ω1, h1⟩
        · rw [he]; simp
        · rw [← bern_cyl k ω1]
          refine measure_mono fun ω hω => cell_inj dig hinj k ω ω1 ?_
          exact (show cell dig k ω = v from hω).trans (show cell dig k ω1 = v from h1).symm
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

lemma code_mem (hN : 2 ≤ N) (K : Set (Fin d → ℝ)) (hKc : IsCompact K) (hne : K.Nonempty)
    (hK : ∀ a, ∀ y ∈ K, (fun i => ((dig a i : ℕ) + y i) / (N : ℝ)) ∈ K) (ω : ℕ → A) :
    code dig ω ∈ K := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN' : 0 < (N : ℝ) := by linarith
  have key : ∀ k, ∀ y ∈ K, (fun i => ((cell dig k ω i : ℝ) + y i) / (N : ℝ) ^ k) ∈ K := by
    intro k
    induction k with
    | zero => intro y hy; simpa [cell] using hy
    | succ k ih =>
      intro y hy
      convert! ih _ (hK (ω k) y hy) using 2 with i
      simp only [cell]; push_cast; field_simp; ring
  obtain ⟨y, hy⟩ := hne
  refine hKc.isClosed.mem_of_tendsto (f := fun k i => ((cell dig k ω i : ℝ) + y i) / (N : ℝ) ^ k)
    (b := atTop) ?_ (Eventually.of_forall fun k => key k y hy)
  rw [tendsto_pi_nhds]
  intro i
  have h1 : Tendsto (fun k : ℕ => (|y i| + 1) * ((N : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hN1)).const_mul (|y i| + 1)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h1
  have hp : 0 < (N : ℝ) ^ k := by positivity
  have a1 := cell_code dig (by omega) k ω i
  have e : ((cell dig k ω i : ℝ) + y i) / (N : ℝ) ^ k - code dig ω i =
      (cell dig k ω i - N ^ k * code dig ω i + y i) * ((N : ℝ)⁻¹) ^ k := by
    rw [inv_pow]; field_simp; ring
  rw [Real.dist_eq, e, abs_mul, abs_of_pos (by positivity : 0 < ((N : ℝ)⁻¹) ^ k)]
  gcongr
  rw [abs_le]
  constructor
  · linarith [a1.1, a1.2, neg_abs_le (y i)]
  · linarith [a1.1, a1.2, le_abs_self (y i)]

lemma lower (hN : 2 ≤ N) (hinj : Function.Injective dig) (hA : 2 ≤ Fintype.card A)
    (K : Set (Fin d → ℝ)) (hKc : IsCompact K) (hne : K.Nonempty)
    (hK : ∀ a, ∀ y ∈ K, (fun i => ((dig a i : ℕ) + y i) / (N : ℝ)) ∈ K) (s : ℝ≥0)
    (hs : (N : ℝ) ^ (s : ℝ) = Fintype.card A) : (s : ℝ≥0∞) ≤ dimH K := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN' : 0 < (N : ℝ) := by linarith
  set m := Fintype.card A with hm
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by simp; omega
  have hmpos : 0 < (m : ℝ) := by positivity
  set C : ℝ≥0∞ := 5 ^ d * m with hC
  have hC0 : C ≠ 0 := by simp [hC]; omega
  have hCt : C ≠ ∞ := by
    rw [hC]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (by simp)
  have hball : ∀ U : Set (Fin d → ℝ), Metric.ediam U ≤ 1 →
      bern A (code dig ⁻¹' U) ≤ C * Metric.ediam U ^ (s : ℝ) := by
    intro U hU
    rcases eq_or_ne (Metric.ediam U) 0 with h0 | h0
    · have : bern A (code dig ⁻¹' U) ≤ 0 := by
        have ht : Tendsto (fun k : ℕ => (5 : ℝ≥0∞) ^ d * ((m : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) := by
          have h1 : (m : ℝ≥0∞)⁻¹ < 1 := by
            rw [ENNReal.inv_lt_one]; exact_mod_cast hA
          simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1)
            (Or.inr (ENNReal.pow_ne_top (by simp)) : _ ∨ (5 : ℝ≥0∞) ^ d ≠ ∞)
        exact ge_of_tendsto' ht fun k => bern_ball dig (by omega) hinj k U (by rw [h0]; exact zero_le)
      exact this.trans zero_le
    · have hfin : Metric.ediam U ≠ ∞ := (hU.trans_lt ENNReal.one_lt_top).ne
      set δ := (Metric.ediam U).toReal with hδ
      have hδ0 : 0 < δ := ENNReal.toReal_pos h0 hfin
      have hδ1 : δ ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hU; simpa using this
      have hδe : Metric.ediam U = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hfin).symm
      obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hδ0 hδ1 (inv_pos.2 hN')
        (inv_lt_one_of_one_lt₀ hN1)
      refine (bern_ball dig (by omega) hinj k U ?_).trans ?_
      · rw [hδe]; exact ENNReal.ofReal_le_ofReal (by rw [← inv_pow]; exact hk2)
      · rw [hC, mul_assoc]
        gcongr
        have hr : ((m : ℝ)⁻¹) ^ k ≤ m * δ ^ (s : ℝ) := by
          have h1 : (((N : ℝ)⁻¹) ^ (k + 1)) ^ (s : ℝ) ≤ δ ^ (s : ℝ) :=
            Real.rpow_le_rpow (by positivity) hk1.le s.2
          have h2 : (((N : ℝ)⁻¹) ^ (k + 1)) ^ (s : ℝ) = ((m : ℝ)⁻¹) ^ (k + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.inv_rpow hN'.le, hs, Real.rpow_natCast]
          rw [h2] at h1
          calc ((m : ℝ)⁻¹) ^ k = m * ((m : ℝ)⁻¹) ^ (k + 1) := by rw [pow_succ]; field_simp
            _ ≤ _ := by gcongr
        have := ENNReal.ofReal_le_ofReal hr
        rw [ENNReal.ofReal_mul hmpos.le, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos hmpos, ENNReal.ofReal_natCast] at this
        rw [hδe, ENNReal.ofReal_rpow_of_pos hδ0]
        exact this
  have hmeas := code_measurable dig
  have hle : C⁻¹ • (bern A).map (code dig) ≤ μH[(s : ℝ)] := by
    refine Measure.le_hausdorffMeasure (s : ℝ) _ 1 one_pos fun U hU => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hC0 hCt]
    calc (bern A).map (code dig) U ≤ (bern A).map (code dig) (closure U) := measure_mono subset_closure
      _ = bern A (code dig ⁻¹' closure U) := Measure.map_apply hmeas isClosed_closure.measurableSet
      _ ≤ C * Metric.ediam (closure U) ^ (s : ℝ) := hball _ (by rwa [Metric.ediam_closure])
      _ = _ := by rw [Metric.ediam_closure]
  refine le_dimH_of_hausdorffMeasure_ne_zero (ne_of_gt ?_)
  refine lt_of_lt_of_le ?_ (hle K)
  rw [Measure.smul_apply, Measure.map_apply hmeas hKc.isClosed.measurableSet]
  have : code dig ⁻¹' K = univ := eq_univ_of_forall fun ω => code_mem dig hN K hKc hne hK ω
  have hprob : IsProbabilityMeasure (bern A) := by unfold bern; infer_instance
  rw [this, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_pos.2 hCt

end lower

end SpongeAux

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_09711_c2.main := by
  classical
  intro d B D D' K K' hK hK' hss hcase
  have hD'ne : D'.Nonempty := by
    rcases D'.eq_empty_or_nonempty with h | h
    · obtain ⟨-, ⟨x, hx⟩, h2⟩ := hK'
      rw [h2, h] at hx; simp at hx
    · exact h
  obtain ⟨a0, ha0, ha0'⟩ := Set.exists_of_ssubset hss
  obtain ⟨a1, ha1⟩ := hD'ne
  have hd : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ha0' (by rwa [Subsingleton.elim a0 a1])
  have hd0 : 0 < d := Fin.pos_iff_nonempty.2 hd
  have hcov : K' ⊆ ⋃ a : D', (fun (x : Fin d → ℝ) i =>
      B.cut i (a.1 i).castSucc + B.len i (a.1 i) * x i) '' K' := by
    intro x hx
    rw [hK'.2.2] at hx
    obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨⟨a, ha⟩, h⟩
  rcases hcase with hfull | ⟨N, hlen⟩
  · subst hfull
    have hdim := SpongeAux.full_dim B K hK
    refine lt_of_lt_of_le ?_ hdim
    obtain ⟨c, b, hc, hc1, -, -, hcb⟩ := SpongeAux.exists_bounds B
    set ρ := ∑ a : D', ∏ i, B.len i (a.1 i) with hρ
    have hvol : ∀ a : B.Digit, 0 < ∏ i, B.len i (a i) :=
      fun a => Finset.prod_pos fun i _ => SpongeAux.len_pos B i _
    have hρ1 : ρ < 1 := by
      rw [← SpongeAux.sum_vol B, hρ, ← Finset.sum_subtype D'.toFinset (fun x => Set.mem_toFinset)
        (fun a : B.Digit => ∏ i, B.len i (a i))]
      refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ a0) ?_ (hvol a0)
        (fun j _ _ => (hvol j).le)
      simpa using ha0'
    have ht : Tendsto (fun s : ℝ => ρ * c ^ (s - d)) (𝓝 (d : ℝ)) (𝓝 (ρ * c ^ ((d : ℝ) - d))) := by
      refine Tendsto.const_mul _ ?_
      exact ((Real.continuous_const_rpow hc.ne').comp (continuous_id.sub continuous_const)).tendsto _
    rw [sub_self, Real.rpow_zero, mul_one] at ht
    have he := (ht.eventually (gt_mem_nhds hρ1)).filter_mono (nhdsWithin_le_nhds (s := Set.Iio (d : ℝ)))
    have he2 : ∀ᶠ s : ℝ in 𝓝[<] (d : ℝ), 0 < s ∧ s < d :=
      Ioo_mem_nhdsLT (by exact_mod_cast hd0)
    obtain ⟨s, hs1, hs2, hs3⟩ := (he.and he2).exists
    have := SpongeAux.upper (A := D') (fun a i => B.len i (a.1 i))
      (fun a i => B.cut i (a.1 i).castSucc) c hc hc1 (fun a i => (hcb i (a.1 i)).1) K' hK'.1 hcov
      s.toNNReal (by rw [Real.coe_toNNReal _ hs2.le]; exact hs1)
    refine this.trans_lt ?_
    have h4 : s.toNNReal < (d : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs2.le]; simpa using hs3
    exact_mod_cast h4
  · have hn : ∀ i, (B.n i : ℝ) * (1 / N) = 1 := by
      intro i
      have := SpongeAux.sum_len B i
      simp_rw [hlen] at this
      simpa using this
    have hN0 : (N : ℝ) ≠ 0 := by
      intro h; have := hn hd.some; rw [h] at this; simp at this
    have hnN : ∀ i, B.n i = N := by
      intro i
      have := hn i
      field_simp at this
      exact_mod_cast this
    have hN2 : 2 ≤ N := by rw [← hnN hd.some]; exact B.two_le _
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
    have hNpos : (0 : ℝ) < N := by linarith
    have hcut : ∀ i (k : ℕ) (hk : k < B.n i + 1), B.cut i ⟨k, hk⟩ = k / N := by
      intro i k
      induction k with
      | zero => intro hk; simpa using B.cut_zero i
      | succ k ih =>
        intro hk
        have h1 := hlen i ⟨k, by omega⟩
        have h2 := ih (by omega)
        have h3 : B.cut i ⟨k + 1, hk⟩ - B.cut i ⟨k, by omega⟩ = 1 / N := h1
        rw [h2] at h3
        push_cast
        rw [add_div]; linarith
    have hmap : ∀ (a : B.Digit) (x : Fin d → ℝ) i, B.map a x i = ((a i : ℕ) + x i) / N := by
      intro a x i
      have : B.cut i (a i).castSucc = (a i : ℕ) / N := hcut i (a i) _
      unfold OMA.S_arxiv_2110_09711_c2.Slicing.map
      rw [this, hlen]; ring
    have hm' : Fintype.card D' + 1 ≤ Fintype.card D := by
      have := Set.card_lt_card hss
      omega
    have hm1 : 1 ≤ Fintype.card D' := Fintype.card_pos_iff.2 ⟨⟨a1, ha1⟩⟩
    have hDne : Nonempty D := ⟨⟨a0, ha0⟩⟩
    set m := Fintype.card D with hm
    set m' := Fintype.card D' with hm''
    have hmm : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hm'
    have hm1' : (1 : ℝ) ≤ m' := by exact_mod_cast hm1
    let s : ℝ := Real.logb N m
    let s' : ℝ := Real.logb N (m' + 1 / 2)
    have hs0 : 0 ≤ s := Real.logb_nonneg hN1 (by linarith)
    have hs0' : 0 ≤ s' := Real.logb_nonneg hN1 (by linarith)
    have hlt : s' < s := Real.logb_lt_logb hN1 (by linarith) (by linarith)
    have hlow : (s.toNNReal : ℝ≥0∞) ≤ dimH K := by
      let _ : MeasurableSpace D := ⊤
      have : MeasurableSingletonClass D := ⟨fun _ => trivial⟩
      refine SpongeAux.lower (A := D) (fun a i => Fin.cast (hnN i) (a.1 i)) hN2 ?_ (by omega) K hK.1
        hK.2.1 ?_ _ ?_
      · intro a b h
        refine Subtype.ext (funext fun i => ?_)
        exact Fin.cast_injective (hnN i) (congrFun h i)
      · intro a y hy
        rw [hK.2.2]
        refine mem_iUnion₂.2 ⟨a.1, a.2, y, hy, ?_⟩
        ext i; rw [hmap]; rfl
      · rw [Real.coe_toNNReal _ hs0]
        exact Real.rpow_logb hNpos (by linarith) (by linarith)
    have hup : dimH K' ≤ (s'.toNNReal : ℝ≥0∞) := by
      refine SpongeAux.upper (A := D') (fun a i => B.len i (a.1 i))
        (fun a i => B.cut i (a.1 i).castSucc) (1 / N) (by positivity)
        ((div_lt_one hNpos).2 hN1) (fun a i => (hlen i _).ge) K' hK'.1 hcov _ ?_
      rw [Real.coe_toNNReal _ hs0']
      simp_rw [hlen]
      have e1 : (∑ _a : D', ∏ _i : Fin d, (1 / (N : ℝ))) = m' * (1 / N) ^ d := by simp [hm'']
      have e2 : ((N : ℝ)) ^ s' = m' + 1 / 2 := Real.rpow_logb hNpos (by linarith) (by linarith)
      have hpos : 0 < (m' : ℝ) + 1 / 2 := by linarith
      change (∑ _a : D', ∏ _i : Fin d, (1 / (N : ℝ))) * (1 / (N : ℝ)) ^ (s' - d) < 1
      rw [e1, Real.rpow_sub (by positivity), Real.rpow_natCast, one_div, Real.inv_rpow hNpos.le, e2]
      have hp : 0 < ((N : ℝ)⁻¹) ^ d := by positivity
      have e3 : (m' : ℝ) * ((N : ℝ)⁻¹) ^ d * (((m' : ℝ) + 1 / 2)⁻¹ / ((N : ℝ)⁻¹) ^ d) =
          m' * ((m' : ℝ) + 1 / 2)⁻¹ := by field_simp
      rw [e3, ← div_eq_mul_inv, div_lt_one hpos]; linarith
    refine hup.trans_lt (lt_of_lt_of_le ?_ hlow)
    exact_mod_cast (Real.toNNReal_lt_toNNReal_iff (hs0'.trans_lt hlt)).2 hlt
