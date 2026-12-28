import OMAStatements.S_mo_476153_c2
import Mathlib

/-! WIP for mo-476153-c2 : fully proved lemmas only (see mo-476153-c2.plan.txt). -/

namespace MO476153
open scoped InnerProductSpace

/-- a unimodular-or-zero multiplier turning `z` into its norm -/
theorem phase_exists (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  · refine ⟨(starRingEnd ℂ) z / (‖z‖ : ℂ), ?_, ?_⟩
    · have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self this]
    · have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp

/-- STEP 1a: matrix coefficients of a `c₀`-type family are absolutely summable. -/
theorem sum_inner_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Γ : Type*} (y : Γ → (H →L[ℂ] H))
    (hb : ∀ (F : Finset Γ) (c : Γ → ℂ), (∀ g, ‖c g‖ ≤ 1) → ‖∑ g ∈ F, c g • y g‖ ≤ 1)
    (ξ η : H) (F : Finset Γ) : ∑ g ∈ F, ‖⟪η, y g ξ⟫_ℂ‖ ≤ ‖η‖ * ‖ξ‖ := by
  choose c hc1 hc2 using fun g => phase_exists (⟪η, y g ξ⟫_ℂ)
  have h1 : ((∑ g ∈ F, ‖⟪η, y g ξ⟫_ℂ‖ : ℝ) : ℂ) = ⟪η, (∑ g ∈ F, c g • y g) ξ⟫_ℂ := by
    have hs : (∑ g ∈ F, c g • y g) ξ = ∑ g ∈ F, c g • (y g ξ) := by simp
    rw [hs, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [inner_smul_right, hc2 g]
  have h2 : ‖⟪η, (∑ g ∈ F, c g • y g) ξ⟫_ℂ‖ ≤ ‖η‖ * ‖ξ‖ := by
    calc _ ≤ ‖η‖ * ‖(∑ g ∈ F, c g • y g) ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖η‖ * (‖∑ g ∈ F, c g • y g‖ * ‖ξ‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖η‖ * (1 * ‖ξ‖) := by gcongr; exact hb F c hc1
      _ = ‖η‖ * ‖ξ‖ := by ring
  have h3 : ‖((∑ g ∈ F, ‖⟪η, y g ξ⟫_ℂ‖ : ℝ) : ℂ)‖ = ∑ g ∈ F, ‖⟪η, y g ξ⟫_ℂ‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  rw [← h3, h1]; exact h2

/-- STEP 1: on a separable Hilbert space, a family of nonzero operators all of whose finite
combinations with coefficients of modulus `≤ 1` have norm `≤ 1` is countable
(`B(H)` contains no `c₀(Γ)` with `Γ` uncountable). -/
theorem countable_of_c0_family {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {Γ : Type*} (y : Γ → (H →L[ℂ] H))
    (hne : ∀ g, y g ≠ 0)
    (hb : ∀ (F : Finset Γ) (c : Γ → ℂ), (∀ g, ‖c g‖ ≤ 1) → ‖∑ g ∈ F, c g • y g‖ ≤ 1) :
    Countable Γ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hS : ∀ ξ η : H, (Function.support fun g => ‖⟪η, y g ξ⟫_ℂ‖).Countable := by
    intro ξ η
    exact (summable_of_sum_le (fun _ => norm_nonneg _) (sum_inner_le y hb ξ η)).countable_support
  have hcov : (Set.univ : Set Γ) ⊆
      ⋃ ξ ∈ D, ⋃ η ∈ D, (Function.support fun g => ‖⟪η, y g ξ⟫_ℂ‖) := by
    intro g _
    have h1 : ∃ v, y g v ≠ 0 := by
      by_contra h
      exact hne g (ContinuousLinearMap.ext fun v => by
        by_contra hv; exact h ⟨v, by simpa using hv⟩)
    obtain ⟨v, hv⟩ := h1
    have ho : IsOpen {ξ : H | y g ξ ≠ 0} := isOpen_ne_fun (y g).continuous continuous_const
    obtain ⟨ξ, hξD, hξ⟩ := hDd.exists_mem_open ho ⟨v, hv⟩
    have ho2 : IsOpen {η : H | ⟪η, y g ξ⟫_ℂ ≠ 0} :=
      isOpen_ne_fun (continuous_id.inner continuous_const) continuous_const
    obtain ⟨η, hηD, hη⟩ := hDd.exists_mem_open ho2 ⟨y g ξ, by simpa using hξ⟩
    simp only [Set.mem_iUnion, Function.mem_support]
    exact ⟨ξ, hξD, η, hηD, by simpa using hη⟩
  have hcount : (⋃ ξ ∈ D, ⋃ η ∈ D, (Function.support fun g => ‖⟪η, y g ξ⟫_ℂ‖)).Countable :=
    hDc.biUnion fun ξ _ => hDc.biUnion fun η _ => hS ξ η
  exact Set.countable_univ_iff.mp (hcount.mono hcov)

open Filter Topology

/-- a sequence of complex numbers that is eventually bounded converges along the fixed
non-principal ultrafilter `hyperfilter ℕ` -/
theorem ulim_exists (u : ℕ → ℂ) (C : ℝ) (hu : ∃ N, ∀ n ≥ N, ‖u n‖ ≤ C) :
    ∃ l : ℂ, Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 l) := by
  obtain ⟨N, hN⟩ := hu
  have hat : ∀ᶠ n in (atTop : Filter ℕ), u n ∈ Metric.closedBall (0 : ℂ) C := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa using hN n hn
  have hmem : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), u n ∈ Metric.closedBall (0 : ℂ) C :=
    hat.filter_mono Nat.hyperfilter_le_atTop
  have hle : (((hyperfilter ℕ).map u : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) C) := by
    rw [le_principal_iff]; exact hmem
  obtain ⟨l, -, hl⟩ :=
    (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds ((hyperfilter ℕ).map u) hle
  exact ⟨l, hl⟩

/-- Tool U: weak-* limit, along `hyperfilter ℕ`, of an eventually bounded sequence, as an element
of the bidual. -/
theorem exists_bidual_ulim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : ℕ → E) (hs : ∃ N, ∀ n ≥ N, ‖s n‖ ≤ 1) :
    ∃ x : (E →L[ℂ] ℂ) →L[ℂ] ℂ, ∀ ψ : E →L[ℂ] ℂ,
      Tendsto (fun n => ψ (s n)) (hyperfilter ℕ : Filter ℕ) (𝓝 (x ψ)) := by
  obtain ⟨N, hN⟩ := hs
  have hbn : ∀ (ψ : E →L[ℂ] ℂ) (n : ℕ), N ≤ n → ‖ψ (s n)‖ ≤ 1 * ‖ψ‖ := by
    intro ψ n hn
    calc ‖ψ (s n)‖ ≤ ‖ψ‖ * ‖s n‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * 1 := by gcongr; exact hN n hn
      _ = 1 * ‖ψ‖ := by ring
  have hex : ∀ ψ : E →L[ℂ] ℂ, ∃ l : ℂ,
      Tendsto (fun n => ψ (s n)) (hyperfilter ℕ : Filter ℕ) (𝓝 l) :=
    fun ψ => ulim_exists _ (1 * ‖ψ‖) ⟨N, fun n hn => hbn ψ n hn⟩
  choose L hL using hex
  have hbound : ∀ ψ, ‖L ψ‖ ≤ 1 * ‖ψ‖ := by
    intro ψ
    have hat : ∀ᶠ n in (atTop : Filter ℕ), ‖ψ (s n)‖ ≤ 1 * ‖ψ‖ := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hbn ψ n hn
    exact le_of_tendsto ((hL ψ).norm) (hat.filter_mono Nat.hyperfilter_le_atTop)
  let Llin : (E →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := fun ψ₁ ψ₂ => by
        refine tendsto_nhds_unique (hL (ψ₁ + ψ₂)) ?_
        simpa using (hL ψ₁).add (hL ψ₂)
      map_smul' := fun c ψ => by
        refine tendsto_nhds_unique (hL (c • ψ)) ?_
        simpa using (hL ψ).const_smul c }
  exact ⟨Llin.mkContinuous 1 hbound, fun ψ => hL ψ⟩

/-- STEP 2 (Lemma C): if the bidual of `E` is isometric to `B(H)`, `H` separable, then every
"asymptotically `c₀`" family of sequences in `E`, each normed by a functional, is countable. -/
theorem countable_of_bidual_family {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))
    {Γ : Type*} (a : Γ → ℕ → E) (φ : Γ → (E →L[ℂ] ℂ))
    (h1 : ∀ F : Finset Γ, ∃ N, ∀ n ≥ N, ∀ c : Γ → ℂ, (∀ g, ‖c g‖ ≤ 1) →
      ‖∑ g ∈ F, c g • a g n‖ ≤ 1)
    (h2 : ∀ g, ∃ N, ∀ n ≥ N, φ g (a g n) = 1) : Countable Γ := by
  have hbd : ∀ g, ∃ N, ∀ n ≥ N, ‖a g n‖ ≤ 1 := by
    intro g
    obtain ⟨N, hN⟩ := h1 {g}
    refine ⟨N, fun n hn => ?_⟩
    simpa using hN n hn (fun _ => 1) (by simp)
  choose x hx using fun g => exists_bidual_ulim (a g) (hbd g)
  apply countable_of_c0_family (fun g => Φ (x g))
  · intro g hg
    have hx0 : x g = 0 := Φ.injective (by rw [Φ.map_zero]; exact hg)
    obtain ⟨N, hN⟩ := h2 g
    have hat : ∀ᶠ n in (atTop : Filter ℕ), (1 : ℂ) = φ g (a g n) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hN n hn).symm
    have ht : Tendsto (fun n => φ g (a g n)) (hyperfilter ℕ : Filter ℕ) (𝓝 1) :=
      (tendsto_const_nhds (x := (1 : ℂ))).congr' (hat.filter_mono Nat.hyperfilter_le_atTop)
    have h := tendsto_nhds_unique (hx g (φ g)) ht
    rw [hx0] at h
    simp at h
  · intro F c hc
    have hΦ' : ∀ F : Finset Γ, ∑ g ∈ F, c g • Φ (x g) = Φ (∑ g ∈ F, c g • x g) := by
      classical
      intro F
      induction F using Finset.induction_on with
      | empty => simp [Φ.map_zero]
      | insert g F hg ih =>
        rw [Finset.sum_insert hg, Finset.sum_insert hg, Φ.map_add, Φ.map_smul, ih]
    have hΦ := hΦ' F
    show ‖∑ g ∈ F, c g • Φ (x g)‖ ≤ 1
    rw [hΦ, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
    obtain ⟨N, hN⟩ := h1 F
    have ht : Tendsto (fun n => ψ (∑ g ∈ F, c g • a g n)) (hyperfilter ℕ : Filter ℕ)
        (𝓝 ((∑ g ∈ F, c g • x g) ψ)) := by
      have e1 : ∀ n, ψ (∑ g ∈ F, c g • a g n) = ∑ g ∈ F, c g • ψ (a g n) := by
        intro n; simp [map_sum]
      have e2 : (∑ g ∈ F, c g • x g) ψ = ∑ g ∈ F, c g • (x g ψ) := by simp
      simp only [e1]
      rw [e2]
      exact tendsto_finset_sum _ fun g _ => (hx g ψ).const_smul (c g)
    have hat : ∀ᶠ n in (atTop : Filter ℕ), ‖ψ (∑ g ∈ F, c g • a g n)‖ ≤ 1 * ‖ψ‖ := by
      filter_upwards [eventually_ge_atTop N] with n hn
      calc _ ≤ ‖ψ‖ * ‖∑ g ∈ F, c g • a g n‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * 1 := by gcongr; exact hN n hn c hc
        _ = 1 * ‖ψ‖ := by ring
    exact le_of_tendsto ht.norm (hat.filter_mono Nat.hyperfilter_le_atTop)

/-- STEP 8c-1: the adjoint of an idempotent with the L-identity satisfies the M-identity. -/
theorem adjoint_M_of_L {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (E : X →L[ℂ] X) (hE : ∀ φ, E (E φ) = E φ) (hL : ∀ φ, ‖φ‖ = ‖E φ‖ + ‖φ - E φ‖)
    (x : X →L[ℂ] ℂ) : ‖x‖ = max ‖x.comp E‖ ‖x - x.comp E‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun φ => ?_
    have h1 : x φ = (x.comp E) (E φ) + (x - x.comp E) (φ - E φ) := by
      simp [hE]
    have h2 : ‖(x.comp E) (E φ)‖ ≤ max ‖x.comp E‖ ‖x - x.comp E‖ * ‖E φ‖ :=
      ((x.comp E).le_opNorm _).trans (by gcongr; exact le_max_left _ _)
    have h3 : ‖(x - x.comp E) (φ - E φ)‖ ≤ max ‖x.comp E‖ ‖x - x.comp E‖ * ‖φ - E φ‖ :=
      ((x - x.comp E).le_opNorm _).trans (by gcongr; exact le_max_right _ _)
    calc ‖x φ‖ = ‖(x.comp E) (E φ) + (x - x.comp E) (φ - E φ)‖ := by rw [← h1]
      _ ≤ ‖(x.comp E) (E φ)‖ + ‖(x - x.comp E) (φ - E φ)‖ := norm_add_le _ _
      _ ≤ max ‖x.comp E‖ ‖x - x.comp E‖ * ‖E φ‖ +
            max ‖x.comp E‖ ‖x - x.comp E‖ * ‖φ - E φ‖ := add_le_add h2 h3
      _ = max ‖x.comp E‖ ‖x - x.comp E‖ * ‖φ‖ := by rw [hL φ]; ring
  · apply max_le
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => ?_
      have hφ := hL φ
      have h0 := norm_nonneg (φ - E φ)
      calc ‖(x.comp E) φ‖ = ‖x (E φ)‖ := rfl
        _ ≤ ‖x‖ * ‖E φ‖ := x.le_opNorm _
        _ ≤ ‖x‖ * ‖φ‖ := by gcongr; linarith
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => ?_
      have hφ := hL φ
      have h0 := norm_nonneg (E φ)
      calc ‖(x - x.comp E) φ‖ = ‖x (φ - E φ)‖ := by simp
        _ ≤ ‖x‖ * ‖φ - E φ‖ := x.le_opNorm _
        _ ≤ ‖x‖ * ‖φ‖ := by gcongr; linarith

/-- STEP 8c-2: the adjoint of an idempotent with the M-identity satisfies the L-identity. -/
theorem adjoint_L_of_M {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (P : Y →L[ℂ] Y) (hP : ∀ y, P (P y) = P y) (hM : ∀ y, ‖y‖ = max ‖P y‖ ‖y - P y‖)
    (ψ : Y →L[ℂ] ℂ) : ‖ψ‖ = ‖ψ.comp P‖ + ‖ψ - ψ.comp P‖ := by
  apply le_antisymm
  · calc ‖ψ‖ = ‖ψ.comp P + (ψ - ψ.comp P)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  · by_contra h
    rw [not_le] at h
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (‖ψ.comp P‖ + ‖ψ - ψ.comp P‖ - ‖ψ‖) / 2 := ⟨_, rfl⟩
    obtain ⟨y1, hy1, h1⟩ :=
      (ψ.comp P).exists_lt_apply_of_lt_opNorm (r := ‖ψ.comp P‖ - δ) (by linarith)
    obtain ⟨y2, hy2, h2⟩ :=
      (ψ - ψ.comp P).exists_lt_apply_of_lt_opNorm (r := ‖ψ - ψ.comp P‖ - δ) (by linarith)
    obtain ⟨c1, hc1, hc1'⟩ := phase_exists ((ψ.comp P) y1)
    obtain ⟨c2, hc2, hc2'⟩ := phase_exists ((ψ - ψ.comp P) y2)
    obtain ⟨z, hz⟩ : ∃ z : Y, z = c1 • P y1 + c2 • (y2 - P y2) := ⟨_, rfl⟩
    have hPz : P z = c1 • P y1 := by
      rw [hz]; simp [hP]
    have hzP : z - P z = c2 • (y2 - P y2) := by
      rw [hPz, hz, add_sub_cancel_left]
    have hn1 : ‖P y1‖ ≤ ‖y1‖ := (le_max_left _ _).trans_eq (hM y1).symm
    have hn2 : ‖y2 - P y2‖ ≤ ‖y2‖ := (le_max_right _ _).trans_eq (hM y2).symm
    have hzn : ‖z‖ ≤ 1 := by
      rw [hM z]
      apply max_le
      · rw [hPz]
        calc ‖c1 • P y1‖ = ‖c1‖ * ‖P y1‖ := norm_smul _ _
          _ ≤ 1 * ‖y1‖ := by gcongr
          _ ≤ 1 := by linarith
      · rw [hzP]
        calc ‖c2 • (y2 - P y2)‖ = ‖c2‖ * ‖y2 - P y2‖ := norm_smul _ _
          _ ≤ 1 * ‖y2‖ := by gcongr
          _ ≤ 1 := by linarith
    have hψz : ψ z = ((‖(ψ.comp P) y1‖ + ‖(ψ - ψ.comp P) y2‖ : ℝ) : ℂ) := by
      have e1 : ψ (P y1) = (ψ.comp P) y1 := rfl
      have e2 : ψ (y2 - P y2) = (ψ - ψ.comp P) y2 := by simp
      rw [hz, map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul, hc1', hc2']
      exact (Complex.ofReal_add _ _).symm
    have hle : ‖ψ z‖ ≤ ‖ψ‖ := by
      calc ‖ψ z‖ ≤ ‖ψ‖ * ‖z‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * 1 := by gcongr
        _ = ‖ψ‖ := mul_one _
    rw [hψz, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith

/-- STEP 8d (core): for an idempotent `Q` on a dual space with the L-identity, a functional `ω`
that is the unique norming functional of some point is either killed or fixed by `Q`. -/
theorem L_alternative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (Q : (Y →L[ℂ] ℂ) →L[ℂ] (Y →L[ℂ] ℂ)) (hQ : ∀ ψ, Q (Q ψ) = Q ψ)
    (hL : ∀ ψ, ‖ψ‖ = ‖Q ψ‖ + ‖ψ - Q ψ‖)
    (ω : Y →L[ℂ] ℂ) (x0 : Y) (hx0 : ‖x0‖ ≤ 1) (hω1 : ‖ω‖ ≤ 1) (hω : ω x0 = 1)
    (huniq : ∀ ψ : Y →L[ℂ] ℂ, ‖ψ‖ ≤ 1 → ψ x0 = 1 → ψ = ω) :
    Q ω = 0 ∨ Q ω = ω := by
  have hab : ‖Q ω‖ + ‖ω - Q ω‖ ≤ 1 := by rw [← hL ω]; exact hω1
  have huv : (Q ω) x0 + (ω - Q ω) x0 = 1 := by simp [hω]
  have hun : ‖(Q ω) x0‖ ≤ ‖Q ω‖ := by
    calc ‖(Q ω) x0‖ ≤ ‖Q ω‖ * ‖x0‖ := (Q ω).le_opNorm _
      _ ≤ ‖Q ω‖ * 1 := by gcongr
      _ = ‖Q ω‖ := mul_one _
  have hvn : ‖(ω - Q ω) x0‖ ≤ ‖ω - Q ω‖ := by
    calc ‖(ω - Q ω) x0‖ ≤ ‖ω - Q ω‖ * ‖x0‖ := (ω - Q ω).le_opNorm _
      _ ≤ ‖ω - Q ω‖ * 1 := by gcongr
      _ = ‖ω - Q ω‖ := mul_one _
  have hre : ((Q ω) x0).re + ((ω - Q ω) x0).re = 1 := by
    have h := congrArg Complex.re huv
    rw [Complex.add_re, Complex.one_re] at h
    exact h
  have h1 : ((Q ω) x0).re ≤ ‖(Q ω) x0‖ := Complex.re_le_norm _
  have h2 : ((ω - Q ω) x0).re ≤ ‖(ω - Q ω) x0‖ := Complex.re_le_norm _
  have hure : ((Q ω) x0).re = ‖Q ω‖ := by linarith
  have huim : ((Q ω) x0).im = 0 := by
    have h3 : ‖(Q ω) x0‖ ^ 2 =
        ((Q ω) x0).re * ((Q ω) x0).re + ((Q ω) x0).im * ((Q ω) x0).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have h4 : ‖(Q ω) x0‖ ^ 2 ≤ ‖Q ω‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hun 2
    rw [hure] at h3
    have h6 := pow_two ‖Q ω‖
    have h5 : ((Q ω) x0).im * ((Q ω) x0).im ≤ 0 := by linarith
    exact mul_self_eq_zero.mp (le_antisymm h5 (mul_self_nonneg _))
  have hueq : (Q ω) x0 = ((‖Q ω‖ : ℝ) : ℂ) := Complex.ext (by simp [hure]) (by simp [huim])
  by_cases hα0 : ‖Q ω‖ = 0
  · left; exact norm_eq_zero.mp hα0
  · right
    have hαc : ((‖Q ω‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hα0
    have hψ : (((‖Q ω‖ : ℝ) : ℂ)⁻¹ • Q ω) = ω := by
      apply huniq
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ hα0]
      · rw [ContinuousLinearMap.smul_apply, hueq, smul_eq_mul, inv_mul_cancel₀ hαc]
    have hQω : Q ω = ((‖Q ω‖ : ℝ) : ℂ) • ω := by
      have h := congrArg (fun f : Y →L[ℂ] ℂ => ((‖Q ω‖ : ℝ) : ℂ) • f) hψ
      simp only [smul_inv_smul₀ hαc] at h
      exact h
    have e1 : (Q (Q ω)) x0 = ((‖Q ω‖ : ℝ) : ℂ) * ((‖Q ω‖ : ℝ) : ℂ) := by
      have h : Q (Q ω) = ((‖Q ω‖ : ℝ) : ℂ) • Q ω := by
        conv_lhs => rw [hQω]
        rw [map_smul]
      rw [h, ContinuousLinearMap.smul_apply, hueq, smul_eq_mul]
    rw [hQ ω, hueq] at e1
    have h7 : ((‖Q ω‖ : ℝ) : ℂ) = 1 := by
      have h := mul_right_cancel₀ hαc
        (show (1 : ℂ) * ((‖Q ω‖ : ℝ) : ℂ) = ((‖Q ω‖ : ℝ) : ℂ) * ((‖Q ω‖ : ℝ) : ℂ) by
          rw [one_mul]; exact e1)
      exact h.symm
    rw [hQω, h7, one_smul]

/-- STEP 8d (tool): if `‖x0 + t • z‖ ≤ 1 + C ‖t‖²` for all `t`, then every functional of norm
`≤ 1` with `ψ x0 = 1` vanishes at `z` (second-order flatness forces norming functionals to
vanish; used to show vector functionals are the unique norming functionals of rank-one partial
isometries). -/
theorem norming_vanish {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (x0 z : Y) (C : ℝ) (hC : ∀ t : ℂ, ‖x0 + t • z‖ ≤ 1 + C * ‖t‖ ^ 2)
    (ψ : Y →L[ℂ] ℂ) (hψ : ‖ψ‖ ≤ 1) (h1 : ψ x0 = 1) : ψ z = 0 := by
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := phase_exists (ψ z)
  have hpos : 0 < ‖ψ z‖ := norm_pos_iff.mpr hne
  have key : ∀ s : ℝ, 0 < s → s * ‖ψ z‖ ≤ |C| * s ^ 2 := by
    intro s hs
    have e : ψ (x0 + ((s : ℂ) * c) • z) = ((1 + s * ‖ψ z‖ : ℝ) : ℂ) := by
      rw [map_add, map_smul, h1, smul_eq_mul, mul_assoc, hc']; push_cast; ring
    have hn : ‖ψ (x0 + ((s : ℂ) * c) • z)‖ ≤ 1 + C * ‖(s : ℂ) * c‖ ^ 2 := by
      calc ‖ψ (x0 + ((s : ℂ) * c) • z)‖ ≤ ‖ψ‖ * ‖x0 + ((s : ℂ) * c) • z‖ := ψ.le_opNorm _
        _ ≤ 1 * ‖x0 + ((s : ℂ) * c) • z‖ := by gcongr
        _ = ‖x0 + ((s : ℂ) * c) • z‖ := one_mul _
        _ ≤ 1 + C * ‖(s : ℂ) * c‖ ^ 2 := hC _
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
    have hsc : ‖(s : ℂ) * c‖ ^ 2 ≤ s ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have h0 : s * ‖c‖ ≤ s := by nlinarith [norm_nonneg c]
      exact pow_le_pow_left₀ (by positivity) h0 2
    have hCs : C * ‖(s : ℂ) * c‖ ^ 2 ≤ |C| * s ^ 2 := by
      calc C * ‖(s : ℂ) * c‖ ^ 2 ≤ |C| * ‖(s : ℂ) * c‖ ^ 2 := by
            gcongr; exact le_abs_self C
        _ ≤ |C| * s ^ 2 := by gcongr
    linarith
  have hC1 : 0 < |C| + 1 := by positivity
  have hs : 0 < ‖ψ z‖ / (2 * (|C| + 1)) := by positivity
  have h3 := key _ hs
  have h4 : ‖ψ z‖ ≤ |C| * (‖ψ z‖ / (2 * (|C| + 1))) := by
    refine le_of_mul_le_mul_left ?_ hs
    calc ‖ψ z‖ / (2 * (|C| + 1)) * ‖ψ z‖ ≤ |C| * (‖ψ z‖ / (2 * (|C| + 1))) ^ 2 := h3
      _ = ‖ψ z‖ / (2 * (|C| + 1)) * (|C| * (‖ψ z‖ / (2 * (|C| + 1)))) := by ring
  have h5 : |C| * (‖ψ z‖ / (2 * (|C| + 1))) = (|C| / (|C| + 1)) * (‖ψ z‖ / 2) := by
    field_simp
  have h6 : |C| / (|C| + 1) ≤ 1 := (div_le_one hC1).mpr (by linarith)
  have h7 : (|C| / (|C| + 1)) * (‖ψ z‖ / 2) ≤ 1 * (‖ψ z‖ / 2) := by gcongr
  linarith

/-- STEP 8d (Hilbert estimate): the rank-one partial isometry `x0 = ξ η*` is a second-order flat
point of the unit sphere of `B(H)` in every direction `z` with `⟪ξ, z η⟫ = 0`. -/
theorem rankOne_flat {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ η : H) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (x0 z : H →L[ℂ] H)
    (hx0 : ∀ ζ, x0 ζ = ⟪η, ζ⟫_ℂ • ξ) (hz : ⟪ξ, z η⟫_ℂ = 0) (t : ℂ) :
    ‖x0 + t • z‖ ≤ 1 + ‖z‖ ^ 2 * ‖t‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ⟪η, ζ⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : H, ζ' = ζ - a • η := ⟨_, rfl⟩
  have hηη : ⟪η, η⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hη]; simp
  have horth : ⟪η, ζ'⟫_ℂ = 0 := by
    rw [hζ', inner_sub_right, inner_smul_right, hηη, ← ha]; simp
  have hζ : ζ = a • η + ζ' := by rw [hζ']; abel
  have hpyth : ‖ζ‖ ^ 2 = ‖a‖ ^ 2 + ‖ζ'‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (a • η) ζ'
    rw [← hζ, inner_smul_left, horth, mul_zero] at h
    rw [h, norm_smul, hη]; simp
  have hT : (x0 + t • z) ζ = a • ξ + t • z ζ := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hx0, ← ha]
  have hzζ : ⟪ξ, z ζ⟫_ℂ = ⟪ξ, z ζ'⟫_ℂ := by
    conv_lhs => rw [hζ]
    rw [map_add, map_smul, inner_add_right, inner_smul_right, hz, mul_zero, zero_add]
  have hin : ‖⟪ξ, z ζ'⟫_ℂ‖ ≤ ‖z‖ * ‖ζ'‖ := by
    calc ‖⟪ξ, z ζ'⟫_ℂ‖ ≤ ‖ξ‖ * ‖z ζ'‖ := norm_inner_le_norm _ _
      _ = ‖z ζ'‖ := by rw [hξ, one_mul]
      _ ≤ ‖z‖ * ‖ζ'‖ := z.le_opNorm _
  have hcross : ‖⟪a • ξ, t • z ζ⟫_ℂ‖ ≤ ‖a‖ * ‖t‖ * (‖z‖ * ‖ζ'‖) := by
    rw [inner_smul_left, inner_smul_right, hzζ, norm_mul, norm_mul, RCLike.norm_conj]
    calc ‖a‖ * (‖t‖ * ‖⟪ξ, z ζ'⟫_ℂ‖) ≤ ‖a‖ * (‖t‖ * (‖z‖ * ‖ζ'‖)) := by gcongr
      _ = ‖a‖ * ‖t‖ * (‖z‖ * ‖ζ'‖) := by ring
  have hsq : ‖a • ξ + t • z ζ‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * (⟪a • ξ, t • z ζ⟫_ℂ).re + ‖t‖ ^ 2 * ‖z ζ‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (a • ξ) (t • z ζ)
    rw [h, norm_smul, norm_smul, hξ, mul_one, mul_pow]
    rfl
  have hre : (⟪a • ξ, t • z ζ⟫_ℂ).re ≤ ‖a‖ * ‖t‖ * (‖z‖ * ‖ζ'‖) :=
    (Complex.re_le_norm _).trans hcross
  have hzn : ‖z ζ‖ ≤ ‖z‖ * ‖ζ‖ := z.le_opNorm _
  rw [hT]
  have hw2 : ‖z ζ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖ζ‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hzn 2
    rwa [mul_pow] at h
  have e1 : ‖t‖ ^ 2 * ‖z ζ‖ ^ 2 ≤ ‖t‖ ^ 2 * (‖z‖ ^ 2 * ‖ζ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
  have e2 : 2 * (⟪a • ξ, t • z ζ⟫_ℂ).re ≤ ‖ζ'‖ ^ 2 + ‖a‖ ^ 2 * ‖t‖ ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ * ‖t‖ * ‖z‖ - ‖ζ'‖)]
  have hA : ‖a‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ'‖]
  have e3 : ‖a‖ ^ 2 * ‖t‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖ζ‖ ^ 2 * ‖t‖ ^ 2 * ‖z‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg ‖t‖) (sq_nonneg ‖z‖))
    nlinarith
  have e4 : 0 ≤ ‖z‖ ^ 4 * ‖t‖ ^ 4 * ‖ζ‖ ^ 2 := by positivity
  have hgoal : ‖a • ξ + t • z ζ‖ ^ 2 ≤ ((1 + ‖z‖ ^ 2 * ‖t‖ ^ 2) * ‖ζ‖) ^ 2 := by
    rw [hsq]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hgoal

/-- STEP 8d: the vector functional `y ↦ ⟪ξ, y η⟫` is the unique functional of norm `≤ 1` on `B(H)`
taking the value `1` at the rank-one partial isometry `ξ η*`. -/
theorem vector_functional_unique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ η : H) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (x0 : H →L[ℂ] H)
    (hx0 : ∀ ζ, x0 ζ = ⟪η, ζ⟫_ℂ • ξ)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) (hψ : ‖ψ‖ ≤ 1) (h1 : ψ x0 = 1) (y : H →L[ℂ] H) :
    ψ y = ⟪ξ, y η⟫_ℂ := by
  have hηη : ⟪η, η⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hη]; simp
  have hξξ : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  have hz : ⟪ξ, (y - ⟪ξ, y η⟫_ℂ • x0) η⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hx0, hηη, one_smul,
      inner_sub_right, inner_smul_right, hξξ, mul_one, sub_self]
  have h0 := norming_vanish x0 (y - ⟪ξ, y η⟫_ℂ • x0) (‖y - ⟪ξ, y η⟫_ℂ • x0‖ ^ 2)
    (fun t => rankOne_flat ξ η hξ hη x0 _ hx0 hz t) ψ hψ h1
  rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_eq_zero] at h0
  exact h0

/-- STEP 8d: for an idempotent `P` on `B(H)` with the M-identity and unit vectors `ξ, η`, the
matrix coefficient `y ↦ ⟪ξ, P y η⟫` is either identically zero or equals `y ↦ ⟪ξ, y η⟫`. -/
theorem M_projection_alternative {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (hP : ∀ y, P (P y) = P y)
    (hM : ∀ y, ‖y‖ = max ‖P y‖ ‖y - P y‖) (ξ η : H) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    (∀ y, ⟪ξ, P y η⟫_ℂ = 0) ∨ (∀ y, ⟪ξ, P y η⟫_ℂ = ⟪ξ, y η⟫_ℂ) := by
  have hηη : ⟪η, η⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hη]; simp
  have hξξ : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  let x0 : H →L[ℂ] H := (innerSL ℂ η).smulRight ξ
  have hx0 : ∀ ζ, x0 ζ = ⟪η, ζ⟫_ℂ • ξ := fun ζ => by simp [x0]
  have hx0n : ‖x0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => ?_
    rw [hx0, norm_smul, hξ, mul_one, one_mul]
    calc ‖⟪η, ζ⟫_ℂ‖ ≤ ‖η‖ * ‖ζ‖ := norm_inner_le_norm _ _
      _ = ‖ζ‖ := by rw [hη, one_mul]
  let ω : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ H η)
  have hω : ∀ y, ω y = ⟪ξ, y η⟫_ℂ := fun y => by simp [ω]
  have hωn : ‖ω‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [hω, one_mul]
    calc ‖⟪ξ, y η⟫_ℂ‖ ≤ ‖ξ‖ * ‖y η‖ := norm_inner_le_norm _ _
      _ = ‖y η‖ := by rw [hξ, one_mul]
      _ ≤ ‖y‖ * ‖η‖ := y.le_opNorm _
      _ = ‖y‖ := by rw [hη, mul_one]
  have hω1 : ω x0 = 1 := by rw [hω, hx0, hηη, one_smul, hξξ]
  let Q : ((H →L[ℂ] H) →L[ℂ] ℂ) →L[ℂ] ((H →L[ℂ] H) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ (H →L[ℂ] H) (H →L[ℂ] H) ℂ).flip P
  have hQ : ∀ ψ, Q ψ = ψ.comp P := fun ψ => rfl
  have hQQ : ∀ ψ, Q (Q ψ) = Q ψ := by
    intro ψ
    rw [hQ, hQ]
    ext y
    simp [hP]
  have hL : ∀ ψ, ‖ψ‖ = ‖Q ψ‖ + ‖ψ - Q ψ‖ := fun ψ => by
    rw [hQ]; exact adjoint_L_of_M P hP hM ψ
  have huniq : ∀ ψ : (H →L[ℂ] H) →L[ℂ] ℂ, ‖ψ‖ ≤ 1 → ψ x0 = 1 → ψ = ω := by
    intro ψ h1 h2
    ext y
    rw [hω]
    exact vector_functional_unique ξ η hξ hη x0 hx0 ψ h1 h2 y
  rcases L_alternative Q hQQ hL ω x0 hx0n hωn hω1 huniq with h | h
  · left
    intro y
    have h' := congrArg (fun f : (H →L[ℂ] H) →L[ℂ] ℂ => f y) h
    simpa [hQ, hω] using h'
  · right
    intro y
    have h' := congrArg (fun f : (H →L[ℂ] H) →L[ℂ] ℂ => f y) h
    simpa [hQ, hω] using h'

/-- STEP 8d (complete): `B(H)` has no nontrivial M-projection. -/
theorem no_M_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (hP : ∀ y, P (P y) = P y)
    (hM : ∀ y, ‖y‖ = max ‖P y‖ ‖y - P y‖) :
    (∀ y, P y = 0) ∨ (∀ y, P y = y) := by
  have alt : ∀ ξ η : H, (∀ y, ⟪ξ, P y η⟫_ℂ = 0) ∨ (∀ y, ⟪ξ, P y η⟫_ℂ = ⟪ξ, y η⟫_ℂ) := by
    intro ξ η
    by_cases hξ : ξ = 0
    · left; intro y; rw [hξ, inner_zero_left]
    by_cases hη : η = 0
    · left; intro y; rw [hη, map_zero, inner_zero_right]
    have h1 : ‖((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have h2 : ‖((‖η‖⁻¹ : ℝ) : ℂ) • η‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
    have hc1 : ((‖ξ‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hξ)
    have hc2 : ((‖η‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hη)
    have hc : (starRingEnd ℂ) ((‖ξ‖⁻¹ : ℝ) : ℂ) * ((‖η‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr hc1) hc2
    have key : ∀ w : H →L[ℂ] H, ⟪((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ, w (((‖η‖⁻¹ : ℝ) : ℂ) • η)⟫_ℂ =
        (starRingEnd ℂ) ((‖ξ‖⁻¹ : ℝ) : ℂ) * ((‖η‖⁻¹ : ℝ) : ℂ) * ⟪ξ, w η⟫_ℂ := by
      intro w
      rw [map_smul, inner_smul_left, inner_smul_right, mul_assoc]
    rcases M_projection_alternative P hP hM _ _ h1 h2 with h | h
    · left; intro y
      have h3 := h y
      rw [key] at h3
      exact (mul_eq_zero.mp h3).resolve_left hc
    · right; intro y
      have h3 := h y
      rw [key, key] at h3
      exact mul_left_cancel₀ hc h3
  by_cases hall : ∀ ξ η : H, ∀ y, ⟪ξ, P y η⟫_ℂ = 0
  · left
    intro y
    ext ζ
    refine ext_inner_left ℂ fun ξ => ?_
    rw [hall ξ ζ y]; simp
  · right
    simp only [not_forall] at hall
    obtain ⟨ξ0, η0, y0, h0⟩ := hall
    have hη0 : η0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [map_zero, inner_zero_right])
    have hB0 : ∀ y, ⟪ξ0, P y η0⟫_ℂ = ⟪ξ0, y η0⟫_ℂ := by
      rcases alt ξ0 η0 with h | h
      · exact absurd (h y0) h0
      · exact h
    have claim1 : ∀ ξ, ∀ y, ⟪ξ, P y η0⟫_ℂ = ⟪ξ, y η0⟫_ℂ := by
      intro ξ
      rcases alt ξ η0 with hA | hB
      · rcases alt (ξ + ξ0) η0 with h | h
        · exfalso
          apply h0
          have h3 := h y0
          rw [inner_add_left, hA y0, zero_add] at h3
          exact h3
        · intro y
          have h3 := h y
          rw [inner_add_left, inner_add_left, hB0 y] at h3
          exact add_right_cancel h3
      · exact hB
    have claim2 : ∀ ξ η, ∀ y, ⟪ξ, P y η⟫_ℂ = ⟪ξ, y η⟫_ℂ := by
      intro ξ η
      rcases alt ξ η with hA | hB
      · rcases alt ξ (η + η0) with h | h
        · have hz : ∀ y : H →L[ℂ] H, ⟪ξ, y η0⟫_ℂ = 0 := by
            intro y
            have h3 := h y
            rw [map_add, inner_add_right, hA y, zero_add, claim1 ξ y] at h3
            exact h3
          have hξ : ξ = 0 := by
            have h3 := hz ((innerSL ℂ η0).smulRight ξ)
            have h4 : ((innerSL ℂ η0).smulRight ξ) η0 = ⟪η0, η0⟫_ℂ • ξ := by simp
            rw [h4, inner_smul_right] at h3
            rcases mul_eq_zero.mp h3 with h5 | h5
            · exact absurd (inner_self_eq_zero.mp h5) hη0
            · exact inner_self_eq_zero.mp h5
          intro y
          rw [hξ, inner_zero_left, inner_zero_left]
        · intro y
          have h3 := h y
          rw [map_add, map_add, inner_add_right, inner_add_right, claim1 ξ y] at h3
          exact add_right_cancel h3
      · exact hB
    intro y
    ext ζ
    refine ext_inner_left ℂ fun ξ => ?_
    exact claim2 ξ ζ y

/-- STEPS 8c+8d assembled: if the bidual of `E` is isometric to `B(H)`, then every idempotent on
the dual `E*` satisfying the L-identity is `0` or the identity (`E*` has no nontrivial
L-summand; this is the Banach-space form of "`E**` is a factor"). -/
theorem L_projection_trivial {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))
    (Ep : (E →L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ)) (hE : ∀ φ, Ep (Ep φ) = Ep φ)
    (hL : ∀ φ, ‖φ‖ = ‖Ep φ‖ + ‖φ - Ep φ‖) :
    (∀ φ, Ep φ = 0) ∨ (∀ φ, Ep φ = φ) := by
  let P' : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) →L[ℂ] ((E →L[ℂ] ℂ) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ (E →L[ℂ] ℂ) (E →L[ℂ] ℂ) ℂ).flip Ep
  have hP' : ∀ x, P' x = x.comp Ep := fun x => rfl
  let Φc : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃L[ℂ] (H →L[ℂ] H) := Φ.toContinuousLinearEquiv
  let P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (Φc : _ →L[ℂ] _).comp (P'.comp (Φc.symm : _ →L[ℂ] _))
  have hPdef : ∀ y, P y = Φ (P' (Φ.symm y)) := fun y => rfl
  have hPP : ∀ y, P (P y) = P y := by
    intro y
    rw [hPdef, hPdef, Φ.symm_apply_apply, hP', hP']
    congr 1
    ext φ
    simp [hE]
  have hPM : ∀ y, ‖y‖ = max ‖P y‖ ‖y - P y‖ := by
    intro y
    have h := adjoint_M_of_L Ep hE hL (Φ.symm y)
    have e : y - Φ (P' (Φ.symm y)) = Φ (Φ.symm y - P' (Φ.symm y)) := by
      rw [Φ.map_sub, Φ.apply_symm_apply]
    rw [hPdef, e, Φ.norm_map, Φ.norm_map, hP', ← h, Φ.symm.norm_map]
  rcases no_M_projection P hPP hPM with h | h
  · left
    intro φ
    ext a
    have h1 := h (Φ (ContinuousLinearMap.apply ℂ ℂ a))
    rw [hPdef, Φ.symm_apply_apply] at h1
    have h2 : P' (ContinuousLinearMap.apply ℂ ℂ a) = 0 :=
      Φ.injective (by rw [h1, Φ.map_zero])
    have h3 := congrArg (fun x : (E →L[ℂ] ℂ) →L[ℂ] ℂ => x φ) h2
    simpa [hP'] using h3
  · right
    intro φ
    ext a
    have h1 := h (Φ (ContinuousLinearMap.apply ℂ ℂ a))
    rw [hPdef, Φ.symm_apply_apply] at h1
    have h2 : P' (ContinuousLinearMap.apply ℂ ℂ a) = ContinuousLinearMap.apply ℂ ℂ a :=
      Φ.injective h1
    have h3 := congrArg (fun x : (E →L[ℂ] ℂ) →L[ℂ] ℂ => x φ) h2
    simpa [hP'] using h3

/-- Tool U for functionals: pointwise limit, along `hyperfilter ℕ`, of an eventually bounded
sequence of functionals (used for the norming functionals `φ_g` of Lemma C and for the
L-projection `E φ = lim_U φ(p_n ·)` of Step 8b). -/
theorem exists_dual_ulim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℕ → (E →L[ℂ] ℂ)) (hf : ∃ N, ∀ n ≥ N, ‖f n‖ ≤ 1) :
    ∃ φ : E →L[ℂ] ℂ, ‖φ‖ ≤ 1 ∧ ∀ a : E,
      Tendsto (fun n => f n a) (hyperfilter ℕ : Filter ℕ) (𝓝 (φ a)) := by
  obtain ⟨N, hN⟩ := hf
  have hbn : ∀ (a : E) (n : ℕ), N ≤ n → ‖f n a‖ ≤ 1 * ‖a‖ := by
    intro a n hn
    calc ‖f n a‖ ≤ ‖f n‖ * ‖a‖ := (f n).le_opNorm _
      _ ≤ 1 * ‖a‖ := by gcongr; exact hN n hn
  have hex : ∀ a : E, ∃ l : ℂ, Tendsto (fun n => f n a) (hyperfilter ℕ : Filter ℕ) (𝓝 l) :=
    fun a => ulim_exists _ (1 * ‖a‖) ⟨N, fun n hn => hbn a n hn⟩
  choose L hL using hex
  have hbound : ∀ a, ‖L a‖ ≤ 1 * ‖a‖ := by
    intro a
    have hat : ∀ᶠ n in (atTop : Filter ℕ), ‖f n a‖ ≤ 1 * ‖a‖ := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hbn a n hn
    exact le_of_tendsto ((hL a).norm) (hat.filter_mono Nat.hyperfilter_le_atTop)
  let Llin : E →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := fun a b => by
        refine tendsto_nhds_unique (hL (a + b)) ?_
        simpa using (hL a).add (hL b)
      map_smul' := fun c a => by
        refine tendsto_nhds_unique (hL (c • a)) ?_
        simpa using (hL a).const_smul c }
  exact ⟨Llin.mkContinuous 1 hbound, Llin.mkContinuous_norm_le zero_le_one hbound,
    fun a => hL a⟩

/-- (for STEP 5 / 8b) a combination, with coefficients of modulus `≤ 1`, of pairwise orthogonal
projections of a Hilbert space has norm `≤ 1`. -/
theorem norm_sum_orthogonal_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Γ : Type*} (F : Finset Γ) (p : Γ → (H →L[ℂ] H)) (c : Γ → ℂ)
    (hsa : ∀ g, ∀ x y, ⟪p g x, y⟫_ℂ = ⟪x, p g y⟫_ℂ) (hid : ∀ g, ∀ x, p g (p g x) = p g x)
    (horth : ∀ g h, g ≠ h → ∀ x, p g (p h x) = 0)
    (hc : ∀ g, ‖c g‖ ≤ 1) : ‖∑ g ∈ F, c g • p g‖ ≤ 1 := by
  classical
  have key : ∀ (d : Γ → ℂ) (ζ : H),
      ‖(∑ g ∈ F, d g • p g) ζ‖ ^ 2 = ∑ g ∈ F, ‖d g‖ ^ 2 * ‖p g ζ‖ ^ 2 := by
    intro d ζ
    have happ : (∑ g ∈ F, d g • p g) ζ = ∑ g ∈ F, d g • p g ζ := by simp
    have hin : ⟪∑ g ∈ F, d g • p g ζ, ∑ g ∈ F, d g • p g ζ⟫_ℂ =
        ∑ g ∈ F, ((‖d g‖ ^ 2 * ‖p g ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [inner_sum, Finset.sum_eq_single g]
      · have hself : ⟪p g ζ, p g ζ⟫_ℂ = ((‖p g ζ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hself]
        push_cast; ring
      · intro h _ hne
        rw [inner_smul_left, inner_smul_right, hsa, horth g h (Ne.symm hne)]
        simp
      · intro hg'
        exact absurd hg hg'
    have h2 : ⟪∑ g ∈ F, d g • p g ζ, ∑ g ∈ F, d g • p g ζ⟫_ℂ =
        ((‖∑ g ∈ F, d g • p g ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hin, ← Complex.ofReal_sum] at h2
    rw [happ]
    exact (Complex.ofReal_injective h2).symm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => ?_
  rw [one_mul]
  have k1 := key c ζ
  have k2 := key (fun _ => 1) ζ
  have hS : ‖(∑ g ∈ F, (1 : ℂ) • p g) ζ‖ ≤ ‖ζ‖ := by
    have h3 : ∑ g ∈ F, ‖(1 : ℂ)‖ ^ 2 * ‖p g ζ‖ ^ 2 =
        (⟪ζ, (∑ g ∈ F, (1 : ℂ) • p g) ζ⟫_ℂ).re := by
      have happ : (∑ g ∈ F, (1 : ℂ) • p g) ζ = ∑ g ∈ F, p g ζ := by simp
      rw [happ, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have e : ⟪ζ, p g ζ⟫_ℂ = ((‖p g ζ‖ ^ 2 : ℝ) : ℂ) := by
        have e1 : ⟪ζ, p g ζ⟫_ℂ = ⟪p g ζ, p g ζ⟫_ℂ := by
          rw [hsa g ζ (p g ζ), hid g ζ]
        rw [e1, inner_self_eq_norm_sq_to_K]; simp
      rw [e, Complex.ofReal_re]; simp
    have h4 : (⟪ζ, (∑ g ∈ F, (1 : ℂ) • p g) ζ⟫_ℂ).re ≤
        ‖ζ‖ * ‖(∑ g ∈ F, (1 : ℂ) • p g) ζ‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h5 : ‖(∑ g ∈ F, (1 : ℂ) • p g) ζ‖ * ‖(∑ g ∈ F, (1 : ℂ) • p g) ζ‖ ≤
        ‖ζ‖ * ‖(∑ g ∈ F, (1 : ℂ) • p g) ζ‖ := by
      rw [← pow_two, k2, h3]; exact h4
    by_cases hx : ‖(∑ g ∈ F, (1 : ℂ) • p g) ζ‖ = 0
    · rw [hx]; exact norm_nonneg ζ
    · exact le_of_mul_le_mul_right h5 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
  have h6 : ∑ g ∈ F, ‖c g‖ ^ 2 * ‖p g ζ‖ ^ 2 ≤ ∑ g ∈ F, ‖(1 : ℂ)‖ ^ 2 * ‖p g ζ‖ ^ 2 := by
    refine Finset.sum_le_sum fun g _ => ?_
    have h : ‖c g‖ ^ 2 ≤ ‖(1 : ℂ)‖ ^ 2 := by
      rw [norm_one]; exact pow_le_pow_left₀ (norm_nonneg _) (hc g) 2
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h7 : ‖(∑ g ∈ F, c g • p g) ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
    rw [k1]
    calc ∑ g ∈ F, ‖c g‖ ^ 2 * ‖p g ζ‖ ^ 2 ≤ ∑ g ∈ F, ‖(1 : ℂ)‖ ^ 2 * ‖p g ζ‖ ^ 2 := h6
      _ = ‖(∑ g ∈ F, (1 : ℂ) • p g) ζ‖ ^ 2 := k2.symm
      _ ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h7

/-- Hahn–Banach: a point outside a closed subspace is separated from it by a functional
vanishing on the subspace. -/
theorem exists_functional_vanishing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (I : Submodule ℂ E) (hI : IsClosed (I : Set E)) (a : E) (ha : a ∉ I) :
    ∃ φ : E →L[ℂ] ℂ, φ a ≠ 0 ∧ ∀ b ∈ I, φ b = 0 := by
  have : IsClosed (I : Set E) := hI
  have hne : ‖(I.mkQL a : E ⧸ I)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact ha ((Submodule.Quotient.mk_eq_zero I).mp h)
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ (I.mkQL a) hne
  refine ⟨g.comp I.mkQL, ?_, fun b hb => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hg]
    exact fun h0 => hne (RCLike.ofReal_eq_zero.mp h0)
  · rw [ContinuousLinearMap.comp_apply]
    have h0 : (I.mkQL b : E ⧸ I) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hb
    rw [h0, map_zero]

/-- STEP 8 (conclusion, abstract form): if `E**` is isometric to `B(H)`, `I` is a closed subspace
of `E`, and `Ep` is a nonzero idempotent on `E*` with the L-identity that kills every functional
vanishing on `I`, then `I = E`. -/
theorem eq_top_of_L_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))
    (I : Submodule ℂ E) (hI : IsClosed (I : Set E))
    (Ep : (E →L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ)) (hE : ∀ φ, Ep (Ep φ) = Ep φ)
    (hL : ∀ φ, ‖φ‖ = ‖Ep φ‖ + ‖φ - Ep φ‖)
    (hkill : ∀ φ : E →L[ℂ] ℂ, (∀ b ∈ I, φ b = 0) → Ep φ = 0)
    (hne : ∃ φ, Ep φ ≠ 0) : I = ⊤ := by
  rcases L_projection_trivial Φ Ep hE hL with h | h
  · obtain ⟨φ, hφ⟩ := hne
    exact absurd (h φ) hφ
  · by_contra hI'
    obtain ⟨a, ha⟩ : ∃ a, a ∉ I := by
      by_contra hall
      exact hI' (Submodule.eq_top_iff'.mpr fun a => by
        by_contra ha
        exact hall ⟨a, ha⟩)
    obtain ⟨φ, hφa, hφI⟩ := exists_functional_vanishing I hI a ha
    have h0 : φ = 0 := (h φ).symm.trans (hkill φ hφI)
    rw [h0] at hφa
    simp at hφa

/-! ## SLICE s36 : steps 3, 4, 5, 6 -/

/-- a functional of norm `≤ 1` with `ψ b = 1` vanishes at every `d` such that `b + z • d` stays in
the unit ball for all `|z| ≤ 1`. -/
theorem norming_eq_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ψ : Y →L[ℂ] ℂ) (hψ : ‖ψ‖ ≤ 1) (b d : Y) (hb : ψ b = 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖b + z • d‖ ≤ 1) : ψ d = 0 := by
  obtain ⟨c, hc, hc'⟩ := phase_exists (ψ d)
  have h1 : ‖ψ (b + c • d)‖ ≤ 1 := by
    calc ‖ψ (b + c • d)‖ ≤ ‖ψ‖ * ‖b + c • d‖ := ψ.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hψ (h c hc) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have e : ψ (b + c • d) = ((1 + ‖ψ d‖ : ℝ) : ℂ) := by
    rw [map_add, map_smul, hb, smul_eq_mul, hc', Complex.ofReal_add, Complex.ofReal_one]
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  exact norm_le_zero_iff.mp (by linarith)

/-- Lemma C′: Lemma C with the norming functionals constructed internally.  It suffices that
each sequence `a g ·` is eventually of norm `≥ 1` and eventually "decreasing" in the sense that
`a g m + z • (a g n - a g m)` stays in the unit ball for `m ≥ n`, `|z| ≤ 1`. -/
theorem countable_of_bidual_family' {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))
    {Γ : Type*} (a : Γ → ℕ → E)
    (h1 : ∀ F : Finset Γ, ∃ N, ∀ n ≥ N, ∀ c : Γ → ℂ, (∀ g, ‖c g‖ ≤ 1) →
      ‖∑ g ∈ F, c g • a g n‖ ≤ 1)
    (h2 : ∀ g, ∃ N, ∀ n ≥ N, 1 ≤ ‖a g n‖)
    (h3 : ∀ g, ∃ N, ∀ n ≥ N, ∀ m ≥ n, ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖a g m + z • (a g n - a g m)‖ ≤ 1) : Countable Γ := by
  have hφ : ∀ g, ∃ φ : E →L[ℂ] ℂ, ∃ N, ∀ n ≥ N, φ (a g n) = 1 := by
    intro g
    obtain ⟨N2, hN2⟩ := h2 g
    obtain ⟨N3, hN3⟩ := h3 g
    have hψ : ∀ m, ∃ ψ : E →L[ℂ] ℂ, ‖ψ‖ ≤ 1 ∧ (max N2 N3 ≤ m → ψ (a g m) = 1) := by
      intro m
      by_cases hm : max N2 N3 ≤ m
      · have hle : ‖a g m‖ ≤ 1 := by
          simpa using hN3 m (le_of_max_le_right hm) m le_rfl 0 (by simp)
        have hn1 : ‖a g m‖ = 1 := le_antisymm hle (hN2 m (le_of_max_le_left hm))
        obtain ⟨ψ, hψ1, hψ2⟩ := exists_dual_vector ℂ (a g m) (by rw [hn1]; exact one_ne_zero)
        exact ⟨ψ, hψ1.le, fun _ => by rw [hψ2, hn1]; simp⟩
      · exact ⟨0, by simp, fun h => absurd h hm⟩
    choose ψ hψ1 hψ2 using hψ
    obtain ⟨φ, -, hφ⟩ := exists_dual_ulim ψ ⟨0, fun n _ => hψ1 n⟩
    refine ⟨φ, max N2 N3, fun n hn => ?_⟩
    have hat : ∀ᶠ m in (atTop : Filter ℕ), (1 : ℂ) = ψ m (a g n) := by
      filter_upwards [eventually_ge_atTop n] with m hm
      have hm' : max N2 N3 ≤ m := le_trans hn hm
      have h0 := norming_eq_zero (ψ m) (hψ1 m) (a g m) (a g n - a g m) (hψ2 m hm')
        (hN3 n (le_of_max_le_right hn) m hm)
      rw [map_sub, hψ2 m hm', sub_eq_zero] at h0
      exact h0.symm
    have ht : Tendsto (fun m => ψ m (a g n)) (hyperfilter ℕ : Filter ℕ) (𝓝 1) :=
      (tendsto_const_nhds (x := (1 : ℂ))).congr' (hat.filter_mono Nat.hyperfilter_le_atTop)
    exact tendsto_nhds_unique (hφ (a g n)) ht
  choose φ hφ using hφ
  exact countable_of_bidual_family Φ a φ h1 hφ

/-- tent function of width `1/k` centred at `t` -/
noncomputable def bump (t : ℂ) (k : ℕ) (z : ℂ) : ℂ := ((max 0 (1 - (k : ℝ) * ‖z - t‖) : ℝ) : ℂ)

theorem bump_continuous (t : ℂ) (k : ℕ) : Continuous (bump t k) := by
  unfold bump
  fun_prop

theorem norm_bump_le (t : ℂ) (k : ℕ) (z : ℂ) : ‖bump t k z‖ ≤ 1 := by
  unfold bump
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)))

theorem bump_self (t : ℂ) (k : ℕ) : bump t k t = 1 := by
  unfold bump
  simp

theorem bump_zero (t : ℂ) (k : ℕ) (hk : 1 ≤ (k : ℝ) * ‖t‖) : bump t k 0 = 0 := by
  unfold bump
  rw [zero_sub, norm_neg, max_eq_left (by linarith)]
  simp

theorem bump_supp (t : ℂ) (k : ℕ) (z : ℂ) (hne : bump t k z ≠ 0) : (k : ℝ) * ‖z - t‖ < 1 := by
  by_contra hge
  rw [not_lt] at hge
  apply hne
  unfold bump
  rw [max_eq_left (by linarith)]
  simp

theorem eventually_large (δ : ℝ) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C ≤ (k : ℝ) * δ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (C / δ)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  calc C = C / δ * δ := by field_simp
    _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right (hN.trans hk') hδ.le

/-- STEP 3: if the bidual of the C⋆-algebra `E` is isometric to `B(H)`, `H` separable, then every
normal element of `E` has countable (quasi)spectrum. -/
theorem countable_quasispectrum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {E : Type*} [NonUnitalCStarAlgebra E]
    (Φ : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H)) (h : E) (hh : IsStarNormal h) :
    (quasispectrum ℂ h).Countable := by
  let Γ := {t : ℂ // t ∈ quasispectrum ℂ h ∧ t ≠ 0}
  let a : Γ → ℕ → E := fun t k => cfcₙ (bump t.1 k) h
  have hΓ : Countable Γ := by
    apply countable_of_bidual_family' Φ a
    · -- h1
      intro F
      have hev : ∀ᶠ k : ℕ in atTop, (∀ t ∈ F, 1 ≤ (k : ℝ) * ‖t.1‖) ∧
          (∀ t ∈ F, ∀ t' ∈ F, t ≠ t' → 2 ≤ (k : ℝ) * ‖t.1 - t'.1‖) := by
        refine Filter.Eventually.and ?_ ?_
        · rw [Filter.eventually_all_finset]
          intro t _
          exact eventually_large _ (norm_pos_iff.mpr t.2.2) 1
        · rw [Filter.eventually_all_finset]
          intro t _
          rw [Filter.eventually_all_finset]
          intro t' _
          by_cases htt : t = t'
          · exact Filter.Eventually.of_forall fun k hne => absurd htt hne
          · have hpos : 0 < ‖t.1 - t'.1‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr fun hval => htt (Subtype.ext hval))
            filter_upwards [eventually_large _ hpos 2] with k hk _ using hk
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun k hk c hc => ?_⟩
      obtain ⟨hk1, hk2⟩ := hN k hk
      have hsum : ∑ g ∈ F, c g • a g k =
          cfcₙ (∑ g ∈ F, fun z => c g • bump g.1 k z) h := by
        rw [cfcₙ_sum (fun (g : Γ) (z : ℂ) => c g • bump g.1 k z) h F
          (fun g _ => ((bump_continuous g.1 k).const_smul (c g)).continuousOn)
          (fun g hg => by simp [bump_zero g.1 k (hk1 g hg)])]
        refine Finset.sum_congr rfl fun g hg => ?_
        exact (cfcₙ_smul (c g) (bump g.1 k) h (bump_continuous g.1 k).continuousOn
          (bump_zero g.1 k (hk1 g hg))).symm
      rw [hsum]
      apply norm_cfcₙ_le
      intro x hx
      simp only [Finset.sum_apply]
      by_cases hex : ∃ g ∈ F, bump g.1 k x ≠ 0
      · obtain ⟨g0, hg0, hne⟩ := hex
        rw [Finset.sum_eq_single_of_mem g0 hg0]
        · rw [norm_smul]
          calc ‖c g0‖ * ‖bump g0.1 k x‖ ≤ 1 * 1 :=
                mul_le_mul (hc g0) (norm_bump_le _ _ _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · intro g' hg' hne'
          have hz : bump g'.1 k x = 0 := by
            by_contra hne2
            have e1 := bump_supp _ _ _ hne
            have e2 := bump_supp _ _ _ hne2
            have e3 := hk2 g' hg' g0 hg0 hne'
            have e4 : ‖g'.1 - g0.1‖ ≤ ‖x - g0.1‖ + ‖x - g'.1‖ := by
              calc ‖g'.1 - g0.1‖ = ‖(x - g0.1) - (x - g'.1)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            have e5 := mul_le_mul_of_nonneg_left e4 (Nat.cast_nonneg (α := ℝ) k)
            linarith
          rw [hz, smul_zero]
      · have hex' : ∀ g ∈ F, bump g.1 k x = 0 := fun g hg => by
          by_contra hne
          exact hex ⟨g, hg, hne⟩
        rw [Finset.sum_eq_zero fun g hg => by rw [hex' g hg, smul_zero]]
        simp
    · -- h2
      intro t
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_large _ (norm_pos_iff.mpr t.2.2) 1)
      refine ⟨N, fun k hk => ?_⟩
      have h1 := norm_apply_le_norm_cfcₙ (bump t.1 k) h t.2.1 (bump_continuous t.1 k).continuousOn
        (bump_zero t.1 k (hN k hk)) hh
      rw [bump_self, norm_one] at h1
      exact h1
    · -- h3
      intro t
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_large _ (norm_pos_iff.mpr t.2.2) 1)
      refine ⟨N, fun n hn m hm z hz => ?_⟩
      have h0n := bump_zero t.1 n (hN n hn)
      have h0m := bump_zero t.1 m (hN m (le_trans hn hm))
      have cn := (bump_continuous t.1 n).continuousOn (s := quasispectrum ℂ h)
      have cm := (bump_continuous t.1 m).continuousOn (s := quasispectrum ℂ h)
      have e : a t m + z • (a t n - a t m) =
          cfcₙ (fun x => bump t.1 m x + z • (bump t.1 n x - bump t.1 m x)) h := by
        show cfcₙ (bump t.1 m) h + z • (cfcₙ (bump t.1 n) h - cfcₙ (bump t.1 m) h) = _
        rw [← cfcₙ_sub (bump t.1 n) (bump t.1 m) h cn h0n cm h0m,
          ← cfcₙ_smul z (fun x => bump t.1 n x - bump t.1 m x) h (cn.sub cm)
            (by simp [h0n, h0m]),
          ← cfcₙ_add (bump t.1 m) (fun x => z • (bump t.1 n x - bump t.1 m x)) h cm h0m
            ((cn.sub cm).const_smul z) (by simp [h0n, h0m])]
      rw [e]
      apply norm_cfcₙ_le
      intro x hx
      obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = max 0 (1 - (m : ℝ) * ‖x - t.1‖) := ⟨_, rfl⟩
      obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = max 0 (1 - (n : ℝ) * ‖x - t.1‖) := ⟨_, rfl⟩
      have hβ0 : 0 ≤ β := hβ ▸ le_max_left _ _
      have hββ' : β ≤ β' := by
        rw [hβ, hβ']
        exact max_le_max le_rfl (sub_le_sub_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (norm_nonneg _)) 1)
      have hβ1 : β' ≤ 1 := by
        rw [hβ']
        exact max_le zero_le_one
          (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)))
      have em : bump t.1 m x = (β : ℂ) := by rw [hβ]; rfl
      have en : bump t.1 n x = (β' : ℂ) := by rw [hβ']; rfl
      simp only [em, en]
      calc ‖(β : ℂ) + z • ((β' : ℂ) - (β : ℂ))‖ ≤ ‖(β : ℂ)‖ + ‖z • ((β' : ℂ) - (β : ℂ))‖ :=
            norm_add_le _ _
        _ = β + ‖z‖ * (β' - β) := by
            rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hβ0, Real.norm_of_nonneg (sub_nonneg.mpr hββ')]
        _ ≤ β + 1 * (β' - β) := by
            have := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hββ')
            linarith
        _ ≤ 1 := by linarith
  have := hΓ
  refine ((Set.countable_range (Subtype.val : Γ → ℂ)).insert 0).mono fun x hx => ?_
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · exact Or.inr ⟨⟨x, hx, hx0⟩, rfl⟩

/-! ### s36: real spectrum, spectral projections, steps 4 and 6 -/

/-- STEP 3 (real form): selfadjoint elements have countable real quasispectrum. -/
theorem countable_quasispectrum_real {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {E : Type*} [NonUnitalCStarAlgebra E]
    (Φ : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H)) (h : E) (hh : IsSelfAdjoint h) :
    (quasispectrum ℝ h).Countable := by
  have hc := countable_quasispectrum Φ h hh.isStarNormal
  have hsub : quasispectrum ℝ h ⊆ (algebraMap ℝ ℂ) ⁻¹' quasispectrum ℂ h := fun r hr =>
    (quasispectrum.algebraMap_mem_iff ℂ).mpr hr
  exact (hc.preimage (algebraMap ℝ ℂ).injective).mono hsub

/-- a countable set of reals misses a point of every nondegenerate open interval -/
theorem exists_gap (S : Set ℝ) (hS : S.Countable) (a b : ℝ) (hab : a < b) :
    ∃ r, a < r ∧ r < b ∧ r ∉ S := by
  by_contra hcon
  have hsub : Set.Ioo a b ⊆ S := fun r hr => by
    by_contra hrS
    exact hcon ⟨r, hr.1, hr.2, hrS⟩
  have h1 := Cardinal.le_aleph0_iff_set_countable.mpr (hS.mono hsub)
  rw [Cardinal.mk_Ioo_real hab] at h1
  exact absurd h1 (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- spectral projection `1_{(r,∞)}(h)` of a selfadjoint `h` at a level `r > 0` outside the
spectrum: it is a projection of the form `h * b`, nonzero if the spectrum meets `(r,∞)`, and if
it is a right unit for `h` then the spectrum below `r` is `{0}`. -/
theorem spectral_projection {E : Type*} [NonUnitalCStarAlgebra E] (h : E) (hh : IsSelfAdjoint h)
    (r : ℝ) (hr : 0 < r) (hrS : r ∉ quasispectrum ℝ h) :
    ∃ q : E, IsSelfAdjoint q ∧ q * q = q ∧ (∃ b : E, q = h * b) ∧
      ((∃ t ∈ quasispectrum ℝ h, r < t) → q ≠ 0) ∧
      (h * q = h → ∀ s ∈ quasispectrum ℝ h, s ≤ r → s = 0) := by
  let χ : ℝ → ℝ := fun x => if r < x then 1 else 0
  let g : ℝ → ℝ := fun x => if r < x then x⁻¹ else 0
  have hχdef : ∀ x, χ x = if r < x then 1 else 0 := fun x => rfl
  have hgdef : ∀ x, g x = if r < x then x⁻¹ else 0 := fun x => rfl
  have hloc : ∀ x ∈ quasispectrum ℝ h, x ≠ r := fun x hx hxr => hrS (hxr ▸ hx)
  have hχc : ContinuousOn χ (quasispectrum ℝ h) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (hloc x hx) with hlt | hgt
    · have : χ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        rw [hχdef, if_neg (not_lt.mpr (le_of_lt hy))]
      exact continuousAt_const.congr this.symm
    · have : χ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        rw [hχdef, if_pos (show r < y from hy)]
      exact continuousAt_const.congr this.symm
  have hgc : ContinuousOn g (quasispectrum ℝ h) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (hloc x hx) with hlt | hgt
    · have : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        rw [hgdef, if_neg (not_lt.mpr (le_of_lt hy))]
      exact continuousAt_const.congr this.symm
    · have : g =ᶠ[𝓝 x] fun y => y⁻¹ := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        rw [hgdef, if_pos (show r < y from hy)]
      exact (continuousAt_inv₀ (ne_of_gt (hr.trans hgt))).congr this.symm
  have hχ0 : χ 0 = 0 := by rw [hχdef, if_neg (not_lt.mpr hr.le)]
  have hg0 : g 0 = 0 := by rw [hgdef, if_neg (not_lt.mpr hr.le)]
  have hidc : ContinuousOn (id : ℝ → ℝ) (quasispectrum ℝ h) := continuousOn_id
  refine ⟨cfcₙ χ h, cfcₙ_predicate χ h, ?_, ⟨cfcₙ g h, ?_⟩, ?_, ?_⟩
  · rw [← cfcₙ_mul χ χ h hχc hχ0 hχc hχ0]
    exact cfcₙ_congr fun x _ => by
      show χ x * χ x = χ x
      rw [hχdef]; split_ifs <;> simp
  · have e : cfcₙ χ h = cfcₙ (fun x => id x * g x) h :=
      cfcₙ_congr fun x _ => by
        show χ x = id x * g x
        rw [hχdef, hgdef, id]
        split_ifs with hx
        · rw [mul_inv_cancel₀ (ne_of_gt (hr.trans hx))]
        · rw [mul_zero]
    rw [e, cfcₙ_mul id g h hidc rfl hgc hg0, cfcₙ_id ℝ h (ha := hh)]
  · rintro ⟨t, ht, hrt⟩ h0
    have h1 := norm_apply_le_norm_cfcₙ χ h ht hχc hχ0 hh
    rw [h0, hχdef, if_pos hrt, norm_zero, norm_one] at h1
    exact absurd h1 (by norm_num)
  · intro hq s hs hsr
    have e : cfcₙ (fun x : ℝ => id x * χ x) h = cfcₙ (id : ℝ → ℝ) h := by
      rw [cfcₙ_mul id χ h hidc rfl hχc hχ0, cfcₙ_id ℝ h (ha := hh), hq]
    have heq := (cfcₙ_eq_cfcₙ_iff_eqOn hh (hidc.mul hχc) (by simp [hχ0]) hidc rfl).mp e
    have h2 : id s * χ s = id s := heq hs
    rw [hχdef, if_neg (not_lt.mpr hsr), mul_zero] at h2
    exact h2.symm

theorem quasispectrum_neg {E : Type*} [NonUnitalCStarAlgebra E] (h : E) (hh : IsSelfAdjoint h)
    (t : ℝ) (ht : t ∈ quasispectrum ℝ h) : -t ∈ quasispectrum ℝ (-h) := by
  have e : cfcₙ (fun x : ℝ => -x) h = -h := cfcₙ_neg_id h (ha := hh)
  have h1 := cfcₙ_map_quasispectrum (fun x : ℝ => -x) h (hf := continuous_neg.continuousOn)
    (hf0 := neg_zero) (ha := hh)
  rw [e] at h1
  rw [h1]
  exact ⟨t, ht, rfl⟩

theorem eq_zero_of_quasispectrum {E : Type*} [NonUnitalCStarAlgebra E] (h : E)
    (hh : IsSelfAdjoint h) (h0 : ∀ t ∈ quasispectrum ℝ h, t = 0) : h = 0 := by
  have e : cfcₙ (id : ℝ → ℝ) h = cfcₙ (0 : ℝ → ℝ) h := cfcₙ_congr fun x hx => by
    rw [h0 x hx]; rfl
  rw [cfcₙ_id ℝ h (ha := hh), cfcₙ_zero] at e
  exact e

/-- STEP 6 (positive case): a selfadjoint element of the corner of a minimal projection whose
spectrum contains `t > 0` equals `t • p`. -/
theorem minimal_scalar_pos {E : Type*} [NonUnitalCStarAlgebra E]
    (hcount : ∀ h : E, IsSelfAdjoint h → (quasispectrum ℝ h).Countable)
    (p : E) (hp : IsSelfAdjoint p)
    (hmin : ∀ q : E, IsSelfAdjoint q → q * q = q → p * q = q → q = 0 ∨ q = p)
    (h : E) (hh : IsSelfAdjoint h) (hph : p * h = h)
    (t : ℝ) (ht : t ∈ quasispectrum ℝ h) (ht0 : 0 < t) : h = t • p := by
  have hhp : h * p = h := by
    have h1 := congrArg star hph
    rwa [star_mul, hh.star_eq, hp.star_eq] at h1
  have key : ∀ t' ∈ quasispectrum ℝ h, 0 < t' → ∀ s ∈ quasispectrum ℝ h, s < t' → s = 0 := by
    intro t' ht' ht'0 s hs hst
    obtain ⟨r, hr1a, hr1b, hr2⟩ := exists_gap _ (hcount h hh) (max s 0) t' (max_lt hst ht'0)
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr1a
    have hsr : s ≤ r := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr1a)
    obtain ⟨q, hq1, hq2, ⟨b, hqb⟩, hq3, hq4⟩ := spectral_projection h hh r hr0 hr2
    have hpq : p * q = q := by rw [hqb, ← mul_assoc, hph]
    rcases hmin q hq1 hq2 hpq with h0 | h1
    · exact absurd h0 (hq3 ⟨t', ht', hr1b⟩)
    · exact hq4 (by rw [h1, hhp]) s hs hsr
  have hS : ∀ s ∈ quasispectrum ℝ h, s = 0 ∨ s = t := by
    intro s hs
    rcases lt_trichotomy s t with hlt | heq | hgt
    · exact Or.inl (key t ht ht0 s hs hlt)
    · exact Or.inr heq
    · exact absurd (key s hs (ht0.trans hgt) t ht hgt) (ne_of_gt ht0)
  have hsq : h * h = t • h := by
    have e1 : cfcₙ (fun x : ℝ => id x * id x) h = h * h := by
      rw [cfcₙ_mul id id h continuousOn_id rfl continuousOn_id rfl, cfcₙ_id ℝ h (ha := hh)]
    have e2 : cfcₙ (fun x : ℝ => t * x) h = t • h := cfcₙ_const_mul_id t h hh
    rw [← e1, ← e2]
    exact cfcₙ_congr fun x hx => by
      show id x * id x = t * x
      rcases hS x hx with h0 | h1
      · rw [h0]; simp
      · rw [h1]; rfl
  have ht' : t ≠ 0 := ne_of_gt ht0
  have hq1 : IsSelfAdjoint (t⁻¹ • h) := (IsSelfAdjoint.all t⁻¹).smul hh
  have hq2 : (t⁻¹ • h) * (t⁻¹ • h) = t⁻¹ • h := by
    rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ht',
      mul_one]
  have hq3 : p * (t⁻¹ • h) = t⁻¹ • h := by rw [mul_smul_comm, hph]
  rcases hmin _ hq1 hq2 hq3 with h0 | h1
  · exfalso
    have hh0 : h = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero ht')
    have h2 := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le h ht hh
    rw [hh0, norm_zero] at h2
    exact ht' (norm_le_zero_iff.mp h2)
  · rw [← h1, smul_smul, mul_inv_cancel₀ ht', one_smul]

/-- STEP 6 (selfadjoint case) -/
theorem minimal_scalar {E : Type*} [NonUnitalCStarAlgebra E]
    (hcount : ∀ h : E, IsSelfAdjoint h → (quasispectrum ℝ h).Countable)
    (p : E) (hp : IsSelfAdjoint p)
    (hmin : ∀ q : E, IsSelfAdjoint q → q * q = q → p * q = q → q = 0 ∨ q = p)
    (h : E) (hh : IsSelfAdjoint h) (hph : p * h = h) : ∃ c : ℝ, h = c • p := by
  by_cases h1 : ∃ t ∈ quasispectrum ℝ h, 0 < t
  · obtain ⟨t, ht, ht0⟩ := h1
    exact ⟨t, minimal_scalar_pos hcount p hp hmin h hh hph t ht ht0⟩
  by_cases h2 : ∃ t ∈ quasispectrum ℝ h, t < 0
  · obtain ⟨t, ht, ht0⟩ := h2
    have h3 := minimal_scalar_pos hcount p hp hmin (-h) hh.neg (by rw [mul_neg, hph]) (-t)
      (quasispectrum_neg h hh t ht) (by linarith)
    refine ⟨t, ?_⟩
    rw [neg_smul] at h3
    exact neg_injective h3
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    apply eq_zero_of_quasispectrum h hh
    intro x hx
    have e1 : x ≤ 0 := not_lt.mp fun hlt => h1 ⟨x, hx, hlt⟩
    have e2 : 0 ≤ x := not_lt.mp fun hlt => h2 ⟨x, hx, hlt⟩
    exact le_antisymm e1 e2

/-- STEP 6: the corner of a minimal projection is one-dimensional. -/
theorem minimal_corner {E : Type*} [NonUnitalCStarAlgebra E]
    (hcount : ∀ h : E, IsSelfAdjoint h → (quasispectrum ℝ h).Countable)
    (p : E) (hp : IsSelfAdjoint p) (hpp : p * p = p)
    (hmin : ∀ q : E, IsSelfAdjoint q → q * q = q → p * q = q → q = 0 ∨ q = p)
    (a : E) : ∃ c : ℂ, p * a * p = c • p := by
  obtain ⟨x, hx⟩ : ∃ x : E, x = p * a * p := ⟨_, rfl⟩
  have hpx : p * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, hpp]
  have hxs : p * star x = star x := by
    rw [hx, star_mul, star_mul, hp.star_eq, ← mul_assoc p p, hpp]
  have h1 : IsSelfAdjoint (x + star x) := by
    rw [isSelfAdjoint_iff, star_add, star_star, add_comm]
  have h2 : IsSelfAdjoint (Complex.I • (star x - x)) := by
    rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  obtain ⟨c1, hc1⟩ := minimal_scalar hcount p hp hmin _ h1 (by rw [mul_add, hpx, hxs])
  obtain ⟨c2, hc2⟩ := minimal_scalar hcount p hp hmin _ h2
    (by rw [mul_smul_comm, mul_sub, hpx, hxs])
  have hI : Complex.I / 2 * Complex.I = -(1 / 2 : ℂ) := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring
  have hx' : x = (1 / 2 : ℂ) • (x + star x) +
      (Complex.I / 2) • (Complex.I • (star x - x)) := by
    rw [smul_smul, hI]; module
  refine ⟨(1 / 2 : ℂ) * c1 + (Complex.I / 2) * c2, ?_⟩
  rw [← hx, hx', hc1, hc2, ← Complex.coe_smul c1 p, ← Complex.coe_smul c2 p, smul_smul,
    smul_smul, ← add_smul]

/-- STEP 4: a nonzero C⋆-algebra all of whose selfadjoint elements have countable spectrum
contains a nonzero projection. -/
theorem exists_projection {E : Type*} [NonUnitalCStarAlgebra E]
    (hcount : ∀ h : E, IsSelfAdjoint h → (quasispectrum ℝ h).Countable)
    (hne : ∃ a : E, a ≠ 0) : ∃ q : E, q ≠ 0 ∧ IsSelfAdjoint q ∧ q * q = q := by
  obtain ⟨a, ha⟩ := hne
  have hh : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
  have hne : star a * a ≠ 0 := fun h0 => ha ((CStarRing.star_mul_self_eq_zero_iff a).mp h0)
  have key : ∀ h : E, IsSelfAdjoint h → (∃ t ∈ quasispectrum ℝ h, 0 < t) →
      ∃ q : E, q ≠ 0 ∧ IsSelfAdjoint q ∧ q * q = q := by
    rintro h hh ⟨t, ht, ht0⟩
    obtain ⟨r, hr1, hr2, hrS⟩ := exists_gap _ (hcount h hh) 0 t ht0
    obtain ⟨q, hq1, hq2, -, hq3, -⟩ := spectral_projection h hh r hr1 hrS
    exact ⟨q, hq3 ⟨t, ht, hr2⟩, hq1, hq2⟩
  by_cases h1 : ∃ t ∈ quasispectrum ℝ (star a * a), 0 < t
  · exact key _ hh h1
  by_cases h2 : ∃ t ∈ quasispectrum ℝ (star a * a), t < 0
  · obtain ⟨t, ht, ht0⟩ := h2
    exact key _ hh.neg ⟨-t, quasispectrum_neg _ hh t ht, by linarith⟩
  · exfalso
    apply hne
    apply eq_zero_of_quasispectrum _ hh
    intro x hx
    have e1 : x ≤ 0 := not_lt.mp fun hlt => h1 ⟨x, hx, hlt⟩
    have e2 : 0 ≤ x := not_lt.mp fun hlt => h2 ⟨x, hx, hlt⟩
    exact le_antisymm e1 e2

/-! ### s36: step 5 (Cantor tree) and the assembled lemma `exists_minimal_projection` -/

theorem not_countable_branches : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
  have h1 := congrFun hn n
  cases h : f n n <;> simp [h] at h1

/-- STEP 5: no Cantor tree of nonzero projections, hence a minimal projection exists.  The
hypothesis `horth` (norm of a combination of pairwise orthogonal projections) is discharged for
subalgebras of `B(H)` by `horth_subalgebra`. -/
theorem exists_minimal_of_no_tree {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {E : Type*} [NonUnitalCStarAlgebra E]
    (Φ : ((E →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))
    (horth : ∀ (ι : Type) (F : Finset ι) (p : ι → E) (c : ι → ℂ), (∀ i, IsSelfAdjoint (p i)) →
      (∀ i, p i * p i = p i) → (∀ i j, i ≠ j → p i * p j = 0) → (∀ i, ‖c i‖ ≤ 1) →
      ‖∑ i ∈ F, c i • p i‖ ≤ 1)
    (p₀ : E) (hp₀ : p₀ ≠ 0 ∧ IsSelfAdjoint p₀ ∧ p₀ * p₀ = p₀) :
    ∃ p : E, p ≠ 0 ∧ IsSelfAdjoint p ∧ p * p = p ∧
      ∀ q : E, IsSelfAdjoint q → q * q = q → p * q = q → q = 0 ∨ q = p := by
  by_contra hno
  have hsplit : ∀ p : {p : E // p ≠ 0 ∧ IsSelfAdjoint p ∧ p * p = p},
      ∃ q : E, IsSelfAdjoint q ∧ q * q = q ∧ p.1 * q = q ∧ q ≠ 0 ∧ q ≠ p.1 := by
    intro p
    by_contra hq
    apply hno
    refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, fun q hq1 hq2 hq3 => ?_⟩
    by_contra hq4
    rw [not_or] at hq4
    exact hq ⟨q, hq1, hq2, hq3, hq4.1, hq4.2⟩
  choose sp hsp1 hsp2 hsp3 hsp4 hsp5 using hsplit
  have hadj : ∀ p q : E, IsSelfAdjoint p → IsSelfAdjoint q → p * q = q → q * p = q := by
    intro p q hp hq hpq
    have h1 := congrArg star hpq
    rwa [star_mul, hq.star_eq, hp.star_eq] at h1
  let child : {p : E // p ≠ 0 ∧ IsSelfAdjoint p ∧ p * p = p} → Bool →
      {p : E // p ≠ 0 ∧ IsSelfAdjoint p ∧ p * p = p} := fun p b =>
    if b then ⟨sp p, hsp4 p, hsp1 p, hsp2 p⟩
    else ⟨p.1 - sp p, sub_ne_zero.mpr (Ne.symm (hsp5 p)), p.2.2.1.sub (hsp1 p), by
      have hqp := hadj p.1 (sp p) p.2.2.1 (hsp1 p) (hsp3 p)
      rw [sub_mul, mul_sub, mul_sub, p.2.2.2, hsp3 p, hqp, hsp2 p, sub_self, sub_zero]⟩
  have hc1 : ∀ p b, p.1 * (child p b).1 = (child p b).1 := by
    intro p b
    cases b
    · show p.1 * (p.1 - sp p) = p.1 - sp p
      rw [mul_sub, p.2.2.2, hsp3 p]
    · show p.1 * sp p = sp p
      exact hsp3 p
  have hc2 : ∀ p b b', b ≠ b' → (child p b).1 * (child p b').1 = 0 := by
    intro p b b' hbb
    have hqp := hadj p.1 (sp p) p.2.2.1 (hsp1 p) (hsp3 p)
    cases b <;> cases b'
    · exact absurd rfl hbb
    · show (p.1 - sp p) * sp p = 0
      rw [sub_mul, hsp3 p, hsp2 p, sub_self]
    · show sp p * (p.1 - sp p) = 0
      rw [mul_sub, hqp, hsp2 p, sub_self]
    · exact absurd rfl hbb
  let node : (ℕ → Bool) → ℕ → {p : E // p ≠ 0 ∧ IsSelfAdjoint p ∧ p * p = p} := fun β n =>
    Nat.rec (motive := fun _ => {p : E // p ≠ 0 ∧ IsSelfAdjoint p ∧ p * p = p}) ⟨p₀, hp₀⟩
      (fun k pk => child pk (β k)) n
  have hnodeS : ∀ β n, node β (n + 1) = child (node β n) (β n) := fun β n => rfl
  let a : (ℕ → Bool) → ℕ → E := fun β n => (node β n).1
  have haS : ∀ β n, a β (n + 1) = (child (node β n) (β n)).1 := fun β n => rfl
  have ha1 : ∀ β n, IsSelfAdjoint (a β n) := fun β n => (node β n).2.2.1
  have ha2 : ∀ β n, a β n * a β n = a β n := fun β n => (node β n).2.2.2
  have ha0 : ∀ β n, a β n ≠ 0 := fun β n => (node β n).2.1
  have T2 : ∀ β n m, n ≤ m → a β n * a β m = a β m := by
    intro β n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ha2 β n
    | succ m hm ih =>
      have h1 : a β m * a β (m + 1) = a β (m + 1) := by
        rw [haS]; exact hc1 (node β m) (β m)
      calc a β n * a β (m + 1) = a β n * (a β m * a β (m + 1)) := by rw [h1]
        _ = (a β n * a β m) * a β (m + 1) := (mul_assoc _ _ _).symm
        _ = a β m * a β (m + 1) := by rw [ih]
        _ = a β (m + 1) := h1
  have T2' : ∀ β n m, n ≤ m → a β m * a β n = a β m := fun β n m hnm =>
    hadj _ _ (ha1 β n) (ha1 β m) (T2 β n m hnm)
  have T1 : ∀ β β' n, (∀ k < n, β k = β' k) → node β n = node β' n := by
    intro β β' n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hk
      rw [hnodeS, hnodeS, ih (fun k hk' => hk k (Nat.lt_succ_of_lt hk')),
        hk n (Nat.lt_succ_self n)]
  have T3 : ∀ β β', β ≠ β' → ∃ K, ∀ n ≥ K, a β n * a β' n = 0 := by
    intro β β' hne
    have hex : ∃ k, β k ≠ β' k := by
      by_contra hall
      apply hne
      funext k
      by_contra hk
      exact hall ⟨k, hk⟩
    classical
    obtain ⟨k, hk, hlt⟩ : ∃ k, β k ≠ β' k ∧ ∀ j < k, β j = β' j :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => by
        by_contra h
        exact Nat.find_min hex hj h⟩
    have hnode : node β k = node β' k := T1 β β' k hlt
    have h0 : a β (k + 1) * a β' (k + 1) = 0 := by
      rw [haS, haS, ← hnode]
      exact hc2 _ _ _ hk
    refine ⟨k + 1, fun n hn => ?_⟩
    calc a β n * a β' n = (a β n * a β (k + 1)) * (a β' (k + 1) * a β' n) := by
          rw [T2' β (k + 1) n hn, T2 β' (k + 1) n hn]
      _ = a β n * (a β (k + 1) * a β' (k + 1)) * a β' n := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hcount : Countable (ℕ → Bool) := by
    apply countable_of_bidual_family' Φ a
    · intro F
      have hev : ∀ᶠ n : ℕ in atTop, ∀ β ∈ F, ∀ β' ∈ F, β ≠ β' → a β n * a β' n = 0 := by
        rw [Filter.eventually_all_finset]
        intro β _
        rw [Filter.eventually_all_finset]
        intro β' _
        by_cases hbb : β = β'
        · exact Filter.Eventually.of_forall fun n hne => absurd hbb hne
        · obtain ⟨K, hK⟩ := T3 β β' hbb
          filter_upwards [eventually_ge_atTop K] with n hn _ using hK n hn
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun n hn c hc => ?_⟩
      have h1 := horth {x // x ∈ F} Finset.univ (fun i => a i.1 n) (fun i => c i.1)
        (fun i => ha1 i.1 n) (fun i => ha2 i.1 n)
        (fun i j hij => hN n hn i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)))
        (fun i => hc i.1)
      rw [← Finset.sum_coe_sort F (fun g => c g • a g n)]
      exact h1
    · intro β
      refine ⟨0, fun n _ => ?_⟩
      have hpos : 0 < ‖a β n‖ := norm_pos_iff.mpr (ha0 β n)
      have h1 := norm_mul_le (a β n) (a β n)
      rw [ha2 β n] at h1
      exact le_of_mul_le_mul_right (by rw [one_mul]; exact h1) hpos
    · intro β
      refine ⟨0, fun n _ m hm z hz => ?_⟩
      have hnm : a β n * a β m = a β m := T2 β n m hm
      have hmn : a β m * a β n = a β m := T2' β n m hm
      have hmm : a β m * a β m = a β m := ha2 β m
      have hnn : a β n * a β n = a β n := ha2 β n
      have h1 := horth Bool Finset.univ (fun b => if b then a β m else a β n - a β m)
        (fun b => if b then 1 else z) ?_ ?_ ?_ ?_
      · simpa using h1
      · intro b
        cases b
        · exact (ha1 β n).sub (ha1 β m)
        · exact ha1 β m
      · intro b
        cases b
        · show (a β n - a β m) * (a β n - a β m) = a β n - a β m
          rw [sub_mul, mul_sub, mul_sub, hnn, hnm, hmn, hmm, sub_self, sub_zero]
        · exact hmm
      · intro b b' hbb
        cases b <;> cases b'
        · exact absurd rfl hbb
        · show (a β n - a β m) * a β m = 0
          rw [sub_mul, hnm, hmm, sub_self]
        · show a β m * (a β n - a β m) = 0
          rw [mul_sub, hmn, hmm, sub_self]
        · exact absurd rfl hbb
      · intro b
        cases b
        · exact hz
        · simp
  exact not_countable_branches hcount

/-- the hypothesis `horth` of `exists_minimal_of_no_tree` holds in every ⋆-subalgebra of `B(H)` -/
theorem horth_subalgebra {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ι : Type) (F : Finset ι)
    (p : ι → A) (c : ι → ℂ) (hsa : ∀ i, IsSelfAdjoint (p i)) (hid : ∀ i, p i * p i = p i)
    (horth : ∀ i j, i ≠ j → p i * p j = 0) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖∑ i ∈ F, c i • p i‖ ≤ 1 := by
  have e : ((∑ i ∈ F, c i • p i : A) : H →L[ℂ] H) = ∑ i ∈ F, c i • (p i : H →L[ℂ] H) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  have hn : ‖∑ i ∈ F, c i • p i‖ = ‖((∑ i ∈ F, c i • p i : A) : H →L[ℂ] H)‖ := rfl
  rw [hn, e]
  apply norm_sum_orthogonal_le F (fun i => (p i : H →L[ℂ] H)) c
  · intro i x y
    have h1 : star (p i : H →L[ℂ] H) = (p i : H →L[ℂ] H) :=
      congrArg Subtype.val (hsa i).star_eq
    have h2 := ContinuousLinearMap.adjoint_inner_right (p i : H →L[ℂ] H) x y
    rw [← ContinuousLinearMap.star_eq_adjoint, h1] at h2
    exact h2.symm
  · intro i x
    have h1 : (p i : H →L[ℂ] H) * (p i : H →L[ℂ] H) = (p i : H →L[ℂ] H) :=
      congrArg Subtype.val (hid i)
    exact congrArg (fun q : H →L[ℂ] H => q x) h1
  · intro i j hij x
    have h1 : (p i : H →L[ℂ] H) * (p j : H →L[ℂ] H) = 0 :=
      congrArg Subtype.val (horth i j hij)
    exact congrArg (fun q : H →L[ℂ] H => q x) h1
  · exact hc

/-- STEPS 3–6 assembled, in terms of the hypotheses of the statement (strong form, keeping the
minimality of `e`): `A` contains a nonzero projection `e` without proper nonzero subprojection in
`A`, and `e A e = ℂ e`. -/
theorem exists_minimal_projection' {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (hnu : ¬ ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a)
    (hΦ : letI : SeminormedAddCommGroup (A →L[ℂ] ℂ) := inferInstance
          letI : NormedSpace ℂ (A →L[ℂ] ℂ) := inferInstance
          Nonempty (((A →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))) :
    ∃ e : A, e ≠ 0 ∧ IsSelfAdjoint e ∧ e * e = e ∧
      (∀ q : A, IsSelfAdjoint q → q * q = q → e * q = q → q = 0 ∨ q = e) ∧
      ∀ a : A, ∃ c : ℂ, e * a * e = c • e := by
  obtain ⟨Φ⟩ := hΦ
  have : IsClosed (A : Set (H →L[ℂ] H)) := hA
  have hcount : ∀ h : A, IsSelfAdjoint h → (quasispectrum ℝ h).Countable :=
    fun h hh => countable_quasispectrum_real Φ h hh
  have hne : ∃ a : A, a ≠ 0 := by
    by_contra hall
    apply hnu
    refine ⟨0, fun a => ?_⟩
    have ha : a = 0 := by
      by_contra ha
      exact hall ⟨a, ha⟩
    rw [ha]
    simp
  obtain ⟨p₀, hp₀⟩ := exists_projection hcount hne
  obtain ⟨p, hp0, hp1, hp2, hmin⟩ :=
    exists_minimal_of_no_tree Φ (fun ι F p c => horth_subalgebra A ι F p c) p₀ hp₀
  exact ⟨p, hp0, hp1, hp2, hmin, fun a => minimal_corner hcount p hp1 hp2 hmin a⟩

/-- STEPS 3–6 assembled, in terms of the hypotheses of the statement: `A` contains a nonzero
projection `e` with `e A e = ℂ e`. -/
theorem exists_minimal_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (hnu : ¬ ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a)
    (hΦ : letI : SeminormedAddCommGroup (A →L[ℂ] ℂ) := inferInstance
          letI : NormedSpace ℂ (A →L[ℂ] ℂ) := inferInstance
          Nonempty (((A →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))) :
    ∃ e : A, e ≠ 0 ∧ IsSelfAdjoint e ∧ e * e = e ∧ ∀ a : A, ∃ c : ℂ, e * a * e = c • e := by
  obtain ⟨e, h0, h1, h2, -, h3⟩ := exists_minimal_projection' A hA hnu hΦ
  exact ⟨e, h0, h1, h2, h3⟩

/-- (free corollary of Step 1, for Step 7) pairwise orthogonal nonzero projections of a separable
Hilbert space form a countable family. -/
theorem countable_orthogonal_projections {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] {Γ : Type*}
    (p : Γ → (H →L[ℂ] H)) (hne : ∀ g, p g ≠ 0)
    (hsa : ∀ g, ∀ x y, ⟪p g x, y⟫_ℂ = ⟪x, p g y⟫_ℂ) (hid : ∀ g, ∀ x, p g (p g x) = p g x)
    (horth : ∀ g h, g ≠ h → ∀ x, p g (p h x) = 0) : Countable Γ :=
  countable_of_c0_family p hne fun F c hc => norm_sum_orthogonal_le F p c hsa hid horth hc

/-! ### s36 bonus (for STEP 8b): the L-projection attached to an increasing approximate unit -/

/-- STEP 8b (abstract form, iterated limits, no off-diagonal lemma): let `p n` be an increasing
sequence in the unit ball of a normed algebra `E` (`p m * p n = p n` for `n ≤ m`) such that
`p k * a * p j → a * p j` (`k → ∞`), `p n * b * p m → p n * b` (`m → ∞`), and such that the "block"
elements `p n * b * p m + (1 - p k) * a * (1 - p m)` (`n ≤ k`) have norm `≤ 1` for `a, b` in the
unit ball.  Then `Ep φ = lim_U φ (p n * ·)` is an idempotent on `E*` with the L-identity, killing
every functional that vanishes on all `p n * a`, and `Ep ≠ 0` when `p 0 ≠ 0`. -/
theorem exists_L_projection_of_approx_unit {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    (p : ℕ → E) (hp1 : ∀ n, ‖p n‖ ≤ 1)
    (hmono : ∀ n m, n ≤ m → p m * p n = p n)
    (hblock : ∀ n m k (a b : E), n ≤ k → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖p n * b * p m + (a - p k * a - a * p m + p k * a * p m)‖ ≤ 1)
    (hL : ∀ (a : E) (j : ℕ), Tendsto (fun k => p k * a * p j) atTop (𝓝 (a * p j)))
    (hR : ∀ (b : E) (n : ℕ), Tendsto (fun m => p n * b * p m) atTop (𝓝 (p n * b)))
    (hne : p 0 ≠ 0) :
    ∃ Ep : (E →L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ), (∀ φ, Ep (Ep φ) = Ep φ) ∧
      (∀ φ, ‖φ‖ = ‖Ep φ‖ + ‖φ - Ep φ‖) ∧
      (∀ φ : E →L[ℂ] ℂ, (∀ n (a : E), φ (p n * a) = 0) → Ep φ = 0) ∧ ∃ φ, Ep φ ≠ 0 := by
  have hbd : ∀ (φ : E →L[ℂ] ℂ) (a : E) (n : ℕ), ‖φ (p n * a)‖ ≤ ‖φ‖ * ‖a‖ := by
    intro φ a n
    have h1 : ‖p n * a‖ ≤ 1 * ‖a‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hp1 n) (norm_nonneg _))
    calc ‖φ (p n * a)‖ ≤ ‖φ‖ * ‖p n * a‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (1 * ‖a‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖φ‖ * ‖a‖ := by ring
  have hex : ∀ (φ : E →L[ℂ] ℂ) (a : E), ∃ l : ℂ,
      Tendsto (fun n => φ (p n * a)) (hyperfilter ℕ : Filter ℕ) (𝓝 l) :=
    fun φ a => ulim_exists _ (‖φ‖ * ‖a‖) ⟨0, fun n _ => hbd φ a n⟩
  choose L hLim using hex
  have hLb : ∀ φ a, ‖L φ a‖ ≤ ‖φ‖ * ‖a‖ := fun φ a =>
    le_of_tendsto (hLim φ a).norm (Filter.Eventually.of_forall fun n => hbd φ a n)
  let L1 : (E →L[ℂ] ℂ) → (E →L[ℂ] ℂ) := fun φ =>
    LinearMap.mkContinuous
      { toFun := L φ
        map_add' := fun a b => by
          refine tendsto_nhds_unique (hLim φ (a + b)) ?_
          simpa [mul_add] using (hLim φ a).add (hLim φ b)
        map_smul' := fun c a => by
          refine tendsto_nhds_unique (hLim φ (c • a)) ?_
          simpa [mul_smul_comm] using (hLim φ a).const_smul c } ‖φ‖ (hLb φ)
  have hL1 : ∀ φ a, L1 φ a = L φ a := fun φ a => rfl
  have hL1n : ∀ φ, ‖L1 φ‖ ≤ ‖φ‖ := fun φ => LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  let Ep : (E →L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := L1
        map_add' := fun φ ψ => by
          ext a
          show L (φ + ψ) a = L φ a + L ψ a
          refine tendsto_nhds_unique (hLim (φ + ψ) a) ?_
          simpa using (hLim φ a).add (hLim ψ a)
        map_smul' := fun c φ => by
          ext a
          show L (c • φ) a = c • L φ a
          refine tendsto_nhds_unique (hLim (c • φ) a) ?_
          simpa using (hLim φ a).const_smul c } 1 (fun φ => by rw [one_mul]; exact hL1n φ)
  have hEpn : ∀ φ, ‖Ep φ‖ ≤ ‖φ‖ := hL1n
  have hEplim : ∀ φ a, Tendsto (fun n => φ (p n * a)) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (Ep φ a)) := hLim
  refine ⟨Ep, ?_, ?_, ?_, ?_⟩
  · intro φ
    ext a
    refine tendsto_nhds_unique (hEplim (Ep φ) a) ?_
    have hconst : ∀ m, Ep φ (p m * a) = φ (p m * a) := by
      intro m
      refine tendsto_nhds_unique (hEplim φ (p m * a)) ?_
      have hat : ∀ᶠ n in (atTop : Filter ℕ), φ (p m * a) = φ (p n * (p m * a)) := by
        filter_upwards [eventually_ge_atTop m] with n hn
        rw [← mul_assoc, hmono m n hn]
      exact (tendsto_const_nhds).congr' (hat.filter_mono Nat.hyperfilter_le_atTop)
    simp only [hconst]
    exact hEplim φ a
  · intro φ
    apply le_antisymm
    · calc ‖φ‖ = ‖Ep φ + (φ - Ep φ)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    · have key : ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖Ep φ b + (φ - Ep φ) a‖ ≤ ‖φ‖ := by
        intro a b ha hb
        have s1 : ∀ n m, ‖φ (p n * b * p m) + (φ - Ep φ) a‖ ≤ ‖φ‖ := by
          intro n m
          have ht : Tendsto
              (fun k => φ (p n * b * p m + (a - p k * a - a * p m + p k * a * p m)))
              (hyperfilter ℕ : Filter ℕ) (𝓝 (φ (p n * b * p m) + (φ - Ep φ) a)) := by
            have e : ∀ k, φ (p n * b * p m + (a - p k * a - a * p m + p k * a * p m)) =
                φ (p n * b * p m) + (φ a - φ (p k * a) - φ (a * p m) + φ (p k * a * p m)) := by
              intro k
              simp only [map_add, map_sub]
            simp only [e]
            have t1 := hEplim φ a
            have t2 : Tendsto (fun k => φ (p k * a * p m)) (hyperfilter ℕ : Filter ℕ)
                (𝓝 (φ (a * p m))) :=
              ((φ.continuous.tendsto _).comp (hL a m)).mono_left Nat.hyperfilter_le_atTop
            have t3 := (tendsto_const_nhds (x := φ (p n * b * p m))
              (f := (hyperfilter ℕ : Filter ℕ))).add
              ((((tendsto_const_nhds (x := φ a) (f := (hyperfilter ℕ : Filter ℕ))).sub t1).sub
                (tendsto_const_nhds (x := φ (a * p m)))).add t2)
            have e2 : φ (p n * b * p m) + (φ - Ep φ) a =
                φ (p n * b * p m) + (φ a - Ep φ a - φ (a * p m) + φ (a * p m)) := by
              show φ (p n * b * p m) + (φ a - Ep φ a) = _
              ring
            rw [e2]
            exact t3
          have hat : ∀ᶠ k in (atTop : Filter ℕ),
              ‖φ (p n * b * p m + (a - p k * a - a * p m + p k * a * p m))‖ ≤ ‖φ‖ := by
            filter_upwards [eventually_ge_atTop n] with k hk
            calc _ ≤ ‖φ‖ * ‖p n * b * p m + (a - p k * a - a * p m + p k * a * p m)‖ :=
                  φ.le_opNorm _
              _ ≤ ‖φ‖ * 1 :=
                  mul_le_mul_of_nonneg_left (hblock n m k a b hk ha hb) (norm_nonneg _)
              _ = ‖φ‖ := mul_one _
          exact le_of_tendsto ht.norm (hat.filter_mono Nat.hyperfilter_le_atTop)
        have s2 : ∀ n, ‖φ (p n * b) + (φ - Ep φ) a‖ ≤ ‖φ‖ := by
          intro n
          have ht : Tendsto (fun m => φ (p n * b * p m) + (φ - Ep φ) a) atTop
              (𝓝 (φ (p n * b) + (φ - Ep φ) a)) :=
            ((φ.continuous.tendsto _).comp (hR b n)).add tendsto_const_nhds
          exact le_of_tendsto ht.norm (Filter.Eventually.of_forall fun m => s1 n m)
        have ht : Tendsto (fun n => φ (p n * b) + (φ - Ep φ) a) (hyperfilter ℕ : Filter ℕ)
            (𝓝 (Ep φ b + (φ - Ep φ) a)) := (hEplim φ b).add tendsto_const_nhds
        exact le_of_tendsto ht.norm (Filter.Eventually.of_forall fun n => s2 n)
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (‖Ep φ‖ + ‖φ - Ep φ‖ - ‖φ‖) / 2 := ⟨_, rfl⟩
      obtain ⟨b, hb, hb'⟩ :=
        (Ep φ).exists_lt_apply_of_lt_opNorm (r := ‖Ep φ‖ - δ) (by linarith)
      obtain ⟨a, ha, ha'⟩ :=
        (φ - Ep φ).exists_lt_apply_of_lt_opNorm (r := ‖φ - Ep φ‖ - δ) (by linarith)
      obtain ⟨c1, hc1, hc1'⟩ := phase_exists (Ep φ b)
      obtain ⟨c2, hc2, hc2'⟩ := phase_exists ((φ - Ep φ) a)
      have hn1 : ‖c2 • a‖ ≤ 1 := by
        rw [norm_smul]
        calc ‖c2‖ * ‖a‖ ≤ 1 * 1 := mul_le_mul hc2 ha.le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hn2 : ‖c1 • b‖ ≤ 1 := by
        rw [norm_smul]
        calc ‖c1‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul hc1 hb.le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h1 := key (c2 • a) (c1 • b) hn1 hn2
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc1', hc2', ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      linarith
  · intro φ hφ
    ext a
    refine tendsto_nhds_unique (hEplim φ a) ?_
    simp only [hφ]
    exact tendsto_const_nhds
  · obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ (p 0) (norm_ne_zero_iff.mpr hne)
    refine ⟨g, fun h0 => ?_⟩
    have h1 : Ep g (p 0) = g (p 0) := by
      refine tendsto_nhds_unique (hEplim g (p 0)) ?_
      have hat : ∀ᶠ n in (atTop : Filter ℕ), g (p 0) = g (p n * p 0) := by
        filter_upwards with n
        rw [hmono 0 n (Nat.zero_le n)]
      exact (tendsto_const_nhds).congr' (hat.filter_mono Nat.hyperfilter_le_atTop)
    rw [h0] at h1
    have h1' : (0 : ℂ) = g (p 0) := h1
    rw [hg] at h1'
    exact (norm_ne_zero_iff.mpr hne) (RCLike.ofReal_eq_zero.mp h1'.symm)

/-- Pythagoras for a selfadjoint idempotent of a Hilbert space -/
theorem proj_pythagoras {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) (hsa : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (hid : ∀ x, P (P x) = P x) (ζ : H) :
    ‖P ζ‖ ^ 2 + ‖ζ - P ζ‖ ^ 2 = ‖ζ‖ ^ 2 := by
  have h0 : ⟪P ζ, ζ - P ζ⟫_ℂ = 0 := by
    rw [hsa, map_sub, hid, sub_self, inner_zero_right]
  have h := norm_add_sq (𝕜 := ℂ) (P ζ) (ζ - P ζ)
  rw [h0, add_sub_cancel] at h
  simp only [map_zero, mul_zero, add_zero] at h
  linarith

/-- the block element `Pn b Pm + (1 - Pk) a (1 - Pm)` has norm `≤ 1` when `Pn Pk = Pn` -/
theorem norm_block_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Pn Pm Pk a b : H →L[ℂ] H)
    (hsan : ∀ x y, ⟪Pn x, y⟫_ℂ = ⟪x, Pn y⟫_ℂ) (hidn : ∀ x, Pn (Pn x) = Pn x)
    (hsam : ∀ x y, ⟪Pm x, y⟫_ℂ = ⟪x, Pm y⟫_ℂ) (hidm : ∀ x, Pm (Pm x) = Pm x)
    (hsak : ∀ x y, ⟪Pk x, y⟫_ℂ = ⟪x, Pk y⟫_ℂ) (hidk : ∀ x, Pk (Pk x) = Pk x)
    (hnk : ∀ x, Pn (Pk x) = Pn x) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖Pn * b * Pm + (a - Pk * a - a * Pm + Pk * a * Pm)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => ?_
  rw [one_mul]
  obtain ⟨v, hv⟩ : ∃ v : H, v = a (ζ - Pm ζ) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : H, u' = b (Pm ζ) := ⟨_, rfl⟩
  have hx : (Pn * b * Pm + (a - Pk * a - a * Pm + Pk * a * Pm)) ζ = Pn u' + (v - Pk v) := by
    rw [hv, hu']
    show Pn (b (Pm ζ)) + (a ζ - Pk (a ζ) - a (Pm ζ) + Pk (a (Pm ζ))) =
      Pn (b (Pm ζ)) + (a (ζ - Pm ζ) - Pk (a (ζ - Pm ζ)))
    rw [map_sub, map_sub]
    abel
  have horth : ⟪Pn u', v - Pk v⟫_ℂ = 0 := by
    rw [hsan, map_sub, hnk, sub_self, inner_zero_right]
  have h1 := norm_add_sq (𝕜 := ℂ) (Pn u') (v - Pk v)
  rw [horth] at h1
  simp only [map_zero, mul_zero, add_zero] at h1
  have h2 := proj_pythagoras Pn hsan hidn u'
  have h3 := proj_pythagoras Pk hsak hidk v
  have h4 := proj_pythagoras Pm hsam hidm ζ
  have h5 : ‖u'‖ ≤ ‖Pm ζ‖ := by
    rw [hu']
    calc ‖b (Pm ζ)‖ ≤ ‖b‖ * ‖Pm ζ‖ := b.le_opNorm _
      _ ≤ 1 * ‖Pm ζ‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖Pm ζ‖ := one_mul _
  have h6 : ‖v‖ ≤ ‖ζ - Pm ζ‖ := by
    rw [hv]
    calc ‖a (ζ - Pm ζ)‖ ≤ ‖a‖ * ‖ζ - Pm ζ‖ := a.le_opNorm _
      _ ≤ 1 * ‖ζ - Pm ζ‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖ζ - Pm ζ‖ := one_mul _
  have h7 : ‖u'‖ ^ 2 ≤ ‖Pm ζ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h8 : ‖v‖ ^ 2 ≤ ‖ζ - Pm ζ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  have h9 : ‖Pn u' + (v - Pk v)‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
    rw [h1]
    linarith [sq_nonneg ‖u' - Pn u'‖, sq_nonneg ‖Pk v‖]
  rw [hx]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h9

/-- STEP 8b for a closed ⋆-subalgebra of `B(H)`: an increasing sequence of projections `p n ∈ A`
with the two approximate-unit properties gives an idempotent `Ep` on `A*` with the L-identity
which kills every functional vanishing on all `p n * a` and is nonzero. -/
theorem exists_L_projection_subalgebra {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (p : ℕ → A) (hsa : ∀ n, IsSelfAdjoint (p n)) (hid : ∀ n, p n * p n = p n)
    (hmono : ∀ n m, n ≤ m → p m * p n = p n)
    (hL : ∀ (a : A) (j : ℕ), Tendsto (fun k => p k * a * p j) atTop (𝓝 (a * p j)))
    (hR : ∀ (b : A) (n : ℕ), Tendsto (fun m => p n * b * p m) atTop (𝓝 (p n * b)))
    (hne : p 0 ≠ 0) :
    ∃ Ep : (A →L[ℂ] ℂ) →L[ℂ] (A →L[ℂ] ℂ), (∀ φ, Ep (Ep φ) = Ep φ) ∧
      (∀ φ, ‖φ‖ = ‖Ep φ‖ + ‖φ - Ep φ‖) ∧
      (∀ φ : A →L[ℂ] ℂ, (∀ n (a : A), φ (p n * a) = 0) → Ep φ = 0) ∧ ∃ φ, Ep φ ≠ 0 := by
  have : IsClosed (A : Set (H →L[ℂ] H)) := hA
  have hsym : ∀ n x y, ⟪(p n : H →L[ℂ] H) x, y⟫_ℂ = ⟪x, (p n : H →L[ℂ] H) y⟫_ℂ := by
    intro n x y
    have h1 : star (p n : H →L[ℂ] H) = (p n : H →L[ℂ] H) :=
      congrArg Subtype.val (hsa n).star_eq
    have h2 := ContinuousLinearMap.adjoint_inner_right (p n : H →L[ℂ] H) x y
    rw [← ContinuousLinearMap.star_eq_adjoint, h1] at h2
    exact h2.symm
  have hidem : ∀ n x, (p n : H →L[ℂ] H) ((p n : H →L[ℂ] H) x) = (p n : H →L[ℂ] H) x := by
    intro n x
    have h1 : (p n : H →L[ℂ] H) * (p n : H →L[ℂ] H) = (p n : H →L[ℂ] H) :=
      congrArg Subtype.val (hid n)
    exact congrArg (fun q : H →L[ℂ] H => q x) h1
  have hmono' : ∀ n k, n ≤ k → ∀ x,
      (p n : H →L[ℂ] H) ((p k : H →L[ℂ] H) x) = (p n : H →L[ℂ] H) x := by
    intro n k hnk x
    have h0 : p n * p k = p n := by
      have h1 := congrArg star (hmono n k hnk)
      rwa [star_mul, (hsa n).star_eq, (hsa k).star_eq] at h1
    have h1 : (p n : H →L[ℂ] H) * (p k : H →L[ℂ] H) = (p n : H →L[ℂ] H) :=
      congrArg Subtype.val h0
    exact congrArg (fun q : H →L[ℂ] H => q x) h1
  have hp1 : ∀ n, ‖p n‖ ≤ 1 := by
    intro n
    show ‖(p n : H →L[ℂ] H)‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => ?_
    rw [one_mul]
    have h := proj_pythagoras (p n : H →L[ℂ] H) (hsym n) (hidem n) ζ
    have h' : ‖(p n : H →L[ℂ] H) ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
      linarith [sq_nonneg ‖ζ - (p n : H →L[ℂ] H) ζ‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'
  exact exists_L_projection_of_approx_unit p hp1 hmono
    (fun n m k a b hnk ha hb => norm_block_le (p n : H →L[ℂ] H) (p m) (p k) a b (hsym n)
      (hidem n) (hsym m) (hidem m) (hsym k) (hidem k) (hmono' n k hnk) ha hb) hL hR hne

end MO476153


/-! ## SLICE s79 : Steps 7, 8.0 and 9, in the concrete model `H_e = closure (A ξ) ⊆ H`
(`ξ` a unit vector fixed by the minimal projection `e`).  Fully proved lemmas only. -/

namespace MO476153
open scoped InnerProductSpace

section Slice79
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 7.0: a nonzero idempotent operator fixes some unit vector. -/
theorem exists_unit_fixed (e : H →L[ℂ] H) (he0 : e ≠ 0) (hid : e * e = e) :
    ∃ ξ : H, ‖ξ‖ = 1 ∧ e ξ = ξ := by
  have h1 : ∃ v, e v ≠ 0 := by
    by_contra h
    push_neg at h
    exact he0 (ContinuousLinearMap.ext fun v => by simpa using h v)
  obtain ⟨v, hv⟩ := h1
  have hn : ‖e v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hee : e (e v) = e v := by
    have := congrArg (fun T : H →L[ℂ] H => T v) hid
    simpa using this
  refine ⟨(‖e v‖ : ℂ)⁻¹ • e v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
  · rw [map_smul, hee]

/-- `⟪x, x⟫ = ‖x‖²` with the real square cast to `ℂ` -/
theorem inner_self_ofReal (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; simp

/-- a selfadjoint operator moves across the inner product -/
theorem sa_inner (e : H →L[ℂ] H) (hsa : star e = e) (x y : H) : ⟪e x, y⟫_ℂ = ⟪x, e y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right e x y, ← ContinuousLinearMap.star_eq_adjoint, hsa]

/-- a projection is a contraction -/
theorem proj_apply_norm_le (e : H →L[ℂ] H) (hsa : star e = e) (hid : e * e = e) (v : H) :
    ‖e v‖ ≤ ‖v‖ := by
  have h1 : ⟪e v, e v⟫_ℂ = ⟪v, e v⟫_ℂ := by
    rw [sa_inner e hsa, ← ContinuousLinearMap.mul_apply, hid]
  have h2 : ‖e v‖ * ‖e v‖ ≤ ‖v‖ * ‖e v‖ := by
    have h3 : ((‖e v‖ * ‖e v‖ : ℝ) : ℂ) = ⟪v, e v⟫_ℂ := by
      rw [← h1, inner_self_ofReal, pow_two]
    have h4 := norm_inner_le_norm (𝕜 := ℂ) v (e v)
    rw [← h3, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h4
    exact h4
  by_cases hx : ‖e v‖ = 0
  · rw [hx]; exact norm_nonneg v
  · exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))

/-- STEP 7.1 (concrete package): a minimal projection `e` of `A ⊆ B(H)` together with a unit
vector `ξ` in its range; the corner functional is the vector state: `e a e = ⟪ξ, a ξ⟫ e`. -/
theorem minimal_package (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (h : ∃ e : A, e ≠ 0 ∧ IsSelfAdjoint e ∧ e * e = e ∧ ∀ a : A, ∃ c : ℂ, e * a * e = c • e) :
    ∃ (e : H →L[ℂ] H) (ξ : H), e ∈ A ∧ star e = e ∧ e * e = e ∧ ‖ξ‖ = 1 ∧ e ξ = ξ ∧
      ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e := by
  obtain ⟨e, he0, hsa, hid, hmin⟩ := h
  have he0' : (e : H →L[ℂ] H) ≠ 0 := fun h0 => he0 (Subtype.ext h0)
  have hsa' : star (e : H →L[ℂ] H) = e := congrArg Subtype.val hsa.star_eq
  have hid' : (e : H →L[ℂ] H) * e = e := congrArg Subtype.val hid
  obtain ⟨ξ, hξ, heξ⟩ := exists_unit_fixed (e : H →L[ℂ] H) he0' hid'
  refine ⟨e, ξ, e.2, hsa', hid', hξ, heξ, fun a ha => ?_⟩
  obtain ⟨c, hc⟩ := hmin ⟨a, ha⟩
  have hc' : (e : H →L[ℂ] H) * a * e = c • (e : H →L[ℂ] H) := congrArg Subtype.val hc
  rw [hc']
  congr 1
  have h1 := congrArg (fun T : H →L[ℂ] H => ⟪ξ, T ξ⟫_ℂ) hc'
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, heξ,
    inner_smul_right] at h1
  rw [← sa_inner _ hsa', heξ, inner_self_ofReal, hξ] at h1
  simpa using h1.symm

/-- STEP 7.2: `‖a e v‖ = ‖a ξ‖ ‖e v‖`; in particular the map `a e ↦ a ξ` is isometric. -/
theorem norm_apply_e (e a : H →L[ℂ] H) (ξ : H) (hsa : star e = e) (hid : e * e = e)
    (hc : e * (star a * a) * e = ⟪ξ, (star a * a) ξ⟫_ℂ • e) (v : H) :
    ‖a (e v)‖ = ‖a ξ‖ * ‖e v‖ := by
  have h1 : ⟪a (e v), a (e v)⟫_ℂ = ⟪a ξ, a ξ⟫_ℂ * ⟪e v, e v⟫_ℂ := by
    have e1 : ⟪a (e v), a (e v)⟫_ℂ = ⟪v, (e * (star a * a) * e) v⟫_ℂ := by
      simp only [ContinuousLinearMap.mul_apply]
      rw [← sa_inner e hsa, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have e2 : ⟪a ξ, a ξ⟫_ℂ = ⟪ξ, (star a * a) ξ⟫_ℂ := by
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have e3 : ⟪e v, e v⟫_ℂ = ⟪v, e v⟫_ℂ := by
      rw [sa_inner e hsa, ← ContinuousLinearMap.mul_apply, hid]
    rw [e1, hc, e2, e3, ContinuousLinearMap.smul_apply, inner_smul_right]
  rw [inner_self_ofReal, inner_self_ofReal, inner_self_ofReal] at h1
  have h3 : ‖a (e v)‖ ^ 2 = (‖a ξ‖ * ‖e v‖) ^ 2 := by
    apply Complex.ofReal_injective
    rw [h1]; push_cast; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h3

/-- STEP 7.2': `‖a e‖ = ‖a ξ‖` (operator norm of `a e` is the Hilbert norm of `a ξ`). -/
theorem norm_mul_e (e a : H →L[ℂ] H) (ξ : H) (hsa : star e = e) (hid : e * e = e)
    (hξ : ‖ξ‖ = 1) (heξ : e ξ = ξ)
    (hc : e * (star a * a) * e = ⟪ξ, (star a * a) ξ⟫_ℂ • e) : ‖a * e‖ = ‖a ξ‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [ContinuousLinearMap.mul_apply, norm_apply_e e a ξ hsa hid hc v]
    gcongr
    exact proj_apply_norm_le e hsa hid v
  · calc ‖a ξ‖ = ‖(a * e) ξ‖ := by rw [ContinuousLinearMap.mul_apply, heξ]
      _ ≤ ‖a * e‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖a * e‖ := by rw [hξ, mul_one]

/-- STEP 7.3 (rank one): on the cyclic vectors `x ξ`, the element `a e b*` acts as the rank one
operator `|a ξ⟩⟨b ξ|`. -/
theorem rankOne_formula (e a b x : H →L[ℂ] H) (ξ : H) (heξ : e ξ = ξ)
    (hc : e * (star b * x) * e = ⟪ξ, (star b * x) ξ⟫_ℂ • e) :
    (a * e * star b) (x ξ) = ⟪b ξ, x ξ⟫_ℂ • a ξ := by
  have h1 : (a * e * star b) (x ξ) = a ((e * (star b * x) * e) ξ) := by
    simp only [ContinuousLinearMap.mul_apply, heξ]
  rw [h1, hc, ContinuousLinearMap.smul_apply, heξ, map_smul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

end Slice79
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79b
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 7.4: the cyclic subspace `A ξ` -/
noncomputable def cyc0 (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  A.toNonUnitalSubalgebra.toSubmodule.map
    ((ContinuousLinearMap.apply ℂ H ξ : (H →L[ℂ] H) →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] H)

theorem mem_cyc0 {A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)} {ξ v : H} :
    v ∈ cyc0 A ξ ↔ ∃ a ∈ A, a ξ = v := Submodule.mem_map

/-- STEP 7.4: the Hilbert space `H_e`, realised concretely as the closed cyclic subspace
`closure (A ξ) ⊆ H` (so it is automatically complete and separable when `H` is). -/
noncomputable abbrev cyc (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  (cyc0 A ξ).topologicalClosure

/-- `H_e` is invariant under `A`. -/
theorem cyc_invariant (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (a : H →L[ℂ] H)
    (ha : a ∈ A) (v : H) (hv : v ∈ cyc A ξ) : a v ∈ cyc A ξ := by
  have hv' : v ∈ closure (cyc0 A ξ : Set H) := hv
  have h : a v ∈ closure (cyc0 A ξ : Set H) := by
    refine map_mem_closure a.continuous hv' fun w hw => ?_
    obtain ⟨b, hb, rfl⟩ := mem_cyc0.mp hw
    exact mem_cyc0.mpr ⟨a * b, mul_mem ha hb, rfl⟩
  exact h

/-- STEP 7.5: the representation `π : A → B(H_e)`, `π(a) = a|_{H_e}`, as a non-unital star
algebra homomorphism. -/
noncomputable def piRep (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    A →⋆ₙₐ[ℂ] (cyc A ξ →L[ℂ] cyc A ξ) where
  toFun a := ((a : H →L[ℂ] H).comp (cyc A ξ).subtypeL).codRestrict (cyc A ξ)
      (fun v => cyc_invariant A ξ a a.2 v v.2)
  map_smul' c a := ContinuousLinearMap.ext fun v => Subtype.ext rfl
  map_zero' := ContinuousLinearMap.ext fun v => Subtype.ext rfl
  map_add' a b := ContinuousLinearMap.ext fun v => Subtype.ext rfl
  map_mul' a b := ContinuousLinearMap.ext fun v => Subtype.ext rfl
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
    show ⟪(star (a : H →L[ℂ] H)) (x : H), (y : H)⟫_ℂ = ⟪(x : H), (a : H →L[ℂ] H) (y : H)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem piRep_apply (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) (a : A)
    (v : cyc A ξ) : ((piRep A ξ a v : cyc A ξ) : H) = (a : H →L[ℂ] H) (v : H) := rfl

/-- STEP 9.0: if `x` kills the cyclic vector then `x e = 0`. -/
theorem mul_e_eq_zero (e x : H →L[ℂ] H) (ξ : H) (hsa : star e = e) (hid : e * e = e)
    (hξ : ‖ξ‖ = 1) (heξ : e ξ = ξ)
    (hc : e * (star x * x) * e = ⟪ξ, (star x * x) ξ⟫_ℂ • e) (hx : x ξ = 0) : x * e = 0 := by
  rw [← norm_eq_zero, norm_mul_e e x ξ hsa hid hξ heξ hc, hx, norm_zero]

end Slice79b
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79c

/-- an orthonormal family in a separable inner product space is countable -/
theorem orthonormal_countable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [TopologicalSpace.SeparableSpace K] {ι : Type*} (v : ι → K) (hv : Orthonormal ℂ v) :
    Countable ι := by
  have hd : ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j) := by
    intro i j hij
    have h : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hv.1 i, hv.1 j, hv.2 hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  have hdisj : (Set.univ : Set ι).PairwiseDisjoint fun i => Metric.ball (v i) (1 / 2) := by
    intro i _ j _ hij
    exact Metric.ball_disjoint_ball (by have := hd i j hij; linarith)
  have hc := hdisj.countable_of_isOpen (fun i _ => Metric.isOpen_ball)
    (fun i _ => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  exact Set.countable_univ_iff.mp hc

/-- a Hilbert basis of an infinite-dimensional space is infinite -/
theorem infinite_of_hilbertBasis {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ι : Type*} (b : HilbertBasis ι ℂ K) (hK : ¬ FiniteDimensional ℂ K) :
    Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  apply hK
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have hcl : IsClosed ((Submodule.span ℂ (Set.range b) : Submodule ℂ K) : Set K) :=
    Submodule.closed_of_finiteDimensional _
  have htop : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [← hcl.submodule_topologicalClosure_eq, b.dense_span]
  exact Module.finite_def.mpr (by rw [← htop]; exact Submodule.fg_span (Set.finite_range b))

/-- STEP 9.4: two separable infinite-dimensional Hilbert spaces are unitarily equivalent. -/
theorem exists_unitary {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hK : ¬ FiniteDimensional ℂ K) (hH : ¬ FiniteDimensional ℂ H) :
    Nonempty (K ≃ₗᵢ[ℂ] H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  obtain ⟨w', b', -⟩ := exists_hilbertBasis ℂ H
  haveI : Countable w := orthonormal_countable b b.orthonormal
  haveI : Countable w' := orthonormal_countable b' b'.orthonormal
  haveI : Infinite w := infinite_of_hilbertBasis b hK
  haveI : Infinite w' := infinite_of_hilbertBasis b' hH
  obtain ⟨σ⟩ := nonempty_equiv_of_countable (α := w) (β := w')
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range (⇑b' ∘ ⇑σ))).topologicalClosure := by
    rw [σ.surjective.range_comp, b'.dense_span]
  let b'' : HilbertBasis w ℂ H := HilbertBasis.mk (b'.orthonormal.comp σ σ.injective) hsp
  exact ⟨b.repr.trans b''.repr.symm⟩

/-- STEP 9.5 (assembly shape for `main`): an isometric linear map `π : E → B(K)` whose range is
the compact operators of `K`, transported along a unitary `V : K ≃ H`, gives an isometric linear
map `E → B(H)` whose range is exactly the compact operators of `H`. -/
theorem assembly {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : E →ₗᵢ[ℂ] (K →L[ℂ] K)) (hπ : Set.range π = {T : K →L[ℂ] K | IsCompactOperator T})
    (V : K ≃ₗᵢ[ℂ] H) :
    ∃ T : E →ₗᵢ[ℂ] (H →L[ℂ] H), Set.range T = {T : H →L[ℂ] H | IsCompactOperator T} := by
  let Vc : K →L[ℂ] H := V.toLinearIsometry.toContinuousLinearMap
  let Wc : H →L[ℂ] K := V.symm.toLinearIsometry.toContinuousLinearMap
  have hVW : ∀ x, Vc (Wc x) = x := fun x => V.apply_symm_apply x
  have hWV : ∀ x, Wc (Vc x) = x := fun x => V.symm_apply_apply x
  have hVn : ∀ x, ‖Vc x‖ = ‖x‖ := fun x => V.norm_map x
  have hWn : ∀ x, ‖Wc x‖ = ‖x‖ := fun x => V.symm.norm_map x
  have hnorm : ∀ S : K →L[ℂ] K, ‖Vc.comp (S.comp Wc)‖ = ‖S‖ := by
    intro S
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      calc ‖Vc (S (Wc x))‖ = ‖S (Wc x)‖ := hVn _
        _ ≤ ‖S‖ * ‖Wc x‖ := S.le_opNorm _
        _ = ‖S‖ * ‖x‖ := by rw [hWn]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      calc ‖S x‖ = ‖Vc (S (Wc (Vc x)))‖ := by rw [hWV, hVn]
        _ ≤ ‖Vc.comp (S.comp Wc)‖ * ‖Vc x‖ := (Vc.comp (S.comp Wc)).le_opNorm (Vc x)
        _ = ‖Vc.comp (S.comp Wc)‖ * ‖x‖ := by rw [hVn]
  let Tl : E →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun a => Vc.comp ((π a).comp Wc)
      map_add' := fun a b => by rw [π.map_add]; ext x; simp
      map_smul' := fun c a => by rw [π.map_smul]; ext x; simp }
  refine ⟨⟨Tl, fun a => (hnorm (π a)).trans (π.norm_map a)⟩, ?_⟩
  ext S
  constructor
  · rintro ⟨a, rfl⟩
    have hc : IsCompactOperator (π a) := by
      have : π a ∈ Set.range π := ⟨a, rfl⟩
      rw [hπ] at this; exact this
    exact (hc.comp_clm Wc).clm_comp Vc
  · intro hS
    have hS' : IsCompactOperator S := hS
    have hc : IsCompactOperator (Wc.comp (S.comp Vc)) := (hS'.comp_clm Vc).clm_comp Wc
    have hmem : Wc.comp (S.comp Vc) ∈ Set.range π := by rw [hπ]; exact hc
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ?_⟩
    show Vc.comp ((π a).comp Wc) = S
    rw [ha]
    ext x
    simp [hVW]

end Slice79c
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79d
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 8.0: the closed two-sided ideal of `A` generated by `e` (closed span of `A e A`),
as a closed subspace of `B(H)`. -/
noncomputable def idealOf (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) :
    Submodule ℂ (H →L[ℂ] H) :=
  (Submodule.span ℂ
    {y : H →L[ℂ] H | ∃ b ∈ A, ∃ c ∈ A, y = b * e * star c}).topologicalClosure

theorem isClosed_idealOf (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) :
    IsClosed (idealOf A e : Set (H →L[ℂ] H)) :=
  Submodule.isClosed_topologicalClosure _

theorem gen_mem_idealOf (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H)
    (b c : H →L[ℂ] H) (hb : b ∈ A) (hc : c ∈ A) : b * e * star c ∈ idealOf A e :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, hb, c, hc, rfl⟩)

/-- induction principle for the ideal: a closed subspace containing the generators `b e c*`
contains the ideal. -/
theorem idealOf_le (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H)
    (N : Submodule ℂ (H →L[ℂ] H)) (hN : IsClosed (N : Set (H →L[ℂ] H)))
    (hgen : ∀ b ∈ A, ∀ c ∈ A, b * e * star c ∈ N) : idealOf A e ≤ N := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hN
  rintro _ ⟨b, hb, c, hc, rfl⟩
  exact hgen b hb c hc

/-- STEP 7.3': on all of `H_e = closure (A ξ)` the element `b e c*` acts as the rank one operator
`|b ξ⟩⟨c ξ|`. -/
theorem rankOne_on_cyc (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) (ξ : H)
    (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (b c : H →L[ℂ] H) (hc : c ∈ A) (v : H) (hv : v ∈ cyc A ξ) :
    (b * e * star c) v = ⟪c ξ, v⟫_ℂ • b ξ := by
  have hcl : IsClosed {v : H | (b * e * star c) v = ⟪c ξ, v⟫_ℂ • b ξ} :=
    isClosed_eq (b * e * star c).continuous
      ((continuous_const.inner continuous_id).smul continuous_const)
  have hsub : (cyc0 A ξ : Set H) ⊆ {v : H | (b * e * star c) v = ⟪c ξ, v⟫_ℂ • b ξ} := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_cyc0.mp hw
    exact rankOne_formula e b c x ξ heξ (hmin _ (mul_mem (star_mem hc) hx))
  exact closure_minimal hsub hcl hv

/-- STEP 9.1: if the ideal generated by `e` is all of `A`, then `π` is injective. -/
theorem piRep_injective (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) (ξ : H)
    (hsa : star e = e) (hid : e * e = e) (hξ : ‖ξ‖ = 1) (heξ : e ξ = ξ)
    (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e) (hI : ∀ a ∈ A, a ∈ idealOf A e) :
    Function.Injective (piRep A ξ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : ∀ b ∈ A, (x : H →L[ℂ] H) (b ξ) = 0 := by
    intro b hb
    have hmem : b ξ ∈ cyc A ξ := Submodule.le_topologicalClosure _ (mem_cyc0.mpr ⟨b, hb, rfl⟩)
    have h := piRep_apply A ξ x ⟨b ξ, hmem⟩
    rw [hx] at h
    exact h.symm.trans (by simp)
  have h2 : ∀ b ∈ A, (x : H →L[ℂ] H) * b * e = 0 := by
    intro b hb
    have hxb : (x : H →L[ℂ] H) * b ∈ A := mul_mem x.2 hb
    exact mul_e_eq_zero e (x * b) ξ hsa hid hξ heξ (hmin _ (mul_mem (star_mem hxb) hxb))
      (h1 b hb)
  have hN : IsClosed ((LinearMap.ker (LinearMap.mulLeft ℂ (x : H →L[ℂ] H)) :
      Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) := by
    have hset : ((LinearMap.ker (LinearMap.mulLeft ℂ (x : H →L[ℂ] H)) :
        Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) = {y | (x : H →L[ℂ] H) * y = 0} := by
      ext y; simp
    rw [hset]
    exact isClosed_eq (continuous_const.mul continuous_id) continuous_const
  have h3 := idealOf_le A e _ hN (fun b hb c hc => by
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc, h2 b hb, zero_mul])
  have h4 : (x : H →L[ℂ] H) * star (x : H →L[ℂ] H) = 0 := by
    have := h3 (hI _ (star_mem x.2))
    rwa [LinearMap.mem_ker, LinearMap.mulLeft_apply] at this
  have h5 : (x : H →L[ℂ] H) = 0 := by
    have h := CStarRing.norm_self_mul_star (x := (x : H →L[ℂ] H))
    rw [h4, norm_zero] at h
    exact norm_eq_zero.mp (mul_self_eq_zero.mp h.symm)
  exact Subtype.ext h5

/-- STEP 9.2a: if the ideal generated by `e` is all of `A`, every `a ∈ A` is compact on `H_e`. -/
theorem compact_on_cyc (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) (ξ : H)
    (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (hI : ∀ a ∈ A, a ∈ idealOf A e) (a : H →L[ℂ] H) (ha : a ∈ A) :
    IsCompactOperator (a.comp (cyc A ξ).subtypeL) := by
  let L : (H →L[ℂ] H) →L[ℂ] (cyc A ξ →L[ℂ] H) :=
    (ContinuousLinearMap.compL ℂ (cyc A ξ) H H).flip (cyc A ξ).subtypeL
  let N : Submodule ℂ (H →L[ℂ] H) :=
    (compactOperator (RingHom.id ℂ) (cyc A ξ) H).comap
      (L : (H →L[ℂ] H) →ₗ[ℂ] (cyc A ξ →L[ℂ] H))
  have hN : IsClosed (N : Set (H →L[ℂ] H)) :=
    IsClosed.preimage L.continuous isClosed_setOf_isCompactOperator
  have hle : idealOf A e ≤ N := by
    refine idealOf_le A e N hN (fun b hb c hc => ?_)
    show IsCompactOperator ((b * e * star c).comp (cyc A ξ).subtypeL)
    have heq : (b * e * star c).comp (cyc A ξ).subtypeL =
        (ContinuousLinearMap.toSpanSingleton ℂ (b ξ)).comp
          ((innerSL ℂ (c ξ)).comp (cyc A ξ).subtypeL) := by
      ext v
      have h := rankOne_on_cyc A e ξ heξ hmin b c hc v v.2
      simpa using h
    rw [heq]
    exact (isCompactOperator_of_locallyCompactSpace_dom
      ((innerSL ℂ (c ξ)).comp (cyc A ξ).subtypeL)).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (b ξ))
  exact hle (hI a ha)

/-- STEP 9.2: if the ideal generated by `e` is all of `A`, then `π(a)` is a compact operator of
`H_e` for every `a ∈ A`. -/
theorem piRep_compact (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) (ξ : H)
    (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (hI : ∀ a ∈ A, a ∈ idealOf A e) (a : A) : IsCompactOperator (piRep A ξ a) := by
  have h := compact_on_cyc A e ξ heξ hmin hI a a.2
  exact h.codRestrict (V := cyc A ξ) (fun v => cyc_invariant A ξ a a.2 v v.2)
    (Submodule.isClosed_topologicalClosure _)

/-- STEP 9.3: an injective `π` is isometric (Mathlib: injective star homomorphisms of
C*-algebras are isometric). -/
theorem piRep_norm (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    [hA : IsClosed (A : Set (H →L[ℂ] H))] (ξ : H)
    (hinj : Function.Injective (piRep A ξ)) (a : A) : ‖piRep A ξ a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map (piRep A ξ) hinj a

end Slice79d
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79e

/-- STEP 9 (assembly shape needed by `main`): given the minimal-projection package `(e, ξ)`,
the conclusion `I = A` of Step 8 (`hI`) and surjectivity of `π` onto the compact operators of
`H_e = closure (A ξ)` (`hrange`), the non-unital closed `A` is isometric to `K(H)` in the exact
form required by `main`. -/
theorem main_of_ideal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (hnu : ¬ ∃ u : A, ∀ a : A, u * a = a ∧ a * u = a)
    (e : H →L[ℂ] H) (ξ : H) (hsa : star e = e) (hid : e * e = e) (hξ : ‖ξ‖ = 1) (heξ : e ξ = ξ)
    (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (hI : ∀ a ∈ A, a ∈ idealOf A e)
    (hrange : ∀ S : cyc A ξ →L[ℂ] cyc A ξ, IsCompactOperator S → ∃ a : A, piRep A ξ a = S) :
    ∃ T : A →ₗᵢ[ℂ] (H →L[ℂ] H), Set.range T = {K : H →L[ℂ] H | IsCompactOperator K} := by
  haveI : IsClosed (A : Set (H →L[ℂ] H)) := hA
  have hinj := piRep_injective A e ξ hsa hid hξ heξ hmin hI
  let πl : A →ₗᵢ[ℂ] (cyc A ξ →L[ℂ] cyc A ξ) :=
    { toFun := piRep A ξ
      map_add' := fun a b => map_add (piRep A ξ) a b
      map_smul' := fun c a => map_smul (piRep A ξ) c a
      norm_map' := fun a => piRep_norm A ξ hinj a }
  have hπ : Set.range πl = {T : cyc A ξ →L[ℂ] cyc A ξ | IsCompactOperator T} := by
    ext S
    constructor
    · rintro ⟨a, rfl⟩
      exact piRep_compact A e ξ heξ hmin hI a
    · intro hS
      obtain ⟨a, ha⟩ := hrange S hS
      exact ⟨a, ha⟩
  have hKinf : ¬ FiniteDimensional ℂ (cyc A ξ) := by
    intro hfd
    have hidc : IsCompactOperator (ContinuousLinearMap.id ℂ (cyc A ξ)) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr hfd
    obtain ⟨u, hu⟩ := hrange _ hidc
    apply hnu
    refine ⟨u, fun a => ⟨hinj ?_, hinj ?_⟩⟩
    · rw [map_mul, hu]; exact one_mul _
    · rw [map_mul, hu]; exact mul_one _
  have hHinf : ¬ FiniteDimensional ℂ H := by
    intro hfd
    haveI := hfd
    exact hKinf inferInstance
  haveI : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  haveI : TopologicalSpace.SeparableSpace (cyc A ξ) := inferInstance
  obtain ⟨V⟩ := exists_unitary hKinf hHinf
  exact assembly πl hπ V

end Slice79e
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79f
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 9.6a: the range of an injective (hence isometric) `π` is closed. -/
theorem isClosed_range_piRep (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    [hA : IsClosed (A : Set (H →L[ℂ] H))] (ξ : H) (hinj : Function.Injective (piRep A ξ)) :
    IsClosed (Set.range (piRep A ξ)) := by
  have hiso : Isometry (piRep A ξ) := NonUnitalStarAlgHom.isometry (piRep A ξ) hinj
  have hce : Topology.IsClosedEmbedding (piRep A ξ : A → (cyc A ξ →L[ℂ] cyc A ξ)) :=
    Isometry.isClosedEmbedding hiso
  exact hce.isClosed_range

/-- `A ξ` is dense in `H_e` (subtype form). -/
theorem dense_cyc0 (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    Dense {v : cyc A ξ | (v : H) ∈ cyc0 A ξ} := by
  intro x
  apply (closure_subtype (p := fun a : H => a ∈ cyc A ξ) (x := x)
    (s := {v : cyc A ξ | (v : H) ∈ cyc0 A ξ})).mpr
  have himg : ((↑) : cyc A ξ → H) '' {v : cyc A ξ | (v : H) ∈ cyc0 A ξ} =
      (cyc0 A ξ : Set H) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hw; exact ⟨⟨w, Submodule.le_topologicalClosure _ hw⟩, hw, rfl⟩
  rw [himg]
  exact x.2

/-- STEP 9.6b: `π(b e c*)` is the rank one operator `|b ξ⟩⟨c ξ|` of `H_e`. -/
theorem piRep_gen (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) (ξ : H)
    (he : e ∈ A) (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (b c : H →L[ℂ] H) (hb : b ∈ A) (hc : c ∈ A) (η₀ z : cyc A ξ) (hη : b ξ = η₀)
    (hz : c ξ = z) :
    piRep A ξ ⟨b * e * star c, mul_mem (mul_mem hb he) (star_mem hc)⟩ =
      InnerProductSpace.rankOne ℂ η₀ z := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [piRep_apply]
  show (b * e * star c) (v : H) = ⟪(z : H), (v : H)⟫_ℂ • (η₀ : H)
  rw [← hη, ← hz]
  exact rankOne_on_cyc A e ξ heξ hmin b c hc v v.2

/-- STEP 9.6c: the range of an injective `π` contains every rank one operator of `H_e`. -/
theorem rankOne_mem_range (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    [hA : IsClosed (A : Set (H →L[ℂ] H))] (e : H →L[ℂ] H) (ξ : H)
    (he : e ∈ A) (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (hinj : Function.Injective (piRep A ξ)) (η ζ : cyc A ξ) :
    InnerProductSpace.rankOne ℂ η ζ ∈ Set.range (piRep A ξ) := by
  have hcl := isClosed_range_piRep A ξ hinj
  have hd := dense_cyc0 A ξ
  have h1 : ∀ η₀ : cyc A ξ, (η₀ : H) ∈ cyc0 A ξ → ∀ ζ' : cyc A ξ,
      InnerProductSpace.rankOne ℂ η₀ ζ' ∈ Set.range (piRep A ξ) := by
    intro η₀ hη₀ ζ'
    have hc1 : IsClosed {z : cyc A ξ |
        InnerProductSpace.rankOne ℂ η₀ z ∈ Set.range (piRep A ξ)} :=
      hcl.preimage (InnerProductSpace.rankOne ℂ η₀).continuous
    have hsub : {v : cyc A ξ | (v : H) ∈ cyc0 A ξ} ⊆ {z : cyc A ξ |
        InnerProductSpace.rankOne ℂ η₀ z ∈ Set.range (piRep A ξ)} := by
      intro z hz
      obtain ⟨b, hb, hbη⟩ := mem_cyc0.mp hη₀
      obtain ⟨c, hc, hcz⟩ := mem_cyc0.mp hz
      exact ⟨_, piRep_gen A e ξ he heξ hmin b c hb hc η₀ z hbη hcz⟩
    exact closure_minimal hsub hc1 (hd ζ')
  have hc2 : IsClosed {y : cyc A ξ |
      InnerProductSpace.rankOne ℂ y ζ ∈ Set.range (piRep A ξ)} :=
    hcl.preimage ((InnerProductSpace.rankOne ℂ (E := cyc A ξ) (F := cyc A ξ)).flip ζ).continuous
  exact closure_minimal (fun y hy => h1 y hy ζ) hc2 (hd η)

end Slice79f
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79g

/-- STEP 9.7 (finite rank approximation of compact operators on a Hilbert space): a closed
subspace `R ⊆ B(K)` containing all rank one operators contains all compact operators. -/
theorem compact_mem_of_rankOne {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : Submodule ℂ (K →L[ℂ] K)) (hR : IsClosed (R : Set (K →L[ℂ] K)))
    (hrk : ∀ η ζ : K, InnerProductSpace.rankOne ℂ η ζ ∈ R) (S : K →L[ℂ] K)
    (hS : IsCompactOperator S) : S ∈ R := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hbb : ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  let P : Finset w → (K →L[ℂ] K) := fun J => ∑ i ∈ J, InnerProductSpace.rankOne ℂ (b i) (b i)
  have hPapp : ∀ J y, P J y = ∑ i ∈ J, ⟪b i, y⟫_ℂ • b i := by
    intro J y
    simp [P]
  have hPnorm : ∀ J, ‖P J‖ ≤ 1 := by
    intro J
    have h := norm_sum_orthogonal_le J (fun i => InnerProductSpace.rankOne ℂ (b i) (b i))
      (fun _ => (1 : ℂ)) ?_ ?_ ?_ (fun _ => by simp)
    · simpa [P] using h
    · intro g x y
      simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
        inner_conj_symm]
      ring
    · intro g x
      simp only [InnerProductSpace.rankOne_apply, inner_smul_right, hbb]
      simp
    · intro g h hgh x
      simp [hbb, hgh]
  have hPS : ∀ J, P J * S ∈ R := by
    intro J
    have h1 : P J * S =
        ∑ i ∈ J, InnerProductSpace.rankOne ℂ (b i) (ContinuousLinearMap.adjoint S (b i)) := by
      ext x
      simp [P, ContinuousLinearMap.adjoint_inner_left]
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => hrk _ _
  have hconv : ∀ y : K, Filter.Tendsto (fun J => P J y) Filter.atTop (nhds y) := by
    intro y
    have h : Filter.Tendsto (fun J : Finset w => ∑ i ∈ J, b.repr y i • b i) Filter.atTop
        (nhds y) := b.hasSum_repr y
    simpa [hPapp, HilbertBasis.repr_apply_apply] using h
  have hmem : S ∈ closure (R : Set (K →L[ℂ] K)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcomp : IsCompact (closure (S '' Metric.closedBall (0 : K) 1)) :=
      IsCompactOperator.isCompact_closure_image_closedBall (f := (S : K →ₗ[ℂ] K)) hS 1
    obtain ⟨t, -, htfin, htcov⟩ := hcomp.finite_cover_balls (e := ε / 4) (by positivity)
    have hev : ∀ᶠ J in (Filter.atTop : Filter (Finset w)), ∀ y ∈ t, ‖P J y - y‖ < ε / 4 := by
      refine (Filter.eventually_all_finite htfin).mpr fun y _ => ?_
      have h2 := (Metric.tendsto_nhds.mp (hconv y)) (ε / 4) (by positivity)
      simpa [dist_eq_norm] using h2
    obtain ⟨J, hJ⟩ := hev.exists
    refine ⟨P J * S, hPS J, ?_⟩
    have hunit : ∀ x : K, ‖x‖ ≤ 1 → ‖(S - P J * S) x‖ ≤ 3 * (ε / 4) := by
      intro x hx
      have hx' : S x ∈ closure (S '' Metric.closedBall (0 : K) 1) :=
        subset_closure ⟨x, by simpa using hx, rfl⟩
      obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.mp (htcov hx')
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have e1 : (S - P J * S) x = (S x - y) - (P J y - y) - P J (S x - y) := by
        have e0 : (S - P J * S) x = S x - P J (S x) := rfl
        rw [e0, map_sub]
        abel
      have h3 : ‖P J (S x - y)‖ ≤ 1 * (ε / 4) := by
        calc ‖P J (S x - y)‖ ≤ ‖P J‖ * ‖S x - y‖ := (P J).le_opNorm _
          _ ≤ 1 * (ε / 4) := mul_le_mul (hPnorm J) hy.le (norm_nonneg _) zero_le_one
      rw [e1]
      calc ‖(S x - y) - (P J y - y) - P J (S x - y)‖
          ≤ ‖(S x - y) - (P J y - y)‖ + ‖P J (S x - y)‖ := norm_sub_le _ _
        _ ≤ (‖S x - y‖ + ‖P J y - y‖) + ‖P J (S x - y)‖ := by
            gcongr
            exact norm_sub_le _ _
        _ ≤ 3 * (ε / 4) := by linarith [hy.le, (hJ y hyt).le]
    have hb : ‖S - P J * S‖ ≤ 3 * (ε / 4) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        have hu : ‖((‖x‖ : ℂ)⁻¹) • x‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
        have h4 := hunit _ hu
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm] at h4
        calc ‖(S - P J * S) x‖ = ‖x‖ * (‖x‖⁻¹ * ‖(S - P J * S) x‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
          _ ≤ ‖x‖ * (3 * (ε / 4)) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
          _ = 3 * (ε / 4) * ‖x‖ := by ring
    rw [dist_eq_norm]
    linarith
  rwa [hR.closure_eq] at hmem

end Slice79g
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79h
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 9.8: an injective `π` is onto the compact operators of `H_e`. -/
theorem piRep_range_compact (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    [hA : IsClosed (A : Set (H →L[ℂ] H))] (e : H →L[ℂ] H) (ξ : H)
    (he : e ∈ A) (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (hinj : Function.Injective (piRep A ξ)) (S : cyc A ξ →L[ℂ] cyc A ξ)
    (hS : IsCompactOperator S) : ∃ a : A, piRep A ξ a = S := by
  let πlin : A →ₗ[ℂ] (cyc A ξ →L[ℂ] cyc A ξ) :=
    { toFun := piRep A ξ
      map_add' := fun a b => map_add (piRep A ξ) a b
      map_smul' := fun c a => map_smul (piRep A ξ) c a }
  have hR : IsClosed ((LinearMap.range πlin : Submodule ℂ (cyc A ξ →L[ℂ] cyc A ξ)) :
      Set (cyc A ξ →L[ℂ] cyc A ξ)) := by
    have hset : ((LinearMap.range πlin : Submodule ℂ (cyc A ξ →L[ℂ] cyc A ξ)) :
        Set (cyc A ξ →L[ℂ] cyc A ξ)) = Set.range (piRep A ξ) := rfl
    rw [hset]
    exact isClosed_range_piRep A ξ hinj
  have h := compact_mem_of_rankOne (LinearMap.range πlin) hR
    (fun η ζ => rankOne_mem_range A e ξ he heξ hmin hinj η ζ) S hS
  exact h

/-- STEP 9 complete, modulo Step 8: package `(e, ξ)` + `I = A` (`hI`) ⟹ conclusion of `main`. -/
theorem main_of_ideal' [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (hnu : ¬ ∃ u : A, ∀ a : A, u * a = a ∧ a * u = a)
    (e : H →L[ℂ] H) (ξ : H) (he : e ∈ A) (hsa : star e = e) (hid : e * e = e) (hξ : ‖ξ‖ = 1)
    (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e)
    (hI : ∀ a ∈ A, a ∈ idealOf A e) :
    ∃ T : A →ₗᵢ[ℂ] (H →L[ℂ] H), Set.range T = {K : H →L[ℂ] H | IsCompactOperator K} := by
  haveI : IsClosed (A : Set (H →L[ℂ] H)) := hA
  have hinj := piRep_injective A e ξ hsa hid hξ heξ hmin hI
  exact main_of_ideal A hA hnu e ξ hsa hid hξ heξ hmin hI
    (fun S hS => piRep_range_compact A e ξ he heξ hmin hinj S hS)

/-- Assembly for `main`: from the minimal projection delivered by Steps 3-6 (`hmin`) and the
Step 8 statement `I = A` for the concrete package (`hStep8`), conclude `main`. -/
theorem main_of_minimal [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (hnu : ¬ ∃ u : A, ∀ a : A, u * a = a ∧ a * u = a)
    (hmin : ∃ e : A, e ≠ 0 ∧ IsSelfAdjoint e ∧ e * e = e ∧ ∀ a : A, ∃ c : ℂ, e * a * e = c • e)
    (hStep8 : ∀ (e : H →L[ℂ] H) (ξ : H), e ∈ A → star e = e → e * e = e → ‖ξ‖ = 1 → e ξ = ξ →
      (∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e) → ∀ a ∈ A, a ∈ idealOf A e) :
    ∃ T : A →ₗᵢ[ℂ] (H →L[ℂ] H), Set.range T = {K : H →L[ℂ] H | IsCompactOperator K} := by
  obtain ⟨e, ξ, he, hsa, hid, hξ, heξ, hm⟩ := minimal_package A hmin
  exact main_of_ideal' A hA hnu e ξ he hsa hid hξ heξ hm (hStep8 e ξ he hsa hid hξ heξ hm)

end Slice79h
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79i
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 8 (interface): if `A** ≅ B(H)` isometrically and `Ep` is a nonzero idempotent on `A*`
with the L-identity that kills every functional vanishing on the ideal generated by `e`, then
the ideal is all of `A` (this is `eq_top_of_L_projection` specialised to `idealOf A e`). -/
theorem ideal_eq_of_L_projection (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H)
    (hΦ : letI : SeminormedAddCommGroup (A →L[ℂ] ℂ) := inferInstance
      letI : NormedSpace ℂ (A →L[ℂ] ℂ) := inferInstance
      Nonempty (((A →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H)))
    (Ep : (A →L[ℂ] ℂ) →L[ℂ] (A →L[ℂ] ℂ)) (hE : ∀ φ, Ep (Ep φ) = Ep φ)
    (hL : ∀ φ, ‖φ‖ = ‖Ep φ‖ + ‖φ - Ep φ‖)
    (hkill : ∀ φ : A →L[ℂ] ℂ,
      (∀ b : A, (b : H →L[ℂ] H) ∈ idealOf A e → φ b = 0) → Ep φ = 0)
    (hne : ∃ φ, Ep φ ≠ 0) : ∀ a ∈ A, a ∈ idealOf A e := by
  obtain ⟨Φ⟩ := hΦ
  let I : Submodule ℂ A :=
    { carrier := {a : A | (a : H →L[ℂ] H) ∈ idealOf A e}
      add_mem' := fun {a b} ha hb => (idealOf A e).add_mem ha hb
      zero_mem' := (idealOf A e).zero_mem
      smul_mem' := fun c a ha => (idealOf A e).smul_mem c ha }
  have hIcl : IsClosed (I : Set A) := (isClosed_idealOf A e).preimage continuous_subtype_val
  have htop : I = ⊤ := eq_top_of_L_projection Φ I hIcl Ep hE hL
    (fun φ hφ => hkill φ (fun b hb => hφ b hb)) hne
  intro a ha
  have hmem : (⟨a, ha⟩ : A) ∈ I := by rw [htop]; exact Submodule.mem_top
  exact hmem

/-- Assembly for `main`, with everything except the L-projection of Step 8a/8b discharged:
given `A** ≅ B(H)` (`hΦ`, in the exact form of the third hypothesis of `main`), the minimal projection of Steps 3-6 (`hmin`), and for the concrete
package `(e, ξ)` an idempotent `Ep` on `A*` with the L-identity, killing the functionals that
vanish on `idealOf A e`, and nonzero (`hStep8b`), the conclusion of `main` holds. -/
theorem main_of_L_projection [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (hnu : ¬ ∃ u : A, ∀ a : A, u * a = a ∧ a * u = a)
    (hΦ : letI : SeminormedAddCommGroup (A →L[ℂ] ℂ) := inferInstance
      letI : NormedSpace ℂ (A →L[ℂ] ℂ) := inferInstance
      Nonempty (((A →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H)))
    (hmin : ∃ e : A, e ≠ 0 ∧ IsSelfAdjoint e ∧ e * e = e ∧ ∀ a : A, ∃ c : ℂ, e * a * e = c • e)
    (hStep8b : ∀ (e : H →L[ℂ] H) (ξ : H), e ∈ A → star e = e → e * e = e → ‖ξ‖ = 1 → e ξ = ξ →
      (∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e) →
      ∃ Ep : (A →L[ℂ] ℂ) →L[ℂ] (A →L[ℂ] ℂ), (∀ φ, Ep (Ep φ) = Ep φ) ∧
        (∀ φ, ‖φ‖ = ‖Ep φ‖ + ‖φ - Ep φ‖) ∧
        (∀ φ : A →L[ℂ] ℂ, (∀ b : A, (b : H →L[ℂ] H) ∈ idealOf A e → φ b = 0) → Ep φ = 0) ∧
        ∃ φ, Ep φ ≠ 0) :
    ∃ T : A →ₗᵢ[ℂ] (H →L[ℂ] H), Set.range T = {K : H →L[ℂ] H | IsCompactOperator K} := by
  refine main_of_minimal A hA hnu hmin fun e ξ he hsa hid hξ heξ hm => ?_
  obtain ⟨Ep, hE, hL, hkill, hne⟩ := hStep8b e ξ he hsa hid hξ heξ hm
  exact ideal_eq_of_L_projection A e hΦ Ep hE hL hkill hne

end Slice79i
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79j
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 8a.0: `e` lies in the ideal it generates. -/
theorem e_mem_idealOf (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H)
    (he : e ∈ A) (hsa : star e = e) (hid : e * e = e) : e ∈ idealOf A e := by
  have h := gen_mem_idealOf A e e e he he
  rwa [hsa, hid, hid] at h

/-- STEP 8a.0: the ideal is contained in `A` (for closed `A`). -/
theorem idealOf_le_self (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (hA : IsClosed (A : Set (H →L[ℂ] H))) (e : H →L[ℂ] H) (he : e ∈ A) :
    ∀ x ∈ idealOf A e, x ∈ A := by
  have h := idealOf_le A e A.toNonUnitalSubalgebra.toSubmodule hA
    (fun b hb c hc => show b * e * star c ∈ A from mul_mem (mul_mem hb he) (star_mem hc))
  exact fun x hx => h hx

/-- STEP 8a.0: `idealOf A e` is a left ideal of `A`. -/
theorem mul_mem_idealOf_left (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H)
    (a : H →L[ℂ] H) (ha : a ∈ A) : ∀ x ∈ idealOf A e, a * x ∈ idealOf A e := by
  have hN : IsClosed (((idealOf A e).comap (LinearMap.mulLeft ℂ a) :
      Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) := by
    have hset : (((idealOf A e).comap (LinearMap.mulLeft ℂ a) :
        Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
        (fun y => a * y) ⁻¹' (idealOf A e : Set (H →L[ℂ] H)) := by
      ext y; simp
    rw [hset]
    exact (isClosed_idealOf A e).preimage (continuous_const.mul continuous_id)
  have h := idealOf_le A e _ hN (fun b hb c hc => by
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc]
    exact gen_mem_idealOf A e (a * b) c (mul_mem ha hb) hc)
  intro x hx
  have h' := h hx
  rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at h'

/-- STEP 8a.0: `idealOf A e` is a right ideal of `A`. -/
theorem mul_mem_idealOf_right (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H)
    (a : H →L[ℂ] H) (ha : a ∈ A) : ∀ x ∈ idealOf A e, x * a ∈ idealOf A e := by
  have hN : IsClosed (((idealOf A e).comap (LinearMap.mulRight ℂ a) :
      Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) := by
    have hset : (((idealOf A e).comap (LinearMap.mulRight ℂ a) :
        Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
        (fun y => y * a) ⁻¹' (idealOf A e : Set (H →L[ℂ] H)) := by
      ext y; simp
    rw [hset]
    exact (isClosed_idealOf A e).preimage (continuous_id.mul continuous_const)
  have h := idealOf_le A e _ hN (fun b hb c hc => by
    rw [Submodule.mem_comap, LinearMap.mulRight_apply]
    have h1 : b * e * star c * a = b * e * star (star a * c) := by
      simp only [star_mul, star_star, mul_assoc]
    rw [h1]
    exact gen_mem_idealOf A e b (star a * c) hb (mul_mem (star_mem ha) hc))
  intro x hx
  have h' := h hx
  rwa [Submodule.mem_comap, LinearMap.mulRight_apply] at h'

/-- STEP 8a.1 (matrix units): `(a e b*)(c e d*) = ⟪b ξ, c ξ⟫ a e d*`.  In particular
`a e a*` is a projection when `‖a ξ‖ = 1`, and `(a e a*)(c e c*) = 0` when `a ξ ⟂ c ξ`. -/
theorem gen_mul_gen (e a b c d : H →L[ℂ] H) (ξ : H)
    (hc : e * (star b * c) * e = ⟪ξ, (star b * c) ξ⟫_ℂ • e) :
    (a * e * star b) * (c * e * star d) = ⟪b ξ, c ξ⟫_ℂ • (a * e * star d) := by
  have h1 : (a * e * star b) * (c * e * star d) = a * (e * (star b * c) * e) * star d := by
    simp only [mul_assoc]
  have h2 : ⟪ξ, (star b * c) ξ⟫_ℂ = ⟪b ξ, c ξ⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h1, hc, h2, mul_smul_comm, smul_mul_assoc]

end Slice79j
end MO476153

namespace MO476153
open scoped InnerProductSpace

section Slice79k
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 8a.0: `idealOf A e` is closed under the adjoint (for selfadjoint `e`). -/
theorem star_mem_idealOf (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H)
    (hsa : star e = e) : ∀ x ∈ idealOf A e, star x ∈ idealOf A e := by
  let N : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {x | star x ∈ idealOf A e}
      add_mem' := fun {x y} hx hy => by
        show star (x + y) ∈ idealOf A e
        rw [star_add]; exact (idealOf A e).add_mem hx hy
      zero_mem' := by
        show star (0 : H →L[ℂ] H) ∈ idealOf A e
        rw [star_zero]; exact (idealOf A e).zero_mem
      smul_mem' := fun c x hx => by
        show star (c • x) ∈ idealOf A e
        rw [star_smul]; exact (idealOf A e).smul_mem _ hx }
  have hN : IsClosed (N : Set (H →L[ℂ] H)) := (isClosed_idealOf A e).preimage continuous_star
  have h := idealOf_le A e N hN (fun b hb c hc => by
    show star (b * e * star c) ∈ idealOf A e
    have h1 : star (b * e * star c) = c * e * star b := by
      simp only [star_mul, star_star, hsa, mul_assoc]
    rw [h1]
    exact gen_mem_idealOf A e c b hc hb)
  exact fun x hx => h hx

end Slice79k
end MO476153


/-! ## SLICE fin : Step 8a (approximate unit of projections of the ideal) and the final glue -/

namespace MO476153
open scoped InnerProductSpace
open Filter Topology

section SliceFin

/-- STEP 8a.1: a compact operator `S` is the norm limit of `P n * S` whenever the contractions
`P n` converge strongly to the identity. -/
theorem compact_tendsto {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : K →L[ℂ] K) (hS : IsCompactOperator S) (P : ℕ → K →L[ℂ] K)
    (hP1 : ∀ n, ‖P n‖ ≤ 1) (hconv : ∀ y : K, Tendsto (fun n => P n y) atTop (𝓝 y)) :
    Tendsto (fun n => P n * S) atTop (𝓝 S) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcomp : IsCompact (closure (S '' Metric.closedBall (0 : K) 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (S : K →ₗ[ℂ] K)) hS 1
  obtain ⟨t, -, htfin, htcov⟩ := hcomp.finite_cover_balls (e := ε / 4) (by positivity)
  have hev : ∀ᶠ n in (atTop : Filter ℕ), ∀ y ∈ t, ‖P n y - y‖ < ε / 4 := by
    refine (Filter.eventually_all_finite htfin).mpr fun y _ => ?_
    have h2 := (Metric.tendsto_nhds.mp (hconv y)) (ε / 4) (by positivity)
    simpa [dist_eq_norm] using h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  have hJ := hN n hn
  have hunit : ∀ x : K, ‖x‖ ≤ 1 → ‖(S - P n * S) x‖ ≤ 3 * (ε / 4) := by
    intro x hx
    have hx' : S x ∈ closure (S '' Metric.closedBall (0 : K) 1) :=
      subset_closure ⟨x, by simpa using hx, rfl⟩
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.mp (htcov hx')
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have e1 : (S - P n * S) x = (S x - y) - (P n y - y) - P n (S x - y) := by
      have e0 : (S - P n * S) x = S x - P n (S x) := rfl
      rw [e0, map_sub]
      abel
    have h3 : ‖P n (S x - y)‖ ≤ 1 * (ε / 4) := by
      calc ‖P n (S x - y)‖ ≤ ‖P n‖ * ‖S x - y‖ := (P n).le_opNorm _
        _ ≤ 1 * (ε / 4) := mul_le_mul (hP1 n) hy.le (norm_nonneg _) zero_le_one
    rw [e1]
    calc ‖(S x - y) - (P n y - y) - P n (S x - y)‖
        ≤ ‖(S x - y) - (P n y - y)‖ + ‖P n (S x - y)‖ := norm_sub_le _ _
      _ ≤ (‖S x - y‖ + ‖P n y - y‖) + ‖P n (S x - y)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ 3 * (ε / 4) := by linarith [hy.le, (hJ y hyt).le]
  have hb : ‖S - P n * S‖ ≤ 3 * (ε / 4) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hu : ‖((‖x‖ : ℂ)⁻¹) • x‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
      have h4 := hunit _ hu
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm] at h4
      calc ‖(S - P n * S) x‖ = ‖x‖ * (‖x‖⁻¹ * ‖(S - P n * S) x‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
        _ ≤ ‖x‖ * (3 * (ε / 4)) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = 3 * (ε / 4) * ‖x‖ := by ring
  rw [dist_eq_norm, norm_sub_rev]
  linarith

/-- STEP 8a.2: on a nonzero separable Hilbert space there is an increasing sequence of finite
rank projections (finite sums of rank one operators) converging strongly to the identity. -/
theorem exists_strong_approx {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (hK : ∃ v : K, v ≠ 0) :
    ∃ P : ℕ → K →L[ℂ] K,
      (∀ R : Submodule ℂ (K →L[ℂ] K),
        (∀ η ζ : K, InnerProductSpace.rankOne ℂ η ζ ∈ R) → ∀ n, P n ∈ R) ∧
      (∀ n, star (P n) = P n) ∧ (∀ n m, n ≤ m → P m * P n = P n) ∧ P 0 ≠ 0 ∧
      ∀ y : K, Tendsto (fun n => P n y) atTop (𝓝 y) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hbb : ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  haveI : Countable w := orthonormal_countable b b.orthonormal
  haveI hne : Nonempty w := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨v, hv⟩ := hK
    apply hv
    have h1 := b.hasSum_repr v
    have h2 : (fun i => b.repr v i • b i) = fun _ => (0 : K) := funext fun i => isEmptyElim i
    rw [h2] at h1
    exact h1.unique hasSum_zero
  obtain ⟨f, hf⟩ := exists_surjective_nat w
  let Q : Finset w → (K →L[ℂ] K) := fun J => ∑ i ∈ J, InnerProductSpace.rankOne ℂ (b i) (b i)
  have hQapp : ∀ J y, Q J y = ∑ i ∈ J, ⟪b i, y⟫_ℂ • b i := by
    intro J y
    simp [Q]
  let J : ℕ → Finset w := fun n => (Finset.range (n + 1)).image f
  have hJmono : Monotone J := fun n m hnm =>
    Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hnm))
  have hJtop : Tendsto J atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone hJmono (fun i => by
      obtain ⟨n, rfl⟩ := hf i
      exact ⟨n, Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self n))⟩)
  refine ⟨fun n => Q (J n), ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR n
    exact Submodule.sum_mem _ fun i _ => hR _ _
  · intro n
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
    simp only [hQapp, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_conj_symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro n m hnm
    refine ContinuousLinearMap.ext fun y => ?_
    have h0 : (Q (J m) * Q (J n)) y = Q (J m) (Q (J n) y) := rfl
    rw [h0, hQapp (J m), hQapp (J n)]
    have h1 : ∀ i, ⟪b i, ∑ j ∈ J n, ⟪b j, y⟫_ℂ • b j⟫_ℂ =
        if i ∈ J n then ⟪b i, y⟫_ℂ else 0 := by
      intro i
      rw [inner_sum]
      simp only [inner_smul_right, hbb, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    simp only [h1, ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hJmono hnm)]
  · intro h0
    have h1 : Q (J 0) (b (f 0)) = 0 := by
      have h2 : Q (J 0) = 0 := h0
      rw [h2]; rfl
    have h3 : Q (J 0) (b (f 0)) = b (f 0) := by
      rw [hQapp]
      simp [J, hbb]
    rw [h3] at h1
    have h4 := hbb (f 0) (f 0)
    rw [h1] at h4
    simp at h4
  · intro y
    have h : Tendsto (fun J : Finset w => ∑ i ∈ J, b.repr y i • b i) atTop (𝓝 y) :=
      b.hasSum_repr y
    have h2 : Tendsto (fun J => Q J y) atTop (𝓝 y) := by
      simpa [hQapp, HilbertBasis.repr_apply_apply] using h
    exact h2.comp hJtop

end SliceFin

section SliceFin2
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- STEP 8a.3: the closed ideal generated by `e`, as a closed ⋆-subalgebra of `B(H)`. -/
noncomputable def idealSub (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (hA : IsClosed (A : Set (H →L[ℂ] H))) (e : H →L[ℂ] H) (he : e ∈ A) (hsa : star e = e) :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := (idealOf A e : Set (H →L[ℂ] H))
  add_mem' := fun ha hb => (idealOf A e).add_mem ha hb
  zero_mem' := (idealOf A e).zero_mem
  mul_mem' := fun {x y} hx hy =>
    mul_mem_idealOf_left A e x (idealOf_le_self A hA e he x hx) y hy
  smul_mem' := fun c x hx => (idealOf A e).smul_mem c hx
  star_mem' := fun {x} hx => star_mem_idealOf A e hsa x hx

theorem mem_idealSub (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (hA : IsClosed (A : Set (H →L[ℂ] H))) (e : H →L[ℂ] H) (he : e ∈ A) (hsa : star e = e)
    (x : H →L[ℂ] H) : x ∈ idealSub A hA e he hsa ↔ x ∈ idealOf A e := Iff.rfl

/-- STEP 8a.3: the ideal generated by `e` inside `A` is also generated by `e` inside itself
(`b e c* = (b e) e (c e)*`). -/
theorem idealOf_le_idealSub (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (hA : IsClosed (A : Set (H →L[ℂ] H))) (e : H →L[ℂ] H) (he : e ∈ A) (hsa : star e = e)
    (hid : e * e = e) : idealOf A e ≤ idealOf (idealSub A hA e he hsa) e := by
  refine idealOf_le A e _ (isClosed_idealOf _ e) (fun b hb c hc => ?_)
  have hbe : b * e ∈ idealSub A hA e he hsa := by
    have h := gen_mem_idealOf A e b e hb he
    rw [hsa, mul_assoc, hid] at h
    exact h
  have hce : c * e ∈ idealSub A hA e he hsa := by
    have h := gen_mem_idealOf A e c e hc he
    rw [hsa, mul_assoc, hid] at h
    exact h
  have h := gen_mem_idealOf (idealSub A hA e he hsa) e (b * e) (c * e) hbe hce
  have hee : ∀ X : H →L[ℂ] H, e * (e * X) = e * X := fun X => by rw [← mul_assoc, hid]
  have heq : b * e * e * star (c * e) = b * e * star c := by
    simp only [star_mul, hsa, mul_assoc, hee]
  rwa [heq] at h

/-- STEP 8a: an approximate unit of increasing projections for the ideal generated by `e`. -/
theorem exists_approx_unit [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (e : H →L[ℂ] H) (ξ : H) (he : e ∈ A) (hsa : star e = e) (hid : e * e = e) (hξ : ‖ξ‖ = 1)
    (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e) :
    ∃ p : ℕ → H →L[ℂ] H, (∀ n, p n ∈ idealOf A e) ∧ (∀ n, star (p n) = p n) ∧
      (∀ n m, n ≤ m → p m * p n = p n) ∧ p 0 ≠ 0 ∧
      (∀ x ∈ idealOf A e, Tendsto (fun k => p k * x) atTop (𝓝 x)) := by
  have hA'cl : IsClosed ((idealSub A hA e he hsa : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) :
      Set (H →L[ℂ] H)) := isClosed_idealOf A e
  generalize hA'def : idealSub A hA e he hsa = A' at hA'cl
  have hmem : ∀ x, x ∈ A' ↔ x ∈ idealOf A e := by
    intro x; rw [← hA'def]; exact Iff.rfl
  haveI : IsClosed (A' : Set (H →L[ℂ] H)) := hA'cl
  have he' : e ∈ A' := (hmem e).mpr (e_mem_idealOf A e he hsa hid)
  have hmin' : ∀ a ∈ A', e * a * e = ⟪ξ, a ξ⟫_ℂ • e := fun a ha =>
    hmin a (idealOf_le_self A hA e he a ((hmem a).mp ha))
  have hI' : ∀ a ∈ A', a ∈ idealOf A' e := by
    intro a ha
    have h := idealOf_le_idealSub A hA e he hsa hid ((hmem a).mp ha)
    rwa [hA'def] at h
  have hinj := piRep_injective A' e ξ hsa hid hξ heξ hmin' hI'
  haveI : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  haveI : TopologicalSpace.SeparableSpace (cyc A' ξ) := inferInstance
  have hK : ∃ v : cyc A' ξ, v ≠ 0 := by
    refine ⟨⟨ξ, Submodule.le_topologicalClosure _ (mem_cyc0.mpr ⟨e, he', heξ⟩)⟩, ?_⟩
    intro h
    have h0 : ξ = 0 := congrArg Subtype.val h
    rw [h0, norm_zero] at hξ
    exact zero_ne_one hξ
  obtain ⟨P, hPR, hPsa, hPmono, hP0, hPconv⟩ := exists_strong_approx hK
  let πlin : A' →ₗ[ℂ] (cyc A' ξ →L[ℂ] cyc A' ξ) :=
    { toFun := piRep A' ξ
      map_add' := fun a b => map_add (piRep A' ξ) a b
      map_smul' := fun c a => map_smul (piRep A' ξ) c a }
  have hmemR : ∀ n, P n ∈ LinearMap.range πlin :=
    hPR (LinearMap.range πlin) (fun η ζ => rankOne_mem_range A' e ξ he' heξ hmin' hinj η ζ)
  choose g hg using hmemR
  have hg' : ∀ n, piRep A' ξ (g n) = P n := hg
  have hP1 : ∀ n, ‖P n‖ ≤ 1 := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact proj_apply_norm_le (P n) (hPsa n) (hPmono n n le_rfl) v
  refine ⟨fun n => (g n : H →L[ℂ] H), fun n => (hmem _).mp (g n).2, ?_, ?_, ?_, ?_⟩
  · intro n
    have h : star (g n) = g n := hinj (by rw [map_star, hg', hPsa])
    exact congrArg Subtype.val h
  · intro n m hnm
    have h : g m * g n = g n := hinj (by rw [map_mul, hg', hg', hPmono n m hnm])
    exact congrArg Subtype.val h
  · intro h0
    have h : g 0 = 0 := Subtype.ext h0
    apply hP0
    rw [← hg', h, map_zero]
  · intro x hx
    have hx' : x ∈ A' := (hmem x).mpr hx
    have hcomp : IsCompactOperator (piRep A' ξ ⟨x, hx'⟩) :=
      piRep_compact A' e ξ heξ hmin' hI' ⟨x, hx'⟩
    have ht := compact_tendsto _ hcomp P hP1 hPconv
    have hnorm : ∀ k, ‖(g k : H →L[ℂ] H) * x - x‖ =
        ‖P k * piRep A' ξ ⟨x, hx'⟩ - piRep A' ξ ⟨x, hx'⟩‖ := by
      intro k
      have h1 := piRep_norm A' ξ hinj (g k * ⟨x, hx'⟩ - ⟨x, hx'⟩)
      rw [map_sub, map_mul, hg'] at h1
      rw [h1]
      rfl
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    exact ht.congr fun k => (hnorm k).symm

/-- STEPS 8a + 8b: the hypothesis `hStep8b` of `main_of_L_projection`. -/
theorem step8b [TopologicalSpace.SeparableSpace H]
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA : IsClosed (A : Set (H →L[ℂ] H)))
    (e : H →L[ℂ] H) (ξ : H) (he : e ∈ A) (hsa : star e = e) (hid : e * e = e) (hξ : ‖ξ‖ = 1)
    (heξ : e ξ = ξ) (hmin : ∀ a ∈ A, e * a * e = ⟪ξ, a ξ⟫_ℂ • e) :
    ∃ Ep : (A →L[ℂ] ℂ) →L[ℂ] (A →L[ℂ] ℂ), (∀ φ, Ep (Ep φ) = Ep φ) ∧
      (∀ φ, ‖φ‖ = ‖Ep φ‖ + ‖φ - Ep φ‖) ∧
      (∀ φ : A →L[ℂ] ℂ, (∀ b : A, (b : H →L[ℂ] H) ∈ idealOf A e → φ b = 0) → Ep φ = 0) ∧
      ∃ φ, Ep φ ≠ 0 := by
  obtain ⟨p, hpI, hpsa, hpmono, hp0, hpconv⟩ :=
    exists_approx_unit A hA e ξ he hsa hid hξ heξ hmin
  let q : ℕ → A := fun n => ⟨p n, idealOf_le_self A hA e he _ (hpI n)⟩
  have hqsa : ∀ n, IsSelfAdjoint (q n) := fun n => Subtype.ext (hpsa n)
  have hqmono : ∀ n m, n ≤ m → q m * q n = q n := fun n m h => Subtype.ext (hpmono n m h)
  have hqid : ∀ n, q n * q n = q n := fun n => hqmono n n le_rfl
  have hL : ∀ (a : A) (j : ℕ), Tendsto (fun k => q k * a * q j) atTop (𝓝 (a * q j)) := by
    intro a j
    rw [tendsto_subtype_rng]
    have h := hpconv ((a : H →L[ℂ] H) * p j) (mul_mem_idealOf_left A e a a.2 _ (hpI j))
    show Tendsto (fun k => p k * (a : H →L[ℂ] H) * p j) atTop (𝓝 ((a : H →L[ℂ] H) * p j))
    simpa only [mul_assoc] using h
  have hR : ∀ (b : A) (n : ℕ), Tendsto (fun m => q n * b * q m) atTop (𝓝 (q n * b)) := by
    intro b n
    rw [tendsto_subtype_rng]
    have hx : p n * (b : H →L[ℂ] H) ∈ idealOf A e :=
      mul_mem_idealOf_right A e b b.2 _ (hpI n)
    have h := hpconv _ (star_mem_idealOf A e hsa _ hx)
    have h2 := (continuous_star.tendsto (star (p n * (b : H →L[ℂ] H)))).comp h
    rw [star_star] at h2
    show Tendsto (fun m => p n * (b : H →L[ℂ] H) * p m) atTop (𝓝 (p n * (b : H →L[ℂ] H)))
    refine h2.congr fun m => ?_
    show star (p m * star (p n * (b : H →L[ℂ] H))) = p n * (b : H →L[ℂ] H) * p m
    rw [star_mul, star_star, hpsa]
  have hq0 : q 0 ≠ 0 := fun h => hp0 (congrArg Subtype.val h)
  obtain ⟨Ep, h1, h2, h3, h4⟩ :=
    exists_L_projection_subalgebra A hA q hqsa hqid hqmono hL hR hq0
  refine ⟨Ep, h1, h2, fun φ hφ => h3 φ (fun n a => hφ _ ?_), h4⟩
  exact mul_mem_idealOf_right A e a a.2 _ (hpI n)

end SliceFin2
end MO476153

theorem OMA.solution : type_of% @OMA.S_mo_476153_c2.main := by
  intro H _ _ _ _ A hA hnu hΦ
  exact MO476153.main_of_L_projection A hA hnu hΦ
    (MO476153.exists_minimal_projection A hA hnu hΦ)
    (fun e ξ he hsa hid hξ heξ hm => MO476153.step8b A hA e ξ he hsa hid hξ heξ hm)
