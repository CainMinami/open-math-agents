import OMAStatements.S_arxiv_2312_14875_c2
import Mathlib

namespace MG23
open Matrix Filter Topology OMA.S_arxiv_2312_14875_c2

lemma dot_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have hM : Mᵀ = M := by simpa using h.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

lemma en_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < energy M x := by
  simpa [energy] using h.dotProduct_mulVec_pos hx

lemma en_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) (x : Fin n → ℝ) :
    0 ≤ energy M x := by
  by_cases hx : x = 0
  · simp [energy, hx]
  · exact (en_pos h hx).le

lemma en_add {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) (x y : Fin n → ℝ) :
    energy M (x + y) = energy M x + 2 * (x ⬝ᵥ (M *ᵥ y)) + energy M y := by
  simp only [energy, mulVec_add, dotProduct_add, add_dotProduct, dot_symm h y x]; ring

lemma en_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    energy M (c • x) = c ^ 2 * energy M x := by
  simp only [energy, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

lemma en_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    energy M (-x) = energy M x := by
  simp [energy, mulVec_neg]

/-- the smoother strictly reduces the energy -/
lemma smooth_lt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) {w : ℝ} (hw : 0 < w)
    (hb : ∀ x, x ≠ 0 → w * energy M x < 2 * (x ⬝ᵥ x)) {e : Fin n → ℝ} (he : e ≠ 0) :
    energy M (e + (-w) • (M *ᵥ e)) < energy M e := by
  have hMe : M *ᵥ e ≠ 0 := fun h0 => by
    have := en_pos h he
    simp [energy, h0] at this
  have h1 := hb _ hMe
  rw [en_add h, en_smul, mulVec_smul, dotProduct_smul, dot_symm h e (M *ᵥ e)]
  simp only [smul_eq_mul]
  nlinarith

variable (d : ℕ → ℕ) (A : ∀ l, Matrix (Fin (d l)) (Fin (d l)) ℝ)
    (P : ∀ l, Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (ω : ℕ → ℝ)

lemma vc_smul (c : ℝ) : ∀ l b x, vcycle d A P ω l (c • b) (c • x) = c • vcycle d A P ω l b x
  | 0, b, x => by simp [vcycle, mulVec_smul]
  | l + 1, b, x => by
    simp only [vcycle]
    have hy : c • x + ω (l + 1) • (c • b - A (l + 1) *ᵥ c • x)
        = c • (x + ω (l + 1) • (b - A (l + 1) *ᵥ x)) := by
      rw [mulVec_smul, ← smul_sub, smul_add, smul_comm (ω (l + 1)) c]
    rw [hy, mulVec_smul, ← smul_sub, mulVec_smul]
    have := vc_smul c l ((P l)ᵀ *ᵥ (b - A (l + 1) *ᵥ (x + ω (l + 1) • (b - A (l + 1) *ᵥ x)))) 0
    rw [smul_zero] at this
    rw [this, mulVec_smul, ← smul_add]

lemma vc_cont : ∀ l, Continuous fun p : (Fin (d l) → ℝ) × (Fin (d l) → ℝ) =>
    vcycle d A P ω l p.1 p.2
  | 0 => by
    simp only [vcycle]
    exact Continuous.matrix_mulVec continuous_const continuous_fst
  | l + 1 => by
    simp only [vcycle]
    have hM : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), Continuous fun v : Fin b → ℝ => M *ᵥ v :=
      fun M => Continuous.matrix_mulVec continuous_const continuous_id
    have hy : Continuous fun p : (Fin (d (l+1)) → ℝ) × (Fin (d (l+1)) → ℝ) =>
        p.2 + ω (l + 1) • (p.1 - A (l + 1) *ᵥ p.2) :=
      by
        have hz : Continuous fun p : (Fin (d (l+1)) → ℝ) × (Fin (d (l+1)) → ℝ) =>
          p.1 - A (l + 1) *ᵥ p.2 := continuous_fst.sub ((hM _).comp continuous_snd)
        fun_prop
    refine hy.add ((hM _).comp ((vc_cont l).comp (Continuous.prodMk ?_ continuous_const)))
    exact (hM _).comp (continuous_fst.sub ((hM _).comp hy))

lemma vc_shift (h0 : (A 0).PosDef) : ∀ l s x, vcycle d A P ω l (A l *ᵥ s) x - s
      = vcycle d A P ω l 0 (x - s)
  | 0, s, x => by
    have : IsUnit (A 0).det := (A 0).isUnit_iff_isUnit_det.1 h0.isUnit
    simp [vcycle, mulVec_mulVec, nonsing_inv_mul _ this]
  | l + 1, s, x => by
    simp only [vcycle]
    have hy : x - s + ω (l + 1) • (0 - A (l + 1) *ᵥ (x - s))
        = (x + ω (l + 1) • (A (l + 1) *ᵥ s - A (l + 1) *ᵥ x)) - s := by
      rw [mulVec_sub, zero_sub, neg_sub]; abel
    rw [hy, mulVec_sub (A (l + 1)) _ s, zero_sub, neg_sub]
    abel

lemma contract (L : ℕ) (hA : ∀ l ≤ L, (A l).PosDef)
    (hG : ∀ l < L, A l = (P l)ᵀ * A (l + 1) * P l)
    (hω : ∀ l ≤ L, 0 < ω l ∧ ∀ x, x ≠ 0 → ω l * energy (A l) x < 2 * (x ⬝ᵥ x)) :
    ∀ l ≤ L, ∀ e, e ≠ 0 → energy (A l) (vcycle d A P ω l 0 e) < energy (A l) e
  | 0, _, e, he => by
    simpa [vcycle, energy] using en_pos (hA 0 (Nat.zero_le _)) he
  | l + 1, hl, e, he => by
    have ih := contract L hA hG hω l (by omega)
    have p1 := hA (l + 1) hl
    have p0 := hA l (by omega)
    have hg := hG l (by omega)
    have hs := smooth_lt p1 (hω _ hl).1 (hω _ hl).2 he
    have hy : e + ω (l + 1) • (0 - A (l + 1) *ᵥ e) = e + (-ω (l + 1)) • (A (l + 1) *ᵥ e) := by
      rw [zero_sub, smul_neg, neg_smul]
    simp only [vcycle]
    rw [hy]
    set y := e + (-ω (l + 1)) • (A (l + 1) *ᵥ e) with hydef
    refine lt_of_le_of_lt ?_ hs
    -- coarse correction
    set r := (P l)ᵀ *ᵥ (0 - A (l + 1) *ᵥ y) with hr
    set w := (A l)⁻¹ *ᵥ r with hw
    have hunit : IsUnit (A l).det := (A l).isUnit_iff_isUnit_det.1 p0.isUnit
    have hAw : A l *ᵥ w = r := by
      rw [hw, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
    set v := vcycle d A P ω l r 0 with hv
    have hvw : energy (A l) (v - w) ≤ energy (A l) w := by
      have h3 := vc_shift d A P ω (hA 0 (Nat.zero_le _)) l w 0
      rw [hAw, zero_sub] at h3
      rw [hv, h3]
      by_cases hw0 : w = 0
      · have h4 := vc_smul d A P ω 0 l 0 0
        simp only [zero_smul] at h4
        rw [hw0, neg_zero, h4]
      · have := ih (-w) (neg_ne_zero.2 hw0)
        rw [en_neg] at this
        exact this.le
    set z := y + P l *ᵥ w with hz
    have hPz : (P l)ᵀ *ᵥ (A (l + 1) *ᵥ z) = 0 := by
      have h5 : (P l)ᵀ *ᵥ (A (l + 1) *ᵥ (P l *ᵥ w)) = r := by
        rw [mulVec_mulVec, mulVec_mulVec, ← hg, hAw]
      rw [hz, mulVec_add, mulVec_add, h5, hr, zero_sub, mulVec_neg]; abel
    have split : ∀ a, energy (A (l + 1)) (P l *ᵥ a + z) = energy (A l) a + energy (A (l + 1)) z := by
      intro a
      have h6 : (P l *ᵥ a) ⬝ᵥ (A (l + 1) *ᵥ z) = 0 := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hPz, zero_dotProduct]
      have h7 : energy (A (l + 1)) (P l *ᵥ a) = energy (A l) a := by
        unfold energy
        rw [hg, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
          mulVec_mulVec, mulVec_mulVec]
      rw [en_add p1, h6, h7]; ring
    have e1 : y + P l *ᵥ v = P l *ᵥ (v - w) + z := by rw [mulVec_sub, hz]; abel
    have e2 : y = P l *ᵥ (-w) + z := by rw [mulVec_neg, hz]; abel
    have e3 : energy (A (l + 1)) y = energy (A l) w + energy (A (l + 1)) z := by
      conv_lhs => rw [e2]
      rw [split, en_neg]
    rw [e1, split, e3]
    linarith

lemma en_cont {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (energy M) := by
  unfold energy
  exact Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)

/-- compactness: a homogeneous continuous strict energy contraction has a rate below 1 -/
lemma rate {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) (T : (Fin n → ℝ) → (Fin n → ℝ))
    (hT : Continuous T) (hs : ∀ (c : ℝ) x, T (c • x) = c • T x)
    (hc : ∀ e, e ≠ 0 → energy M (T e) < energy M e) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ e, energy M (T e) ≤ ρ * energy M e := by
  have T0 : T 0 = 0 := by simpa using hs 0 0
  by_cases hn : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty
  · obtain ⟨m, hm, hmax⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMaxOn hn
      (f := fun e => energy M (T e) / energy M e)
      (((en_cont M).comp hT).continuousOn.div (en_cont M).continuousOn (fun e he => by
        refine (en_pos h ?_).ne'
        rintro rfl
        simp at he))
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    refine ⟨energy M (T m) / energy M m, div_nonneg (en_nonneg h _) (en_nonneg h _),
      (div_lt_one (en_pos h hm0)).2 (hc m hm0), fun e => ?_⟩
    by_cases he : e = 0
    · subst he; rw [T0]; simp [energy]
    · have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
      have h1 : ‖e‖⁻¹ • e ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [norm_smul, hne]
      have h2 := hmax h1
      simp only [Set.mem_ofPred_eq, hs, en_smul] at h2
      rw [mul_div_mul_left _ _ (by positivity)] at h2
      exact (div_le_iff₀ (en_pos h he)).1 h2
  · refine ⟨0, le_rfl, one_pos, fun e => ?_⟩
    have : e = 0 := by
      by_contra he
      have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
      exact hn ⟨‖e‖⁻¹ • e, by simp [norm_smul, hne]⟩
    subst this; rw [T0]; simp [energy]

lemma lower {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ e, c * ‖e‖ ^ 2 ≤ energy M e := by
  by_cases hn : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty
  · obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hn
      (en_cont M).continuousOn
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    refine ⟨energy M m, en_pos h hm0, fun e => ?_⟩
    by_cases he : e = 0
    · subst he; simp [energy]
    · have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
      have h2 := hmin (show ‖e‖⁻¹ • e ∈ Metric.sphere (0 : Fin n → ℝ) 1 by simp [norm_smul, hne])
      simp only [Set.mem_ofPred_eq, en_smul] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖e‖)
      have h4 : (‖e‖⁻¹ ^ 2 * energy M e) * ‖e‖ ^ 2 = energy M e := by field_simp
      linarith
  · refine ⟨1, one_pos, fun e => ?_⟩
    have : e = 0 := by
      by_contra he
      have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
      exact hn ⟨‖e‖⁻¹ • e, by simp [norm_smul, hne]⟩
    subst this; simp [energy]

end MG23

open MG23 Filter Topology OMA.S_arxiv_2312_14875_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875_c2.main := by
  intro L d A P ω hA hG hω
  have hL := hA L le_rfl
  obtain ⟨ρ, r0, r1, hρ⟩ := rate hL (vcycle d A P ω L 0)
    ((vc_cont d A P ω L).comp (Continuous.prodMk continuous_const continuous_id))
    (fun c x => by simpa using vc_smul d A P ω c L 0 x)
    (contract d A P ω L hA hG hω L le_rfl)
  refine ⟨ρ, r0, r1, fun b x₀ s hs => ?_⟩
  have step : ∀ k : ℕ, energy (A L) ((vcycle d A P ω L b)^[k] x₀ - s)
      ≤ ρ ^ k * energy (A L) (x₀ - s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hs, vc_shift d A P ω (hA 0 (Nat.zero_le _)), hs, pow_succ']
      calc _ ≤ ρ * energy (A L) ((vcycle d A P ω L b)^[k] x₀ - s) := hρ _
        _ ≤ ρ * (ρ ^ k * energy (A L) (x₀ - s)) := mul_le_mul_of_nonneg_left ih r0
        _ = _ := by ring
  refine ⟨step, ?_⟩
  obtain ⟨c, hc, hlow⟩ := lower hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun k : ℕ => ρ ^ k * energy (A L) (x₀ - s) / c) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).mul_const
      (energy (A L) (x₀ - s))).div_const c
  have h2 : Tendsto (fun k : ℕ => ‖(vcycle d A P ω L b)^[k] x₀ - s‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) h1
    rw [le_div_iff₀ hc, mul_comm]
    exact (hlow _).trans (step k)
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
