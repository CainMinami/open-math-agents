import OMAReductions.R_arxiv_2411_06953_R2

namespace OMA.R_arxiv_2411_06953_R2_H1_R1

open Filter Set
open scoped Topology

/-- Simultaneous tail perturbation at two fixed arguments. The signs need
only be realized at the original roots. The perturbed digits may differ
in an entire block, and no new zeros are required here. -/
def H1 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → p.1 ≠ p.2 → 0 < p.1 * p.2 →
    (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0) →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → series a p.1 = 0 → series a p.2 = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - p.1| → |z - p.1| < η → series a z ≠ 0) ∧
        (0 < |z - p.2| → |z - p.2| < η → series a z ≠ 0)) ∧
      ¬ (∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
        ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series a w * series b p.1 < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series a w * series b p.2 < 0))) →
    ∃ (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) (s t : ℝ),
      (∀ i, -1 ≤ a i ∧ a i ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0 ∧
      (∀ n i, -1 ≤ b n i ∧ b n i ≤ 1) ∧ (∀ n i, i < n → b n i = a i) ∧
      (∀ n, s * series (b n) p.1 < 0 ∧ t * series (b n) p.2 < 0) ∧
      (∀ δ > 0, ∃ w : ℝ, |w - p.1| < δ ∧ 0 < s * series a w) ∧
      (∀ δ > 0, ∃ w : ℝ, |w - p.2| < δ ∧ 0 < t * series a w)

/-- Continuity in the digit sequence for each point of the open unit interval. -/
def H2 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ),
    (∀ i, -1 ≤ a i ∧ a i ≤ 1) → (∀ n i, -1 ≤ b n i ∧ b n i ≤ 1) →
    (∀ n i, i < n → b n i = a i) →
    ∀ w : ℝ, |w| < 1 → Tendsto (fun n => series (b n) w) atTop (𝓝 (series a w))

theorem main : H1 → H2 → OMA.R_arxiv_2411_06953_R2.H1 := by
  intro perturb limit p hx hy ne same root rigid ε he
  let F := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  obtain ⟨a, b, s, t, ha, _, _, hb, agree, sign, left, right⟩ :=
    perturb p hx hy ne same root rigid
  have persist (z u : ℝ) (hz : |z| < 1) (hs : ∀ n, u * F (b n) z < 0)
      (near : ∀ δ > 0, ∃ w : ℝ, |w - z| < δ ∧ 0 < u * F a w) :
      ∀ᶠ n in atTop, ∃ x : ℝ, x ≠ z ∧ |x - z| < ε ∧ |x| < 1 ∧ F (b n) x = 0 := by
    let δ := min ε (1 - |z|)
    obtain ⟨w, hw, hp⟩ := near δ (lt_min he (sub_pos.mpr hz))
    have inside (x : ℝ) (h : |x - z| < δ) : |x| < 1 := by
      have hm := h.trans_le (min_le_right _ _)
      have ht := abs_add_le (x - z) z
      rw [sub_add_cancel] at ht
      linarith
    have conv : Tendsto (fun n => u * F (b n) w) atTop (𝓝 (u * F a w)) :=
      (limit a b ha hb agree w (inside w hw)).const_mul u
    filter_upwards [conv.eventually (lt_mem_nhds hp)] with n hn
    change 0 < u * F (b n) w at hn
    have opp : F (b n) z * F (b n) w < 0 := by
      by_contra! hge
      linarith only [mul_neg_of_neg_of_pos (hs n) hn, mul_nonneg (sq_nonneg u) hge]
    obtain ⟨x, between, hzero⟩ := LocusApproximation.root_between F (fun _ _ => rfl)
      (hb n) hz (inside w hw) opp
    have close : |x - z| < δ := by
      rw [abs_lt] at hw ⊢
      rcases Set.mem_uIcc.mp between with h | h <;> constructor <;> linarith
    refine ⟨x, ?_, close.trans_le (min_le_left _ _), inside x close, hzero⟩
    rintro rfl
    exact (ne_of_lt (hs n)) (by rw [hzero, mul_zero])
  obtain ⟨n, ⟨x, hne, hdx, hux, hzx⟩, y, _, hdy, huy, hzy⟩ :=
    ((persist p.1 s hx (fun n => (sign n).1) left).and
      (persist p.2 t hy (fun n => (sign n).2) right)).exists
  refine ⟨(x,y), fun h => hne (congrArg Prod.fst h), ?_, hux, huy, b n, hb n, hzx, hzy⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨hdx, hdy⟩

end OMA.R_arxiv_2411_06953_R2_H1_R1
