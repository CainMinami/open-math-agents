import OMAStatements.S_arxiv_2209_06667_c2
import Mathlib

open OMA.S_arxiv_2209_06667_c2

namespace LipoB

lemma frac_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a / (1 + a) < b / (1 + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma frac_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (frac_lt ha h).le

lemma frac_lt_one {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

lemma frac_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a / (1 + a) := by positivity

lemma d_lt {κ a b : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hab : a < b) :
    a / (1 + a) + 2 * κ * a ^ 2 < b / (1 + b) + 2 * κ * b ^ 2 := by
  have h1 := frac_lt ha hab
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ]

lemma uniq {V κ m a b : ℝ} (hV : 0 < V) (hκ : 0 ≤ κ) (ha : Steady V κ m a) (hb : Steady V κ m b) :
    a = b := by
  have h : a / (1 + a) + 2 * κ * a ^ 2 = b / (1 + b) + 2 * κ * b ^ 2 :=
    mul_left_cancel₀ hV.ne' (ha.2.symm.trans hb.2)
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h (d_lt hκ ha.1 h').ne
  · exact h'
  · exact absurd h (d_lt hκ hb.1 h').ne'

lemma exist {V κ m : ℝ} (hV : 0 < V) (hκ : 0 < κ) (hm : 0 < m) : ∃ q, Steady V κ m q := by
  have hc : ContinuousOn (fun q : ℝ => V * (q / (1 + q) + 2 * κ * q ^ 2))
      (Set.Icc 0 (1 + m / (2 * κ * V))) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_id (by fun_prop)
      intro x hx; have := hx.1; positivity
    · fun_prop
  have hB : (0:ℝ) ≤ 1 + m / (2 * κ * V) := by positivity
  have := intermediate_value_Icc hB hc
  have hmem : m ∈ Set.Icc (V * ((0:ℝ) / (1 + 0) + 2 * κ * 0 ^ 2))
      (V * ((1 + m / (2 * κ * V)) / (1 + (1 + m / (2 * κ * V)))
        + 2 * κ * (1 + m / (2 * κ * V)) ^ 2)) := by
    constructor
    · simp; exact hm.le
    · set t := m / (2 * κ * V) with ht
      have ht0 : 0 ≤ t := by positivity
      have hmt : m = V * (2 * κ * t) := by rw [ht]; field_simp
      have h1 := frac_nonneg hB
      rw [hmt]
      apply mul_le_mul_of_nonneg_left _ hV.le
      nlinarith [mul_pos hκ hκ, mul_nonneg hκ.le ht0, mul_nonneg hκ.le (mul_nonneg ht0 ht0)]
  obtain ⟨q, hq, hq'⟩ := this hmem
  exact ⟨q, hq.1, hq'.symm⟩

lemma rate_eq {V κ m q : ℝ} (h : Steady V κ m q) :
    rateMG V κ q = (m + V * (q / (1 + q))) / 2 := by
  have := h.2
  unfold rateMG; linarith

lemma steady_pos {V κ m q : ℝ} (hm : 0 < m) (h : Steady V κ m q) : 0 < q := by
  rcases h.1.eq_or_lt with h0 | h0
  · have := h.2; rw [← h0] at this; simp at this; linarith
  · exact h0

lemma decr {V κ κ' m q q' : ℝ} (hV : 0 < V) (hm : 0 < m) (hκ : 0 ≤ κ) (hκκ : κ < κ')
    (h : Steady V κ m q) (h' : Steady V κ' m q') : q' < q := by
  by_contra hcon
  push Not at hcon
  have hq := steady_pos hm h
  have e : q / (1 + q) + 2 * κ * q ^ 2 = q' / (1 + q') + 2 * κ' * q' ^ 2 :=
    mul_left_cancel₀ hV.ne' (h.2.symm.trans h'.2)
  have h1 := frac_le h.1 hcon
  have h2 : q ^ 2 ≤ q' ^ 2 := by nlinarith
  have h3 : κ * q ^ 2 ≤ κ * q' ^ 2 := mul_le_mul_of_nonneg_left h2 hκ
  have h4 : κ * q' ^ 2 < κ' * q' ^ 2 := mul_lt_mul_of_pos_right hκκ (by nlinarith)
  linarith

end LipoB

open LipoB in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667_c2.main := by
  intro V m hV hm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro κ hκ
    obtain ⟨q, hq⟩ := exist hV hκ hm
    exact ⟨q, hq, fun y hy => uniq hV hκ.le hy hq⟩
  · constructor
    · rintro ⟨q, h0, h⟩
      have := frac_lt_one h0
      rw [h]; simp only [mul_zero, zero_mul, add_zero]; nlinarith
    · intro h
      have hVm : 0 < V - m := by linarith
      refine ⟨m / (V - m), by positivity, ?_⟩
      have : 1 + m / (V - m) = V / (V - m) := by field_simp; ring
      rw [this]; field_simp; ring
  · intro hmV
    refine ⟨?_, ?_, ?_⟩
    · intro κ κ' q q' hκ hκκ h h'
      have hlt := frac_lt h'.1 (decr hV hm hκ hκκ h h')
      have := mul_lt_mul_of_pos_left hlt hV
      constructor
      · rw [rate_eq h, rate_eq h']; linarith
      · unfold rateFA; linarith
    · intro q h
      have := h.2
      unfold rateMG; linarith
    · intro κ q hκ h
      have hq := steady_pos hm h
      have h1 : 0 < V * (q / (1 + q)) := by positivity
      have h2 : 0 < V * (κ * q ^ 2) := by positivity
      have h3 := h.2
      constructor
      · rw [rate_eq h]; linarith
      · unfold rateMG; linarith
  · intro hVm
    constructor
    · -- a DG level Q beyond which the MG rate exceeds V
      have hd : 0 < m - V := by linarith
      set Q : ℝ := V / (m - V) with hQ
      have hQ0 : 0 < Q := by positivity
      refine ⟨(m - V) / (2 * V * Q ^ 2), by positivity, ?_⟩
      intro κ q hκ hκ0 h
      have hκQ : κ * (2 * V * Q ^ 2) < m - V := by
        rwa [lt_div_iff₀ (by positivity)] at hκ0
      have hqQ : Q < q := by
        by_contra hcon
        push Not at hcon
        have h1 := frac_lt_one h.1
        have h2 : q ^ 2 ≤ Q ^ 2 := by nlinarith [h.1]
        have h3 : κ * V * q ^ 2 ≤ κ * V * Q ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 := h.2
        nlinarith
      have h5 := mul_lt_mul_of_pos_left (frac_lt hQ0.le hqQ) hV
      have h6 : V * (Q / (1 + Q)) = V * V / m := by
        rw [hQ]; have : 1 + V / (m - V) = m / (m - V) := by field_simp; ring
        rw [this]; field_simp
      have h7 : 2 * V - m ≤ V * V / m := by
        rw [le_div_iff₀ hm]; nlinarith [sq_nonneg (m - V)]
      rw [rate_eq h]; linarith
    · intro q hq
      have := frac_lt_one hq
      unfold rateMG; nlinarith
