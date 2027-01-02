import OMAStatements.S_mo_508213_c2
import Mathlib

namespace AltSumAux

open OMA.S_mo_508213_c2

lemma pa_zero (l : List ℤ) : partialAlt l 0 = 0 := by simp [partialAlt]

lemma pa_succ (l : List ℤ) (k : ℕ) :
    partialAlt l (k + 1) = l.getD k 0 - partialAlt l k := by
  unfold partialAlt
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  have h : ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * l.getD (j - 1) 0
      = - ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * l.getD (j - 1) 0 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  rw [h]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
  ring

lemma alt_eq (l : List ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ j * l.getD (j - 1) 0 = (-1) ^ n * partialAlt l n := by
  induction n with
  | zero => simp [partialAlt]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pa_succ]
    simp only [Nat.add_sub_cancel]
    ring

lemma determined (l : List ℤ) (n : ℕ) (p : ℕ → ℤ) (h0 : p 0 = 0)
    (hrec : ∀ k, 1 ≤ k → k ≤ n → l.getD (k - 1) 0 = p (k - 1) + p k) :
    ∀ m, m ≤ n → p m = partialAlt l m := by
  intro m
  induction m with
  | zero => intro _; simp [h0, pa_zero]
  | succ m ih =>
    intro hm
    have h := hrec (m + 1) (by omega) hm
    simp only [Nat.add_sub_cancel] at h
    rw [pa_succ, ← ih (by omega)]
    linarith

end AltSumAux

theorem OMA.solution : type_of% @OMA.S_mo_508213_c2.main := by
  intro l
  have hV : OMA.S_mo_508213_c2.Valid l ↔ OMA.S_mo_508213_c2.partialAlt l l.length = 0 ∧
      ∀ k, 1 ≤ k → k ≤ l.length - 1 → 0 < OMA.S_mo_508213_c2.partialAlt l k := by
    unfold OMA.S_mo_508213_c2.Valid
    rw [AltSumAux.alt_eq, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]
  have hiff : OMA.S_mo_508213_c2.Valid l ↔ ∃ p : ℕ → ℤ, p 0 = 0 ∧ p l.length = 0 ∧
        (∀ k, 1 ≤ k → k ≤ l.length - 1 → 0 < p k) ∧
        ∀ k, 1 ≤ k → k ≤ l.length → l.getD (k - 1) 0 = p (k - 1) + p k := by
    rw [hV]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨OMA.S_mo_508213_c2.partialAlt l, AltSumAux.pa_zero l, h1, h2, ?_⟩
      intro k hk1 _
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [AltSumAux.pa_succ]
      ring
    · rintro ⟨p, h0, hn, hpos, hrec⟩
      have hd := AltSumAux.determined l l.length p h0 hrec
      exact ⟨by rw [← hd l.length le_rfl]; exact hn,
        fun k h1 h2 => by rw [← hd k (by omega)]; exact hpos k h1 h2⟩
  refine ⟨hiff, ?_⟩
  intro hv h4 k hk2 hkn
  obtain ⟨p, h0, hn, hpos, hrec⟩ := hiff.1 hv
  have hnn : ∀ k, k ≤ l.length → 0 ≤ p k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp [h0]
    rcases eq_or_lt_of_le hk with rfl | h'
    · simp [hn]
    exact le_of_lt (hpos k h (by omega))
  have e1 := hrec (k - 1) (by omega) (by omega)
  have e2 := hrec k (by omega) (by omega)
  have e3 := hrec (k + 1) (by omega) (by omega)
  rw [show k - 1 - 1 = k - 2 by omega] at e1
  rw [show k + 1 - 1 = k by omega] at e3
  have hsum : 0 < p (k - 2) + p (k + 1) := by
    rcases (by omega : k = 2 ∨ 3 ≤ k) with h | h
    · have := hpos (k + 1) (by omega) (by omega)
      have := hnn (k - 2) (by omega)
      linarith
    · have := hpos (k - 2) (by omega) (by omega)
      have := hnn (k + 1) (by omega)
      linarith
  rw [e1, e2, e3]
  linarith
