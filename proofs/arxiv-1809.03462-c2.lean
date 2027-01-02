import OMAStatements.S_arxiv_1809_03462_c2
import Mathlib

namespace CraneSize

open OMA.S_arxiv_1809_03462_c2 Finset

lemma w_cat (k : ℕ) (hk : 1 ≤ k) : w k = 2 * (catalan (k - 1) : ℝ) / 4 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := succ_mul_catalan_eq_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((m + 1 : ℕ) : ℝ) * (catalan m : ℝ) = ((2 * m).choose m : ℝ) := by exact_mod_cast h
  rw [w, show 2 * (m + 1) - 2 = 2 * m by omega, show m + 1 - 1 = m by omega, ← h']
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

lemma cat_conv (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 1), (catalan (i - 1) : ℝ) * (catalan (m + 2 - i - 1) : ℝ) =
      (catalan (m + 1) : ℝ) := by
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [show Icc 1 (m + 1) = Ico 1 (m + 2) by ext; simp; omega, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [show 1 + a - 1 = a by omega, show m + 2 - (1 + a) - 1 = m - a by omega]

lemma w_rec : SizeRec w := by
  intro k hk
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this
    simp [w]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [if_neg (by omega), zero_add, show m + 2 - 1 = m + 1 by omega]
    have hs : ∑ i ∈ Icc 1 (m + 1), w i * w (m + 2 - i) =
        4 / 4 ^ (m + 2) * ∑ i ∈ Icc 1 (m + 1),
          (catalan (i - 1) : ℝ) * (catalan (m + 2 - i - 1) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [w_cat i (by omega), w_cat (m + 2 - i) (by omega)]
      have e : (4 : ℝ) ^ (m + 2) = 4 ^ i * 4 ^ (m + 2 - i) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      field_simp
      ring
    rw [hs, cat_conv, w_cat (m + 2) (by omega), show m + 2 - 1 = m + 1 by omega]
    ring

lemma uniq (q : ℕ → ℝ) (hq : SizeRec q) : ∀ k : ℕ, 1 ≤ k → q k = w k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [hq k hk, w_rec k hk]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [ih i (by omega) (by omega), ih (k - i) (by omega) (by omega)]

end CraneSize

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03462_c2.main :=
  ⟨CraneSize.w_cat, CraneSize.w_rec, CraneSize.uniq⟩
