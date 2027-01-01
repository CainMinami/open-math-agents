import OMAStatements.S_mo_457634_c2
import Mathlib

namespace X4_457634
open OMA.S_mo_457634_c2

theorem not_both {x : Fin 8 → ℝ} (h : Integral x) (h' : HalfIntegral x) : False := by
  obtain ⟨k, hk⟩ := h 0
  obtain ⟨l, hl⟩ := h' 0
  have h1 : (2 * k : ℝ) = 2 * l + 1 := by linarith
  have h2 : 2 * k = 2 * l + 1 := by exact_mod_cast h1
  omega

/-- number of minus signs -/
def cnt (s : Fin 8 → Bool) : ℤ := ∑ i, if s i then 1 else 0

theorem half_iff {a : Fin 8 → ℝ} {k : Fin 8 → ℤ} (hk : ∀ i, a i = k i + 1 / 2) (s : Fin 8 → Bool) :
    signed s a ∈ E8 ↔ cnt s ≡ ∑ i, k i + 4 [ZMOD 2] := by
  have hh : HalfIntegral (signed s a) := by
    intro i
    by_cases h : s i = true
    · exact ⟨-k i - 1, by simp only [signed, h, if_true, hk]; push_cast; ring⟩
    · exact ⟨k i, by simp only [signed, h, if_false, hk]; simp⟩
  have hs : ∑ i, signed s a i = ((∑ i, k i + 4 - cnt s - 2 * ∑ i, (if s i then k i else 0) : ℤ) : ℝ) := by
    have h4 : (4 : ℝ) = ∑ _i : Fin 8, (1 / 2 : ℝ) := by simp; norm_num
    push_cast [cnt]
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s i = true
    · simp only [signed, h, if_true, hk]; ring
    · simp [signed, h, hk]
  constructor
  · rintro ⟨-, m, hm⟩
    rw [hs] at hm
    have : ∑ i, k i + 4 - cnt s - 2 * ∑ i, (if s i then k i else 0) = 2 * m := by exact_mod_cast hm
    unfold Int.ModEq; omega
  · intro h
    refine ⟨Or.inr hh, (∑ i, k i + 4 - cnt s) / 2 - ∑ i, (if s i then k i else 0), ?_⟩
    rw [hs]
    have : ∑ i, k i + 4 - cnt s - 2 * ∑ i, (if s i then k i else 0) =
        2 * ((∑ i, k i + 4 - cnt s) / 2 - ∑ i, (if s i then k i else 0)) := by
      unfold Int.ModEq at h; omega
    exact_mod_cast this

theorem neg_cnt {a : Fin 8 → ℝ} (ha : ∀ i, 0 < a i) (s : Fin 8 → Bool) : (negCount (signed s a) : ℤ) = cnt s := by
  rw [negCount, cnt, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : s i = true
  · simp [signed, h, ha i]
  · simp [signed, h, (ha i).le]

theorem int_iff {a : Fin 8 → ℝ} (ha : Integral a) (s : Fin 8 → Bool) : signed s a ∈ E8 ↔ a ∈ E8 := by
  choose k hk using ha
  have hi : Integral (signed s a) := by
    intro i
    by_cases h : s i = true
    · exact ⟨-k i, by simp [signed, h, hk]⟩
    · exact ⟨k i, by simp [signed, h, hk]⟩
  have hs : ∑ i, signed s a i = ∑ i, a i - 2 * ((∑ i, (if s i then k i else 0) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s i = true
    · simp only [signed, h, if_true, hk]; ring
    · simp [signed, h]
  constructor
  · rintro ⟨-, m, hm⟩
    refine ⟨Or.inl fun i => ⟨k i, hk i⟩, m + ∑ i, (if s i then k i else 0), ?_⟩
    push_cast at hs ⊢
    linarith
  · rintro ⟨-, m, hm⟩
    refine ⟨Or.inl hi, m - ∑ i, (if s i then k i else 0), ?_⟩
    push_cast at hs ⊢
    linarith

end X4_457634

open X4_457634 OMA.S_mo_457634_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_457634_c2.main := by
  refine ⟨⟨?_, ?_⟩, ?_, fun a ha s => int_iff ha s⟩
  · have hi : Integral ![-1, 1, 0, 0, 0, 0, 0, 0] := by
      intro i
      refine ⟨(![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) i, ?_⟩
      fin_cases i <;> simp
    refine ⟨_, ⟨Or.inl hi, 0, ?_⟩, hi, ?_, ?_⟩
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ]; norm_num
    · have : negCount ![-1, 1, 0, 0, 0, 0, 0, 0] = 1 := by
        exact Finset.card_eq_one.2 ⟨0, by ext i; fin_cases i <;> simp⟩
      rw [this]; decide
  · have hi : HalfIntegral ![-1/2, 3/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2] := by
      intro i
      refine ⟨(![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) i, ?_⟩
      fin_cases i <;> simp <;> norm_num
    refine ⟨_, ⟨Or.inr hi, 2, ?_⟩, hi, ?_, ?_⟩
    · simp [Fin.sum_univ_succ]; norm_num
    · simp [Fin.sum_univ_succ]; norm_num
    · have : negCount ![-1/2, 3/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2] = 1 := by
        exact Finset.card_eq_one.2 ⟨0, by ext i; fin_cases i <;> simp <;> norm_num⟩
      rw [this]; decide
  · intro a ha hh
    choose k hk using hh
    have hpos : ∀ i, 0 < a i := by
      intro i
      refine lt_of_le_of_ne (ha i) fun h => ?_
      have h1 := hk i
      rw [← h] at h1
      have h2 : (2 * k i + 1 : ℝ) = 0 := by linarith
      have h3 : 2 * k i + 1 = 0 := by exact_mod_cast h2
      omega
    refine ⟨∑ i, k i + 4, ?_, fun s => ?_, fun t => ?_⟩
    · push_cast
      simp only [hk, Finset.sum_add_distrib]
      simp; norm_num
    · rw [half_iff hk, neg_cnt hpos]
    · have hc : ∀ b, cnt (Fin.snoc t b) = (∑ i, if t i then 1 else 0) + if b then 1 else 0 := by
        intro b
        rw [cnt, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simp only [half_iff hk, hc]
      generalize (∑ i, if t i = true then (1 : ℤ) else 0) = A
      generalize ∑ i, k i + 4 = N
      rcases Int.emod_two_eq_zero_or_one (N - A) with h | h
      · refine ⟨false, by simp [Int.ModEq]; omega, fun b hb => ?_⟩
        cases b
        · rfl
        · simp [Int.ModEq] at hb; omega
      · refine ⟨true, by simp [Int.ModEq]; omega, fun b hb => ?_⟩
        cases b
        · simp [Int.ModEq] at hb; omega
        · rfl
