import OMAStatements.S_oeis_a203292
import Mathlib

open OMA.S_oeis_a203292 Finset PowerSeries

def g (a d : ℕ) := 2 * min (a + 1) (d + 1) - max (a + 1) (d + 1)

theorem T (n) : a n = n + 1 + ∑ i ∈ range n, ∑ d ∈ range n, g i d := by
  have : arrays n = (range (n + 1)).image (fun w : ℕ => (-(w : ℤ), 0, 0, (w : ℤ))) ∪ ((range n ×ˢ range n).sigma fun p => range (g p.1 p.2)).image fun p => (-(p.1.1 + 1 : ℤ), -(p.2 + 1 + (p.1.2 - p.1.1 : ℕ) : ℤ), (p.2 + 1 + (p.1.1 - p.1.2 : ℕ) : ℤ), (p.1.2 + 1 : ℤ)) := by
    ext ⟨x, y, z, w⟩
    simp only [arrays, mem_filter, mem_union, mem_image, mem_product, mem_sigma, mem_range, mem_Icc, good, positiveCount, negativeCount, Prod.mk.injEq, Sigma.exists, Prod.exists]
    constructor
    · intro h
      by_cases c : y = 0
      · exact .inl ⟨w.toNat, by grind⟩
      · exact .inr ⟨(-x - 1).toNat, (w - 1).toNat, (min (-y) z - 1).toNat, by grind [g]⟩
    · rintro (⟨w, h, rfl, rfl, rfl, rfl⟩ | ⟨i, d, t, h, rfl, rfl, rfl, rfl⟩) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind [g]
  rw [a, this, card_union_of_disjoint, card_image_of_injective, card_image_of_injective, card_sigma, sum_product, card_range]
  · simp
  · intro ⟨⟨a, b⟩, c⟩ ⟨⟨d, e⟩, f⟩ h
    simp at h
    grind
  · intro a b h
    simpa using h
  · rw [disjoint_left]
    simp
    grind

theorem U : ∀ n, ∑ d ∈ range n, (2 * (d + 1) - (n + 1)) = n ^ 2 / 4
  | 0 | 1 => rfl
  | n + 2 => by
    rw [sum_range_succ, sum_range_succ']
    have := U n
    have (d : ℕ) : 2 * (d + 1 + 1) - (n + 2 + 1) = 2 * (d + 1) - (n + 1) := by grind
    simp only [this]
    grind

theorem V (n) : a (n + 1) = a n + 1 + (n + 1) + 2 * (n ^ 2 / 4) := by
  have : ∑ d ∈ range n, g n d = n ^ 2 / 4 := (sum_congr rfl fun d h => by grind [g]).trans (U n)
  simp only [T, sum_range_succ, sum_add_distrib, fun i => show g i n = g n i by grind [g], this]
  grind [g]

theorem W (n) : 24 * a n = 24 + 32 * n + 6 * n ^ 2 + 4 * n ^ 3 + n % 2 * 6 := by
  induction n with
  | zero => rw [T]; simp
  | succ n h =>
    rw [V]
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · grind
    · grind

theorem OMA.solution : type_of% @OMA.S_oeis_a203292.main := by
  refine ⟨by grind [W], by grind [W], ?_⟩
  have b n : (a (n + 5) : ℤ) = 3 * a (n + 4) - 2 * a (n + 3) - 2 * a (n + 2) + 3 * a (n + 1) - a n := by
    have := V n
    have := V (n + 1)
    have := V (n + 2)
    have := V (n + 3)
    have := V (n + 4)
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd' <;> grind
  have v : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 12 ∧ a 4 = 21 ∧ a 5 = 35 := by grind [W]
  rw [mul_comm]
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [seriesCoeff, v, pow_succ, coeff_X, mul_add, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> grind
