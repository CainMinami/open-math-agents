import OMAStatements.S_arxiv_2002_11999_c2
import Mathlib

namespace OMA.P_arxiv_2002_11999_c2

open OMA.S_arxiv_2002_11999_c2

theorem inner_count (a b M : ℕ) (h : a + b ≤ M) :
    ((Finset.range (M + 1)).filter (fun z => a + b + z ≤ M)).card = M + 1 - (a + b) := by
  have : (Finset.range (M + 1)).filter (fun z => a + b + z ≤ M) = Finset.range (M + 1 - (a + b)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem card_eq_sum (m₁ m₂ : ℕ) :
    (fflv m₁ m₂).card = ∑ a ∈ Finset.range (m₁ + 1), ∑ b ∈ Finset.range (m₂ + 1),
      (m₁ + m₂ + 1 - (a + b)) := by
  unfold fflv
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.mem_range] at ha hb
  rw [← Finset.card_filter]
  have := inner_count a b (m₁ + m₂) (by omega)
  simpa [Nat.add_assoc] using this

theorem sum_cast (m₁ m₂ : ℕ) :
    ((∑ a ∈ Finset.range (m₁ + 1), ∑ b ∈ Finset.range (m₂ + 1),
      (m₁ + m₂ + 1 - (a + b)) : ℕ) : ℤ) =
    ∑ a ∈ Finset.range (m₁ + 1), ∑ b ∈ Finset.range (m₂ + 1),
      ((m₁ + m₂ + 1 : ℤ) - a - b) := by
  push_cast
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  rw [Finset.mem_range] at ha hb
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem inner_sum (B : ℕ) (c : ℤ) :
    2 * ∑ b ∈ Finset.range (B + 1), (c - b) = (B + 1) * (2 * c - B) := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem double_sum (A B : ℕ) (M : ℤ) :
    2 * ∑ a ∈ Finset.range (A + 1), ∑ b ∈ Finset.range (B + 1), (M - a - b) =
      (A + 1) * (B + 1) * (2 * M - A - B) := by
  induction A with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero]
    rw [inner_sum]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := inner_sum B (M - ((n + 1 : ℕ) : ℤ))
    have e : ∑ b ∈ Finset.range (B + 1), (M - ((n + 1 : ℕ) : ℤ) - b) =
        ∑ b ∈ Finset.range (B + 1), (M - ((n + 1 : ℕ) : ℤ) - (b : ℤ)) := rfl
    rw [e, h]
    push_cast
    ring

end OMA.P_arxiv_2002_11999_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_11999_c2.main := by
  intro m₁ m₂
  have h1 := OMA.P_arxiv_2002_11999_c2.card_eq_sum m₁ m₂
  have h2 := OMA.P_arxiv_2002_11999_c2.sum_cast m₁ m₂
  have h3 := OMA.P_arxiv_2002_11999_c2.double_sum m₁ m₂ ((m₁ + m₂ + 1 : ℕ) : ℤ)
  have key : ((2 * (OMA.S_arxiv_2002_11999_c2.fflv m₁ m₂).card : ℕ) : ℤ) =
      (((m₁ + 1) * (m₂ + 1) * (m₁ + m₂ + 2) : ℕ) : ℤ) := by
    push_cast
    rw [h1]
    rw [h2]
    push_cast at h3
    rw [h3]
    ring
  exact_mod_cast key
