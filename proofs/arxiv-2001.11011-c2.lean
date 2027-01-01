import OMAStatements.S_arxiv_2001_11011_c2
import Mathlib

namespace Wd01C

open OMA.S_arxiv_2001_11011_c2

/-- Edge flux `K j sin(θ (j+1) - θ j)`. -/
noncomputable def flux {n : ℕ} (K θ : ZMod n → ℝ) (j : ZMod n) : ℝ :=
  K j * Real.sin (θ (j + 1) - θ j)

lemma dev_eq {n : ℕ} (ω K θ : ZMod n → ℝ) (Ω : ℝ) (h : IsPhaseLocked n ω K θ Ω) (i : ZMod n) :
    ω i - Ω = flux K θ (i - 1) - flux K θ i := by
  have hi := h i
  unfold flux
  have e : θ (i - 1) - θ i = -(θ (i - 1 + 1) - θ (i - 1)) := by
    rw [sub_add_cancel]; ring
  rw [e, Real.sin_neg] at hi
  linarith

lemma flux_abs {n : ℕ} (K θ : ZMod n → ℝ) (hK : ∀ i, 0 ≤ K i) (j : ZMod n) :
    |flux K θ j| ≤ K j := by
  unfold flux
  rw [abs_mul, abs_of_nonneg (hK j)]
  exact mul_le_of_le_one_right (hK j) (Real.abs_sin_le_one _)

end Wd01C

open OMA.S_arxiv_2001_11011_c2 Wd01C in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_11011_c2.main := by
  intro n _ ω K θ Ω hK h
  refine ⟨?_, ?_⟩
  · have hsum : ∑ i, (ω i - Ω) = 0 := by
      rw [Finset.sum_congr rfl (fun i _ => dev_eq ω K θ Ω h i), Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      exact Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) (flux K θ)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      sub_eq_zero] at hsum
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [hsum]; field_simp
  · intro i m
    have htel : ∑ k ∈ Finset.range m, (ω (i + k) - Ω) =
        flux K θ (i - 1) - flux K θ (i + m - 1) := by
      rw [Finset.sum_congr rfl (fun (k : ℕ) _ => dev_eq ω K θ Ω h (i + (k : ZMod n)))]
      have := Finset.sum_range_sub' (fun k : ℕ => flux K θ (i + (k : ZMod n) - 1)) m
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      ring
    rw [htel]
    calc |flux K θ (i - 1) - flux K θ (i + m - 1)|
        ≤ |flux K θ (i - 1)| + |flux K θ (i + m - 1)| := abs_sub _ _
      _ ≤ K (i - 1) + K (i + m - 1) := add_le_add (flux_abs K θ hK _) (flux_abs K θ hK _)
