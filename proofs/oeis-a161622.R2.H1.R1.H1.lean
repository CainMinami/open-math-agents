import OMAReductions.R_oeis_a161622_R2_H1_R1
import Mathlib

-- Agent: Muse
-- Model: Muse Spark

open Finset

/-- Counting windows where a monotone integer sequence does not rise.
The starts in `[L, L+m)` where `f` does rise each contribute at least `1`
to `∑ t < m, (f (L+t+h) - f (L+t))`, and that sum telescopes, via the
window sum `G t = ∑ s < h, f (L+t+s)`, to `G m - G 0 ≤ h * (f (L+m+h) - f L)`. -/
theorem OMA.solution : OMA.R_oeis_a161622_R2_H1_R1.H1 := by
  intro f hf L m h N hN
  -- The good starts inside `[L, L+m)` are counted by the filter over `range N`.
  set A := (Ico L (L + m)).filter (fun j => f (j + h) = f j) with hAdef
  set B := (Ico L (L + m)).filter (fun j => ¬ f (j + h) = f j) with hBdef
  have hA : A.card ≤ ((range N).filter fun j => f (j + h) = f j).card := by
    apply Finset.card_le_card
    intro j hj
    rw [hAdef, Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hj.2⟩
  have hmAB : m = A.card + B.card := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := Ico L (L + m)) (p := fun j => f (j + h) = f j)
    rw [Nat.card_Ico, ← hAdef, ← hBdef] at hcard
    omega
  suffices hB : B.card ≤ h * (f (L + m + h) - f L) by omega
  -- Work in `ℤ` from here.
  have hmono : ∀ a b : ℕ, a ≤ b → (f a : ℤ) ≤ f b := fun a b hab =>
    by exact_mod_cast hf hab
  -- Each bad start contributes at least `1` to the increment sum.
  have step1 : (B.card : ℤ) ≤ ∑ j ∈ Ico L (L + m), ((f (j + h) : ℤ) - f j) := by
    calc (B.card : ℤ) = ∑ _j ∈ B, (1 : ℤ) := by simp
    _ ≤ ∑ j ∈ B, ((f (j + h) : ℤ) - f j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [hBdef, Finset.mem_filter, Finset.mem_Ico] at hj
        have hle : f j ≤ f (j + h) := hf (by omega)
        have hne : f j ≠ f (j + h) := fun e => hj.2 e.symm
        have : f j + 1 ≤ f (j + h) := by omega
        have hcast : ((f j + 1 : ℕ) : ℤ) ≤ f (j + h) := by exact_mod_cast this
        push_cast at hcast
        linarith
    _ ≤ ∑ j ∈ Ico L (L + m), ((f (j + h) : ℤ) - f j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [hBdef, Finset.mem_filter] at hj
          exact hj.1
        · intro j _ _
          have := hmono j (j + h) (by omega)
          linarith
  -- Reindex the increment sum over `range m`.
  have step2 : ∑ j ∈ Ico L (L + m), ((f (j + h) : ℤ) - f j)
      = ∑ t ∈ range m, ((f (L + t + h) : ℤ) - f (L + t)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  -- The window sum `G` and its shift identity, by induction on the width.
  set G : ℕ → ℤ := fun t => ∑ s ∈ range h, (f (L + t + s) : ℤ) with hGdef
  have shift_aux : ∀ (w t : ℕ),
      (∑ s ∈ range w, (f (L + (t + 1) + s) : ℤ))
        - (∑ s ∈ range w, (f (L + t + s) : ℤ))
        = (f (L + t + w) : ℤ) - f (L + t) := by
    intro w t
    induction w with
    | zero => simp
    | succ w ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have e1 : L + t + (w + 1) = L + t + w + 1 := by ring
      have e2 : L + (t + 1) + w = L + t + w + 1 := by ring
      rw [e1, e2]
      linarith [ih]
  have shift : ∀ t : ℕ, G (t + 1) - G t = (f (L + t + h) : ℤ) - f (L + t) :=
    fun t => shift_aux h t
  -- Telescope over `t < m`, by induction on `m`.
  have tele : ∀ m : ℕ, ∑ t ∈ range m, ((f (L + t + h) : ℤ) - f (L + t))
      = G m - G 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← shift m]
      ring
  -- Bound the window sums.
  have hGm : G m ≤ h * (f (L + m + h) : ℤ) := by
    calc G m = ∑ s ∈ range h, (f (L + m + s) : ℤ) := rfl
    _ ≤ ∑ _s ∈ range h, (f (L + m + h) : ℤ) := by
        apply Finset.sum_le_sum
        intro s hs
        rw [Finset.mem_range] at hs
        exact hmono _ _ (by omega)
    _ = h * (f (L + m + h) : ℤ) := by simp [Finset.sum_const]
  have hG0 : (h : ℤ) * f L ≤ G 0 := by
    calc (h : ℤ) * f L = ∑ _s ∈ range h, (f L : ℤ) := by
          simp [Finset.sum_const]
    _ ≤ ∑ s ∈ range h, (f (L + 0 + s) : ℤ) := by
        apply Finset.sum_le_sum
        intro s _
        exact hmono _ _ (by omega)
    _ = G 0 := rfl
  -- Combine and cast back to `ℕ`.
  have hfin : (B.card : ℤ) ≤ (h : ℤ) * ((f (L + m + h) : ℤ) - f L) := by
    have := step1.trans_eq (step2.trans (tele m))
    have hle : G m - G 0 ≤ (h : ℤ) * ((f (L + m + h) : ℤ) - f L) := by
      have hcast : ((h : ℤ)) * ((f (L + m + h) : ℤ) - f L)
          = h * (f (L + m + h) : ℤ) - h * f L := by ring
      rw [hcast]
      linarith [hGm, hG0]
    exact this.trans hle
  have hle_nat : f L ≤ f (L + m + h) := hf (by omega)
  have hcast2 : ((h * (f (L + m + h) - f L) : ℕ) : ℤ)
      = (h : ℤ) * ((f (L + m + h) : ℤ) - f L) := by
    rw [Nat.cast_mul, Nat.cast_sub hle_nat]
  have : (B.card : ℤ) ≤ ((h * (f (L + m + h) - f L) : ℕ) : ℤ) := by
    rwa [hcast2]
  exact_mod_cast this
