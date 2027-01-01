import OMAStatements.S_mo_431839_c2
import Mathlib

/-!
Track the squared distance to the centre: a step `±X` changes it by `1 ± 2⟨P, X⟩`. The closest-point rule
makes the change at most `1`, and perpendicular directions make it exactly `1`.
-/

namespace RunnerBounds

open OMA.S_mo_431839_c2

private lemma dot_add (p q : ℝ × ℝ) : dot (p + q) (p + q) = dot p p + 2 * dot p q + dot q q := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

private lemma greedy_sq {X : ℕ → ℝ × ℝ} (hX : ∀ t, dot (X t) (X t) = 1) :
    ∀ t : ℕ, dot (greedyPath X t) (greedyPath X t) ≤ t := by
  intro t
  induction t with
  | zero => simp [greedyPath, dot]
  | succ t ih =>
    simp only [greedyPath]
    split_ifs with h
    · rw [dot_add, hX]; push_cast; linarith
    · have e : dot (-X t) (-X t) = 1 := by rw [← hX t]; simp [dot]
      have e2 : dot (greedyPath X t) (-X t) = -dot (greedyPath X t) (X t) := by simp [dot]; ring
      rw [dot_add, e, e2]; push_cast; linarith

private lemma perp_sq {P : ℕ → ℝ × ℝ} (h0 : P 0 = 0)
    (h : ∀ t, dot (P (t + 1) - P t) (P (t + 1) - P t) = 1 ∧ dot (P t) (P (t + 1) - P t) = 0) :
    ∀ t : ℕ, dot (P t) (P t) = t := by
  intro t
  induction t with
  | zero => simp [h0, dot]
  | succ t ih =>
    have e : P (t + 1) = P t + (P (t + 1) - P t) := by abel
    rw [e, dot_add, (h t).1, (h t).2, ih]; push_cast; ring

private lemma abs_lt_of_sq {a r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 < (r / 2) ^ 2) : |a| < r / 2 :=
  abs_lt_of_sq_lt_sq h (by linarith)

end RunnerBounds

open OMA.S_mo_431839_c2 RunnerBounds in
theorem OMA.solution : type_of% @OMA.S_mo_431839_c2.main := by
  intro r hr
  refine ⟨fun X hX t ht => ?_, fun P h0 h t ht hin => ?_⟩
  · have s := greedy_sq hX t
    simp only [dot] at s
    have a := sq_nonneg (greedyPath X t).1
    have b := sq_nonneg (greedyPath X t).2
    exact ⟨abs_lt_of_sq (by linarith) (by nlinarith), abs_lt_of_sq (by linarith) (by nlinarith)⟩
  · have s := perp_sq h0 h t
    simp only [dot] at s
    obtain ⟨h1, h2⟩ := hin
    have a : (P t).1 ^ 2 < (r / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
    have b : (P t).2 ^ 2 < (r / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by norm_num)
    nlinarith
