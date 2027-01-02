import OMAStatements.S_mo_293941_c2
import Mathlib

namespace W1_293941

open OMA.S_mo_293941_c2 Real

lemma charac {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin d → ℝ) (y : ℝ) :
    (x ∈ patch p ∧ y = height p x) ↔
      (0 < y ∧ (∀ i, 0 < x i ∧ x i < y) ∧ y ^ p + ∑ i, (x i) ^ p = 1) := by
  have hp0 : p ≠ 0 := by linarith
  constructor
  · rintro ⟨⟨hR, hx⟩, rfl⟩
    refine ⟨rpow_pos_of_pos hR _, hx, ?_⟩
    unfold height
    rw [← rpow_mul hR.le, one_div_mul_cancel hp0, rpow_one]
    unfold resid; ring
  · rintro ⟨hy, hx, hsum⟩
    have hR : resid p x = y ^ p := by unfold resid; linarith
    have hh : height p x = y := by
      unfold height
      rw [hR, ← rpow_mul hy.le, mul_one_div_cancel hp0, rpow_one]
    refine ⟨⟨by rw [hR]; exact rpow_pos_of_pos hy _, fun i => by rw [hh]; exact hx i⟩, hh.symm⟩

lemma pieceA {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (z : Fin (d + 1) → ℝ) (hz : ∑ i, |z i| ^ p = 1)
    (k : Fin (d + 1)) :
    piece z k ↔
      ((fun i => |z (k.succAbove i)|) ∈ patch p ∧ |z k| = height p (fun i => |z (k.succAbove i)|)) := by
  have hp0 : p ≠ 0 := by linarith
  have hsplit : |z k| ^ p + ∑ i, |z (k.succAbove i)| ^ p = 1 := by
    rw [← hz, Fin.sum_univ_succAbove (fun i => |z i| ^ p) k]
  rw [charac hp]
  constructor
  · intro h
    have hy : 0 < |z k| := by
      rcases (abs_nonneg (z k)).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hall : ∀ i : Fin d, |z (k.succAbove i)| ^ p = 0 := by
          intro i
          have := h (k.succAbove i) (Fin.succAbove_ne k i)
          rw [← heq] at this
          linarith [this.1, this.2]
        rw [← heq, zero_rpow hp0, Finset.sum_eq_zero (fun i _ => hall i)] at hsplit
        norm_num at hsplit
    exact ⟨hy, fun i => h (k.succAbove i) (Fin.succAbove_ne k i), hsplit⟩
  · rintro ⟨_, hx, _⟩ i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    exact hx j

lemma pieceB {d : ℕ} (z : Fin (d + 1) → ℝ) (k k' : Fin (d + 1)) (h : piece z k) (h' : piece z k') :
    k = k' := by
  by_contra hne
  have h1 := (h k' (Ne.symm hne)).2
  have h2 := (h' k hne).2
  linarith

lemma pieceC {d : ℕ} (z : Fin (d + 1) → ℝ) (h0 : ∀ i, z i ≠ 0)
    (huniq : ∀ i j, (∀ l, |z l| ≤ |z i|) → (∀ l, |z l| ≤ |z j|) → i = j) : ∃ k, piece z k := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |z i|) Finset.univ_nonempty
  have hk' : ∀ l, |z l| ≤ |z k| := fun l => hk l (Finset.mem_univ l)
  refine ⟨k, fun i hi => ⟨abs_pos.mpr (h0 i), ?_⟩⟩
  rcases (hk' i).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply hi
    apply huniq i k _ hk'
    intro l
    rw [heq]
    exact hk' l

end W1_293941

theorem OMA.solution : type_of% @OMA.S_mo_293941_c2.main := by
  intro d p hp z hz
  exact ⟨fun k => W1_293941.pieceA hp z hz k, fun k k' h h' => W1_293941.pieceB z k k' h h',
    fun h0 hu => W1_293941.pieceC z h0 hu⟩
