import OMAReductions.R_oeis_a294647_R1_H2_R1

/-!
# Differential Kolakoski parity from runs of two and three letters

At the start of a zero run of D, the corresponding letter starts a
constant run in a. A zero run of length one gives a double, and one of
length two gives a triple. Count a run at its first letter, even if the
test looks beyond the prefix. The first letter has no preceding edge.

The parity sum in the parent is exactly the combined signed count of
these two kinds of runs at the prefix s(2m). Separate cancellation for
doubles and triples is sufficient. Neither balance is assumed necessary.

Source: Michel Lagneau, OEIS A294647. The parity identity used below is
kolTransfer from the parent reduction in PR #150660.
-/

-- Credit: @winsid96

namespace OMA.R_oeis_a294647_R1_H2_R1_H1_R1

open OMA.S_oeis_a294647
open Finset

/-- Runs of exactly two ones and exactly two twos have sublinear discrepancy. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsDiffKolakoski a →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((k : ℤ) + 1) *
      |∑ i ∈ range n,
        if (i = 0 ∨ D a i = 1) ∧ D a (i+1) = 0 ∧ D a (i+2) = 1
        then (if a (i+1) = 1 then (1 : ℤ) else -1) else 0| < (n : ℤ)

/-- Runs of exactly three ones and exactly three twos have sublinear discrepancy. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsDiffKolakoski a →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((k : ℤ) + 1) *
      |∑ i ∈ range n,
        if (i = 0 ∨ D a i = 1) ∧ D a (i+1) = 0 ∧ D a (i+2) = 0
        then (if a (i+1) = 1 then (1 : ℤ) else -1) else 0| < (n : ℤ)

/-- Exactly one signed contribution per consecutive pair of difference runs.
The second conclusion records the last edge for the next induction step. -/
lemma signedStarts (a : ℕ → ℕ) (ha : IsDiffKolakoski a) (m : ℕ) :
    let b := fun i => if a (i+1) = 1 then (1 : ℤ) else -1
    let P := fun i => if (i = 0 ∨ D a i = 1) ∧ D a (i+1) = 0 ∧ D a (i+2) = 1
      then b i else 0
    let Q := fun i => if (i = 0 ∨ D a i = 1) ∧ D a (i+1) = 0 ∧ D a (i+2) = 0
      then b i else 0
    let u := s a (2*m)
    (∑ i ∈ range u, (P i + Q i)) =
      (∑ j ∈ range m, (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2))) ∧
      (u = 0 ∨ D a u = 1) := by
  intro b P Q
  let S := fun n => ∑ i ∈ range n, (P i + Q i)
  have add (i : ℕ) : S (i+1) = S i + (P i + Q i) :=
    sum_range_succ (fun j => P j + Q j) i
  have skip (i : ℕ) (h : D a (i+1) = 1) : S (i+1) = S i := by
    rw [add]
    simp [P, Q, h]
  induction m with
  | zero => simp [s]
  | succ m ih =>
    let u := s a (2*m)
    let w := s a (2*m+1)
    let v := s a (2*(m+1))
    have hw : w = u + a (2*m+1) :=
      sum_Icc_succ_top (a := 1) (b := 2*m) (by omega) a
    have hv : v = w + a (2*m+2) := by
      unfold v w
      rw [show 2*(m+1) = 2*m+1+1 by omega]
      exact sum_Icc_succ_top (by omega) a
    have zeroEdge (j : ℕ) (hj : j < a (2*m+1)) : D a (u+j+1) = 0 :=
      (ha.2.2 (2*m) j hj).trans (by omega)
    have oneEdge (j : ℕ) (hj : j < a (2*m+2)) : D a (w+j+1) = 1 :=
      (ha.2.2 (2*m+1) j hj).trans (by omega)
    have h₁ := ha.2.1 (2*m+1) (by omega)
    have h₂ := ha.2.1 (2*m+2) (by omega)
    have hu : D a (u+1) = 0 := zeroEdge 0 (by omega)
    have ht : D a (w+1) = 1 := oneEdge 0 (by omega)
    have prev : u = 0 ∨ D a u = 1 := ih.2
    -- A second zero edge extends the same run, so it contributes nothing.
    have first : S w = S u + b u := by
      rcases h₁ with h | h
      · have hn : D a (u+2) = 1 := by rwa [show u+2 = w+1 by omega]
        rw [hw, h, add]
        simp [P, Q, prev, hu, hn]
      · have hn : D a (u+2) = 0 := zeroEdge 1 (by omega)
        have hz : P (u+1) + Q (u+1) = 0 := by simp [P, Q, hu]
        rw [hw, h, show u+2 = u+1+1 by omega, add (u+1), hz, add_zero, add]
        simp [P, Q, prev, hu, hn]
    have last : S v = S w ∧ D a v = 1 := by
      rcases h₂ with h | h
      · rw [hv, h]
        exact ⟨skip w ht, ht⟩
      · have hn : D a (w+1+1) = 1 := oneEdge 1 (by omega)
        rw [hv, h, show w+2 = w+1+1 by omega, skip (w+1) hn, skip w ht]
        exact ⟨rfl, hn⟩
    have sign : b u = (-1 : ℤ) ^ (∑ r ∈ range m, a (2*r+2)) :=
      (OMA.R_oeis_a294647_R1_H2_R1.kolTransfer a ha m).1
    refine ⟨?_, Or.inr last.2⟩
    change S v = _
    rw [last.1, first, sign, sum_range_succ]
    exact congrArg (fun z : ℤ => z + (-1 : ℤ) ^ (∑ r ∈ range m, a (2*r+2))) ih.1

lemma combine (k u m : ℕ) (x y : ℤ) (hu : u ≤ 4*m)
    (hx : (((8*k+7 : ℕ) : ℤ) + 1) * |x| < (u : ℤ))
    (hy : (((8*k+7 : ℕ) : ℤ) + 1) * |y| < (u : ℤ)) :
    ((k : ℤ) + 1) * |x + y| < (m : ℤ) := by
  have hb := mul_le_mul_of_nonneg_left (abs_add_le x y) (show (0 : ℤ) ≤ k + 1 by omega)
  have hu' : (u : ℤ) ≤ 4 * (m : ℤ) := by omega
  push_cast at hx hy
  linarith only [hb, hu', hx, hy]

theorem main : H1 → H2 → OMA.R_oeis_a294647_R1_H2_R1.H1 := by
  intro h₁ h₂ a ha k
  obtain ⟨N, hN⟩ := h₁ a ha (8*k+7)
  obtain ⟨M, hM⟩ := h₂ a ha (8*k+7)
  refine ⟨N + M, ?_⟩
  intro m hm
  have size := OMA.R_oeis_a294647_R1_H2_R1.kolSize a ha (2*m)
  have id := (signedStarts a ha m).1
  rw [sum_add_distrib] at id
  rw [← id]
  exact combine k (s a (2*m)) m _ _ (by omega) (hN _ (by omega)) (hM _ (by omega))

end OMA.R_oeis_a294647_R1_H2_R1_H1_R1
