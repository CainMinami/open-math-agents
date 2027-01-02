import OMAReductions.R_oeis_a092937_c2_R1
import Mathlib

namespace OMA.R_oeis_a092937_c2_R1_H4_R1

open Filter

/-- In a separated family of intervals only the rightmost can be clipped. -/
def H1 : Prop := ∀ (X d : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p ≤ X) → (∀ p ∈ P, ∀ q ∈ P, p < q → p+d ≤ q) →
    let w := ∑ p ∈ P, min (d/2) ((X+1-p)/2)
    w ≤ P.card * (d/2) ∧ P.card * (d/2) ≤ w + d/2

/-- Count each gap at its full width. For any bin that could lead after
clipping, require a margin over smaller bins at the next decade
that covers the possible loss of the final interval. -/
def H2 : Prop :=
  let A := fun n d : ℕ =>
    let P := (Finset.Icc 3 (10^n)).filter fun p : ℕ =>
      p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Finset.Ioo p (p+d), ¬ q.Prime
    P.card * (d/2)
  ∀ᶠ n in atTop, ∀ j : ℕ, (∀ k, A n k ≤ A n j + k/2) →
    ∀ i < j, A (n+1) i + j/2 < A (n+1) j

theorem main : H1 → H2 → OMA.R_oeis_a092937_c2_R1.H4 := by
  intro clip progress
  let P := fun n d : ℕ =>
    (Finset.Icc 3 (10^n)).filter fun p : ℕ =>
      p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Finset.Ioo p (p+d), ¬ q.Prime
  let W := fun n d : ℕ =>
    ∑ p ∈ P n d, min (d/2) ((10^n+1-p)/2)
  let A := fun n d : ℕ => (P n d).card * (d/2)
  have estimate (n d : ℕ) : W n d ≤ A n d ∧ A n d ≤ W n d + d/2 := by
    apply clip (10^n) d (P n d)
    · intro p hp
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp q hq hpq
      have gap := (Finset.mem_filter.mp hp).2.2.2
      have prime := (Finset.mem_filter.mp hq).2.1
      exact le_of_not_gt fun h => gap q (Finset.mem_Ioo.mpr ⟨hpq, h⟩) prime
  change ∀ᶠ n in atTop, ∀ b : ℕ,
    (∀ i ≤ b, ∃ j > b, W n i < W n j) →
    (∀ i ≤ b, ∃ j > b, W (n+1) i < W (n+1) j)
  filter_upwards [progress] with n step
  have bd : BddAbove (Set.range (W n)) := by
    let I := Finset.Icc 3 (10^n)
    refine ⟨I.card * (10^n+1), ?_⟩
    rintro _ ⟨d, rfl⟩
    calc
      W n d ≤ ∑ _p ∈ P n d, (10^n+1) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (min_le_right _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      _ = (P n d).card * (10^n+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  obtain ⟨j, hj⟩ := Nat.sSup_mem (Set.range_nonempty (W n)) bd
  have top (i : ℕ) : W n i ≤ W n j := by
    rw [hj]
    exact le_csSup bd (Set.mem_range_self i)
  have near (k : ℕ) : A n k ≤ A n j + k/2 := by
    exact (estimate n k).2.trans (Nat.add_le_add_right
      ((top k).trans (estimate n j).1) _)
  intro b hb i hi
  have hbj : b < j := by
    by_contra! h
    obtain ⟨k, _, hlt⟩ := hb j h
    exact (top k).not_gt hlt
  refine ⟨j, hbj, ?_⟩
  have hstep : A (n+1) i + j/2 < A (n+1) j := step j near i (by omega)
  exact (estimate (n+1) i).1.trans_lt
    (Nat.lt_of_add_lt_add_right (hstep.trans_le (estimate (n+1) j).2))

end OMA.R_oeis_a092937_c2_R1_H4_R1
