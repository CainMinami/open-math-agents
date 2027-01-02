import OMAReductions.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1

-- Step OeisA219791.conjecture_2.R1.H2.R1.H1.R1.H3
-- Credit: @CosmicCrusader23
-- Interchange order of summation over divisors of gcd(f j, (nthRoot r (f j))!).

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1.H3 := by
  intro s f w r hf
  have hdiv : ∀ j ∈ s,
      (Nat.gcd (f j) (Nat.nthRoot r (f j)).factorial).divisors =
        (Icc 1 (s.sup f)).filter (fun d => d ∣ f j ∧ d ∣ (Nat.nthRoot r (f j)).factorial) := by
    intro j hj
    have hj1 : 1 < f j := hf j hj
    have hgcd_pos : 0 < Nat.gcd (f j) (Nat.nthRoot r (f j)).factorial :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    ext d
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd1 (by omega)
      have hd_le : d ≤ f j := Nat.le_of_dvd (by omega) hd1
      exact ⟨⟨hd_pos, le_trans hd_le (Finset.le_sup hj)⟩, hd1, hd2⟩
    · rintro ⟨_, hd1, hd2⟩
      exact ⟨⟨hd1, hd2⟩, hgcd_pos.ne'⟩
  calc
    (∑ j ∈ s, w j * ∑ d ∈ (Nat.gcd (f j) (Nat.nthRoot r (f j)).factorial).divisors, moebius d)
        = ∑ j ∈ s, ∑ d ∈ Icc 1 (s.sup f),
            if d ∣ f j ∧ d ∣ (Nat.nthRoot r (f j)).factorial then moebius d * w j else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum, hdiv j hj, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    _ = ∑ d ∈ Icc 1 (s.sup f), ∑ j ∈ s,
            if d ∣ f j ∧ d ∣ (Nat.nthRoot r (f j)).factorial then moebius d * w j else 0 :=
      Finset.sum_comm
    _ = ∑ d ∈ Icc 1 (s.sup f), moebius d *
          ∑ j ∈ s.filter (fun j => d ∣ f j ∧ d ∣ (Nat.nthRoot r (f j)).factorial), w j := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
