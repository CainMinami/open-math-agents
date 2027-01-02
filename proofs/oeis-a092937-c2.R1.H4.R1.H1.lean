import OMAReductions.R_oeis_a092937_c2_R1_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a092937_c2_R1_H4_R1.H1 := by
  intro X d P hX sep w
  constructor
  · calc
      w ≤ ∑ _p ∈ P, d/2 :=
        Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp
  · by_cases h : P.Nonempty
    · let m := P.max' h
      have hm : m ∈ P := Finset.max'_mem P h
      let f := fun p => min (d/2) ((X+1-p)/2)
      have full : ∑ p ∈ P.erase m, f p = (P.erase m).card * (d/2) := by
        calc
          _ = ∑ _p ∈ P.erase m, d/2 := by
            apply Finset.sum_congr rfl
            intro p hp
            obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
            have hlt : p < m := lt_of_le_of_ne (Finset.le_max' P p hp) hne
            have hpq := sep p hp m hm hlt
            have hmX := hX m hm
            exact min_eq_left (by omega)
          _ = _ := by simp
      have hw : (P.erase m).card * (d/2) ≤ w := by
        rw [← full]
        exact Finset.sum_le_sum_of_subset (Finset.erase_subset m P)
      calc
        P.card * (d/2) = ((P.erase m).card + 1) * (d/2) := by
          rw [Finset.card_erase_add_one hm]
        _ ≤ w + d/2 := by rw [Nat.add_mul, one_mul]; omega
    · have he : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]
