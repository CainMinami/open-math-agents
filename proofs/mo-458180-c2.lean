import OMAStatements.S_mo_458180_c2
import Mathlib

open Filter Topology OMA.S_mo_458180_c2

theorem OMA.solution : type_of% @OMA.S_mo_458180_c2.main := by
  refine ⟨?_, ?_⟩
  · intro ι _ f b hf hb hfb
    have bdd : ∀ k, BddAbove (Set.range fun i => f i k) := fun k =>
      ⟨b k, by rintro _ ⟨i, rfl⟩; exact hfb i k⟩
    obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
    refine ⟨fun k => ⨆ i, f i k, ?_, ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hf i0) hb
        (fun k => le_ciSup (bdd k) i0) (fun k => ciSup_le fun i => hfb i k)
    · intro i k
      exact le_ciSup (bdd k) i
    · intro t _ ht k
      exact ciSup_le fun i => ht i k
  · refine ⟨fun n k => if k ≤ n ∧ Even k then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro n
      show Tendsto _ atTop (𝓝 0)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with k hk
      rw [if_neg (by omega)]
    · intro n m hnm k
      show (if k ≤ n ∧ Even k then (1 : ℝ) else 0) ≤ if k ≤ m ∧ Even k then 1 else 0
      by_cases h1 : k ≤ n ∧ Even k
      · rw [if_pos h1, if_pos ⟨by omega, h1.2⟩]
      · rw [if_neg h1]; split_ifs <;> norm_num
    · intro n k
      dsimp only
      split_ifs <;> norm_num
    · rintro ⟨s, ⟨L, hL⟩, hup, hleast⟩
      have hodd : ∀ j, s (2 * j + 1) = 0 := by
        intro j
        have h0 : 0 ≤ s (2 * j + 1) := by
          have := hup 0 (2 * j + 1)
          simpa using this
        have ht : Function.update s (2 * j + 1) 0 ∈ Conv := by
          refine ⟨L, hL.congr' ?_⟩
          filter_upwards [eventually_gt_atTop (2 * j + 1)] with k hk
          rw [Function.update_of_ne (by omega)]
        have hle := hleast _ ht (by
          intro n k
          by_cases hk : k = 2 * j + 1
          · subst hk
            dsimp only
            rw [Function.update_self, if_neg]
            rintro ⟨_, he⟩
            exact (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩) he
          · rw [Function.update_of_ne hk]
            exact hup n k)
        have := hle (2 * j + 1)
        rw [Function.update_self] at this
        linarith
      have heven : ∀ j, 1 ≤ s (2 * j) := by
        intro j
        have := hup (2 * j) (2 * j)
        simpa using this
      have t1 : Tendsto (fun j => s (2 * j + 1)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_mono (fun j => show j ≤ 2 * j + 1 by omega) tendsto_id)
      have t2 : Tendsto (fun j => s (2 * j)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_mono (fun j => show j ≤ 2 * j by omega) tendsto_id)
      simp only [hodd] at t1
      have hL0 : L = 0 := tendsto_nhds_unique t1 tendsto_const_nhds
      have hL1 : 1 ≤ L := ge_of_tendsto' t2 heven
      linarith
