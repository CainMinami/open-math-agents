import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R1.H2 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨hp.ne'⟩
  refine (Finset.card_image_of_injOn (f := fun x : ZMod p => x.val + 1) fun x _ y _ h =>
    ZMod.val_injective p (Nat.succ_injective h)).symm.trans_le (le_csSup ⟨p, ?_⟩
      ⟨_, fun y hy => ?_, fun t ht ⟨a, d, hc, he⟩ => ?_, rfl⟩)
  · rintro _ ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    have := ZMod.val_lt x
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · have hm : ∀ n : ℕ, n < k → ∃ e ∈ E, e.val + 1 = a + n * d := fun n hn =>
      Finset.mem_image.1 (ht (he ▸ ⟨n, by exact_mod_cast hn, rfl⟩))
    by_cases hd : d = 0
    · subst hd
      rw [← hc]
      exact (Set.encard_le_encard (he ▸ by
        rintro _ ⟨n, -, rfl⟩
        simp)).trans_eq (Set.encard_singleton a)
    · obtain ⟨e0, -, h0⟩ := hm 0 (by omega)
      obtain ⟨e1, -, h1⟩ := hm 1 (by omega)
      have := ZMod.val_lt e0
      have := ZMod.val_lt e1
      refine (hE ⟨(a - 1 : ℕ), d, fun h => ?_, fun i hi => ?_⟩).elim
      · have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d p).1 h)
        omega
      · obtain ⟨e, he', h⟩ := hm i hi
        rwa [show ((a - 1 : ℕ) : ZMod p) + i * d = e by
          rw [← Nat.cast_mul, ← Nat.cast_add, show a - 1 + i * d = e.val by omega,
            ZMod.natCast_zmod_val]]
