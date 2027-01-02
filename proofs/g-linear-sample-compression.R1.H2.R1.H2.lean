import OMAReductions.R_g_linear_sample_compression_R1_H2_R1

-- Step g-linear-sample-compression.R1.H2.R1.H2: hypothesis H2 of reduction g-linear-sample-compression.R1.H2.R1
-- Credit: @fullstackzach

theorem OMA.solution : OMA.R_g_linear_sample_compression_R1_H2_R1.H2 := by
  classical
  intro I K _ L E F hsym hirrefl hG
  generalize hcard : F.card = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hne : F.Nonempty
    · by_cases hdense : ∀ i ∈ F, ∃ t : {m : K // L i m} ↪ I,
          ∀ m, t m ∈ F ∧ E i (t m) ∧ L (t m) m.val
      · exact hG F Finset.Subset.rfl hne hdense
      · push Not at hdense
        obtain ⟨i₀, hi₀, hnot⟩ := hdense
        set F' := F.erase i₀
        have hsub : F' ⊆ F := Finset.erase_subset i₀ F
        have hlt : F'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hi₀
        obtain ⟨c', hc'L, hc'E⟩ :=
          ih F'.card hlt F'
            (fun i hi => hirrefl i (hsub hi))
            (fun G hGF' => hG G (Finset.Subset.trans hGF' hsub))
            rfl
        have hex : ∃ m : K, L i₀ m ∧ ∀ j ∈ F', E i₀ j → c' j ≠ m := by
          by_contra hall
          push Not at hall
          have hchoose : ∀ m : {m : K // L i₀ m}, ∃ j ∈ F', E i₀ j ∧ c' j = m.val :=
            fun m => hall m.val m.property
          let tFun : {m : K // L i₀ m} → I := fun m => Classical.choose (hchoose m)
          have htSpec : ∀ m : {m : K // L i₀ m},
              tFun m ∈ F' ∧ E i₀ (tFun m) ∧ c' (tFun m) = m.val :=
            fun m => Classical.choose_spec (hchoose m)
          have htInj : Function.Injective tFun := by
            intro m₁ m₂ heq
            apply Subtype.ext
            rw [← (htSpec m₁).2.2, ← (htSpec m₂).2.2, heq]
          obtain ⟨m, hm⟩ := hnot ⟨tFun, htInj⟩
          exact hm (hsub (htSpec m).1) (htSpec m).2.1
            ((htSpec m).2.2 ▸ hc'L (tFun m) (htSpec m).1)
        obtain ⟨m, hmL, hmE⟩ := hex
        refine ⟨Function.update c' i₀ m, ?_, ?_⟩
        · intro i hi
          by_cases hEq : i = i₀
          · rw [hEq, Function.update_self]
            exact hmL
          · rw [Function.update_of_ne hEq]
            exact hc'L i (Finset.mem_erase.mpr ⟨hEq, hi⟩)
        · intro i hi j hj hEij
          by_cases hiEq : i = i₀
          · rw [hiEq] at hEij ⊢
            by_cases hjEq : j = i₀
            · rw [hjEq] at hEij
              exact absurd hEij (hirrefl i₀ hi₀)
            · rw [Function.update_self, Function.update_of_ne hjEq]
              exact (hmE j (Finset.mem_erase.mpr ⟨hjEq, hj⟩) hEij).symm
          · by_cases hjEq : j = i₀
            · rw [hjEq] at hEij ⊢
              rw [Function.update_of_ne hiEq, Function.update_self]
              exact hmE i (Finset.mem_erase.mpr ⟨hiEq, hi⟩) (hsym i i₀ hEij)
            · rw [Function.update_of_ne hiEq, Function.update_of_ne hjEq]
              exact hc'E i (Finset.mem_erase.mpr ⟨hiEq, hi⟩)
                j (Finset.mem_erase.mpr ⟨hjEq, hj⟩) hEij
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => Classical.arbitrary K, by simp, by simp⟩
