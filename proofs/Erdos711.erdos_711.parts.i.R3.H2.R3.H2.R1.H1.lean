import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R3_H2_R1

-- Step Erdos711.erdos_711.parts.i.R3.H2.R3.H2.R1.H1
-- Split by @vcheckk. Proof written by Claude Code (Claude Opus) agents.
-- Hall's marriage theorem on the index set Fin n. A family of indices containing a
-- small divisor d ≤ t already sees the n multiples d * (m / d + 1 + j), j < n, inside
-- (m, m + n t]; a family of large divisors only is covered by the hypothesis.

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3_H2_R1.H1 := by
  classical
  intro n m t _hn _ht hall
  let T : Fin n → Finset ℕ := fun i =>
    (Finset.Ioc m (m + n * t)).filter (fun x => (i.val + 1) ∣ x)
  have key : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion T).card := by
    intro s
    by_cases hsmall : ∃ i ∈ s, i.val + 1 ≤ t
    · obtain ⟨i, hi, hit⟩ := hsmall
      have hdpos : 0 < i.val + 1 := Nat.succ_pos _
      have hsub : (Finset.range n).image (fun j => (i.val + 1) * (m / (i.val + 1) + 1 + j))
          ⊆ s.biUnion T := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [Finset.mem_biUnion]
        refine ⟨i, hi, ?_⟩
        simp only [T, Finset.mem_filter, Finset.mem_Ioc]
        have e1 := Nat.div_add_mod m (i.val + 1)
        have e2 := Nat.mod_lt m hdpos
        have e3 : (i.val + 1) * (m / (i.val + 1) + 1 + j)
            = (i.val + 1) * (m / (i.val + 1)) + (i.val + 1) * (j + 1) := by ring
        have e4 : (i.val + 1) * (j + 1) ≤ (i.val + 1) * n := Nat.mul_le_mul le_rfl hj
        have e5 : (i.val + 1) * n ≤ n * t := by
          rw [Nat.mul_comm n t]; exact Nat.mul_le_mul hit le_rfl
        refine ⟨⟨?_, ?_⟩, Dvd.intro _ rfl⟩
        · rw [e3]
          have : i.val + 1 ≤ (i.val + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        · rw [e3]; omega
      have hinj : Set.InjOn (fun j => (i.val + 1) * (m / (i.val + 1) + 1 + j))
          (Finset.range n : Set ℕ) := by
        intro a _ b _ hab
        have := Nat.eq_of_mul_eq_mul_left hdpos hab
        omega
      calc s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
        _ = ((Finset.range n).image
              (fun j => (i.val + 1) * (m / (i.val + 1) + 1 + j))).card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        _ ≤ (s.biUnion T).card := Finset.card_le_card hsub
    · push_neg at hsmall
      let D := s.image (fun i : Fin n => i.val + 1)
      have hD : D ⊆ (Finset.Icc 1 n).filter (fun d => t < d) := by
        intro d hd
        simp only [D, Finset.mem_image] at hd
        obtain ⟨i, hi, rfl⟩ := hd
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have := i.isLt
        exact ⟨⟨by omega, by omega⟩, hsmall i hi⟩
      have hcardD : D.card = s.card := by
        apply Finset.card_image_of_injective
        intro a b hab
        exact Fin.ext (by simpa using hab)
      calc s.card = D.card := hcardD.symm
        _ ≤ _ := hall D hD
        _ ≤ (s.biUnion T).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, D, Finset.mem_image] at hx
          obtain ⟨hx, d, ⟨i, hi, rfl⟩, hdx⟩ := hx
          rw [Finset.mem_biUnion]
          exact ⟨i, hi, by simp only [T, Finset.mem_filter]; exact ⟨hx, hdx⟩⟩
  obtain ⟨f, hf, hfT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 key
  refine ⟨f, hf, fun i => ?_⟩
  have h := hfT i
  simp only [T, Finset.mem_filter, Finset.mem_Ioc] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, by omega, h3⟩
