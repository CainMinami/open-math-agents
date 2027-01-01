import OMAReductions.R_oeis_a067677_R1

open OMA.S_oeis_a067677

theorem OMA.solution : OMA.R_oeis_a067677_R1.H2 := by
  intro m hm
  classical
  let p : ℕ → Prop := fun n => 4 ≤ n ∧ ¬ n.Prime
  have hp_inf : (Set.ofPred p).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => 2 * (n + 2))
      (fun a b h => by
        have h' : a + 2 = b + 2 := Nat.mul_left_cancel (by decide : 0 < 2) h
        omega)
      (fun n => by
        show p (2 * (n + 2))
        refine ⟨by omega, ?_⟩
        intro hp
        have h2 : 2 * (n + 2) = 2 := hp.even_iff.mp (even_two_mul _)
        omega)
  have hmem : p (Nat.nth p (m - 1)) := Nat.nth_mem_of_infinite hp_inf (m - 1)
  have hid : nthComposite m = Nat.nth p (m - 1) := rfl
  rw [hid]
  refine ⟨hmem.1, hmem.2, ?_⟩
  have : DecidablePred p := fun n => inferInstance
  have hcount : m ≤ Nat.count p (2 * m + 3) := by
    rw [Nat.count_eq_card_filter_range p (2 * m + 3)]
    let s : Finset ℕ := (Finset.range m).image fun i => 2 * (i + 2)
    have hs : s ⊆ (Finset.range (2 * m + 3)).filter p := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i < m := Finset.mem_range.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      refine ⟨by omega, ?_⟩
      intro hp
      have h2 : 2 * (i + 2) = 2 := hp.even_iff.mp (even_two_mul _)
      omega
    have hinj : Function.Injective (fun i : ℕ => 2 * (i + 2)) := by
      intro a b h
      have h' : a + 2 = b + 2 := Nat.mul_left_cancel (by decide : 0 < 2) h
      omega
    have hcard : s.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hle : s.card ≤ ((Finset.range (2 * m + 3)).filter p).card :=
      Finset.card_le_card hs
    rwa [hcard] at hle
  have hlt : m - 1 < Nat.count p (2 * m + 3) := by omega
  have hnth : Nat.nth p (m - 1) < 2 * m + 3 :=
    (Nat.lt_nth_iff_count_lt hp_inf).mp hlt
  omega
