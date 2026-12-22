import OMAReductions.R_oeis_a285087_R1

open OMA.S_oeis_a285087

private lemma part0_eq : partNum 0 = 1 := by decide

private def q3 : Nat.Partition 3 := ⟨{3}, by simp, by simp⟩
private def q21 : Nat.Partition 3 := ⟨{2, 1}, by simp, by simp⟩
private def q111 : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, by simp⟩

private lemma q_distinct : q3 ≠ q21 ∧ q3 ≠ q111 ∧ q21 ≠ q111 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hm : (3 : ℕ) ∈ q3.parts := by simp [q3]
    rw [h] at hm; simp [q21] at hm
  · intro h; have hm : (3 : ℕ) ∈ q3.parts := by simp [q3]
    rw [h] at hm; simp [q111] at hm
  · intro h; have hm : (2 : ℕ) ∈ q21.parts := by simp [q21]
    rw [h] at hm; simp [q111] at hm

private lemma part3_cases (p : Nat.Partition 3) : p = q3 ∨ p = q21 ∨ p = q111 := by
  have hne : p.parts ≠ 0 := fun h0 => by have hs := p.parts_sum; rw [h0] at hs; simp at hs
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hapos : 0 < a := p.parts_pos ha
  set s := p.parts.erase a
  have hc1 : a ::ₘ s = p.parts := Multiset.cons_erase ha
  have hs1 : a + s.sum = 3 := by have hs := p.parts_sum; rw [← hc1, Multiset.sum_cons] at hs; exact hs
  have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
  have hac : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases hac with rfl | rfl | rfl
  · have hne2 : s ≠ 0 := fun h0 => by rw [h0] at hs1; simp at hs1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne2
    have hbpos : 0 < b := hs_pos b hb
    set t := s.erase b
    have hc2 : b ::ₘ t = s := Multiset.cons_erase hb
    have hs2 : b + t.sum = 2 := by
      have : s.sum = 2 := by omega
      rw [← hc2, Multiset.sum_cons] at this; exact this
    have ht_pos : ∀ x ∈ t, 0 < x := fun x hx => hs_pos x (Multiset.mem_of_mem_erase hx)
    have hbc : b = 1 ∨ b = 2 := by omega
    rcases hbc with rfl | rfl
    · have hne3 : t ≠ 0 := fun h0 => by rw [h0] at hs2; simp at hs2
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne3
      have hcpos : 0 < c := ht_pos c hc
      set u := t.erase c
      have hc3 : c ::ₘ u = t := Multiset.cons_erase hc
      have hs3 : c + u.sum = 1 := by
        have : t.sum = 1 := by omega
        rw [← hc3, Multiset.sum_cons] at this; exact this
      have hc_eq1 : c = 1 := by omega
      subst hc_eq1
      have hu0 : u = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by
        have := ht_pos x (Multiset.mem_of_mem_erase hx)
        have := Multiset.le_sum_of_mem hx; omega)
      right; right; ext1; rw [← hc1, ← hc2, ← hc3, hu0]; rfl
    · have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by
        have := ht_pos x hx; have := Multiset.le_sum_of_mem hx; omega)
      right; left; ext1
      rw [← hc1, ← hc2, ht0]
      change ({1, 2} : Multiset ℕ) = {2, 1}
      exact Multiset.pair_comm 1 2
  · have hne2 : s ≠ 0 := fun h0 => by rw [h0] at hs1; simp at hs1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne2
    have hbpos : 0 < b := hs_pos b hb
    set t := s.erase b
    have hc2 : b ::ₘ t = s := Multiset.cons_erase hb
    have hs2 : b + t.sum = 1 := by
      have : s.sum = 1 := by omega
      rw [← hc2, Multiset.sum_cons] at this; exact this
    have hb1 : b = 1 := by omega
    subst hb1
    have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by
      have := hs_pos x (Multiset.mem_of_mem_erase hx)
      have := Multiset.le_sum_of_mem hx; omega)
    right; left; ext1; rw [← hc1, ← hc2, ht0]; rfl
  · have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by
      have := hs_pos x hx; have := Multiset.le_sum_of_mem hx; omega)
    left; ext1; rw [← hc1, hs0]; rfl

private lemma part3_eq : partNum 3 = 3 := by
  obtain ⟨d1, d2, d3⟩ := q_distinct
  unfold partNum
  rw [← Finset.card_univ]
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) = {q3, q21, q111} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact part3_cases p
  rw [huniv, Finset.card_insert_of_notMem, Finset.card_pair d3]
  simp [d1, d2]

theorem OMA.solution : OMA.R_oeis_a285087_R1.H1 := by
  refine ⟨fun n hn1 hp => ?_, ?_, fun hunb => ?_⟩
  · by_contra hlt
    have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    change (partNum 0).Prime at hp
    rw [part0_eq] at hp
    norm_num at hp
  · change (partNum 3).Prime
    rw [part3_eq]; norm_num
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨n, hgt, hp⟩ := hunb (max N 2) (le_max_right N 2)
    exact ⟨n, ⟨by omega, hp⟩, by omega⟩
