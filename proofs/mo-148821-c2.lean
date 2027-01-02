import OMAStatements.S_mo_148821_c2

open Finset OMA.S_mo_148821_c2

namespace OMA.S_mo_148821_c2

private theorem count {n : ℕ} (E : Edges n) (w : Fin n → ℕ) :
    (∑ e ∈ E, ∑ v ∈ e, w v) = ∑ v, deg E v * w v := by
  calc
    _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then w v else 0 := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← sum_filter, sum_const, smul_eq_mul]
      rfl

end OMA.S_mo_148821_c2

theorem OMA.solution : type_of% @OMA.S_mo_148821_c2.main := by
  intro n b _ G R O hG hR hO cap
  obtain ⟨sub, matching, disj, maximal⟩ := hR
  let S := univ.biUnion R
  have size : ∀ e ∈ S, e.card = 2 := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hG e (sub i hi)
  have pos : ∀ e ∈ S, ∀ v ∈ e, 1 ≤ deg S v := by
    intro e he v hv
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩
  have cover : ∀ e ∈ O, b ≤ (∑ v ∈ e, deg S v) + (if e ∈ S then b - 2 else 0) := by
    intro e he
    by_cases hs : e ∈ S
    · rw [if_pos hs]
      have h : (∑ v ∈ e, 1) ≤ ∑ v ∈ e, deg S v := sum_le_sum (pos e hs)
      simp [hG e (hO he)] at h
      omega
    rw [if_neg hs, add_zero]
    have hit (i : Fin b) : ∃ f ∈ R i, ∃ v ∈ e, v ∈ f :=
      maximal i e (hO he) (fun j _ hj => hs (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
    choose f hf v hv hvf using hit
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact disjoint_left.mp (disj i j ne) (hf i) (eq.symm ▸ hf j : f i ∈ R j)
    calc
      b = ∑ i : Fin b, ∑ x ∈ e, if x = v i then 1 else 0 := by simp [hv]
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        apply card_le_card_of_injOn f
        · intro i hi
          have hx := (mem_filter.mp hi).2
          exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hf i⟩, hx.symm ▸ hvf i⟩
        · exact inj.injOn
  have mass : (∑ v, deg S v) = S.card * 2 := by
    have h := count S (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [← h]
    simpa using (sum_congr (s₁ := S) rfl size : (∑ e ∈ S, e.card) = ∑ _e ∈ S, 2)
  calc
    b * O.card = ∑ _e ∈ O, b := by simp [mul_comm]
    _ ≤ _ := sum_le_sum cover
    _ = (∑ v, deg O v * deg S v) + (O.filter fun e => e ∈ S).card * (b - 2) := by
      rw [sum_add_distrib, count, ← sum_filter, sum_const, smul_eq_mul]
    _ ≤ (∑ v, b * deg S v) + S.card * (b - 2) := by
      exact Nat.add_le_add (sum_le_sum fun v _ => Nat.mul_le_mul_right _ (cap v))
        (Nat.mul_le_mul_right _ (card_le_card fun e he => (mem_filter.mp he).2))
    _ = _ := by rw [← mul_sum, mass]; ring
