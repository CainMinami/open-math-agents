import OMAStatements.S_oeis_a357061_c2

open OMA.S_oeis_a357061_c2

private theorem total (n : ℕ) :
    4 * (n + 1) + 4 * ∑ i ∈ indices n, ((crossings n i).card + 1) =
      8 * n ^ 2 + 4 := by
  have hc : (indices n).card = n := by simp [indices, Nat.card_Icc]
  have he : ∀ i ∈ indices n, (crossings n i).card + 1 = (n-1)*2+1 := by
    intro i hi
    simp [crossings, Finset.card_erase_of_mem hi, hc]
  rw [Finset.sum_congr rfl he, Finset.sum_const, hc, smul_eq_mul]
  cases n with
  | zero => rfl
  | succ n => rw [Nat.succ_sub_one]; ring

private theorem collision (n : ℕ) (ho : Odd n) (hn : 5 ≤ n) : ¬ simple n := by
  obtain ⟨k, rfl⟩ := ho
  intro h
  have hi : 1 ∈ indices (2*k+1) := by simp [indices]
  have hj : (k,true) ∈ crossings (2*k+1) 1 := by
    simp [crossings, indices] <;> omega
  have hl : (k+1,false) ∈ crossings (2*k+1) 1 := by
    simp [crossings, indices] <;> omega
  have hk : 1 < k+1 := by omega
  have eq : cut (2*k+1) 1 (k,true) = cut (2*k+1) 1 (k+1,false) := by
    simp [cut, hk]
    have hp : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    apply (div_eq_div_iff (by positivity) (by ring_nf; positivity)).mpr
    ring
  have := h 1 hi hj hl eq
  simp at this

theorem OMA.solution : type_of% @OMA.S_oeis_a357061_c2.main := by
  intro n
  constructor
  · intro hs
    rw [a, ← total n]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [Finset.card_image_of_injOn (hs i hi)]
  · intro ho hn
    have h := collision n ho hn
    refine ⟨h, ?_⟩
    rw [a, ← total n]
    apply Nat.add_lt_add_left
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    apply Finset.sum_lt_sum
    · exact fun i _ => Nat.add_le_add_right Finset.card_image_le 1
    · unfold simple at h
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      refine ⟨i, hi, Nat.add_lt_add_right ?_ 1⟩
      exact lt_of_le_of_ne Finset.card_image_le (fun e => hne (Finset.card_image_iff.mp e))
