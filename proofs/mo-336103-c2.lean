import OMAStatements.S_mo_336103_c2

open Pointwise Equiv Equiv.Perm

theorem OMA.solution : type_of% @OMA.S_mo_336103_c2.main := by
  intro n
  have order : Fintype.card (Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  constructor
  · intro X hX _
    have full (g : Perm (Fin n)) : g ∈ X * X := by
      by_contra h
      have bound : X.card ≤ Xᶜ.card := by
        refine Finset.card_le_card_of_injOn (fun a => a⁻¹ * g) ?_ ?_
        · intro a ha
          apply Finset.mem_compl.mpr
          intro hb
          exact h (Finset.mem_mul.mpr ⟨a, ha, a⁻¹ * g, hb, by simp⟩)
        · intro a _ b _ e
          exact inv_injective (mul_right_cancel e)
      rw [Finset.card_compl, order] at bound
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    apply Finset.eq_univ_of_forall
    intro g
    exact Finset.mem_mul.mpr ⟨g * a⁻¹, full _, a, ha, by simp⟩
  · intro t ht
    by_cases hn : 2 ≤ n
    · let X : Finset (Perm (Fin n)) := ofSign (-1)
      let Y : Finset (Perm (Fin n)) := ofSign 1
      let s : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hs : sign s = -1 := sign_swap (by simp)
      have bound : Y.card ≤ X.card := by
        refine Finset.card_le_card_of_injOn (fun a => s * a) ?_ ?_
        · intro a ha
          exact mem_ofSign.mpr (by rw [map_mul, hs, mem_ofSign.mp ha, mul_one])
        · intro a _ b _ e
          exact mul_left_cancel e
      have total : Y.card + X.card = n.factorial := by
        simpa only [Finset.card_disjUnion, Finset.card_univ, order, X, Y] using
          congrArg Finset.card (ofSign_disjUnion (α := Fin n))
      have gen : Subgroup.closure (X : Set (Perm (Fin n))) = ⊤ := by
        apply top_unique
        rw [← closure_isSwap]
        exact Subgroup.closure_mono fun a ha => mem_ofSign.mpr (IsSwap.sign_eq ha)
      by_contra! h
      have bad : (1 : Perm (Fin n)) ∈ X * X * X := by
        rw [ht X (by omega) gen]
        exact Finset.mem_univ _
      obtain ⟨d, hd, c, hc, e⟩ := Finset.mem_mul.mp bad
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hd
      have contra := congrArg sign e
      rw [map_mul, map_mul, map_one, mem_ofSign.mp ha, mem_ofSign.mp hb,
        mem_ofSign.mp hc] at contra
      revert contra
      decide
    · interval_cases n <;> simp [Nat.factorial]
