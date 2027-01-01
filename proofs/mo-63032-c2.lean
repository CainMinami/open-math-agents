import OMAStatements.S_mo_63032_c2

theorem OMA.solution : type_of% @OMA.S_mo_63032_c2.main := by
  intro n m
  let S := (Finset.Icc m (Nat.sqrt (n / 2))).filter
    (fun x => (Nat.sqrt (n - x ^ 2)) ^ 2 = n - x ^ 2)
  have root (x y : ℕ) (h : x ^ 2 + y ^ 2 = n) :
      Nat.sqrt (n - x ^ 2) = y := by
    rw [← h, Nat.add_sub_cancel_left, pow_two y, Nat.sqrt_eq]
  let e : {p : ℕ × ℕ // m ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = n} ≃ ↥S :=
    { toFun := fun p => ⟨p.val.1, by
        rcases p with ⟨⟨x,y⟩, hm, hxy, he⟩
        change x ∈ S
        change x ≤ y at hxy
        change x ^ 2 + y ^ 2 = n at he
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hm, ?_⟩, ?_⟩
        · apply Nat.le_sqrt.mpr
          have := Nat.mul_self_le_mul_self hxy
          simp only [pow_two] at he
          omega
        · rw [root x y he]
          omega⟩
      invFun := fun a => ⟨(a.val, Nat.sqrt (n - a.val ^ 2)), by
        rcases a with ⟨x,h⟩
        obtain ⟨hx, hs⟩ := Finset.mem_filter.mp h
        obtain ⟨hm, hu⟩ := Finset.mem_Icc.mp hx
        have hb := Nat.le_sqrt.mp hu
        rw [← pow_two] at hb
        change m ≤ x ∧ x ≤ Nat.sqrt (n - x ^ 2) ∧ x ^ 2 + (Nat.sqrt (n - x ^ 2)) ^ 2 = n
        refine ⟨hm, Nat.le_sqrt.mpr ?_, ?_⟩
        · rw [← pow_two]
          omega
        · rw [hs]
          omega⟩
      left_inv := by
        rintro ⟨⟨x,y⟩, _, _, he⟩
        apply Subtype.ext
        exact Prod.ext rfl (root x y he)
      right_inv := by rintro ⟨x,h⟩; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [S]
