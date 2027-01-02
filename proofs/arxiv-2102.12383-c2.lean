import OMAStatements.S_arxiv_2102_12383_c2

open OMA.S_arxiv_2102_12383_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383_c2.main := by
  intro F _ _ _ hchar b c
  classical
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · apply one_ne_zero (α := F)
      simpa only [Nat.cast_one] using
        (CharP.cast_eq_zero_iff F (ringChar F) 1).mpr (by simp [h1])
    · exact hchar h2
  let t : F := b / 2
  let d : F := t ^ 2 - c
  have hb : 2 * t = b := by
    dsimp [t]
    field_simp
  have hd : d = 0 ↔ b ^ 2 - 4 * c = 0 := by
    have h : 4 * d = b ^ 2 - 4 * c := by
      dsimp [d]
      rw [← hb]
      ring
    have h4 : (4 : F) ≠ 0 := by
      convert mul_ne_zero h2 h2 using 1 <;> ring
    rw [← h, mul_eq_zero]
    simp [h4]
  let e : F × F ≃ F × F :=
    { toFun := fun p => (p.1 - p.2 + t, p.1 + p.2 + t)
      invFun := fun p => ((p.1 + p.2) / 2 - t, (p.2 - p.1) / 2)
      left_inv := by
        rintro ⟨x, y⟩
        apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        rintro ⟨u, v⟩
        apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  let P := fun x : F => {y : F // y ^ 2 = x ^ 2 + b * x + c}
  let Q := {p : F × F // p.1 * p.2 = d}
  let E : (Σ x, P x) ≃ Q :=
    ({ toFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
       invFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
       left_inv := by rintro ⟨x, y, h⟩; rfl
       right_inv := by rintro ⟨⟨x, y⟩, h⟩; rfl } :
       (Σ x, P x) ≃ {p : F × F // p.2 ^ 2 = p.1 ^ 2 + b * p.1 + c}).trans
      (Equiv.subtypeEquiv e (by
        rintro ⟨x, y⟩
        change y ^ 2 = x ^ 2 + b * x + c ↔ (x - y + t) * (x + y + t) = d
        dsimp [d]
        constructor <;> intro h
        · linear_combination -h + x * hb
        · linear_combination -h + x * hb))
  have hsum : (∑ x : F, ((Finset.univ.filter
      fun y : F => y ^ 2 = x ^ 2 + b * x + c).card : ℤ)) = (Fintype.card Q : ℤ) := by
    rw [← Fintype.card_congr E, Fintype.card_sigma, Nat.cast_sum]
    congr 1
    funext x
    rw [Fintype.card_subtype]
  let N := {x : F // x ≠ 0}
  have hn : Fintype.card N = Fintype.card F - 1 := by
    change Fintype.card {x : F // x ≠ 0} = _
    rw [Fintype.card_subtype]
    have he : (Finset.univ.filter fun x : F => x ≠ 0) = Finset.univ.erase 0 := by
      ext x
      simp
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  simp only [legendre, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← hd]
  by_cases hz : d = 0
  · let Z : F ⊕ N ≃ Q :=
      { toFun := Sum.elim (fun u => ⟨(u, 0), by simp [hz]⟩)
          (fun v => ⟨(0, v.1), by simp [hz]⟩)
        invFun := fun p =>
          if hv : p.1.2 = 0 then Sum.inl p.1.1 else Sum.inr ⟨p.1.2, hv⟩
        left_inv := by
          rintro (u | v)
          · simp
          · simp [v.2]
        right_inv := by
          rintro ⟨⟨u, v⟩, hp⟩
          change u * v = d at hp
          have hu : u = 0 ∨ v = 0 := mul_eq_zero.mp (hp.trans hz)
          rcases hu with rfl | rfl
          · by_cases hv : v = 0 <;> simp [hv]
          · simp }
    rw [← Fintype.card_congr Z, Fintype.card_sum, hn, Nat.cast_add, Nat.cast_sub hpos]
    simp [hz]
    <;> omega
  · have hu (p : Q) : p.1.1 ≠ 0 := by
      intro h
      exact hz (p.2.symm.trans (by simp [h]))
    let W : N ≃ Q :=
      { toFun := fun u => ⟨(u.1, d / u.1), by
          change u.1 * (d / u.1) = d
          field_simp [u.2]⟩
        invFun := fun p => ⟨p.1.1, hu p⟩
        left_inv := fun _ => rfl
        right_inv := by
          intro p
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · change d / p.1.1 = p.1.2
            rw [div_eq_iff (hu p), mul_comm]
            exact p.2.symm }
    rw [← Fintype.card_congr W, hn, Nat.cast_sub hpos]
    simp [hz]
