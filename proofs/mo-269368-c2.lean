import OMAStatements.S_mo_269368_c2

open Polynomial Finset OMA.S_mo_269368_c2

theorem OMA.solution : type_of% @OMA.S_mo_269368_c2.main := by
  intro p hp _ a g hg
  have hp2 := hp.out.two_le
  have gn := hg.ne_zero (by omega)
  let S := (Icc 2 (p - 2)).filter fun (x : ℕ) => (x : ZMod p) = a + g ^ x
  constructor
  · let F : ℕ → (ZMod p)[X] := fun x => X ^ x - C ((x : ZMod p) - a)
    have nz : ∀ x ∈ Icc 2 (p - 2), F x ≠ 0 := by
      intro x hx
      obtain ⟨h, _⟩ := mem_Icc.mp hx
      exact X_pow_sub_C_ne_zero (by omega) _
    suffices H : ∀ s ⊆ Icc 2 (p - 2),
        (∏ x ∈ s, F x).rootMultiplicity g =
        ∑ x ∈ s, if (x : ZMod p) = a + g ^ x then (1 : ℕ) else 0 by
      simpa [fixCount, profile, F, sum_boole] using (H _ (Subset.refl _)).symm
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      intro hs
      obtain ⟨h, sub⟩ := insert_subset_iff.mp hs
      have nx := nz x h
      have ns : (∏ i ∈ s, F i) ≠ 0 := prod_ne_zero_iff.mpr fun i hi => nz i (sub hi)
      rw [prod_insert hx, sum_insert hx, rootMultiplicity_mul (mul_ne_zero nx ns), ih sub]
      congr 1
      have hr : (F x).IsRoot g ↔ (x : ZMod p) = a + g ^ x := by
        simp only [F, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
        constructor <;> intro e <;> linear_combination -e
      split
      next he =>
        have lo := (rootMultiplicity_pos nx).mpr (hr.mpr he)
        have hn : (x : ZMod p) ≠ 0 := by
          obtain ⟨hl, hu⟩ := mem_Icc.mp h
          exact fun e => absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff x p).mp e)) (by omega)
        have hd : ¬ (derivative (F x)).IsRoot g := by
          simp [F, IsRoot, derivative_X_pow, hn, gn]
        have hi : ¬ 1 < (F x).rootMultiplicity g :=
          fun ht => hd ((one_lt_rootMultiplicity_iff_isRoot nx).mp ht).2
        omega
      next he => exact rootMultiplicity_eq_zero (mt hr.mp he)
  · have info : ∀ x ∈ S, x < p ∧ g ^ x = (x : ZMod p) - a := by
      intro x hx
      obtain ⟨h, e⟩ := mem_filter.mp hx
      have := (mem_Icc.mp h).2
      exact ⟨by omega, by rw [e]; ring⟩
    have inj : ∀ x < p, ∀ y < p, (x : ZMod p) = (y : ZMod p) → x = y := by
      intro x hx y hy e
      simpa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val e
    change S.card * (S.card - 1) ≤ _
    rw [Nat.mul_sub, Nat.mul_one, ← offDiag_card]
    rw [← card_range (2 * p)]
    apply card_le_card_of_injOn (fun t : ℕ × ℕ => t.1 + p - t.2)
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
      have := (info x hx).1
      apply mem_range.mpr
      dsimp
      omega
    · rintro ⟨x,y⟩ h ⟨u,v⟩ k e
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
      obtain ⟨hu,hv,_⟩ := mem_offDiag.mp k
      obtain ⟨lx,ex⟩ := info x hx
      obtain ⟨ly,ey⟩ := info y hy
      obtain ⟨lu,eu⟩ := info u hu
      obtain ⟨lv,ev⟩ := info v hv
      dsimp at e hxy
      have eq : x + v = u + y := by omega
      have add : (x : ZMod p) + v = u + (y : ZMod p) := by simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) eq
      have mul := congrArg (fun n : ℕ => g ^ n) eq
      rw [pow_add, pow_add, ex, ev, eu, ey] at mul
      have z : ((x : ZMod p) - y) * ((x : ZMod p) - u) = 0 := by
        linear_combination ((x : ZMod p) - a) * add - mul
      have xu := inj x lx u lu (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
        (fun q => hxy (inj x lx y ly (sub_eq_zero.mp q)))))
      exact Prod.ext xu (show y = v by omega)
