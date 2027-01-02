import OMAStatements.S_mo_496150_c2
open OMA.S_mo_496150_c2

theorem OMA.solution : type_of% @OMA.S_mo_496150_c2.main := by
  intro F _ _ _ _ v mul _ π hp χ φ _ _ a n _ lev m r c hc lc
  have one : v 1 = 0 := by
    have h := mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  have divv (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : v (x/y) = v x - v y := by
    have h := mul (x/y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ _ hy] at h
    omega
  have powv (k : ℤ) : v ((π ^ k : Fˣ) : F) = k := by
    induction k using Int.induction_on with
    | zero => simpa using one
    | succ i ih =>
      rw [zpow_add, zpow_one, Units.val_mul, mul _ _ (Units.ne_zero _) π.ne_zero, ih, hp]
    | pred i ih =>
      rw [zpow_sub, zpow_one, ← div_eq_mul_inv, Units.val_div_eq_div_val,
        divv _ _ (Units.ne_zero _) π.ne_zero, ih, hp]
  have scale (t : F) (ht : t ≠ 0) :
      (∀ x, Deep v r x → φ (t*x) = 1) ↔ -n ≤ v t + r := by
    rw [← lev (v t + r)]
    constructor
    · intro h y hy
      rcases hy with h0 | hy
      · simp [h0]
      by_cases hz : y = 0
      · simp [hz]
      rw [← mul_div_cancel₀ y ht]
      apply h
      right
      rw [divv _ _ hz ht]
      omega
    · intro h x hx
      apply h
      by_cases hz : x = 0
      · exact Or.inl (by rw [hz, mul_zero])
      right
      rw [mul _ _ ht hz]
      exact add_le_add_right (hx.resolve_left hz) _
  have classify (d : Fˣ) :
      (v d = m ∧ Lin v χ φ r d) ↔ U v (a / 2 : ℤ) (d / c) := by
    have vd : v ((d / c : Fˣ) : F) = v d - v c := by
      rw [Units.val_div_eq_div_val, divv _ _ d.ne_zero c.ne_zero]
    unfold U
    rw [vd, hc, sub_eq_zero]
    apply and_congr_right
    intro hd
    let z := ((d / c : Fˣ) : F) - 1
    have eq (x : F) : (c : F)*z*x = (d : F)*x - (c : F)*x := by
      dsimp [z]
      rw [Units.val_div_eq_div_val, mul_sub, mul_div_cancel₀ _ c.ne_zero, mul_one, sub_mul]
    have aux : Lin v χ φ r d ↔ ∀ x, Deep v r x → φ ((c : F)*z*x) = 1 := by
      constructor
      · intro ld x hx
        rw [eq, φ.map_sub_eq_div, div_eq_one]
        by_cases h : 1 + x = 0
        · have hneg : v (-1) = 0 := by
            have e := mul (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
            rw [neg_mul_neg, one_mul, one] at e
            omega
          have ex : x = -1 := by linear_combination h
          subst x
          have hr := hx.resolve_left (neg_ne_zero.mpr one_ne_zero)
          have triv (w : Fˣ) (hw : v w = m) : φ ((w : F)*(-1)) = 1 := by
            apply (lev (-n)).mpr le_rfl
            right
            rw [mul _ _ w.ne_zero (neg_ne_zero.mpr one_ne_zero), hw, hneg]
            dsimp [m, r] at *
            omega
          rw [triv d hd, triv c hc]
        · let y := Units.mk0 (1+x) h
          exact (ld x hx y rfl).symm.trans (lc x hx y rfl)
      · intro h x hx y hy
        have e := h x hx
        rw [eq, φ.map_sub_eq_div, div_eq_one] at e
        exact (lc x hx y hy).trans e.symm
    rw [aux]
    change _ ↔ z = 0 ∨ _ ≤ v z
    by_cases hz : z = 0
    · simp [hz]
    rw [scale _ (mul_ne_zero c.ne_zero hz), mul _ _ c.ne_zero hz, hc, or_iff_right hz]
    dsimp [m, r]
    omega
  refine ⟨⟨c / π ^ m, ?_, (mul_div_cancel _ _).symm⟩, classify, ?_, ?_⟩
  · rw [Units.val_div_eq_div_val, divv _ _ c.ne_zero (Units.ne_zero _), hc, powv, sub_self]
  · rw [← classify, powv, and_iff_right rfl]
  · intro β _ b hb hba d hd ld
    obtain ⟨hu, hz⟩ := (classify d).mp ⟨hd, ld⟩
    have e : β (d / c) = 1 := by
      apply (hb b).mpr le_rfl
      exact ⟨hu, hz.imp_right fun h => by omega⟩
    rw [map_div, div_eq_one] at e
    rw [e]
