import OMAStatements.S_mo_408863_c2

open OMA.S_mo_408863_c2

private lemma scale (p q r s k x y : ℤ) (hk : k = 1 ∨ k = -1) :
    cubic p q r s (k*x) (k*y) = k * cubic p q r s x y := by
  rcases hk with rfl | rfl <;> unfold cubic <;> ring

private lemma criterion (p q r s : ℤ) :
    hasSpecial p q r s ↔
      ∃ a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) ∧
        cubic p q r s (a-c) (b-d) = cubic p q r s a b - cubic p q r s c d := by
  constructor
  · rintro ⟨t,u,w,a,b,c,d,hd,h⟩
    have inv (x y : ℤ) :
        cubic p q r s (x*d + y*(-c)) (x*(-b) + y*a) = cubic t u u w x y := by
      have e := h (x*d + y*(-c)) (x*(-b) + y*a)
      rw [show (x*d + y*(-c))*a + (x*(-b) + y*a)*c = (a*d-b*c)*x by ring,
          show (x*d + y*(-c))*b + (x*(-b) + y*a)*d = (a*d-b*c)*y by ring,
          scale t u u w _ x y hd] at e
      exact mul_left_cancel₀ (by omega : a*d-b*c ≠ 0) e
    refine ⟨d,-b,-c,a,by rw [show d*a- -b * -c = a*d-b*c by ring]; exact hd, ?_⟩
    have e₁ := inv 1 0
    have e₂ := inv 0 1
    have e₃ := inv 1 (-1)
    simp only [one_mul, zero_mul, add_zero, zero_add, neg_one_mul, neg_neg] at e₁ e₂ e₃
    rw [sub_neg_eq_add, sub_eq_add_neg, e₃, e₁, e₂]
    unfold cubic
    ring
  · rintro ⟨a,b,c,d,hd,h⟩
    let u := p*a^2*c + q*(a^2*d + 2*a*b*c) + r*(2*a*b*d + b^2*c) + s*b^2*d
    have changeBasis (x y : ℤ) :
        cubic p q r s (x*a+y*c) (x*b+y*d) =
          cubic (cubic p q r s a b) u u (cubic p q r s c d) x y := by
      unfold cubic at h
      simp only [cubic, u]
      linear_combination x*y^2 * h
    refine ⟨cubic p q r s a b,u,cubic p q r s c d,d,-b,-c,a,?_,?_⟩
    · rw [show d*a- -b * -c = a*d-b*c by ring]
      exact hd
    · intro x y
      rw [← changeBasis, show d*a- -b * -c = a*d-b*c by ring,
          show (x*d+y*(-c))*a+(x*(-b)+y*a)*c = (a*d-b*c)*x by ring,
          show (x*d+y*(-c))*b+(x*(-b)+y*a)*d = (a*d-b*c)*y by ring,
          scale p q r s _ x y hd]

private lemma modTwo (t u w x y : ZMod 2) :
    t*x^3 + 3*u*x^2*y + 3*u*x*y^2 + w*y^3 = t*x + w*y := by
  revert t u w x y
  decide

private lemma parity (p q r s : ℤ) (h : hasSpecial p q r s) :
    (q : ZMod 2) + r = 0 := by
  obtain ⟨t,u,w,a,b,c,d,hd,e⟩ := h
  have eqn (x y : ℤ) := congrArg (fun z : ℤ => (z : ZMod 2)) (e x y)
  have e₁ := eqn 1 0
  have e₂ := eqn 0 1
  have e₃ := eqn 1 1
  rcases hd with hd | hd <;>
    simp only [hd, cubic] at e₁ e₂ e₃ <;>
    push_cast at e₁ e₂ e₃ <;>
    rw [modTwo] at e₁ e₂ e₃ <;>
    simp only [show (3 : ZMod 2) = 1 by decide, show (-1 : ZMod 2) = 1 by decide] at e₁ e₂ e₃ <;>
    linear_combination e₃ - e₁ - e₂

theorem OMA.solution : type_of% @OMA.S_mo_408863_c2.main := by
  refine ⟨criterion, ⟨1,0,1,1,by norm_num [disc],?_⟩,
    ⟨4,0,1,0,by norm_num [disc],?_⟩, ⟨0,2,1,1,by norm_num [disc],?_⟩⟩
  all_goals
    intro h
    have he := parity _ _ _ _ h
    revert he
    decide
