import OMAStatements.S_oeis_a180336_c2

private lemma flt (a b c : ℤ) (h : a^3 + b^3 + c^3 = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra! hn
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree)
    a b (-c) hn.1 hn.2.1 (neg_ne_zero.mpr hn.2.2) (by linarith)

private lemma normPos (l a b : ℤ) (hl : 0 < l) (ha : a ≠ 0 ∨ b ≠ 0) :
    0 < a^2 + l*b^2 := by
  rcases ha with ha | hb <;> positivity

private def GoalL (l : ℤ) : Prop :=
  ∃ k m h : ℤ, 0 < k ∧ 0 < m ∧ h ≠ 0 ∧ 4*k*m^3 - k^4 = l*h^2

private lemma finishCubes (l a b c : ℤ) (hl : 0 < l) (hc : 0 < c)
    (hb : b ≠ 0) (hr : 2*(a^3 - 3*l*a*b^2) + c^3 = 0) : GoalL l := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [hc.ne'] at hr
  have hi : 3*a^2*b-l*b^3 ≠ 0 := by
    intro hi
    have ht : (2*a)^3 + (2*a)^3 + (-c)^3 = 0 := by
      apply mul_left_cancel₀ hb
      linear_combination -b * hr + 6*a * hi
    rcases flt _ _ _ ht with h | h | h <;> omega
  refine ⟨c^2, a^2+l*b^2, c*2*(3*a^2*b-l*b^3), by positivity,
    normPos l a b hl (.inl ha), by positivity, ?_⟩
  linear_combination c^2*(2*(a^3-3*l*a*b^2)-c^3)*hr

private lemma normalized (l a b c d t : ℤ) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 < a^2+l*b^2) (hc : 0 < c^2+l*d^2)
    (hr : a^3+c^3+t^3 = 3*l*(a*b^2+c*d^2))
    (hi : 3*(a^2*b+c^2*d) = l*(b^3+d^3))
    (hs : b^3+d^3 = 0) : GoalL l := by
  have hd : d = -b := by
    by_contra hn
    have hp : 0 < (b-d)^2+b^2+d^2 := by nlinarith [sq_pos_of_ne_zero (show b+d ≠ 0 by omega)]
    have hz : (b+d)*((b-d)^2+b^2+d^2) = 0 := by linear_combination 2*hs
    exact (mul_ne_zero (by omega : b+d ≠ 0) hp.ne') hz
  subst d
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hr ha hc
    rcases flt a c t (by linarith) with h | h | h <;> subst_vars <;> simp_all
  have hz : (a-c)*(a+c)*b = 0 := by linarith [congrArg (fun x : ℤ => l*x) hs]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hb) with h | h
  · have : c = a := by omega
    subst c
    exact finishCubes l a b t hl ht hb (by linarith)
  · have : c = -a := by omega
    subst c
    exfalso
    linarith [show 0 < t^3 by positivity]

set_option maxHeartbeats 2000000 in
private lemma rotate (l a b c d e f E F : ℤ) (hl : 0 < l)
    (ha : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0 ∨ d ≠ 0) (he : e ≠ 0 ∨ f ≠ 0)
    (hr : a^3+c^3+e^3 = 3*l*E) (hi : 3*(a^2*b+c^2*d+e^2*f) = l*F)
    (hE : a*b^2+c*d^2+e*f^2 = E) (hF : b^3+d^3+f^3 = F)
    (hw : 3*E*f-F*e = 0) : GoalL l := by
  have hp := normPos l e f hl he
  apply normalized l (a*e+l*b*f) (b*e-a*f) (c*e+l*d*f) (d*e-c*f) (e^2+l*f^2) hl hp
  · rw [show (a*e+l*b*f)^2+l*(b*e-a*f)^2 = (a^2+l*b^2)*(e^2+l*f^2) by ring]
    exact mul_pos (normPos l a b hl ha) hp
  · rw [show (c*e+l*d*f)^2+l*(d*e-c*f)^2 = (c^2+l*d^2)*(e^2+l*f^2) by ring]
    exact mul_pos (normPos l c d hl hc) hp
  · linear_combination (e^3-3*l*e*f^2)*(hr-3*l*hE) + l*(3*e^2*f-l*f^3)*(hi-l*hF)
  · linear_combination (e^3-3*l*e*f^2)*(hi-l*hF) - (3*e^2*f-l*f^3)*(hr-3*l*hE)
  · linear_combination e^3*hF - 3*e^2*f*hE + e*f^2*hi - f^3*hr - (e^2+l*f^2)*hw

private lemma chord (l a b c d e f E F : ℤ)
    (hr : a^3+c^3+e^3 = 3*l*E) (hi : 3*(a^2*b+c^2*d+e^2*f) = l*F)
    (hE : a*b^2+c*d^2+e*f^2 = E) (hF : b^3+d^3+f^3 = F) :
    3*E*b-F*a = 0 ∨ 3*E*d-F*c = 0 ∨ 3*E*f-F*e = 0 := by
  apply flt
  linear_combination 27*E^3*hF - 27*E^2*F*hE + 3*E*F^2*hi - F^3*hr

theorem OMA.solution : type_of% @OMA.S_oeis_a180336_c2.main := by
  intro l hl _ a b c d e f ha hc he hr hi
  let E := a*b^2+c*d^2+e*f^2
  let F := b^3+d^3+f^3
  rcases chord l a b c d e f E F hr hi rfl rfl with h | h | h
  · exact rotate l c d e f a b E F hl hc he ha (by unfold E; linarith)
      (by unfold F; linarith) (by unfold E; ring) (by unfold F; ring) h
  · exact rotate l e f a b c d E F hl he ha hc (by unfold E; linarith)
      (by unfold F; linarith) (by unfold E; ring) (by unfold F; ring) h
  · exact rotate l a b c d e f E F hl ha hc he hr hi rfl rfl h
