import OMAStatements.S_mo_165108_c2

open OMA.S_mo_165108_c2

private lemma expandF (u v w : ℂ) :
    F (u+w) (v+w) w = (u+v)^3 + 9*w*Q u v := by
  unfold F Q
  ring

private lemma away (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0)
    (hz : Z a b = 0) : Q a b ≠ 0 := by
  have e : a+b = 0 := by simpa [Z] using hz
  intro q
  have ha : a^2 = 0 := by
    unfold Q at q
    linear_combination q / 3 + (2*a-b)/3 * e
  have h0 : a = 0 := by simpa using ha
  simp [h0] at e
  simp [h0,e] at h

private lemma proj (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    (X a b = Z a b ∧ Y a b = Z a b) ↔ Q a b = 0 := by
  simp only [X, Y, add_eq_right, mul_eq_zero, show (9:ℂ) ≠ 0 by norm_num, false_or]
  tauto

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_165108_c2.main := by
  refine ⟨expandF, ?_, ?_⟩
  · intro x y z hf
    constructor
    · rintro ⟨hx,hy,hz⟩
      by_contra hn
      have h : x-z ≠ 0 ∨ y-z ≠ 0 := by
        simp only [sub_ne_zero]
        tauto
      have q : Q (x-z) (y-z) = 0 := by
        unfold Q
        linear_combination (hx + hy + hz) / 9
      apply away _ _ h _ q
      unfold F at hf
      unfold Z
      unfold Q at q
      linear_combination -hf + 9*z*q
    · rintro ⟨rfl,rfl⟩
      unfold singular
      constructor
      · ring
      constructor <;> ring
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2) (-3 : ℂ) (by decide)
    refine ⟨(1+d)/2, (1-d)/2, ?_, ?_, ?_, ?_⟩
    · intro e
      have : d = 0 := by linear_combination e
      norm_num [this] at hd
    · intro a b
      unfold Q
      linear_combination b^2/4 * hd
    · intro a b h
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold X Y
        rw [expandF]
        unfold Z Q
        ring
      · by_contra! hn
        exact away a b h hn.2.2 ((proj a b h).mp
          ⟨hn.1.trans hn.2.2.symm, hn.2.1.trans hn.2.2.symm⟩)
      · rw [proj a b h]
        have eq : Q a b = (a-(1+d)/2*b)*(a-(1-d)/2*b) := by
          unfold Q
          linear_combination b^2/4 * hd
        rw [eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      · intro q
        refine ⟨9*Q a b, mul_ne_zero (by norm_num) q, ?_, ?_⟩ <;> simp only [X, Y] <;> ring
    · intro x y z hf h
      have e : Z (x-z) (y-z) = 9*Q (x-z) (y-z)*z := by
        unfold F at hf
        unfold Z Q
        linear_combination -hf
      have q : Q (x-z) (y-z) ≠ 0 := by
        intro hq
        exact away _ _ (by simpa only [sub_ne_zero] using h) (by rw [e,hq]; ring) hq
      refine ⟨9*Q (x-z) (y-z), mul_ne_zero (by norm_num) q, ?_, ?_, e⟩
      · unfold X
        rw [e]
        ring
      · unfold Y
        rw [e]
        ring
