import OMAStatements.S_mo_179991_c2

section

open OMA.S_mo_179991_c2 Real

namespace EntropyProof

variable {q : ℝ}

private theorem pc {a : ℝ} (h : 0 < a) : cell q a := ⟨h.le, .inr h⟩

private theorem mean (hq : q ≠ 1) (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    tsallis q x = x * qInformation q x + (1-x) * qInformation q (1-x) := by
  have := (sub_pos.2 hu).ne'
  unfold tsallis powerSum qInformation
  rw [rpow_sub_one hx.ne', rpow_sub_one this]
  field_simp
  ring

private theorem satisfies (hq : q ≠ 1) (f : ℝ → ℝ)
    (hf : ∀ x, binary q x → f x = tsallis q x) : informationFunction q f := by
  refine ⟨fun x hx => ?_, ?_, fun x y hx hy hu hv hz => ?_⟩
  · rw [hf x hx, hf _ ⟨hx.2, by simpa using hx.1⟩]
    simp [tsallis, powerSum, add_comm]
  · rw [hf _ (by norm_num [binary, cell]), mean hq _ (by norm_num) (by norm_num)]
    ring_nf
  have c : ∀ a b : ℝ, 0 < a → cell q b → cell q (a-b) → binary q (b/a) := by
    intro a b ha hb hc
    have d : ∀ t, cell q t → cell q (t/a) :=
      fun _ ht => ⟨div_nonneg ht.1 ha.le, ht.2.imp_right (div_pos · ha)⟩
    rw [binary, one_sub_div ha.ne']
    exact ⟨d _ hb, d _ hc⟩
  have hw : cell q (1-y-x) := by rwa [sub_right_comm]
  have a := sub_pos.2 hu
  have b := sub_pos.2 hv
  rw [hf x ⟨hx, pc a⟩, hf y ⟨hy, pc b⟩, hf _ (c _ _ a hy hz), hf _ (c _ _ b hx hw)]
  unfold tsallis powerSum
  simp only [one_sub_div a.ne', one_sub_div b.ne', div_rpow, a.le, b.le, hx.1, hy.1, hz.1, hw.1]
  field_simp
  ring_nf

private theorem characterize (hq : q ≠ 1) (f : ℝ → ℝ) :
    informationFunction q f ↔ ∀ x, binary q x → f x = tsallis q x := by
  refine ⟨fun hf x hx => ?_, satisfies hq f⟩
  have ht := satisfies hq (tsallis q) (fun _ _ => rfl)
  let g := fun x => f x - tsallis q x
  have S : ∀ x, binary q x → g x = g (1-x) := fun x hx =>
    congrArg₂ (· - ·) (hf.1 x hx) (ht.1 x hx)
  have half : g (1/2) = 0 := sub_eq_zero.2 (hf.2.1.trans ht.2.1.symm)
  have E := fun x y a b c d e => congrArg₂ (· - ·) (hf.2.2 x y a b c d e) (ht.2.2 x y a b c d e)
  have zero (hp : 0 < q) : g 0 = 0 := by
    have e := E 0 (1/2) ⟨le_rfl, .inl hp⟩ (pc (by norm_num)) one_pos (by norm_num) (pc (by norm_num))
    norm_num at e
    refine (mul_eq_zero.1 (?_ : (1-(1/2)^q) * g 0 = 0)).resolve_left
      (sub_pos.2 (rpow_lt_one (by norm_num) (by norm_num) hp)).ne'
    unfold g
    linear_combination e
  apply sub_eq_zero.1
  rcases hx.1.1.eq_or_lt with rfl|a
  · exact zero (hx.1.2.resolve_right (lt_irrefl _))
  rcases hx.2.1.eq_or_lt with e|b
  · exact (S x hx).trans (by rw [← e]; exact zero (hx.2.2.resolve_right e.not_lt))
  rw [sub_pos] at b
  let H := fun s a : ℝ => s ^ q * g (a/s)
  have F (s a : ℝ) (ha : 0 < a) (h : a < s) : H s a = H s (s-a) := by
    have hs := ha.trans h
    unfold H
    rw [← one_sub_div hs.ne', ← S]
    exact ⟨pc (div_pos ha hs), pc (sub_pos.2 ((div_lt_one hs).2 h))⟩
  have G (a : ℝ) (ha : 0 < a) : H (a+a) a = 0 := by
    have : a/(a+a) = 1/2 := by field_simp; ring
    simp only [H, this, half, mul_zero]
  have W (s a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b<s) :
      H s a + H (s-a) b = H s b + H (s-b) a := by
    have hs : 0 < s := by linarith
    have V (u v : ℝ) (hu : u < s) :
        H (s-u) v = s^q * ((1-u/s)^q * g (v/s/(1-u/s))) := by
      simp only [H, ← mul_assoc, ← mul_rpow hs.le (sub_nonneg.2 ((div_le_one hs).2 hu.le)),
        div_div, mul_sub, mul_one, mul_div_cancel₀ _ hs.ne']
    have e := E (a/s) (b/s) (pc (div_pos ha hs)) (pc (div_pos hb hs))
      ((div_lt_one hs).2 (by linarith)) ((div_lt_one hs).2 (by linarith))
      (pc (by field_simp; linarith))
    rw [V a b (by linarith), V b a (by linarith)]
    unfold H g
    linear_combination s^q * e
  have D : H 2 (2*x) = 2 * H 1 x := by
    linear_combination (norm := ring_nf) W 2 x 1 a one_pos (by linarith)
      - W (2-x) (1-x) x (by linarith) a (by linarith)
      - W 2 x (2-2*x) a (by linarith) (by linarith)
      - F (2-x) 1 one_pos (by linarith) - F (2-x) x a (by linarith)
      - F 2 (2-2*x) (by linarith) (by linarith)
      + G 1 one_pos - G (1-x) (by linarith) - G x a
  simp [H] at D
  exact D.resolve_left fun h => hq (by simpa using congrArg (logb 2) h)

private theorem convertEntropy (hq : q ≠ 1) (f : ℝ → ℝ) (x : ℝ) (hx : binary q x) :
    transform q f x = tsallis q x ↔ f x = renyi q x := by
  have hn := sub_ne_zero.2 hq.symm
  have := hx.2.1
  have hp : 0 < powerSum q x := by
    unfold powerSum
    rcases hx.1.1.eq_or_lt with rfl|h
    · norm_num; positivity
    positivity
  unfold transform tsallis renyi
  rw [div_left_inj' hn, sub_left_inj, eq_div_iff hn, ← exp_log hp, exp_eq_exp, log_exp, mul_comm]

end EntropyProof

open EntropyProof

theorem OMA.solution : type_of% @OMA.S_mo_179991_c2.main := by
  intro q hq
  refine ⟨fun p r hp hr => ?_, mean hq, characterize hq,
    fun f => (characterize hq _).trans (forall₂_congr (convertEntropy hq f))⟩
  have := sub_ne_zero.2 hq.symm
  unfold qInformation
  rw [mul_rpow hp.le hr.le]
  field_simp
  ring

end
