import OMAStatements.S_mo_179991_c2

open OMA.S_mo_179991_c2 Real

namespace EntropyProof

variable {q : ℝ}

private theorem mean (hq : q ≠ 1) (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    tsallis q x = x * qInformation q x + (1-x) * qInformation q (1-x) := by
  have hp : 0 < 1-x := by linarith
  unfold tsallis powerSum qInformation
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hp.ne']
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq.symm
  field_simp
  ring

private theorem splitPower (q a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (h : b ≤ a) :
    a ^ q * powerSum q (b/a) = b ^ q + (a-b) ^ q := by
  unfold powerSum
  rw [mul_add, ← Real.mul_rpow ha.le (div_nonneg hb ha.le),
    ← Real.mul_rpow ha.le (sub_nonneg.mpr ((div_le_one ha).mpr h)),
    mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']

private theorem satisfies (hq : q ≠ 1) (f : ℝ → ℝ)
    (hf : ∀ x, binary q x → f x = tsallis q x) : informationFunction q f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hy : binary q (1-x) := ⟨hx.2, by rw [sub_sub_cancel]; exact hx.1⟩
    rw [hf x hx, hf _ hy]
    unfold tsallis powerSum
    rw [sub_sub_cancel, add_comm (x ^ q)]
  · rw [hf _ (by unfold binary cell; norm_num), mean hq _ (by norm_num) (by norm_num),
      show (1:ℝ)-1/2 = 1/2 by norm_num]
    ring
  intro x y hx hy hxu hyu hz
  have pos : ∀ a : ℝ, 0 < a → cell q a := fun _ h => ⟨h.le, Or.inr h⟩
  have cond : ∀ a b : ℝ, 0 < a → cell q b → cell q (a-b) → binary q (b/a) := by
    intro a b ha hb hc
    rw [binary, show 1-b/a = (a-b)/a by field_simp]
    have divCell : ∀ t, cell q t → cell q (t/a) :=
      fun _ ht => ⟨div_nonneg ht.1 ha.le, ht.2.imp_right (fun h => div_pos h ha)⟩
    exact ⟨divCell _ hb, divCell _ hc⟩
  have hz' : cell q (1-y-x) := by rw [sub_right_comm]; exact hz
  have ax := sub_pos.mpr hxu
  have ay := sub_pos.mpr hyu
  rw [hf x ⟨hx, pos _ ax⟩, hf y ⟨hy, pos _ ay⟩, hf _ (cond _ _ ax hy hz),
    hf _ (cond _ _ ay hx hz')]
  have e := splitPower q _ _ ax hy.1 (sub_nonneg.mp hz.1)
  have d := splitPower q _ _ ay hx.1 (sub_nonneg.mp hz'.1)
  rw [sub_right_comm (1:ℝ) y x] at d
  unfold tsallis
  rw [← mul_div_assoc, ← mul_div_assoc, mul_sub, mul_sub, e, d]
  unfold powerSum
  ring

private theorem uniqueInterior (hq : q ≠ 1) (g : ℝ → ℝ)
    (sym : ∀ x, binary q x → g x = g (1-x))
    (half : g (1/2) = 0)
    (eqn : ∀ x y, cell q x → cell q y → x < 1 → y < 1 → cell q (1-x-y) →
      g x + (1-x)^q * g (y/(1-x)) = g y + (1-y)^q * g (x/(1-y)))
    (x : ℝ) (hx : 0 < x) (hu : x < 1) : g x = 0 := by
  let H := fun s a : ℝ => s ^ q * g (a/s)
  have pos : ∀ a : ℝ, 0 < a → cell q a := fun _ h => ⟨h.le, Or.inr h⟩
  have flip (s a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b=s) :
      H s a = H s b := by
    have hp : 0 < s := by linarith
    have e : 1-a/s=b/s := by field_simp; linarith
    unfold H
    rw [sym _ ⟨pos _ (div_pos ha hp), by rw [e]; exact pos _ (div_pos hb hp)⟩, e]
  have diag (s a : ℝ) (ha : 0 < a) (hs : a+a=s) : H s a = 0 := by
    have hp : 0 < s := by linarith
    unfold H
    rw [show a/s = 1/2 by field_simp; linarith, half, mul_zero]
  have swap (s a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b<s) :
      H s a + H (s-a) b = H s b + H (s-b) a := by
    have hp : 0 < s := by linarith
    have aux (u v : ℝ) (hu : u < s) :
        s^q * ((1-u/s)^q * g (v/s/(1-u/s))) = H (s-u) v := by
      have he : 0 < 1-u/s := sub_pos.mpr ((div_lt_one hp).mpr hu)
      rw [← mul_assoc, ← Real.mul_rpow hp.le he.le, div_div, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
    have e := eqn (a/s) (b/s) (pos _ (div_pos ha hp)) (pos _ (div_pos hb hp))
      ((div_lt_one hp).mpr (by linarith)) ((div_lt_one hp).mpr (by linarith))
      (pos _ (by rw [sub_sub, ← add_div]; exact sub_pos.mpr ((div_lt_one hp).mpr h)))
    have d := congrArg (fun t => s^q * t) e
    rw [mul_add, mul_add, aux a b (by linarith), aux b a (by linarith)] at d
    exact d
  -- Group the four weights x, 1-x, x, 1-x by rows and by columns.
  have A := swap 2 x 1 hx (by norm_num) (by linarith)
  have B := swap (2-x) (1-x) x (by linarith) hx (by linarith)
  have C := swap 2 x (2-2*x) hx (by linarith) (by linarith)
  rw [diag 2 1 (by norm_num) (by norm_num), show (2:ℝ)-1=1 by norm_num,
    flip (2-x) 1 (1-x) (by norm_num) (by linarith) (by ring)] at A
  rw [show 2-x-(1-x)=1 by ring, diag (2-x-x) (1-x) (by linarith) (by ring)] at B
  rw [flip (2-x) (2-2*x) x (by linarith) hx (by ring),
    flip 2 (2-2*x) (2*x) (by linarith) (by linarith) (by ring),
    diag (2-(2-2*x)) x hx (by ring)] at C
  have D : H 2 (2*x) = 2 * H 1 x := by linarith only [A,B,C]
  unfold H at D
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), one_rpow, div_one, one_mul] at D
  have hinj : StrictMono (fun t : ℝ => (2:ℝ)^t) :=
    fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  have hn : (2:ℝ)^q ≠ 2 := fun h => hq (hinj.injective (h.trans (Real.rpow_one _).symm))
  exact (mul_eq_zero.mp (show ((2:ℝ)^q-2)*g x=0 by rw [sub_mul, D, sub_self])).resolve_left
    (sub_ne_zero.mpr hn)

private theorem characterize (hq : q ≠ 1) (f : ℝ → ℝ) :
    informationFunction q f ↔ ∀ x, binary q x → f x = tsallis q x := by
  refine ⟨fun hf => ?_, satisfies hq f⟩
  have ht := satisfies hq (tsallis q) (fun _ _ => rfl)
  let g := fun x => f x - tsallis q x
  have sym : ∀ x, binary q x → g x = g (1-x) := by
    intro x hx
    unfold g
    rw [hf.1 x hx, ht.1 x hx]
  have half : g (1/2) = 0 := by unfold g; rw [hf.2.1, ht.2.1, sub_self]
  have eqn : ∀ x y, cell q x → cell q y → x < 1 → y < 1 → cell q (1-x-y) →
      g x + (1-x)^q * g (y/(1-x)) = g y + (1-y)^q * g (x/(1-y)) := by
    intro x y a b c d e
    unfold g
    linear_combination hf.2.2 x y a b c d e - ht.2.2 x y a b c d e
  have zero (hp : 0 < q) : g 0 = 0 := by
    have e := eqn 0 (1/2) ⟨le_rfl, Or.inl hp⟩ (by unfold cell; norm_num)
      (by norm_num) (by norm_num) (by unfold cell; norm_num)
    rw [sub_zero, div_one, half, mul_zero, add_zero, zero_div, zero_add] at e
    have h : (1-(1:ℝ)/2)^q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
    exact (mul_eq_zero.mp (show (1-(1-(1:ℝ)/2)^q)*g 0=0 by
      rw [sub_mul, one_mul, sub_eq_zero]; exact e)).resolve_left (sub_ne_zero.mpr h.ne')
  intro x hx
  apply sub_eq_zero.mp
  change g x = 0
  rcases hx.1.1.eq_or_lt with e|a
  · rw [← e]
    exact zero (hx.1.2.resolve_right (not_lt.mpr e.ge))
  rcases hx.2.1.eq_or_lt with e|b
  · rw [sym x hx, ← e]
    exact zero (hx.2.2.resolve_right (not_lt.mpr e.ge))
  exact uniqueInterior hq g sym half eqn x a (sub_pos.mp b)

private theorem convertEntropy (hq : q ≠ 1) (f : ℝ → ℝ) (x : ℝ) (hx : binary q x) :
    transform q f x = tsallis q x ↔ f x = renyi q x := by
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hp : 0 < powerSum q x := by
    unfold powerSum
    rcases hx.1.1.eq_or_lt with e|h
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx.1.1 _)
        (Real.rpow_pos_of_pos (by linarith) _)
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _) (Real.rpow_nonneg hx.2.1 _)
  unfold transform tsallis renyi
  rw [div_left_inj' hn, sub_left_inj, eq_div_iff hn, mul_comm (f x)]
  constructor
  · intro h
    rw [← h, Real.log_exp]
  · intro h
    rw [h, Real.exp_log hp]

end EntropyProof

open EntropyProof

theorem OMA.solution : type_of% @OMA.S_mo_179991_c2.main := by
  intro q hq
  refine ⟨?_, mean hq, characterize hq, ?_⟩
  · intro p r hp hr
    have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq.symm
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp
    ring
  intro f
  rw [characterize hq]
  exact forall_congr' fun x => forall_congr' fun hx => convertEntropy hq f x hx
