import OMAStatements.S_mo_280634_c2

namespace OMA.S_mo_280634_c2
noncomputable section

variable {a z u v : ℂ} {s r : ℝ}

lemma half_norm (s : ℝ) : ‖halfTurn s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma turn_norm (s : ℝ) : ‖turn s‖ = 1 := by
  rw [turn, norm_pow, half_norm, one_pow]

lemma half_ne (s : ℝ) : halfTurn s ≠ 0 := Complex.exp_ne_zero _

lemma turn_ne (s : ℝ) : turn s ≠ 0 := pow_ne_zero _ (half_ne _)

lemma half_zero : halfTurn 0 = 1 := by simp [halfTurn]

lemma half_one : halfTurn 1 = -1 := by
  simp [halfTurn, Complex.exp_pi_mul_I]

lemma turn_zero : turn 0 = 1 := by rw [turn, half_zero, one_pow]

lemma turn_one : turn 1 = 1 := by rw [turn, half_one]; norm_num

lemma turn_neg (s : ℝ) : turn (-s) = (turn s)⁻¹ := by
  simp only [turn, halfTurn, neg_mul, Complex.ofReal_neg, Complex.exp_neg, inv_pow]

lemma inner (s : ℝ) (h : ‖z‖ ≤ 1/4) : angle s z = s := by
  have h' : 1 ≤ max 0 (2 - 4 * ‖z‖) := le_max_of_le_right (by linarith)
  rw [angle, min_eq_left h', mul_one]

lemma outer (s : ℝ) (h : 1/2 ≤ ‖z‖) : angle s z = 0 := by
  rw [angle, max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]

lemma spin_norm (s : ℝ) (z : ℂ) : ‖spin s z‖ = ‖z‖ := by
  rw [spin, norm_mul, turn_norm, one_mul]

lemma spin_zero (z : ℂ) : spin 0 z = z := by
  simp [spin, angle, turn_zero]

lemma spin_outer (s : ℝ) (h : 1/2 ≤ ‖z‖) : spin s z = z := by
  rw [spin, outer s h, turn_zero, one_mul]

lemma spin_back (s : ℝ) (z : ℂ) : spin (-s) (spin s z) = z := by
  have h : angle (-s) (spin s z) = -angle s z := by
    rw [angle, spin_norm, neg_mul, angle]
  rw [spin, h, turn_neg, spin, inv_mul_cancel_left₀ (turn_ne _)]

lemma spin_cont : Continuous (fun q : ℝ × ℂ => spin q.1 q.2) := by
  unfold spin turn halfTurn angle
  fun_prop

lemma root_sq (x : ℂ) : Complex.sqrt x ^ 2 = x :=
  Complex.cpow_ofNat_inv_pow x 2

lemma root_ne (h : ‖u‖ < 1) : Complex.sqrt (1 + u) ≠ 0 := by
  intro he
  have hh := root_sq (1 + u)
  rw [he, zero_pow (by decide)] at hh
  exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one h) hh.symm

lemma ratio_ne (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ratio u v ≠ 0 :=
  div_ne_zero (root_ne hv) (root_ne hu)

lemma ratio_same (hu : ‖u‖ < 1) : ratio u u = 1 := div_self (root_ne hu)

lemma ratio_sq (hu : ‖u‖ < 1) (v : ℂ) :
    ratio u v ^ 2 * (1 + u) = 1 + v := by
  rw [ratio, div_pow, root_sq, root_sq, div_mul_cancel₀ _ (Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_of_norm_lt_one hu))]

lemma ratio_cont {f g : ℝ × ℂ → ℂ} {D : Set (ℝ × ℂ)}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hf' : ∀ q ∈ D, ‖f q‖ < 1) (hg' : ∀ q ∈ D, ‖g q‖ < 1) :
    ContinuousOn (fun q => ratio (f q) (g q)) D := by
  have aux : ∀ h : ℝ × ℂ → ℂ, ContinuousOn h D → (∀ q ∈ D, ‖h q‖ < 1) →
      ContinuousOn (fun q => Complex.sqrt (1 + h q)) D := by
    intro h hc hl
    exact Complex.continuousOn_sqrt.comp (continuousOn_const.add hc)
      (fun q hq => Complex.mem_slitPlane_of_norm_lt_one (hl q hq))
  exact (aux g hg hg').div (aux f hf hf') (fun q hq => root_ne (hf' q hq))

lemma small_div (ha : 1 ≤ ‖a‖) (hz : ‖z‖ ≤ 1/2) : ‖z / a‖ < 1 := by
  rw [norm_div, div_lt_iff₀ (by linarith : 0 < ‖a‖)]
  linarith

lemma fixed_same (ha : 1 ≤ ‖a‖) (h : spin s z = z) : fixedFactor a s z = 1 := by
  unfold fixedFactor
  split
  · rename_i hz
    rw [h, ratio_same (small_div ha hz)]
  · rfl

lemma fixed_ne (ha : 1 ≤ ‖a‖) (s : ℝ) (z : ℂ) : fixedFactor a s z ≠ 0 := by
  unfold fixedFactor
  split
  · rename_i hz
    exact ratio_ne (small_div ha hz) (small_div ha (by rwa [spin_norm]))
  · exact one_ne_zero

lemma fixed_cont (ha : 1 ≤ ‖a‖) :
    Continuous (fun q : ℝ × ℂ => fixedFactor a q.1 q.2) := by
  unfold fixedFactor
  refine continuous_if_le continuous_snd.norm continuous_const ?_ continuousOn_const ?_
  · exact ratio_cont (continuous_snd.div_const a).continuousOn
      (spin_cont.div_const a).continuousOn (fun _ h => small_div ha h)
      (fun q h => small_div ha (by rw [spin_norm]; exact h))
  · intro q h
    rw [spin_outer _ (ge_of_eq h), ratio_same (small_div ha (le_of_eq h))]

lemma fixed_sq (ha : 1 ≤ ‖a‖) (s : ℝ) (z : ℂ) :
    fixedFactor a s z ^ 2 * (z + a) = spin s z + a := by
  unfold fixedFactor
  split
  · rename_i hz
    have hn : a ≠ 0 := norm_pos_iff.mp (by linarith)
    have eq (w : ℂ) : w + a = (1 + w / a) * a := by
      rw [add_mul, div_mul_cancel₀ _ hn, one_mul, add_comm]
    rw [eq z, ← mul_assoc, ratio_sq (small_div ha hz), ← eq]
  · rename_i hz
    rw [spin_outer _ (le_of_not_ge hz), one_pow, one_mul]


lemma large_ne (hz : 1/4 ≤ ‖z‖) : z ≠ 0 := norm_pos_iff.mp (by linarith)

lemma moving_small (hr : 0 < r) (hb : r < 1/4) (hz : 1/4 ≤ ‖z‖) :
    ‖-(r : ℂ) / z‖ < 1 := by
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    div_lt_iff₀ (by linarith : 0 < ‖z‖)]
  linarith

lemma moving_small' (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (hz : 1/4 ≤ ‖z‖) :
    ‖-(turn s * r) / spin s z‖ < 1 := by
  rw [norm_div, norm_neg, norm_mul, turn_norm, one_mul, spin_norm,
    ← norm_neg (r : ℂ), ← norm_div]
  exact moving_small hr hb hz

lemma moving_ne (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (z : ℂ) :
    movingFactor r s z ≠ 0 := by
  unfold movingFactor
  split
  · exact one_ne_zero
  · rename_i h
    exact ratio_ne (moving_small hr hb (le_of_not_ge h))
      (moving_small' hr hb s (le_of_not_ge h))

lemma moving_same (hr : 0 < r) (hb : r < 1/4) (ht : turn s = 1)
    (h : spin s z = z) : movingFactor r s z = 1 := by
  unfold movingFactor
  split
  · rfl
  · rename_i hz
    rw [ht, one_mul, h, ratio_same (moving_small hr hb (le_of_not_ge hz))]


lemma moving_cont (hr : 0 < r) (hb : r < 1/4) :
    Continuous (fun q : ℝ × ℂ => movingFactor r q.1 q.2) := by
  unfold movingFactor
  refine continuous_if_le continuous_snd.norm continuous_const continuousOn_const ?_ ?_
  · refine ratio_cont ?_ ?_ (fun q h => moving_small hr hb h)
      (fun q h => moving_small' hr hb q.1 h)
    · exact continuousOn_const.div continuous_snd.continuousOn (fun _ h => large_ne h)
    · have hc : Continuous (fun q : ℝ × ℂ => -(turn q.1 * r)) := by
        unfold turn halfTurn
        fun_prop
      exact hc.continuousOn.div spin_cont.continuousOn
        (fun _ h => large_ne (by rw [spin_norm]; exact h))
  · intro q h
    rw [spin, inner _ (le_of_eq h), ← mul_neg, mul_div_mul_left _ _ (turn_ne _),
      ratio_same (moving_small hr hb (ge_of_eq h))]

lemma moving_sq (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (z : ℂ) :
    (halfTurn (angle s z) * movingFactor r s z) ^ 2 * (z - r) =
      spin s z - turn s * r := by
  rw [mul_pow, ← turn]
  by_cases h : ‖z‖ ≤ 1/4
  · rw [movingFactor, if_pos h, one_pow, mul_one, spin, inner _ h, mul_sub]
  · have hz := le_of_not_ge h
    have eq (w b : ℂ) (hw : w ≠ 0) : w - b = (1 + -b / w) * w := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hw, sub_eq_add_neg, add_comm]
    rw [movingFactor, if_neg h, eq z _ (large_ne hz), eq (spin s z) _
      (large_ne (by rwa [spin_norm])), mul_assoc, ← mul_assoc (ratio _ _ ^ 2),
      ratio_sq (moving_small hr hb hz), spin]
    ring

lemma scale_cont (hr : 0 < r) (hb : r < 1/4) :
    Continuous (fun q : ℝ × ℂ => scale r q.1 q.2) := by
  have hc : Continuous (fun q : ℝ × ℂ => halfTurn (angle q.1 q.2)) := by
    unfold halfTurn angle
    fun_prop
  exact ((((fixed_cont (a := 1) (by norm_num)).mul
    (fixed_cont (a := -1) (by norm_num))).mul
    (fixed_cont (a := -2) (by norm_num))).mul
    (fixed_cont (a := -3) (by norm_num))).mul (hc.mul (moving_cont hr hb))

lemma scale_ne (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (z : ℂ) : scale r s z ≠ 0 := by
  unfold scale
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨⟨⟨⟨fixed_ne (by norm_num) _ _, fixed_ne (by norm_num) _ _⟩,
    fixed_ne (by norm_num) _ _⟩, fixed_ne (by norm_num) _ _⟩,
    half_ne _, moving_ne hr hb s z⟩

lemma scale_same (hr : 0 < r) (hb : r < 1/4) (ht : turn s = 1)
    (h : spin s z = z) : scale r s z = halfTurn (angle s z) := by
  rw [scale, fixed_same (a := 1) (by norm_num) h, fixed_same (a := -1) (by norm_num) h,
    fixed_same (a := -2) (by norm_num) h, fixed_same (a := -3) (by norm_num) h,
    moving_same hr hb ht h]
  simp

lemma combine {a b c d e f : ℂ} (h : a ^ 2 * b = c) (k : d ^ 2 * e = f) :
    (a * d) ^ 2 * (b * e) = c * f := by
  rw [← h, ← k]
  ring

lemma scale_sq (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (z : ℂ) :
    scale r s z ^ 2 * Q (1 + (r : ℂ)) z = Q (loop r s) (spin s z) := by
  unfold Q loop
  rw [show z + 1 - (1 + (r : ℂ)) = z - r by ring,
    show spin s z + 1 - (1 + turn s * r) = spin s z - turn s * r by ring]
  simp only [sub_eq_add_neg]
  exact combine (combine (combine (combine (fixed_sq (a := 1) (by norm_num) s z)
    (fixed_sq (a := -1) (by norm_num) s z)) (fixed_sq (a := -2) (by norm_num) s z))
    (fixed_sq (a := -3) (by norm_num) s z)) (moving_sq hr hb s z)


def mult (r s : ℝ) (z : ℂ) : ℂ := turn (angle s z) * scale r s z

lemma mult_ne (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (z : ℂ) :
    mult r s z ≠ 0 := mul_ne_zero (turn_ne _) (scale_ne hr hb s z)

lemma mult_cont (hr : 0 < r) (hb : r < 1/4) :
    Continuous (fun q : ℝ × ℂ => mult r q.1 q.2) := by
  have hc : Continuous (fun q : ℝ × ℂ => turn (angle q.1 q.2)) := by
    unfold turn halfTurn angle
    fun_prop
  exact hc.mul (scale_cont hr hb)

def back (r s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (spin (-s) p.1, p.2 / mult r s (spin (-s) p.1))

lemma transport_cont (hr : 0 < r) (hb : r < 1/4) :
    Continuous (fun q : ℝ × (ℂ × ℂ) => transport r q.1 q.2) := by
  have hc : Continuous (fun q : ℝ × (ℂ × ℂ) => (q.1, q.2.1)) := by fun_prop
  exact (spin_cont.comp hc).prodMk (((mult_cont hr hb).comp hc).mul continuous_snd.snd)

lemma back_cont (hr : 0 < r) (hb : r < 1/4) :
    Continuous (fun q : ℝ × (ℂ × ℂ) => back r q.1 q.2) := by
  have hc : Continuous (fun q : ℝ × (ℂ × ℂ) => spin (-q.1) q.2.1) := by
    unfold spin turn halfTurn angle
    fun_prop
  have ht : Continuous (fun q : ℝ × (ℂ × ℂ) => q.1) := continuous_fst
  have hm := (mult_cont hr hb).comp₂ ht hc
  have hy : Continuous (fun q : ℝ × (ℂ × ℂ) => q.2.2) := by fun_prop
  unfold back
  exact hc.prodMk (hy.div hm (fun q => mult_ne hr hb q.1 (spin (-q.1) q.2.1)))

lemma back_spec (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (p : ℂ × ℂ) :
    back r s (transport r s p) = p ∧ transport r s (back r s p) = p := by
  have hs : spin s (spin (-s) p.1) = p.1 := by simpa using spin_back (-s) p.1
  constructor
  · change (spin (-s) (spin s p.1), mult r s p.1 * p.2 /
      mult r s (spin (-s) (spin s p.1))) = p
    rw [spin_back, mul_div_cancel_left₀ _ (mult_ne hr hb _ _)]
  · change (spin s (spin (-s) p.1), mult r s (spin (-s) p.1) *
      (p.2 / mult r s (spin (-s) p.1))) = p
    rw [hs, mul_div_cancel₀ _ (mult_ne hr hb _ _)]

lemma carries (hr : 0 < r) (hb : r < 1/4) (s : ℝ) (p : ℂ × ℂ) :
    fiber (1 + (r : ℂ)) p ↔ fiber (loop r s) (transport r s p) := by
  change p.2 ^ 2 = p.1 ^ 2 * Q (1 + (r : ℂ)) p.1 ↔
    (mult r s p.1 * p.2) ^ 2 = spin s p.1 ^ 2 * Q (loop r s) (spin s p.1)
  have h : spin s p.1 ^ 2 * Q (loop r s) (spin s p.1) =
      mult r s p.1 ^ 2 * (p.1 ^ 2 * Q (1 + (r : ℂ)) p.1) := by
    rw [← scale_sq hr hb, mult, spin]
    ring
  rw [h, mul_pow]
  exact ⟨fun he => congrArg _ he, mul_left_cancel₀ (pow_ne_zero _ (mult_ne hr hb _ _))⟩

lemma spin_inner_one (h : ‖z‖ ≤ 1/4) : spin 1 z = z := by
  rw [spin, inner _ h, turn_one, one_mul]

lemma scale_inner_one (hr : 0 < r) (hb : r < 1/4) (h : ‖z‖ ≤ 1/4) :
    scale r 1 z = -1 := by
  rw [scale_same hr hb turn_one (spin_inner_one h), inner _ h, half_one]

lemma branches (hr : 0 < r) (hb : r < 1/4) :
    ∃ v : ℂ, v ^ 2 = Q (1 + (r : ℂ)) 0 ∧ v ≠ -v ∧ scale r 1 0 * v = -v := by
  let v := Complex.sqrt (Q (1 + (r : ℂ)) 0)
  have hs : v ^ 2 = Q (1 + (r : ℂ)) 0 := root_sq _
  have hn : Q (1 + (r : ℂ)) 0 ≠ 0 := by
    rw [show Q (1 + (r : ℂ)) 0 = 6 * (r : ℂ) by unfold Q; ring]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hr.ne')
  refine ⟨v, hs, ?_, ?_⟩
  · intro he
    have h : (2 : ℂ) * v = 0 := by rw [two_mul, ← sub_neg_eq_add, ← he, sub_self]
    have hv := (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact hn (by rw [← hs, hv, zero_pow (by decide)])
  · rw [scale_inner_one hr hb (by norm_num), neg_one_mul]

end
end OMA.S_mo_280634_c2

open OMA.S_mo_280634_c2

theorem OMA.solution : type_of% @OMA.S_mo_280634_c2.main := by
  intro r hr hb
  refine ⟨by rw [loop, turn_zero, one_mul], by rw [loop, turn_one, one_mul],
    transport_cont hr hb, ⟨back r, back_cont hr hb, back_spec hr hb⟩,
    ?_, carries hr hb, ?_, ?_, scale_cont hr hb, scale_sq hr hb, branches hr hb⟩
  · intro p
    rw [transport, spin_zero, scale_same hr hb turn_zero (spin_zero _)]
    simp [angle, turn_zero, half_zero]
  · intro p h
    rw [transport, spin_inner_one h, scale_inner_one hr hb h, inner _ h, turn_one,
      one_mul, neg_one_mul]
  · intro p h
    rw [transport, spin_outer _ h, scale_same hr hb turn_one (spin_outer _ h),
      outer _ h, turn_zero, half_zero, one_mul, one_mul]

