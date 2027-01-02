import OMAStatements.S_mo_202645_c2
open OMA.S_mo_202645_c2

private lemma twoNorm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 2)

private lemma integral {t : ℚ} (ht : Dyadic t) (h : ‖(t : ℚ_[2])‖ ≤ 1) :
    ∃ a : ℤ, t = a := by
  obtain ⟨k, b, hb⟩ := ht
  have hd : (2 : ℤ)^k ∣ b := by
    have he : (t : ℚ_[2]) * 2^k = b := by exact_mod_cast hb
    have hn : ‖(b : ℚ_[2])‖ ≤ (2 : ℝ)^(-(k : ℤ)) := by
      rw [← he, norm_mul, norm_pow, twoNorm, zpow_neg, zpow_natCast, inv_pow]
      exact mul_le_of_le_one_left (by positivity) h
    simpa using (Padic.norm_int_le_pow_iff_dvd (p := 2) b k).mp (by simpa using hn)
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, mul_right_cancel₀ (show (2 : ℚ)^k ≠ 0 by positivity) ?_⟩
  rw [hb, ha, mul_comm]
  push_cast
  ring

private lemma diff {s t : ℚ} (hs : Dyadic s) (ht : Dyadic t) : Dyadic (s - t) := by
  obtain ⟨k,a,ha⟩ := hs
  obtain ⟨l,b,hb⟩ := ht
  refine ⟨k+l, a*2^l - b*2^k, ?_⟩
  push_cast
  rw [← ha, ← hb, pow_add]
  ring

private lemma ball {a b : ℚ_[2]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le ha (by rwa [norm_neg]))

private lemma domain (x : ℝ) (y : ℚ_[2]) :
    ∃! t : ℚ, Dyadic t ∧ x - (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ ‖y - (t : ℚ_[2])‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖y‖ (show (1 : ℝ) < 2 by norm_num)
  let z : ℤ_[2] := ⟨y * 2^k, by
    rw [norm_mul, norm_pow, twoNorm, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hk.le⟩
  let u : ℚ := (z.appr k : ℚ) / 2^k
  have hu : ‖y - (u : ℚ_[2])‖ ≤ 1 := by
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (PadicInt.appr_spec k z)
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
    unfold u
    push_cast
    rw [← mul_div_cancel_right₀ y (show (2 : ℚ_[2])^k ≠ 0 by exact pow_ne_zero _ (by norm_num)),
      ← sub_div, norm_div, div_le_one (by exact norm_pos_iff.mpr (pow_ne_zero _ (by norm_num))), norm_pow, twoNorm, inv_pow]
    simpa [z, zpow_neg] using h
  let m := ⌊x - (u : ℝ)⌋
  let t : ℚ := u + m
  have ht : Dyadic t := by
    refine ⟨k, (z.appr k : ℤ) + m * 2^k, ?_⟩
    unfold t u
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    push_cast
    rfl
  have hx : x - (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    have hm := Int.floor_eq_iff.mp (show ⌊x - (u : ℝ)⌋ = m from rfl)
    simp only [Set.mem_Ico, t, Rat.cast_add, Rat.cast_intCast]
    constructor <;> linarith
  have hy : ‖y - (t : ℚ_[2])‖ ≤ 1 := by
    simpa [t, sub_add_eq_sub_sub] using ball hu (Padic.norm_int_le_one m)
  refine ⟨t, ⟨ht,hx,hy⟩, ?_⟩
  rintro s ⟨hs, ⟨hs₁,hs₂⟩, hsy⟩
  obtain ⟨a,ha⟩ := integral (diff hs ht) (by
    rw [Rat.cast_sub, show (s : ℚ_[2]) - t = (y - t) - (y - s) by ring]
    exact ball hy hsy)
  have he : (s : ℝ) - t = a := by exact_mod_cast ha
  obtain ⟨ht₁,ht₂⟩ := hx
  have h₁ : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith)
  have h₂ : a < (1 : ℤ) := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
  rw [show a = 0 by omega, Int.cast_zero] at ha
  exact sub_eq_zero.mp ha

private lemma scale {t : ℚ} (ht : Dyadic t) (b : ℤ) : Dyadic (t * b) := by
  obtain ⟨k,a,ha⟩ := ht
  refine ⟨k,a*b,?_⟩
  rw [mul_right_comm, ha, Int.cast_mul]

theorem OMA.solution : type_of% @OMA.S_mo_202645_c2.main := by
  refine ⟨domain, ?_⟩
  intro n d j _hn hd hj hratio
  have hd' : (d : ℚ_[2]) ≠ 0 := by exact_mod_cast hd
  have hdpos := norm_pos_iff.mpr hd'
  let y : ℚ_[2] := -(n : ℚ_[2]) / d / 2
  have hy : ‖y‖ = (2 : ℝ)^(j+1) := by
    unfold y
    rw [norm_div, norm_div, norm_neg, hratio, mul_div_cancel_right₀ _ hdpos.ne',
      twoNorm, div_inv_eq_mul, pow_succ]
  obtain ⟨t, ⟨ht, ⟨hl,hu⟩, he⟩, _⟩ := domain (1/2) y
  have htn : ‖(t : ℚ_[2])‖ = (2 : ℝ)^(j+1) := by
    have h : 1 < ‖y‖ := by rw [hy]; exact one_lt_pow₀ (by norm_num) (by omega)
    exact (Padic.norm_eq_of_norm_sub_lt_left (he.trans_lt h)).symm.trans hy
  have hstrict : (t : ℝ) < 1/2 := by
    refine lt_of_le_of_ne (by linarith) ?_
    intro h
    have ht' : t = 1/2 := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact h
    rw [ht', Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, norm_div, norm_one, twoNorm,
      div_inv_eq_mul, one_mul, pow_succ] at htn
    have := one_lt_pow₀ (show (1 : ℝ) < 2 by norm_num) hj.ne'
    linarith
  obtain ⟨q,hq⟩ := integral (scale ht ((2 : ℤ)^(j+1))) (by
    push_cast
    rw [norm_mul, htn, norm_pow, twoNorm, inv_pow, mul_inv_cancel₀ (by positivity)])
  push_cast at hq
  have hqr : (t : ℝ) * 2^(j+1) = q := by exact_mod_cast hq
  have hb : |q| < (2 : ℤ)^j := by
    rw [pow_succ] at hqr
    have h : |(q : ℝ)| < (2 : ℝ)^j := by
      rw [abs_lt]
      constructor
      · nlinarith [mul_lt_mul_of_pos_right hu (show (0 : ℝ) < 2^j by positivity)]
      · nlinarith [mul_lt_mul_of_pos_right hstrict (show (0 : ℝ) < 2^j by positivity)]
    exact_mod_cast h
  let w : ℚ := n + t * (2*d : ℤ)
  have hw : Dyadic w := by
    have h := diff (show Dyadic (n : ℚ) from ⟨0,n,by simp⟩) (scale ht (-(2*d)))
    simpa [w, sub_neg_eq_add] using h
  have hwlt : ‖(w : ℚ_[2])‖ < ‖(d : ℚ_[2])‖ := by
    have heq : (w : ℚ_[2]) = -(y - t) * 2 * d := by
      unfold w y
      push_cast
      field_simp
      <;> ring
    rw [heq, norm_mul, norm_mul, norm_neg, twoNorm]
    exact mul_lt_of_lt_one_left hdpos (by linarith)
  obtain ⟨r,hr⟩ := integral hw (hwlt.le.trans (Padic.norm_int_le_one d))
  refine ⟨q,r,hb,?_,by simpa [hr] using hwlt⟩
  rw [← hr, ← hq, pow_succ]
  unfold w
  push_cast
  field_simp
  <;> ring
