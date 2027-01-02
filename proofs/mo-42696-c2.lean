import OMAStatements.S_mo_42696_c2

open Complex Filter Topology HurwitzZeta OMA.S_mo_42696_c2

namespace MO42696

variable {q : ℂ} {Z A C : ℂ → ℂ}

private lemma log_two_ne : log 2 ≠ 0 := by
  intro h
  have e := Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)
  rw [h, Complex.exp_zero] at e
  norm_num at e

private lemma scaled {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    1 / (2 * x) ^ s = (2 : ℂ) ^ (-s) * (1 / x ^ s) := by
  have h : log (2 * x) = log 2 + log x := by
    simpa only [ofReal_ofNat, ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] using
      log_ofReal_mul (by norm_num : (0 : ℝ) < 2) hx
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [cpow_neg, cpow_def_of_ne_zero (mul_ne_zero h2 hx),
    cpow_def_of_ne_zero h2, cpow_def_of_ne_zero hx, h, add_mul, Complex.exp_add,
    one_div, one_div, mul_inv]

/- 在绝对收敛半平面，把级数按奇偶分开。 -/
private lemma series_dup (hZ : IsHurwitz q Z) (hA : IsHurwitz (q / 2) A)
    (hC : IsHurwitz ((q + 1) / 2) C) (s : ℂ) (hs : 1 < s.re) :
    Z s = (2 : ℂ) ^ (-s) * (C s + A s) := by
  let f := fun n : ℕ ↦ 1 / (n + q : ℂ) ^ s
  have he : HasSum (fun n : ℕ ↦ f (2 * n)) ((2 : ℂ) ^ (-s) * A s) := by
    convert! (hA.2.2.2 s hs).mul_left ((2 : ℂ) ^ (-s)) using 1
    funext n
    dsimp [f]
    rw [← scaled (hA.1 n) s]
    push_cast
    ring_nf
  have ho : HasSum (fun n : ℕ ↦ f (2 * n + 1)) ((2 : ℂ) ^ (-s) * C s) := by
    convert! (hC.2.2.2 s hs).mul_left ((2 : ℂ) ^ (-s)) using 1
    funext n
    dsimp [f]
    rw [← scaled (hC.1 n) s]
    push_cast
    ring_nf
  rw [add_comm (C s), mul_add]
  exact (hZ.2.2.2 s hs).unique (HasSum.even_add_odd (f := f) he ho)

private lemma regular_diff (hZ : IsHurwitz q Z) : Differentiable ℂ (regular Z) := by
  have hd (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ (regular Z) s := by
    refine (((hasDerivAt_id' s).differentiableAt.sub_const 1).mul
      (hZ.2.1 s hs)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact if_neg ht
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using hd t ht
    · rw [continuousAt_iff_punctured_nhds, show regular Z 1 = 1 by simp [regular]]
      refine hZ.2.2.1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (if_neg ht).symm
  · exact hd s hs

private lemma norm_diff (hZ : IsHurwitz q Z) : Differentiable ℂ (normalized Z) := by
  have hd : Differentiable ℂ (fun s : ℂ ↦ 1 - s + 1) := by fun_prop
  exact (regular_diff hZ).neg.mul (differentiable_one_div_Gamma.comp hd)

private lemma power_deriv (s : ℂ) :
    HasDerivAt (fun t : ℂ ↦ (2 : ℂ) ^ (-t)) ((2 : ℂ) ^ (-s) * log 2 * (-1)) s :=
  (hasDerivAt_id' s).neg.const_cpow (Or.inl (by norm_num))

/- 整函数恒等原理使倍乘公式同时覆盖 s = 1 和 Gamma 的所有极点。 -/
private lemma norm_dup (hZ : IsHurwitz q Z) (hA : IsHurwitz (q / 2) A)
    (hC : IsHurwitz ((q + 1) / 2) C) :
    normalized Z = fun s ↦ (2 : ℂ) ^ (-s) * (normalized C s + normalized A s) := by
  have hp : Differentiable ℂ (fun t : ℂ ↦ (2 : ℂ) ^ (-t)) :=
    fun t ↦ (power_deriv t).differentiableAt
  refine (analyticOnNhd_univ_iff_differentiable.mpr (norm_diff hZ)).eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr
      (hp.mul ((norm_diff hC).add (norm_diff hA)))) (z₀ := 2) ?_
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with s hs
  have hn : s ≠ 1 := by
    intro e
    subst s
    norm_num at hs
  simp only [normalized, regular, if_neg hn, series_dup hZ hA hC s hs]
  ring

private lemma difference_eq (hZ : IsHurwitz q Z) (hA : IsHurwitz (q / 2) A)
    (hC : IsHurwitz ((q + 1) / 2) C) (s : ℂ) :
    difference Z A C s = log 2 * normalized Z s := by
  have he := norm_dup hZ hA hC
  have hd := ((power_deriv s).mul (((norm_diff hC s).hasDerivAt).add
    (norm_diff hA s).hasDerivAt)).deriv
  have hd' : deriv (normalized Z) s =
      (2 : ℂ) ^ (-s) * log 2 * (-1) * (normalized C s + normalized A s) +
      (2 : ℂ) ^ (-s) * (deriv (normalized C) s + deriv (normalized A) s) := by
    rw [he]
    exact hd
  simp only [difference, psi, sub_add_cancel, hd', congrFun he s]
  ring

private lemma norm_eq (s : ℂ) (hs : s ≠ 1) :
    normalized Z s = Z s * (Gamma (1 - s))⁻¹ := by
  rw [normalized, regular, if_neg hs, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - s)]
  ring

private lemma norm_bern (z : ℂ) :
    normalized Z (1 - z) = -bern Z z * (Gamma (z + 1))⁻¹ := by
  simp only [normalized, bern, sub_sub_cancel]

/- 对 Bernoulli 函数的阶数求导，得到不涉及 q 的半参数的单点公式。 -/
private lemma single (hZ : IsHurwitz q Z) (z : ℂ) (hz : Gamma (z + 1) ≠ 0) :
    psi Z (-z) = (deriv (bern Z) z -
      (Real.eulerMascheroniConstant + digamma (z + 1)) * bern Z z) / Gamma (z + 1) := by
  have hb : Differentiable ℂ (bern Z) :=
    (regular_diff hZ).comp (show Differentiable ℂ (fun t : ℂ ↦ 1 - t) by fun_prop)
  have hg := differentiableAt_Gamma (z + 1) (fun m hm ↦ hz (by rw [hm, Gamma_neg_nat_eq_zero]))
  have hd := (((hb z).hasDerivAt.neg).mul
    ((hg.hasDerivAt.comp_add_const z 1).inv hz)).deriv
  have hl := ((norm_diff hZ (1 - z)).hasDerivAt.comp z
    ((hasDerivAt_id' z).const_sub 1)).deriv
  have he : (normalized Z ∘ (fun t : ℂ ↦ 1 - t)) =
      (-bern Z) * (fun t : ℂ ↦ Gamma (t + 1))⁻¹ := funext norm_bern
  rw [he] at hl
  rw [hd] at hl
  simp only [Pi.neg_apply, Pi.inv_apply, mul_neg, mul_one] at hl
  rw [psi, show -z + 1 = 1 - z by ring, norm_bern, digamma_def, logDeriv_apply]
  have ht := congrArg Neg.neg hl
  rw [neg_neg] at ht
  rw [← ht]
  field_simp
  ring

/- 由倒 Gamma 递推直接计算每个零点处的导数。 -/
private lemma inv_gamma_deriv (n : ℕ) :
    HasDerivAt (fun t : ℂ ↦ (Gamma t)⁻¹) ((-1 : ℂ) ^ n * n.factorial) (-(n : ℂ)) := by
  have he : (fun t : ℂ ↦ (Gamma t)⁻¹) =
      (fun t : ℂ ↦ t) * (fun t : ℂ ↦ (Gamma (t + 1))⁻¹) :=
    funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  induction n with
  | zero =>
    rw [he]
    push_cast
    have hd := (hasDerivAt_id' (0 : ℂ)).mul
      ((differentiable_one_div_Gamma (0 + 1)).hasDerivAt.comp_add_const 0 1)
    simpa using hd
  | succ n ih =>
    let x : ℂ := -((n + 1 : ℕ) : ℂ)
    have hx : x + 1 = -(n : ℂ) := by dsimp [x]; push_cast; ring
    rw [← hx] at ih
    have hd := (hasDerivAt_id' x).mul (ih.comp_add_const x 1)
    rw [he]
    convert! hd using 1
    rw [hx, Gamma_neg_nat_eq_zero, Nat.factorial_succ, pow_succ]
    dsimp [x]
    push_cast
    ring

private lemma integer_order (hZ : IsHurwitz q Z) (n : ℕ) (hn : 0 < n) :
    normalized Z (n + 1) = 0 ∧
    psi Z n = (-1 : ℂ) ^ (n + 1) * n.factorial * Z (n + 1) := by
  have hs : (n : ℂ) + 1 ≠ 1 := by simpa using (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0)
  have he : 1 - ((n : ℂ) + 1) = -(n : ℂ) := by ring
  have h0 : normalized Z (n + 1) = 0 := by
    rw [norm_eq _ hs, he, Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  refine ⟨h0, ?_⟩
  have hloc : normalized Z =ᶠ[𝓝 ((n : ℂ) + 1)]
      (Z * (fun t : ℂ ↦ (Gamma (1 - t))⁻¹)) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using norm_eq t ht
  have hi := inv_gamma_deriv n
  rw [← he] at hi
  have hd := ((hZ.2.1 _ hs).hasDerivAt.mul
    (hi.comp _ ((hasDerivAt_id' ((n : ℂ) + 1)).const_sub 1))).deriv
  rw [psi, h0, hloc.deriv_eq]
  rw [mul_zero, add_zero]
  refine hd.trans ?_
  simp only [Function.comp_apply, he, Gamma_neg_nat_eq_zero, inv_zero, pow_succ]
  ring

lemma connections (hZ : IsHurwitz q Z) (hA : IsHurwitz (q / 2) A)
    (hC : IsHurwitz ((q + 1) / 2) C) : Connections Z A C := by
  have hlog := log_two_ne
  have hd := difference_eq hZ hA hC
  refine ⟨hd, ?_, ?_, single hZ, ?_⟩
  · intro s hs
    have hn : s ≠ 1 := by
      intro h
      exact hs (by rw [h, sub_self, Gamma_zero])
    rw [hd, norm_eq s hn]
    field_simp
  · intro z hz
    rw [hd, norm_bern]
    field_simp
  · intro n hn
    obtain ⟨h0, hp⟩ := integer_order hZ n hn
    refine ⟨by rw [hd, h0, mul_zero], ?_, hp, ?_⟩
    · have he : difference Z A C = (fun s ↦ log 2 * normalized Z s) := funext hd
      rw [he, ((norm_diff hZ ((n : ℂ) + 1)).hasDerivAt.const_mul (log 2)).deriv,
        psi, h0, mul_zero, add_zero]
      field_simp
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hs : (n : ℂ) + 1 ≠ 1 := by simpa using hn'
      rw [hp, bern, show 1 - -(n : ℂ) = n + 1 by ring, regular, if_neg hs,
        add_sub_cancel_right, mul_div_cancel_left₀ _ hn']

lemma mathlib_hurwitz {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    IsHurwitz (x : ℂ) (hurwitzZeta x) := by
  refine ⟨?_, fun _ hs ↦ differentiableAt_hurwitzZeta _ hs, hurwitzZeta_residue_one _,
    fun _ hs ↦ hasSum_hurwitzZeta_of_one_lt_re ⟨hx.1.le, hx.2⟩ hs⟩
  intro n hn
  have hr := congrArg Complex.re hn
  simp only [add_re, natCast_re, ofReal_re, zero_re] at hr
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hx.1).ne' hr

end MO42696

open MO42696

theorem OMA.solution : type_of% @OMA.S_mo_42696_c2.main := by
  refine ⟨fun _ _ _ _ hZ hA hC ↦ connections hZ hA hC, ?_⟩
  intro q hq
  have hA := mathlib_hurwitz (x := q / 2) (by
    constructor <;> linarith [hq.1, hq.2])
  have hC := mathlib_hurwitz (x := (q + 1) / 2) (by
    constructor <;> linarith [hq.1, hq.2])
  push_cast at hA hC
  refine ⟨connections (mathlib_hurwitz hq) hA hC, ?_⟩
  intro k hk
  have hne : -(k : ℂ) ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [neg_re, natCast_re, one_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : (k : ℂ) + 1 ≠ 0 := by
    intro h
    apply hne
    linear_combination -h
  rw [bern, show 1 - ((k : ℂ) + 1) = -k by ring, regular, if_neg hne,
    hurwitzZeta_neg_nat hk ⟨hq.1.le, hq.2⟩]
  field_simp
  ring
