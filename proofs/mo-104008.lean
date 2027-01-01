import OMAStatements.S_mo_104008

namespace MO104008

open OMA.S_mo_104008

private lemma poissonPMF_nonneg {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 0 ≤ poissonPMF α k := by
  unfold poissonPMF
  positivity

private lemma poissonPMF_succ (α : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * poissonPMF α (k + 1) = α * poissonPMF α k := by
  unfold poissonPMF
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma summable_poissonPMF (α : ℝ) : Summable (poissonPMF α) := by
  have h : poissonPMF α = fun k => Real.exp (-α) * (α ^ k / k.factorial) := by
    ext k; unfold poissonPMF; ring
  rw [h]
  exact (Real.summable_pow_div_factorial α).mul_left (Real.exp (-α))

private lemma tsum_poissonPMF (α : ℝ) : ∑' k : ℕ, poissonPMF α k = 1 := by
  have h : poissonPMF α = fun k => Real.exp (-α) * (α ^ k / k.factorial) := by
    ext k; unfold poissonPMF; ring
  rw [h, (Real.summable_pow_div_factorial α).tsum_mul_left]
  have hexp : ∑' k : ℕ, α ^ k / (k.factorial : ℝ) = Real.exp α := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos α).ne']

private lemma summable_mul_poissonPMF (α : ℝ) :
    Summable (fun k : ℕ => (k : ℝ) * poissonPMF α k) := by
  rw [← summable_nat_add_iff 1]
  simpa only [Nat.cast_add, Nat.cast_one, poissonPMF_succ] using
    (summable_poissonPMF α).mul_left α

private lemma tsum_mul_poissonPMF (α : ℝ) :
    ∑' k : ℕ, (k : ℝ) * poissonPMF α k = α := by
  rw [(summable_mul_poissonPMF α).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, poissonPMF_succ,
    tsum_mul_left, tsum_poissonPMF, mul_one]

private lemma summable_prod_poissonPMF (lam μ : ℝ) :
    Summable (fun p : ℕ × ℕ => poissonPMF lam p.1 * poissonPMF μ p.2) :=
  summable_mul_of_summable_norm (summable_poissonPMF lam).norm (summable_poissonPMF μ).norm

private lemma summable_prod_fst (lam μ : ℝ) :
    Summable (fun p : ℕ × ℕ => (p.1 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2) :=
  summable_mul_of_summable_norm (summable_mul_poissonPMF lam).norm (summable_poissonPMF μ).norm

private lemma summable_prod_snd (lam μ : ℝ) :
    Summable (fun p : ℕ × ℕ => (p.2 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  have hs := summable_mul_of_summable_norm (summable_poissonPMF lam).norm (summable_mul_poissonPMF μ).norm
  exact hs.congr (fun p => by ring)

private lemma summable_prod_bd {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    {c : ℕ × ℕ → ℝ} (hc : ∀ p, |c p| ≤ 1) :
    Summable (fun p : ℕ × ℕ => c p * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine Summable.of_norm_bounded (summable_prod_poissonPMF lam μ) (fun p => ?_)
  have hw : 0 ≤ poissonPMF lam p.1 * poissonPMF μ p.2 :=
    mul_nonneg (poissonPMF_nonneg hlam _) (poissonPMF_nonneg hμ _)
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_left hw (hc p)

private lemma summable_prod_absDiff {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    Summable (fun p : ℕ × ℕ => |(p.1 : ℝ) - (p.2 : ℝ)| * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine Summable.of_norm_bounded ((summable_prod_fst lam μ).add (summable_prod_snd lam μ))
    (fun p => ?_)
  have hw : 0 ≤ poissonPMF lam p.1 * poissonPMF μ p.2 :=
    mul_nonneg (poissonPMF_nonneg hlam _) (poissonPMF_nonneg hμ _)
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hw]
  rw [← add_mul, ← add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa using abs_sub (p.1 : ℝ) (p.2 : ℝ)) hw

private lemma summable_prod_ite_snd (lam μ : ℝ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Summable (fun p : ℕ × ℕ => (if P p then (p.2 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine ((summable_prod_snd lam μ).indicator {p | P p}).congr fun x => ?_
  by_cases h : P x <;> simp [Set.indicator,h]

private lemma summable_prod_ite_fst (lam μ : ℝ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Summable (fun p : ℕ × ℕ => (if P p then (p.1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine ((summable_prod_fst lam μ).indicator {p | P p}).congr fun x => ?_
  by_cases h : P x <;> simp [Set.indicator,h]

private noncomputable def evProb (P : ℕ × ℕ → Prop) [DecidablePred P] (lam μ : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, (if P p then (1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2

private lemma summable_evProb (P : ℕ × ℕ → Prop) [DecidablePred P] {lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    Summable (fun p : ℕ × ℕ => (if P p then (1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) :=
  summable_prod_bd hlam hμ (fun p => by split_ifs <;> norm_num)

private lemma tsum_ylt (lam μ : ℝ) :
    (∑' p : ℕ × ℕ, (if p.1 < p.2 then (p.2 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) =
      μ * evProb (fun p => p.1 ≤ p.2) lam μ := by
  let J : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2+1)
  have hi : Function.Injective J := by
    intro p q h
    simp [J] at h
    exact Prod.ext h.1 h.2
  rw [← hi.tsum_eq, evProb, ← tsum_mul_left]
  · refine tsum_congr fun ⟨x,y⟩ => ?_
    simp only [J, Nat.cast_succ, Nat.lt_succ_iff]
    split_ifs
    · linear_combination poissonPMF lam x * poissonPMF_succ μ y
    · simp
  · rintro ⟨x, _|y⟩ h
    · simp [Function.mem_support] at h
    · exact ⟨(x,y),rfl⟩

private lemma tsum_xlt (lam μ : ℝ) :
    (∑' p : ℕ × ℕ, (if p.1 < p.2 then (p.1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) =
      lam * evProb (fun p => p.1 + 1 < p.2) lam μ := by
  let J : ℕ × ℕ → ℕ × ℕ := fun p => (p.1+1, p.2)
  have hi : Function.Injective J := by
    intro p q h
    simp [J] at h
    exact Prod.ext h.1 h.2
  rw [← hi.tsum_eq, evProb, ← tsum_mul_left]
  · refine tsum_congr fun ⟨x,y⟩ => ?_
    simp only [J, Nat.cast_succ, Nat.lt_succ_iff]
    split_ifs
    · linear_combination poissonPMF μ y * poissonPMF_succ lam x
    · simp
  · rintro ⟨_|x, y⟩ h
    · simp [Function.mem_support] at h
    · exact ⟨(x,y),rfl⟩

private lemma tsum_evProb_eq (lam μ : ℝ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.1 = p.2) lam μ = ∑' n : ℕ, poissonPMF lam n * poissonPMF μ n := by
  unfold evProb
  rw [(summable_evProb (fun p => p.1 = p.2) hlam hμ).tsum_prod]
  refine tsum_congr (fun x => ?_)
  simp [ite_mul]

private lemma tsum_evProb_succ (lam μ : ℝ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.2 = p.1 + 1) lam μ = ∑' n : ℕ, poissonPMF lam n * poissonPMF μ (n + 1) := by
  unfold evProb
  rw [(summable_evProb (fun p => p.2 = p.1 + 1) hlam hμ).tsum_prod]
  refine tsum_congr (fun x => ?_)
  simp [ite_mul]

private lemma evProb_part {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.2 < p.1) lam μ + evProb (fun p => p.1 = p.2) lam μ +
      evProb (fun p => p.1 < p.2) lam μ = 1 := by
  have hgt := summable_evProb (fun p => p.2 < p.1) hlam hμ
  have hlt := summable_evProb (fun p => p.1 < p.2) hlam hμ
  have heq := summable_evProb (fun p => p.1 = p.2) hlam hμ
  have hprod := tsum_mul_tsum_of_summable_norm (summable_poissonPMF lam).norm (summable_poissonPMF μ).norm
  rw [tsum_poissonPMF, tsum_poissonPMF, mul_one] at hprod
  trans ∑' p : ℕ × ℕ, poissonPMF lam p.1 * poissonPMF μ p.2
  · unfold evProb
    rw [← hgt.tsum_add heq, ← (hgt.add heq).tsum_add hlt]
    refine tsum_congr (fun p => ?_)
    split_ifs <;> first | omega | simp
  · exact hprod.symm

private lemma evProb_le_eq {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.1 ≤ p.2) lam μ =
      evProb (fun p => p.1 = p.2) lam μ + evProb (fun p => p.1 < p.2) lam μ := by
  have heq := summable_evProb (fun p => p.1 = p.2) hlam hμ
  have hlt := summable_evProb (fun p => p.1 < p.2) hlam hμ
  unfold evProb
  rw [← heq.tsum_add hlt]
  refine tsum_congr (fun p => ?_)
  split_ifs <;> first | omega | simp

private lemma evProb_lt_eq {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.1 < p.2) lam μ =
      evProb (fun p => p.1 + 1 < p.2) lam μ + evProb (fun p => p.2 = p.1 + 1) lam μ := by
  have hlt2 := summable_evProb (fun p => p.1 + 1 < p.2) hlam hμ
  have hsucc := summable_evProb (fun p => p.2 = p.1 + 1) hlam hμ
  unfold evProb
  rw [← hlt2.tsum_add hsucc]
  refine tsum_congr (fun p => ?_)
  split_ifs <;> first | omega | simp

private lemma general_id {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    absDiffExpectation lam μ =
      (lam - μ) * (∑' x : ℕ, ∑' y : ℕ,
        (if y < x then (1 : ℝ) else if x < y then -1 else 0) *
          poissonPMF lam x * poissonPMF μ y) +
      (lam + μ) * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ n) +
      lam * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ (n + 1)) +
      μ * (∑' n : ℕ, poissonPMF lam (n + 1) * poissonPMF μ n) := by
  have hAbs := summable_prod_absDiff hlam hμ
  have hx := summable_prod_fst lam μ
  have hy := summable_prod_snd lam μ
  have hgt := summable_evProb (fun p => p.2 < p.1) hlam hμ
  have hlt := summable_evProb (fun p => p.1 < p.2) hlam hμ
  have hylt := summable_prod_ite_snd lam μ (fun p => p.1 < p.2)
  have hxlt := summable_prod_ite_fst lam μ (fun p => p.1 < p.2)
  have hsum_x : ∑' p : ℕ × ℕ, (p.1 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 = lam := by
    have hprod := tsum_mul_tsum_of_summable_norm (summable_mul_poissonPMF lam).norm (summable_poissonPMF μ).norm
    rw [tsum_mul_poissonPMF, tsum_poissonPMF, mul_one] at hprod
    exact hprod.symm
  have hsum_y : ∑' p : ℕ × ℕ, (p.2 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 = μ := by
    have hprod := tsum_mul_tsum_of_summable_norm (summable_poissonPMF lam).norm (summable_mul_poissonPMF μ).norm
    rw [tsum_poissonPMF, tsum_mul_poissonPMF, one_mul] at hprod
    trans ∑' p : ℕ × ℕ, poissonPMF lam p.1 * ((p.2 : ℝ) * poissonPMF μ p.2)
    · refine tsum_congr (fun p => by ring)
    · exact hprod.symm
  have hdiff_exp : absDiffExpectation lam μ =
      (lam - μ) + 2 * (μ * evProb (fun p => p.1 ≤ p.2) lam μ -
        lam * evProb (fun p => p.1 + 1 < p.2) lam μ) := by
    unfold absDiffExpectation
    rw [← hAbs.tsum_prod]
    have hsplit : (fun p : ℕ × ℕ => |(p.1 : ℝ) - (p.2 : ℝ)| * poissonPMF lam p.1 * poissonPMF μ p.2) =
        fun p => ((p.1 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 -
          (p.2 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2) +
          2 * ((if p.1 < p.2 then (p.2 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2 -
            (if p.1 < p.2 then (p.1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
      funext p
      by_cases hxy : p.1 < p.2
      · have hle' : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hxy.le
        rw [abs_of_nonpos (sub_nonpos.mpr hle')]
        simp only [hxy, ↓reduceIte]; ring
      · have hle' : (p.2 : ℝ) ≤ p.1 := by exact_mod_cast (not_lt.mp hxy)
        rw [abs_of_nonneg (sub_nonneg.mpr hle')]
        simp only [hxy, ↓reduceIte]; ring
    rw [hsplit, (hx.sub hy).tsum_add ((hylt.sub hxlt).mul_left 2), hx.tsum_sub hy,
      (hylt.sub hxlt).tsum_mul_left 2, hylt.tsum_sub hxlt, hsum_x, hsum_y,
      tsum_ylt lam μ, tsum_xlt lam μ]
  have hsign : (∑' x : ℕ, ∑' y : ℕ,
      (if y < x then (1 : ℝ) else if x < y then -1 else 0) * poissonPMF lam x * poissonPMF μ y) =
      evProb (fun p => p.2 < p.1) lam μ - evProb (fun p => p.1 < p.2) lam μ := by
    have hsb : Summable (fun p : ℕ × ℕ =>
        (if p.2 < p.1 then (1 : ℝ) else if p.1 < p.2 then -1 else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) :=
      summable_prod_bd hlam hμ (fun p => by split_ifs <;> norm_num)
    unfold evProb
    rw [← hsb.tsum_prod, ← hgt.tsum_sub hlt]
    refine tsum_congr (fun p => ?_)
    split_ifs <;> first | omega | simp
  have hsymm : lam * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ (n + 1)) =
      μ * (∑' n : ℕ, poissonPMF lam (n + 1) * poissonPMF μ n) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    linear_combination poissonPMF lam (n+1) * poissonPMF_succ μ n -
      poissonPMF μ (n+1) * poissonPMF_succ lam n
  rw [hdiff_exp, hsign, ← tsum_evProb_eq lam μ hlam hμ, ← hsymm, ← tsum_evProb_succ lam μ hlam hμ]
  have hpart := evProb_part hlam hμ
  have hle_eq := evProb_le_eq hlam hμ
  have hlt_eq := evProb_lt_eq hlam hμ
  conv_lhs => rw [← mul_one (lam - μ), ← hpart]
  rw [hle_eq, hlt_eq]
  ring

private lemma tsum_bessel_eq (lam : ℝ) (k : ℕ) :
    ∑' n : ℕ, poissonPMF lam n * poissonPMF lam (n + k) =
      Real.exp (-2 * lam) * modifiedBesselI k (2 * lam) := by
  unfold modifiedBesselI
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold poissonPMF
  rw [mul_div_cancel_left₀ lam two_ne_zero, show -2 * lam = -lam + -lam by ring,
    Real.exp_add, show 2*n+k = n+(n+k) by omega, pow_add]
  ring

end MO104008

theorem OMA.solution : type_of% @OMA.S_mo_104008.main := by
  refine ⟨fun lam μ hlam hμ => MO104008.general_id hlam hμ, fun lam hlam => ?_⟩
  have hg := MO104008.general_id hlam hlam
  have hb0 := MO104008.tsum_bessel_eq lam 0
  have hb1 := MO104008.tsum_bessel_eq lam 1
  have hcomm : (∑' n : ℕ, OMA.S_mo_104008.poissonPMF lam (n + 1) * OMA.S_mo_104008.poissonPMF lam n) =
      ∑' n : ℕ, OMA.S_mo_104008.poissonPMF lam n * OMA.S_mo_104008.poissonPMF lam (n + 1) := by
    refine tsum_congr (fun n => mul_comm _ _)
  simp only [Nat.add_zero] at hb0
  rw [hg, sub_self, zero_mul, zero_add, hcomm, hb0, hb1]
  ring
