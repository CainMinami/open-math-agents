import OMAStatements.S_mo_291727_c2

open NumberField Filter Topology OMA.S_mo_291727_c2

variable {F : Type} [Field F] [NumberField F]

private lemma norm_gt (p : Place F) : 1 < (Ideal.absNorm p.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p

private lemma factor_gt (p : Place F) {s : ℝ} (hs : 0 < s) : 1 < localZeta p s := by
  have h := Real.one_lt_rpow (norm_gt p) hs
  exact (one_lt_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))).mpr
    (sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans h)))

private lemma factor_pos (p : Place F) {s : ℝ} (hs : 0 < s) : 0 < localZeta p s :=
  zero_lt_one.trans (factor_gt p hs)

private lemma factor_le (p : Place F) {s : ℝ} (hs : 1 < s) :
    localZeta p s ≤ localZeta p 1 := by
  have h := Real.one_lt_rpow (norm_gt p) (show (0 : ℝ) < 1 from zero_lt_one)
  exact inv_anti₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))
    (sub_le_sub_left (inv_anti₀ (zero_lt_one.trans h)
      (Real.rpow_lt_rpow_of_exponent_lt (norm_gt p) hs).le) _)

private lemma ratio_pos (p : Place F) {s : ℝ} (hs : 0 < s) : 0 < ratio p s :=
  div_pos (factor_pos p hs) (factor_pos p (by norm_num))

private lemma ratio_lim (p : Place F) :
    Tendsto (ratio p) (𝓝[>] 1) (𝓝 (ratio p 1)) := by
  have h := Real.one_lt_rpow (norm_gt p) (show (0 : ℝ) < 1 from zero_lt_one)
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hp := (tendsto_const_nhds (x := (Ideal.absNorm p.asIdeal : ℝ))).rpow hid
    (Or.inr zero_lt_one)
  exact ((tendsto_const_nhds.sub (hp.inv₀ (zero_lt_one.trans h).ne')).inv₀
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).ne').div_const _

theorem OMA.solution : type_of% @OMA.S_mo_291727_c2.main := by
  classical
  intro K _ _ euler
  let Z := fun s : ℝ => (dedekindZeta K s).re
  let R := dedekindZeta_residue K
  have hR : 0 < R := dedekindZeta_residue_pos K
  have pole : Tendsto (fun s : ℝ => (s - 1) * Z s) (𝓝[>] 1) (𝓝 R) := by
    simpa [Function.comp_def, Complex.mul_re, Z, R] using
      (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have e2 : HasProd (fun p : Place K => localZeta p 2) (Z 2) := euler 2 (by norm_num)
  have zpos : 0 < Z 2 := by
    apply zero_lt_one.trans_le
    exact ge_of_tendsto e2 (Eventually.of_forall fun S =>
      Finset.one_le_prod fun p _ => (factor_gt p (by norm_num)).le)
  have prodRatio (s : ℝ) (hs : 1 < s) :
      HasProd (fun p : Place K => ratio p s) (Z s / Z 2) :=
    (euler s hs).div₀ e2 zpos.ne'
  let c := fun p : Place K => (localZeta p 1)⁻¹ * ratio p 1
  have hc : HasProd c (Z 2)⁻¹ := by
    have eq : c = fun p : Place K => (localZeta p 2)⁻¹ := by
      funext p
      simp only [c, ratio, div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ (factor_pos p zero_lt_one).ne', one_mul]
    rw [eq]
    exact e2.inv₀ zpos.ne'
  let A := R * ∏' p, c p
  have ha : A = R / Z 2 := by rw [show A = R * ∏' p, c p from rfl, hc.tprod_eq, div_eq_mul_inv]
  have apos : 0 < A := ha.symm ▸ div_pos hR zpos
  have reg : Tendsto (fun s : ℝ => (s - 1) * ∏' p : Place K, ratio p s)
      (𝓝[>] 1) (𝓝 A) := by
    rw [ha]
    apply (pole.div_const (Z 2)).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [(prodRatio s hs).tprod_eq, mul_div_assoc]
  refine ⟨?_, ?_, ?_, ?_, apos, reg, ?_⟩
  · refine tendsto_atTop.2 fun b => ?_
    have small : Tendsto (fun s : ℝ => (s - 1) * b) (𝓝[>] 1) (𝓝 0) := by
      simpa using (((show Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) from
        nhdsWithin_le_nhds).sub_const 1).mul_const b)
    have right : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
    obtain ⟨s, hs, hb⟩ := (right.and (small.eventually_lt reg apos)).exists
    have hs' : 1 < s := hs
    have big := lt_of_mul_lt_mul_left hb (sub_nonneg.mpr hs'.le)
    rw [(prodRatio s hs').tprod_eq] at big
    have lim : Tendsto (fun S : Finset (Place K) => ∏ p ∈ S, ratio p s)
        atTop (𝓝 (Z s / Z 2)) := prodRatio s hs'
    filter_upwards [lim.eventually (lt_mem_nhds big)] with S hS
    exact le_trans (le_of_lt hS) (Finset.prod_le_prod
      (fun p _ => (ratio_pos p (zero_lt_one.trans hs')).le)
      (fun p _ => div_le_div_of_nonneg_right (factor_le p hs')
        (factor_pos p (by norm_num)).le))
  · apply pole.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [(euler s hs).tprod_eq]
  · simpa [Z] using hc
  · simpa [Z] using ha
  · intro q
    constructor
    · exact ne_of_lt (show c q < ratio q 1 from
        mul_lt_of_lt_one_left (ratio_pos q zero_lt_one)
          (inv_lt_one_of_one_lt₀ (factor_gt q zero_lt_one)))
    · apply (reg.div (ratio_lim q) (ratio_pos q zero_lt_one).ne').congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h := (prodRatio s hs).div₀ (hasProd_ite_eq q (ratio q s))
        (ratio_pos q (zero_lt_one.trans hs)).ne'
      have eq : (fun p : Place K => if p = q then 1 else ratio p s) =
          (fun p => ratio p s / (if p = q then ratio q s else 1)) := by
        funext p
        by_cases hp : p = q
        · subst p
          simp [(ratio_pos q (zero_lt_one.trans hs)).ne']
        · simp [hp]
      rw [Pi.div_apply, eq, h.tprod_eq, (prodRatio s hs).tprod_eq, mul_div_assoc]
