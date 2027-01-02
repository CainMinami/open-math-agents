import OMAStatements.S_arxiv_2512_19421_c2
import Mathlib

namespace P251219421

open Set OMA.S_arxiv_2512_19421_c2 Filter Topology

lemma pw_mul (q a b : ℝ) : pw q (a * b) = pw q a * pw q b := by
  simp only [pw, abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]; ring

lemma pw_eq_zero {q a : ℝ} : pw q a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra h0
    have : 0 < |a| ^ (q - 2) := Real.rpow_pos_of_pos (abs_pos.mpr h0) _
    exact (mul_ne_zero this.ne' h0) h
  · rintro rfl; simp [pw]

lemma abs_pw {q : ℝ} (hq : 1 < q) (a : ℝ) : |pw q a| = |a| ^ (q - 1) := by
  by_cases h : a = 0
  · subst h; simp [pw, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · have h0 : 0 < |a| := abs_pos.mpr h
    rw [pw, abs_mul, abs_of_nonneg (by positivity), show q - 1 = (q - 2) + 1 by ring,
      Real.rpow_add_one h0.ne']

lemma pw_nonneg {q a : ℝ} (hq : 1 < q) (ha : 0 ≤ a) : pw q a = a ^ (q - 1) := by
  rw [← abs_of_nonneg (show 0 ≤ pw q a by unfold pw; positivity), abs_pw hq, abs_of_nonneg ha]

lemma abs_eq {q : ℝ} (hq : 1 < q) (a : ℝ) {e : ℝ} : |a| ^ e = |pw q a| ^ (e / (q - 1)) := by
  rw [abs_pw hq, ← Real.rpow_mul (abs_nonneg a)]
  congr 1; field_simp [show q - 1 ≠ 0 by linarith]

lemma sign_pw {p q : ℝ} (hp : 1 < p) {a : ℝ} (ha : a ≠ 0) :
    ((SignType.sign (pw q a) : SignType) : ℝ) * pw p a = |a| ^ (p - 1) := by
  have h1 : 0 < |a| ^ (q - 2) := Real.rpow_pos_of_pos (abs_pos.mpr ha) _
  have h2 : SignType.sign (pw q a) = SignType.sign a := by
    rw [pw, sign_mul, sign_pos h1, one_mul]
  have h3 : ((SignType.sign a : SignType) : ℝ) * a = |a| := sign_mul_self a
  have h4 : 0 < |a| := abs_pos.mpr ha
  rw [h2, pw, mul_left_comm, h3, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one h4.ne']

/-- The derivative of a power of `|T|` from the equation. -/
lemma deriv_abs {p q κ : ℝ} (hp : 1 < p) (hq : 1 < q) {T : ℝ → ℝ} {t : ℝ}
    (hT : HasDerivAt (fun τ => pw q (T τ)) (κ * pw p (T t)) t) (h0 : T t ≠ 0) (e : ℝ) :
    HasDerivAt (fun τ => |T τ| ^ e) (e / (q - 1) * κ * |T t| ^ (e - (q - p))) t := by
  have hy : pw q (T t) ≠ 0 := fun h => h0 (pw_eq_zero.mp h)
  have h1 := (hasDerivAt_abs hy).comp t hT
  have h2 := h1.rpow_const (p := e / (q - 1)) (Or.inl (abs_ne_zero.mpr hy))
  have h3 : (fun τ => |T τ| ^ e) = fun τ => (abs ∘ fun τ => pw q (T τ)) τ ^ (e / (q - 1)) := by
    funext τ; exact abs_eq hq _
  rw [h3]
  refine h2.congr_deriv ?_
  have hpos : 0 < |T t| := abs_pos.mpr h0
  have h4 := sign_pw (q := q) hp h0
  have h5 : |pw q (T t)| ^ (e / (q - 1) - 1) * |T t| ^ (p - 1) = |T t| ^ (e - (q - p)) := by
    rw [abs_pw hq, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    congr 1; field_simp [show q - 1 ≠ 0 by linarith]; ring
  simp only [Function.comp]
  rw [← h5, ← h4]; ring

/-- A continuous nonnegative function with derivative at most `M` where it is not zero is Lipschitz. -/
lemma lip_half {g g' : ℝ → ℝ} {M s t : ℝ} (hst : s ≤ t) (hc : ContinuousOn g (Icc s t))
    (h0 : ∀ x ∈ Icc s t, 0 ≤ g x) (hd : ∀ x ∈ Icc s t, g x ≠ 0 → HasDerivAt g (g' x) x)
    (hM : 0 ≤ M) (hb : ∀ x ∈ Icc s t, g x ≠ 0 → |g' x| ≤ M) : |g t - g s| ≤ M * (t - s) := by
  have mvt : ∀ u v, s ≤ u → u ≤ v → v ≤ t → (∀ x ∈ Ioo u v, g x ≠ 0) →
      |g v - g u| ≤ M * (v - u) := by
    intro u v hu huv hv hne
    rcases huv.eq_or_lt with rfl | huv'
    · simp
    have hsub : Icc u v ⊆ Icc s t := Icc_subset_Icc hu hv
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope g g' huv' (hc.mono hsub)
      (fun x hx => hd x (hsub (Ioo_subset_Icc_self hx)) (hne x hx))
    have h1 := hb c (hsub (Ioo_subset_Icc_self hc1)) (hne c hc1)
    have h2 : 0 < v - u := by linarith
    rw [hc2, abs_div, abs_of_pos h2, div_le_iff₀ h2] at h1
    exact h1
  by_cases hz : ∃ r ∈ Icc s t, g r = 0
  · have hcl : IsCompact (Icc s t ∩ g ⁻¹' {0}) :=
      isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
    have hne : (Icc s t ∩ g ⁻¹' {0}).Nonempty := by
      obtain ⟨r, h1, h2⟩ := hz; exact ⟨r, h1, h2⟩
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := hcl.exists_isGreatest hne
    obtain ⟨l, ⟨hl1, hl2⟩, hl3⟩ := hcl.exists_isLeast hne
    have hr2' : g r = 0 := hr2
    have hl2' : g l = 0 := hl2
    have a1 := mvt r t hr1.1 hr1.2 le_rfl (fun x hx h => by
      have := hr3 ⟨⟨hr1.1.trans hx.1.le, hx.2.le⟩, h⟩
      linarith [hx.1])
    have a2 := mvt s l le_rfl hl1.1 hl1.2 (fun x hx h => by
      have := hl3 ⟨⟨hx.1.le, hx.2.le.trans hl1.2⟩, h⟩
      linarith [hx.2])
    rw [hr2', sub_zero] at a1
    rw [hl2', zero_sub, abs_neg] at a2
    have b1 := h0 t ⟨hst, le_rfl⟩
    have b2 := h0 s ⟨le_rfl, hst⟩
    rw [abs_of_nonneg b1] at a1
    rw [abs_of_nonneg b2] at a2
    have c1 : M * (t - r) ≤ M * (t - s) := by gcongr; exact hr1.1
    have c2 : M * (l - s) ≤ M * (t - s) := by gcongr; exact hl1.2
    rw [abs_le]; constructor <;> linarith
  · push Not at hz
    exact mvt s t le_rfl hst le_rfl fun x hx => hz x (Ioo_subset_Icc_self hx)

lemma rpow_diff {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (he1 : e ≤ 1) :
    |a ^ e - b ^ e| ≤ |a - b| ^ e := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ e - y ^ e ≤ |x - y| ^ e := by
    intro x y hx hy
    have h1 : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
    have h2 := Real.rpow_le_rpow hx h1 he
    have h3 := Real.rpow_add_le_add_rpow hy (abs_nonneg (x - y)) he he1
    linarith
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  rw [abs_sub_comm] at h2
  rw [abs_le]; constructor <;> linarith

/-- The time factor is Hölder on compact sets. -/
lemma time_holder {p q κ : ℝ} (hp : 1 < p) (hq : 1 < q) {T : ℝ → ℝ}
    (hT : ∀ t, 0 < t → HasDerivAt (fun τ => pw q (T τ)) (κ * pw p (T t)) t) {t₁ t₂ : ℝ} (h1 : 0 < t₁) :
    ∃ C, 0 ≤ C ∧ (∀ t ∈ Icc t₁ t₂, |T t| ≤ C) ∧
      ∀ t ∈ Icc t₁ t₂, ∀ s ∈ Icc t₁ t₂, |T t - T s| ≤ C * |t - s| ^ timeExp p q := by
  have hq1 : 0 < q - 1 := by linarith
  have hyc : ContinuousOn (fun τ => pw q (T τ)) (Ioi 0) := fun t ht =>
    (hT t ht).continuousAt.continuousWithinAt
  have hpc : ∀ e : ℝ, 0 < e → ContinuousOn (fun τ => |T τ| ^ e) (Ioi 0) := by
    intro e he
    have : (fun τ => |T τ| ^ e) = fun τ => |pw q (T τ)| ^ (e / (q - 1)) := by
      funext τ; exact abs_eq hq _
    rw [this]
    exact hyc.abs.rpow_const fun _ _ => Or.inr (by positivity)
  have hsub : Icc t₁ t₂ ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le h1 ht.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hpc 1 one_pos).mono hsub)
  have hB' : ∀ t ∈ Icc t₁ t₂, |T t| ≤ max B 0 := by
    intro t ht
    have := hB t ht
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_left _ _)
  set B' := max B 0 with hBdef
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hexp : 0 < timeExp p q := by
    unfold timeExp; split_ifs with h
    · exact one_pos
    · have : 0 < q - p := by linarith
      positivity
  -- Hölder bound for `|T|`
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc t₁ t₂, ∀ s ∈ Icc t₁ t₂, s ≤ t →
      |(|T t| - |T s|)| ≤ K * |t - s| ^ timeExp p q := by
    by_cases hc : q ≤ p + 1
    · refine ⟨1 / (q - 1) * |κ| * B' ^ (1 - (q - p)), by positivity, ?_⟩
      intro t ht s hs hst
      have hI : Icc s t ⊆ Icc t₁ t₂ := Icc_subset_Icc hs.1 ht.2
      have := lip_half (g := fun τ => |T τ| ^ (1 : ℝ))
        (g' := fun t => 1 / (q - 1) * κ * |T t| ^ (1 - (q - p)))
        (M := 1 / (q - 1) * |κ| * B' ^ (1 - (q - p))) hst
        ((hpc 1 one_pos).mono (hI.trans hsub)) (fun x _ => by positivity)
        (fun x hx h0 => deriv_abs hp hq (hT x (hsub (hI hx))) (by
          intro h; apply h0; simp [h]) 1) (by positivity)
        (fun x hx h0 => by
          rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / (q - 1) by positivity),
            abs_of_nonneg (show 0 ≤ |T x| ^ (1 - (q - p)) by positivity)]
          gcongr
          · linarith
          · exact hB' x (hI hx))
      simp only [Real.rpow_one] at this
      rwa [timeExp, if_pos hc, Real.rpow_one, abs_of_nonneg (sub_nonneg.mpr hst)]
    · have hqp : 1 < q - p := by linarith
      set M := (q - p) / (q - 1) * |κ| with hMdef
      have hM : 0 ≤ M := by have : 0 < q - p := by linarith
                            positivity
      refine ⟨M ^ (1 / (q - p)), by positivity, ?_⟩
      intro t ht s hs hst
      have hI : Icc s t ⊆ Icc t₁ t₂ := Icc_subset_Icc hs.1 ht.2
      have h3 := lip_half (g := fun τ => |T τ| ^ (q - p))
        (g' := fun t => (q - p) / (q - 1) * κ * |T t| ^ ((q - p) - (q - p)))
        (M := M) hst
        ((hpc (q - p) (by linarith)).mono (hI.trans hsub)) (fun x _ => by positivity)
        (fun x hx h0 => deriv_abs hp hq (hT x (hsub (hI hx))) (by
          intro h; apply h0; simp [h, Real.zero_rpow (show q - p ≠ 0 by linarith)]) (q - p)) hM
        (fun x hx h0 => by
          rw [sub_self, Real.rpow_zero, mul_one, abs_mul,
            abs_of_pos (show 0 < (q - p) / (q - 1) by apply div_pos <;> linarith)])
      have h4 : ∀ x : ℝ, |x| = (|x| ^ (q - p)) ^ (1 / (q - p)) := by
        intro x
        rw [← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel (by linarith), Real.rpow_one]
      have he1 : 1 / (q - p) ≤ 1 := by rw [div_le_one (by linarith)]; exact hqp.le
      have he0 : 0 ≤ 1 / (q - p) := by apply div_nonneg <;> linarith
      have h5 := rpow_diff (a := |T t| ^ (q - p)) (b := |T s| ^ (q - p)) (by positivity)
        (by positivity) he0 he1
      rw [← h4, ← h4] at h5
      rw [timeExp, if_neg hc, ← Real.mul_rpow hM (abs_nonneg _), abs_of_nonneg (sub_nonneg.mpr hst)]
      exact h5.trans (Real.rpow_le_rpow (abs_nonneg _) h3 he0)
  have main : ∀ t ∈ Icc t₁ t₂, ∀ s ∈ Icc t₁ t₂, s ≤ t →
      |T t - T s| ≤ 2 * K * |t - s| ^ timeExp p q := by
    intro t ht s hs hst
    have hI : Icc s t ⊆ Icc t₁ t₂ := Icc_subset_Icc hs.1 ht.2
    have h3 := hK t ht s hs hst
    have h6 : 0 ≤ K * |t - s| ^ timeExp p q := by positivity
    by_cases hsg : 0 ≤ T t * T s
    · have : |T t - T s| = |(|T t| - |T s|)| := by
        rcases le_total 0 (T t) with a | a <;> rcases le_total 0 (T s) with b | b
        · rw [abs_of_nonneg a, abs_of_nonneg b]
        · rcases eq_or_lt_of_le a with a' | a'
          · rw [← a']; simp
          · rcases eq_or_lt_of_le b with b' | b'
            · rw [b']; simp
            · nlinarith [mul_neg_of_pos_of_neg a' b']
        · rcases eq_or_lt_of_le a with a' | a'
          · rw [a']; simp
          · rcases eq_or_lt_of_le b with b' | b'
            · rw [← b']; simp
            · nlinarith [mul_neg_of_neg_of_pos a' b']
        · rw [abs_of_nonpos a, abs_of_nonpos b, ← abs_neg]; congr 1; ring
      rw [this]; linarith
    · obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Icc s t, T r = 0 := by
        have hcc : ContinuousOn (fun τ => pw q (T τ)) (uIcc s t) := by
          rw [uIcc_of_le hst]; exact hyc.mono (hI.trans hsub)
        have hv := intermediate_value_uIcc hcc
        have hpp : ∀ a : ℝ, ∃ c, 0 < c + 1 ∧ 0 ≤ c ∧ pw q a = c * a := fun a =>
          ⟨|a| ^ (q - 2), by positivity, by positivity, rfl⟩
        obtain ⟨c1, _, hc1, e1⟩ := hpp (T s)
        obtain ⟨c2, _, hc2, e2⟩ := hpp (T t)
        have h0 : (0 : ℝ) ∈ uIcc (pw q (T s)) (pw q (T t)) := by
          rw [mem_uIcc, e1, e2]
          push Not at hsg
          rcases le_total 0 (T s) with a | a <;> rcases le_total 0 (T t) with b | b
          · nlinarith [mul_nonneg a b]
          · right; exact ⟨mul_nonpos_of_nonneg_of_nonpos hc2 b, mul_nonneg hc1 a⟩
          · left; exact ⟨mul_nonpos_of_nonneg_of_nonpos hc1 a, mul_nonneg hc2 b⟩
          · nlinarith [mul_nonneg_of_nonpos_of_nonpos a b]
        obtain ⟨r, hr, hr0⟩ := hv h0
        rw [uIcc_of_le hst] at hr
        exact ⟨r, hr, pw_eq_zero.mp hr0⟩
      have k1 := hK t ht r (hI hr) hr.2
      have k2 := hK r (hI hr) s hs hr.1
      rw [hr0, abs_zero, sub_zero, abs_abs] at k1
      rw [hr0, abs_zero, zero_sub, abs_neg, abs_abs] at k2
      have m1 : |t - r| ^ timeExp p q ≤ |t - s| ^ timeExp p q := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hexp.le
        rw [abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith [hr.1]
      have m2 : |r - s| ^ timeExp p q ≤ |t - s| ^ timeExp p q := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hexp.le
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith [hr.2]
      have m3 := mul_le_mul_of_nonneg_left m1 hK0
      have m4 := mul_le_mul_of_nonneg_left m2 hK0
      have m5 := abs_sub (T t) (T s)
      linarith
  refine ⟨max B' (2 * K), le_max_of_le_left hB0, fun t ht => (hB' t ht).trans (le_max_left _ _), ?_⟩
  intro t ht s hs
  have hle : ∀ z : ℝ, 2 * K * |z| ^ timeExp p q ≤ max B' (2 * K) * |z| ^ timeExp p q := fun z => by
    gcongr; exact le_max_right _ _
  rcases le_total s t with h | h
  · exact (main t ht s hs h).trans (hle _)
  · rw [abs_sub_comm (T t), abs_sub_comm t]; exact (main s hs t ht h).trans (hle _)

lemma deriv_sep (X : ℝ → ℝ) (c y : ℝ) : deriv (fun z => X z * c) y = deriv X y * c := by
  simp

theorem part1 {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (I : Set ℝ) (X T : ℝ → ℝ)
    (hu : IsSolution p q I (fun x t => X x * T t)) (a b t₁ t₂ : ℝ) (hab : Icc a b ⊆ I) (h1 : 0 < t₁) :
    ∃ C, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ t ∈ Icc t₁ t₂, ∀ s ∈ Icc t₁ t₂,
      |X x * T t - X y * T s| ≤ C * (|x - y| + |t - s| ^ timeExp p q) := by
  by_cases hX : ∀ x ∈ I, X x = 0
  · refine ⟨0, fun x hx y hy t _ s _ => ?_⟩
    rw [hX x (hab hx), hX y (hab hy)]; simp
  by_cases hT0 : ∀ t, 0 < t → T t = 0
  · refine ⟨0, fun x hx y hy t ht s hs => ?_⟩
    rw [hT0 t (h1.trans_le ht.1), hT0 s (h1.trans_le hs.1)]; simp
  push Not at hX hT0
  obtain ⟨x₀, hx₀, hX0⟩ := hX
  obtain ⟨t₀, ht₀, hTt⟩ := hT0
  -- the space factor
  have hXd : ∀ x ∈ I, DifferentiableAt ℝ X x := by
    intro x hx
    have := (hu x hx t₀ ht₀).1.mul_const (T t₀)⁻¹
    simpa [mul_assoc, hTt] using this
  have hpT : pw p (T t₀) ≠ 0 := fun h => hTt (pw_eq_zero.mp h)
  have hXf : ∀ x ∈ I, ∃ E, HasDerivAt (fun y => pw p (deriv X y)) E x := by
    intro x hx
    obtain ⟨D, -, hD⟩ := (hu x hx t₀ ht₀).2
    simp only [deriv_sep, pw_mul] at hD
    have := hD.mul_const (pw p (T t₀))⁻¹
    refine ⟨D * (pw p (T t₀))⁻¹, ?_⟩
    simpa [mul_assoc, hpT] using this
  obtain ⟨E, hE⟩ := hXf x₀ hx₀
  have hqX : pw q (X x₀) ≠ 0 := fun h => hX0 (pw_eq_zero.mp h)
  have hode : ∀ t, 0 < t → HasDerivAt (fun τ => pw q (T τ)) (E / pw q (X x₀) * pw p (T t)) t := by
    intro t ht
    obtain ⟨D, hD1, hD2⟩ := (hu x₀ hx₀ t ht).2
    simp only [deriv_sep, pw_mul] at hD1 hD2
    have h3 := hD2.unique (hE.mul_const (pw p (T t)))
    have h4 := hD1.const_mul (pw q (X x₀))⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hqX, one_mul] at h4
    refine h4.congr_deriv ?_
    rw [h3]; ring
  obtain ⟨C, hC0, hC1, hC2⟩ := time_holder hp hq hode (t₂ := t₂) h1
  have hXc : ContinuousOn X (Icc a b) := fun x hx => (hXd x (hab hx)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hXc
  have hdc : ContinuousOn (fun x => |pw p (deriv X x)| ^ (1 / (p - 1))) (Icc a b) := by
    have : ContinuousOn (fun y => pw p (deriv X y)) (Icc a b) := fun x hx => by
      obtain ⟨E, hE⟩ := hXf x (hab hx); exact hE.continuousAt.continuousWithinAt
    exact this.abs.rpow_const fun _ _ => Or.inr (by have : 0 < p - 1 := by linarith
                                                    positivity)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  have hL' : ∀ x ∈ Icc a b, ‖deriv X x‖ ≤ L := by
    intro x hx
    have := hL x hx
    rw [← abs_eq hp, Real.rpow_one] at this
    simpa using this
  refine ⟨max (L * C) (B * C), fun x hx y hy t ht s hs => ?_⟩
  have e1 : ‖X x - X y‖ ≤ L * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => hXd z (hab hz)) hL' (convex_Icc a b) hy hx
  simp only [Real.norm_eq_abs] at e1 hB
  have e2 := hC2 t ht s hs
  have e3 := hC1 t ht
  have e4 := hB y hy
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL' x hx)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans e4
  have e5 : 0 ≤ |t - s| ^ timeExp p q := by positivity
  calc |X x * T t - X y * T s| = |(X x - X y) * T t + X y * (T t - T s)| := by congr 1; ring
    _ ≤ |X x - X y| * |T t| + |X y| * |T t - T s| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
    _ ≤ (L * |x - y|) * C + B * (C * |t - s| ^ timeExp p q) := by gcongr
    _ = (L * C) * |x - y| + (B * C) * |t - s| ^ timeExp p q := by ring
    _ ≤ max (L * C) (B * C) * |x - y| + max (L * C) (B * C) * |t - s| ^ timeExp p q := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

/-! The explicit solution. -/

lemma pos_part_deriv {e : ℝ} (he : 1 < e) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => (max (τ - 1) 0) ^ e) (e * (max (t - 1) 0) ^ (e - 1)) t := by
  rcases lt_trichotomy t 1 with h | h | h
  · have h1 : (fun τ : ℝ => (max (τ - 1) 0) ^ e) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with τ hτ
      rw [max_eq_right (by linarith), Real.zero_rpow (by linarith)]
    refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (0 : ℝ)) h1).congr_deriv ?_
    rw [max_eq_right (by linarith), Real.zero_rpow (by linarith), mul_zero]
  · subst h
    have h2 : HasDerivAt (fun τ : ℝ => (τ - 1) ^ e) 0 1 := by
      have := ((hasDerivAt_id (1 : ℝ)).sub_const 1).rpow_const (p := e) (Or.inr he.le)
      refine this.congr_deriv ?_
      simp [Real.zero_rpow (show e - 1 ≠ 0 by linarith)]
    have h3 : HasDerivWithinAt (fun τ : ℝ => (max (τ - 1) 0) ^ e) 0 (Ici 1) 1 :=
      h2.hasDerivWithinAt.congr (fun x hx => by
        rw [max_eq_left (by simpa using hx)]) (by simp)
    have h4 : HasDerivWithinAt (fun τ : ℝ => (max (τ - 1) 0) ^ e) 0 (Iic 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Iic 1) (0 : ℝ)).congr (fun x hx => by
        rw [max_eq_right (by simpa using hx), Real.zero_rpow (by linarith)])
        (by simp [Real.zero_rpow (show e ≠ 0 by linarith)])
    have h5 := h4.union h3
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h5
    refine h5.congr_deriv ?_
    simp [Real.zero_rpow (show e - 1 ≠ 0 by linarith)]
  · have h1 : (fun τ : ℝ => (max (τ - 1) 0) ^ e) =ᶠ[𝓝 t] fun τ => (τ - 1) ^ e := by
      filter_upwards [lt_mem_nhds h] with τ hτ
      rw [max_eq_left (by linarith)]
    have := ((hasDerivAt_id t).sub_const 1).rpow_const (p := e) (Or.inr he.le)
    refine (this.congr_of_eventuallyEq h1).congr_deriv ?_
    rw [max_eq_left (by linarith)]; simp

theorem part2 {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p + 1 < q) :
    ∃ u : ℝ → ℝ → ℝ, IsSolution p q (Ioi 0) u ∧
      (∀ x ∈ Ioi (0 : ℝ), ∀ t, 0 ≤ u x t) ∧ ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
      (∀ x ∈ Ioi (0 : ℝ), ∀ t ≤ 1, u x t = 0) ∧
      ∀ x ∈ Ioi (0 : ℝ), ∀ α, 1 / (q - p) < α → ∀ C δ, 0 < δ →
        ∃ t ∈ Ioo 1 (1 + δ), C * |t - 1| ^ α < |u x t - u x 1| := by
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hqp : 0 < q - p := by linarith
  set g : ℝ := 1 / (q - p) with hg
  have hg0 : 0 < g := by positivity
  have hgq : g * (q - p) = 1 := by rw [hg]; field_simp
  set A : ℝ := (p * g) ^ (p - 1) * ((p * g + 1) * (p - 1)) with hA
  have hA0 : 0 < A := by positivity
  set c : ℝ := A / (g * (q - 1)) with hc
  have hc0 : 0 < c := by positivity
  have hcA : c * (g * (q - 1)) = A := by rw [hc]; field_simp
  set T : ℝ → ℝ := fun t => c ^ g * (max (t - 1) 0) ^ g with hT
  have hT0 : ∀ t, 0 ≤ T t := fun t => by positivity
  refine ⟨fun x t => x ^ (-(p * g)) * T t, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hx0 : (0 : ℝ) < x := hx
    have dX : ∀ y : ℝ, 0 < y → HasDerivAt (fun z : ℝ => z ^ (-(p * g)) * T t)
        (-(p * g) * y ^ (-(p * g) - 1) * T t) y := fun y hy =>
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).mul_const _
    refine ⟨(dX x hx0).differentiableAt, A * x ^ (-(p * g) * (q - 1)) * T t ^ (p - 1), ?_, ?_⟩
    · have h1 : (fun τ => pw q (x ^ (-(p * g)) * T τ)) = fun τ =>
          x ^ (-(p * g) * (q - 1)) * c ^ (g * (q - 1)) * (max (τ - 1) 0) ^ (g * (q - 1)) := by
        funext τ
        rw [pw_mul, pw_nonneg hq (by positivity), pw_nonneg hq (hT0 τ), ← Real.rpow_mul hx0.le]
        simp only [hT]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le,
          ← Real.rpow_mul (le_max_right _ _)]
        ring
      simp only []
      rw [h1]
      have he : g * (q - 1) - 1 = g * (p - 1) := by linear_combination hgq
      have he1 : 1 < g * (q - 1) := by
        have : 0 < g * (p - 1) := by positivity
        linarith
      refine ((pos_part_deriv he1 t).const_mul _).congr_deriv ?_
      simp only [hT]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le,
          ← Real.rpow_mul (le_max_right _ _), he, ← hcA,
          show g * (q - 1) = g * (p - 1) + 1 by linarith, Real.rpow_add_one hc0.ne']
      ring_nf
    · have h1 : (fun y => pw p (deriv (fun z => z ^ (-(p * g)) * T t) y)) =ᶠ[𝓝 x] fun y =>
          -((p * g) ^ (p - 1) * T t ^ (p - 1)) * y ^ ((-(p * g) - 1) * (p - 1)) := by
        filter_upwards [lt_mem_nhds hx0] with y hy
        rw [(dX y hy).deriv, pw_mul, pw_mul, pw_nonneg hp (hT0 t),
          pw_nonneg (a := y ^ (-(p * g) - 1)) hp (by positivity),
          show pw p (-(p * g)) = -((p * g) ^ (p - 1)) by
            rw [← pw_nonneg hp (show 0 ≤ p * g by positivity)]; simp [pw],
          ← Real.rpow_mul hy.le]
        ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ h1
      refine ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul _).congr_deriv ?_
      rw [show (-(p * g) - 1) * (p - 1) - 1 = -(p * g) * (q - 1) by linear_combination p * hgq, hA]
      ring
  · intro x hx t
    have hx0 : (0 : ℝ) < x := hx
    have := hT0 t
    positivity
  · have hTc : Continuous T := by
      refine continuous_const.mul ?_
      exact ((continuous_id.sub continuous_const).max continuous_const).rpow_const
        fun _ => Or.inr hg0.le
    refine ContinuousOn.mul ?_ (hTc.comp continuous_snd).continuousOn
    exact continuous_fst.continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz.1)
  · intro x _ t ht
    simp only [hT]
    rw [max_eq_right (by linarith), Real.zero_rpow hg0.ne']; ring
  · intro x hx α hα C δ hδ
    have hx0 : (0 : ℝ) < x := hx
    set k : ℝ := x ^ (-(p * g)) * c ^ g with hk
    have hk0 : 0 < k := by positivity
    have hlim : Tendsto (fun z : ℝ => C * z ^ (α - g)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun z : ℝ => z ^ (α - g)) (𝓝 0) (𝓝 (0 ^ (α - g))) :=
        (Real.continuousAt_rpow_const 0 (α - g) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at h2
      simpa using (h2.mono_left nhdsWithin_le_nhds).const_mul C
    have hev := (hlim.eventually_lt_const hk0).and (Ioo_mem_nhdsGT hδ)
    obtain ⟨z, hz1, hz2, hz3⟩ := hev.exists
    refine ⟨1 + z, ⟨by linarith, by linarith⟩, ?_⟩
    have e1 : x ^ (-(p * g)) * T (1 + z) = k * z ^ g := by
      simp only [hT, hk]
      rw [show 1 + z - 1 = z by ring, max_eq_left hz2.le]; ring
    have e2 : x ^ (-(p * g)) * T 1 = 0 := by
      simp only [hT]; simp [Real.zero_rpow hg0.ne']
    simp only []
    rw [e1, e2, sub_zero, show 1 + z - 1 = z by ring, abs_of_pos hz2,
      abs_of_pos (by positivity), show α = (α - g) + g by ring, Real.rpow_add hz2, ← mul_assoc]
    have : 0 < z ^ g := by positivity
    gcongr

end P251219421

open P251219421 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421_c2.main := by
  intro p q hp hq
  exact ⟨fun I X T _ hu a b t₁ t₂ hab h1 => part1 hp hq I X T hu a b t₁ t₂ hab h1,
    fun h => part2 hp hq h⟩
