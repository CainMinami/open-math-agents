import OMAStatements.S_mo_473372

-- Problem: mo-473372 (statement written in this run, statements/mo-473372.lean)
-- Credit: @julianibarz

section

open Complex Polynomial

namespace OMA.Mo473372Proof

lemma log_calculus (s : Multiset ℂ) (c z : ℂ) (h : ∀ a ∈ s, z - a ≠ 0) (p : ℂ[X])
    (hp : p = C c * (s.map fun a => X - C a).prod) :
    p.derivative.eval z = p.eval z * (s.map fun a => (z - a)⁻¹).sum ∧
    p.derivative.derivative.eval z = p.eval z *
      ((s.map fun a => (z - a)⁻¹).sum ^ 2 - (s.map fun a => (z - a)⁻¹ ^ 2).sum) := by
  induction s using Multiset.induction_on generalizing p with
  | empty => simp [hp]
  | cons a s ih =>
    have := h a (by simp)
    obtain ⟨q, hq⟩ : ∃ q, q = C c * (s.map fun a => X - C a).prod := ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (by simp [hx])) q hq
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, ← hq] at hp
    simp [hp, h1, h2, derivative_mul]
    constructor <;> field_simp <;> ring

lemma wedge {s : Multiset ℂ} (hu : ∀ a ∈ s, ‖a‖ = 1) {r θ α : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hn : (s.card : ℝ) * (1 - r) < 1) (hlog : (s.map fun a => (r * exp (θ * I) - a)⁻¹).sum = 0)
    (ha : exp (α * I) ∈ s) (h1 : α - 2 * Real.pi ≤ θ) (h2 : θ ≤ α) :
    ∃ u : ℂ, r * exp (θ * I) - exp (α * I) = exp (↑((θ + α) / 2) * I) * u ∧
      u.re ^ 2 < u.im ^ 2 ∧ u.im < 0 := by
  set z := (r : ℂ) * exp (θ * I) with hz
  set x := (θ - α) / 2 with hx
  have e : z - exp (α * I) = exp (↑((θ + α) / 2) * I) * (r * exp (x * I) - exp (-x * I)) := by
    rw [hz, mul_sub, mul_left_comm, ← exp_add, ← exp_add]
    push_cast [hx]
    ring_nf
  refine ⟨_, e, ?_⟩
  have hzr : ‖z‖ = r := by simp [hz, norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hb : ∀ b ∈ s, 0 < normSq (z - b) ∧
      2 * (z * (z - b)⁻¹).re = 1 - (1 - r ^ 2) / normSq (z - b) ∧
      (1 - r) / (1 + r) ≤ (1 - r ^ 2) / normSq (z - b) := by
    intro b hb
    have hw : 0 < normSq (z - b) := normSq_pos.2 (sub_ne_zero.2 fun e => by
      rw [e, hu b hb] at hzr
      linarith)
    have hnorm : normSq b = 1 := by simp [normSq_eq_norm_sq, hu b hb]
    refine ⟨hw, ?_, ?_⟩
    · have := hw.ne'
      rw [← hzr, ← normSq_eq_norm_sq, ← div_eq_mul_inv, div_re]
      field_simp
      simp only [sub_re, sub_im, normSq_apply] at hnorm ⊢
      linarith
    · have hd : normSq (z - b) ≤ (1 + r) ^ 2 := by
        rw [normSq_eq_norm_sq]
        gcongr
        simpa [hzr, hu b hb, add_comm] using norm_sub_le z b
      rw [div_le_div_iff₀ (by linarith) hw]
      nlinarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.2 hr1.le)]
  have hsum : (s.map fun b => 1 - (1 - r) / (1 + r) - 2 * (z * (z - b)⁻¹).re).sum =
      s.card * (1 - (1 - r) / (1 + r)) := by
    have : (s.map fun b => (z * (z - b)⁻¹).re).sum = 0 :=
      (Multiset.sum_hom' s reAddGroupHom fun b => z * (z - b)⁻¹).trans
        (by rw [Multiset.sum_map_mul_left, hlog, mul_zero, map_zero])
    rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, this]
    simp
  have hle := Multiset.single_le_sum
    (s := s.map fun b => 1 - (1 - r) / (1 + r) - 2 * (z * (z - b)⁻¹).re)
    (Multiset.forall_mem_map_iff.2 fun b hm => by linarith [(hb b hm).2]) _
    (Multiset.mem_map_of_mem _ ha)
  obtain ⟨hD, hf, -⟩ := hb _ ha
  rw [hsum, hf] at hle
  have hc : (1 - r) / (1 + r) * (1 + r) = 1 - r := div_mul_cancel₀ _ (by linarith)
  have H1 : (1 - r ^ 2) / normSq (z - exp (α * I)) ≤
      s.card * (1 - (1 - r) / (1 + r)) + (1 - r) / (1 + r) := by linarith
  rw [div_le_iff₀ hD] at H1
  have hDu : normSq (z - exp (α * I)) =
      ((r - 1) * Real.cos x) ^ 2 + ((r + 1) * Real.sin x) ^ 2 := by
    rw [e, map_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I, normSq_apply]
    simp [exp_re, exp_im]
    ring
  have hre : (r * exp (x * I) - exp (-x * I)).re = (r - 1) * Real.cos x := by
    simp [exp_re]
    ring
  have him : (r * exp (x * I) - exp (-x * I)).im = (r + 1) * Real.sin x := by
    simp [exp_im]
    ring
  rw [hre, him]
  generalize normSq (z - exp (α * I)) = D at *
  have H2 := (mul_le_mul_of_nonneg_right H1 (by linarith : (0 : ℝ) ≤ 1 + r)).trans_eq
    (show _ = (2 * s.card * r + 1 - r) * D by linear_combination D * (1 - s.card) * hc)
  have H3 : (1 - r ^ 2) ^ 2 < (1 + r ^ 2) * D := by
    linarith [mul_le_mul_of_nonneg_right H2 (sub_nonneg.2 hr1.le),
      mul_pos (mul_pos hr (sub_pos.2 hn)) hD]
  have H4 : ((r - 1) * Real.cos x) ^ 2 < ((r + 1) * Real.sin x) ^ 2 := by
    refine lt_of_mul_lt_mul_left (a := 2 * r) ?_ (by linarith)
    rw [hDu] at H3
    linear_combination H3 + (1 - r ^ 2) ^ 2 * Real.sin_sq_add_cos_sq x
  refine ⟨H4, mul_neg_of_pos_of_neg (by linarith)
    (lt_of_le_of_ne (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)) fun h => ?_)⟩
  rw [h] at H4
  nlinarith [sq_nonneg ((r - 1) * Real.cos x)]

end OMA.Mo473372Proof

open OMA.S_mo_473372 OMA.Mo473372Proof

theorem OMA.solution : type_of% @OMA.S_mo_473372.main := by
  classical
  intro n hn p hp hu lo hi _ _ _ _ hgap
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
    omega
  have hq : p.derivative ≠ 0 := fun e => by
    have := derivative_eq_zero.1 e
    omega
  by_contra! h
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (zero_lt_one.trans h)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hz
  rw [ht, Multiset.card_cons, Nat.lt_add_left_iff_pos, Multiset.card_pos_iff_exists_mem] at h
  obtain ⟨w, hw⟩ := h
  have hw' := Multiset.mem_cons_of_mem (b := z) hw
  rw [← ht] at hw'
  obtain ⟨hwr, ρ, φ, hρ, hρ1, hφ, hφ', hwe⟩ := Multiset.mem_filter.1 hw'
  obtain ⟨hzr, r, θ, hr, hr1, hθ, hθ', hze⟩ := Multiset.mem_filter.1 hz
  rw [mem_roots hq] at hzr hwr
  have hd : z = w → p.derivative.derivative.IsRoot z := by
    rintro rfl
    have := Multiset.count_le_of_le z (Multiset.filter_le (· ∈ sector n lo hi) p.derivative.roots)
    rw [ht, Multiset.count_cons_self, count_roots] at this
    exact ((one_lt_rootMultiplicity_iff_isRoot hq).1
      (by have := Multiset.count_pos.2 hw; omega)).2
  have polar : ∀ r : ℝ, 1 - 1 / (n : ℝ) < r → 0 < r ∧ (n : ℝ) * (1 - r) < 1 := fun r h => by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := (div_le_one (zero_lt_one.trans_le hn')).2 hn'
    exact ⟨by linarith, (lt_div_iff₀' (zero_lt_one.trans_le hn')).1 (by linarith)⟩
  have hlog : ∀ z : ℂ, ∀ r θ : ℝ, z = r * exp (θ * I) → 0 < r → r < 1 → p.derivative.IsRoot z →
      (∀ a ∈ p.roots, z - a ≠ 0) ∧ (p.roots.map fun a => (z - a)⁻¹).sum = 0 ∧
      (p.derivative.derivative.IsRoot z → (p.roots.map fun a => (z - a)⁻¹ ^ 2).sum = 0) := by
    intro z r θ hz hr hr1 h1
    have hne : ∀ a ∈ p.roots, z - a ≠ 0 := fun a ha e => by
      have := hu a ha
      rw [← sub_eq_zero.1 e, hz, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hr.le] at this
      linarith
    have h0 : p.eval z ≠ 0 := fun e => hne z ((mem_roots hp0).2 e) (sub_self z)
    obtain ⟨d1, d2⟩ := log_calculus _ _ _ hne p (IsAlgClosed.splits p).eq_prod_roots
    have hS := (mul_eq_zero.1 (d1.symm.trans h1)).resolve_left h0
    exact ⟨hne, hS, fun h2 => by simpa [hS, h0] using d2.symm.trans h2⟩
  obtain ⟨hr0, hrn⟩ := polar r hr
  obtain ⟨hρ0, hρn⟩ := polar ρ hρ
  obtain ⟨z0, z1, z2⟩ := hlog z r θ hze hr0 hr1 hzr
  obtain ⟨w0, w1, -⟩ := hlog w ρ φ hwe hρ0 hρ1 hwr
  have hcard : p.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hp
  have hzero : (p.roots.map fun a => a * (z - a)⁻¹ * (w - a)⁻¹).sum = 0 := by
    by_cases he : z = w
    · have : (p.roots.map fun a => a * (z - a)⁻¹ * (w - a)⁻¹) =
          p.roots.map fun a => z * (z - a)⁻¹ ^ 2 - (z - a)⁻¹ := by
        refine Multiset.map_congr rfl fun a ha => ?_
        have := z0 a ha
        rw [← he]
        field_simp
        ring
      rw [this, Multiset.sum_map_sub, Multiset.sum_map_mul_left, z2 (hd he), z1, mul_zero,
        sub_zero]
    · have : (p.roots.map fun a => z * (z - a)⁻¹ - w * (w - a)⁻¹) =
          p.roots.map fun a => (w - z) * (a * (z - a)⁻¹ * (w - a)⁻¹) := by
        refine Multiset.map_congr rfl fun a ha => ?_
        have := z0 a ha
        have := w0 a ha
        field_simp
        ring
      have := congrArg Multiset.sum this
      rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left,
        Multiset.sum_map_mul_left, z1, w1, mul_zero, mul_zero, sub_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 (Ne.symm he))
  have hneg : ∀ a ∈ p.roots,
      (exp (↑((θ + φ) / 2) * I) * (a * (z - a)⁻¹ * (w - a)⁻¹)).re < 0 := by
    intro a ha
    have hα := toIocMod_mem_Ioc Real.two_pi_pos lo a.arg
    have he : a = exp (toIocMod Real.two_pi_pos lo a.arg * I) := by
      rw [← Circle.coe_exp, toIocMod, Circle.periodic_exp.sub_zsmul_eq, Circle.coe_exp]
      simpa [hu a ha] using (norm_mul_exp_arg_mul_I a).symm
    generalize toIocMod Real.two_pi_pos lo a.arg = α at *
    have hαhi : hi ≤ α := le_of_not_gt fun h => hgap α hα.1 h (he ▸ (mem_roots hp0).1 ha)
    obtain ⟨u, u1, u2, u3⟩ := wedge hu hr0 hr1 (hcard ▸ hrn) (hze ▸ z1) (he ▸ ha)
      (by linarith [hα.2]) (hθ'.trans hαhi)
    obtain ⟨v, v1, v2, v3⟩ := wedge hu hρ0 hρ1 (hcard ▸ hρn) (hwe ▸ w1) (he ▸ ha)
      (by linarith [hα.2]) (hφ'.trans hαhi)
    have u0 : u ≠ 0 := by
      rintro rfl
      simp at u3
    have v0 : v ≠ 0 := by
      rintro rfl
      simp at v3
    have : exp (↑((θ + φ) / 2) * I) * (a * (z - a)⁻¹ * (w - a)⁻¹) = (v * u)⁻¹ := by
      have hang : exp (↑((θ + φ) / 2) * I) * exp (α * I) =
          exp (↑((θ + α) / 2) * I) * exp (↑((φ + α) / 2) * I) := by
        rw [← exp_add, ← exp_add]
        push_cast
        ring_nf
      rw [hze, hwe, he, u1, v1]
      field_simp [exp_ne_zero, u0, v0]
      linear_combination (norm := ring_nf) hang
    have h := mul_lt_mul'' (sq_lt_sq.1 u2) (sq_lt_sq.1 v2) (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul, ← abs_mul, abs_of_pos (mul_pos_of_neg_of_neg u3 v3), abs_lt] at h
    rw [this, inv_re]
    exact div_neg_of_neg_of_pos (by rw [mul_re]; linarith) (normSq_pos.2 (mul_ne_zero v0 u0))
  have hlt := Multiset.sum_lt_sum_of_nonempty (s := p.roots) (g := fun _ => (0 : ℝ))
    (fun e => by
      rw [Multiset.empty_eq_zero] at e
      simp [e] at hcard
      omega) hneg
  have := Multiset.sum_hom' p.roots reAddGroupHom fun a =>
    exp (↑((θ + φ) / 2) * I) * (a * (z - a)⁻¹ * (w - a)⁻¹)
  rw [Multiset.sum_map_mul_left, hzero, mul_zero, map_zero] at this
  exact hlt.ne (this.trans (by simp))

end
