import OMAStatements.S_mo_350227_c2

namespace OMA.P_350227
open scoped RealInnerProductSpace
open OMA.S_mo_350227_c2

private lemma inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : inner ℝ x x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

private lemma part1 :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Set E) (f : E → ℝ) (grad : E → E) (m : ℝ),
      0 ≤ m →
      (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) →
      (∀ x, DifferentiableAt ℝ grad x) →
      (∀ x v, m * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ grad x v) v) →
      (∀ x, x ∈ M ↔ f x = 1) →
      (∀ x ∈ M, ‖grad x‖ = 1) →
      ∀ x ∈ M, ∀ y ∈ M,
        UnitNormalAt M x (grad x) ∧ UnitNormalAt M y (grad y) ∧
        1 * m * ‖x - y‖ ≤ ‖grad x - grad y‖ := by
  intro E _ _ _ M f grad m hm hf hgd hhess hM hnorm x hx y hy
  have hunit : ∀ z ∈ M, UnitNormalAt M z (grad z) := by
    intro z hz
    refine ⟨hnorm z hz, fun γ I t hI ht hmaps hγt hdiff => ?_⟩
    have hcomp : HasDerivAt (fun s => f (γ s)) (inner ℝ (grad (γ t)) (deriv γ t)) t := by
      have := (hf (γ t)).comp_hasDerivAt t hdiff.hasDerivAt
      simpa [innerSL_apply_apply, Function.comp_def] using this
    have hconst : (fun s => f (γ s)) =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact (hM (γ s)).mp (hmaps hs)
    have hzero : HasDerivAt (fun s => f (γ s)) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst
    rw [hγt] at hcomp
    exact hcomp.unique hzero
  refine ⟨hunit x hx, hunit y hy, ?_⟩
  rw [one_mul]
  by_cases hxy : x = y
  · simp [hxy]
  · set v := x - y
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let g : ℝ → ℝ := fun t => inner ℝ (grad (y + t • v)) v - m * ‖v‖ ^ 2 * t
    have hgderiv : ∀ t : ℝ, HasDerivAt g
        (inner ℝ (fderiv ℝ grad (y + t • v) v) v - m * ‖v‖ ^ 2) t := by
      intro t
      have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v |>.const_add y
      have hgc : HasDerivAt (fun s : ℝ => grad (y + s • v)) (fderiv ℝ grad (y + t • v) v) t :=
        (hgd (y + t • v)).hasFDerivAt.comp_hasDerivAt t hline
      have hin : HasDerivAt (fun s : ℝ => inner ℝ (grad (y + s • v)) v)
          (inner ℝ (fderiv ℝ grad (y + t • v) v) v) t := by
        simpa using hgc.inner ℝ (hasDerivAt_const t v)
      have hlin : HasDerivAt (fun s : ℝ => m * ‖v‖ ^ 2 * s) (m * ‖v‖ ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (m * ‖v‖ ^ 2)
      exact hin.sub hlin
    have hmono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hgderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hgderiv t).differentiableAt.differentiableWithinAt)
        (fun t _ => by
          rw [(hgderiv t).deriv]
          exact sub_nonneg.mpr (hhess (y + t • v) v))
    have h01 : g 0 ≤ g 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hinner : m * ‖v‖ ^ 2 ≤ inner ℝ (grad x - grad y) v := by
      have hg0 : g 0 = inner ℝ (grad y) v := by simp [g]
      have hg1 : g 1 = inner ℝ (grad x) v - m * ‖v‖ ^ 2 := by
        simp [g, v, add_sub_cancel]
      rw [hg0, hg1] at h01
      rw [inner_sub_left]
      linarith
    have hcs : inner ℝ (grad x - grad y) v ≤ ‖grad x - grad y‖ * ‖v‖ :=
      real_inner_le_norm (grad x - grad y) v
    have hcomb : m * ‖v‖ * ‖v‖ ≤ ‖grad x - grad y‖ * ‖v‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hcomb hvpos

private lemma exists_unit_ortho {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) (u : E) :
    ∃ v : E, ‖v‖ = 1 ∧ inner ℝ u v = 0 := by
  let S : Submodule ℝ E := Submodule.span ℝ {u}
  have hS : Module.finrank ℝ S ≤ 1 := by
    calc Module.finrank ℝ S ≤ ({u} : Finset E).card := by
          simpa [S] using finrank_span_le_card ({u} : Set E)
      _ = 1 := Finset.card_singleton u
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hwne⟩ := exists_ne (0 : Sᗮ)
  have hw0 : (w : E) ≠ 0 := by intro h; exact hwne (Subtype.ext h)
  have hwnorm : 0 < ‖(w : E)‖ := norm_pos_iff.mpr hw0
  refine ⟨‖(w : E)‖⁻¹ • (w : E), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm.ne']
  · rw [inner_smul_right]
    have h0 : inner ℝ u (w : E) = 0 :=
      (Submodule.mem_orthogonal S w).mp w.2 u (Submodule.subset_span (Set.mem_singleton u))
    rw [h0, mul_zero]

private lemma part2 :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      2 ≤ Module.finrank ℝ E →
      ∀ (K M : Set E) (n ψ : E → E) (m : ℝ),
      0 < m →
      (∀ x ∈ M, x ∈ K ∧ ‖n x‖ = 1 ∧ DifferentiableAt ℝ n x) →
      (∀ x ∈ M, ∀ w, inner ℝ (n x) w = 0 → m * ‖w‖ ^ 2 ≤ inner ℝ (fderiv ℝ n x w) w) →
      (∀ u, ‖u‖ = 1 → ψ u ∈ M ∧ n (ψ u) = u ∧ DifferentiableAt ℝ ψ u) →
      (∀ x ∈ M, ψ (n x) = x) →
      (∀ x ∈ K, ∀ u, ‖u‖ = 1 → inner ℝ (x - ψ u) u ≤ 0) →
      ∀ x ∈ M, ∀ y ∈ M,
        UnitNormalAt M x (n x) ∧ UnitNormalAt M y (n y) ∧
        ‖y - (x - (1 / m) • n x)‖ ≤ 1 / m ∧
        1 * m * ‖x - y‖ ≤ ‖n x - n y‖ := by
  intro E _ _ _ hd K M n ψ m hm hM hshape hψ hψn hsupp
  have hunit : ∀ z ∈ M, UnitNormalAt M z (n z) := by
    intro z hz
    obtain ⟨_, hnz, _⟩ := hM z hz
    refine ⟨hnz, fun γ I t hI ht hmaps hγt hdiff => ?_⟩
    have hmax : IsLocalMax (fun s => inner ℝ (γ s - z) (n z)) t := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hsub := hsupp (γ s) (hM (γ s) (hmaps hs)).1 (n z) hnz
      rw [hψn z hz] at hsub
      simpa [hγt] using hsub
    have hder : HasDerivAt (fun s => inner ℝ (γ s - z) (n z)) (inner ℝ (deriv γ t) (n z)) t := by
      have h1 : HasDerivAt (fun s => γ s - z) (deriv γ t) t := by
        simpa using hdiff.hasDerivAt.sub_const z
      simpa using h1.inner ℝ (hasDerivAt_const t (n z))
    have hz0 := hmax.hasDerivAt_eq_zero hder
    rw [real_inner_comm]
    exact hz0
  have hball : ∀ x ∈ M, ∀ y ∈ K, ‖y - (x - (1 / m) • n x)‖ ≤ 1 / m := by
    intro x hx y hy
    set R := 1 / m
    have hRpos : 0 < R := one_div_pos.mpr hm
    set n₀ := n x
    have hn₀ : ‖n₀‖ = 1 := (hM x hx).2.1
    set c := x - R • n₀
    have hcircle : ∀ v : E, ‖v‖ = 1 → inner ℝ n₀ v = 0 →
        ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
          inner ℝ (ψ (Real.cos s • n₀ + Real.sin s • v))
            (Real.cos s • n₀ + Real.sin s • v) ≤
          inner ℝ c (Real.cos s • n₀ + Real.sin s • v) + R := by
      intro v hv hnv s hs
      let u : ℝ → E := fun t => Real.cos t • n₀ + Real.sin t • v
      let u' : ℝ → E := fun t => (-Real.sin t) • n₀ + Real.cos t • v
      have hu_norm : ∀ t : ℝ, ‖u t‖ = 1 := by
        intro t
        have hsq : ‖u t‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            conj_trivial, real_inner_self_eq_norm_sq, hn₀, hv, hnv, one_pow]
          rw [real_inner_comm n₀ v, hnv]
          have := Real.sin_sq_add_cos_sq t
          nlinarith
        nlinarith [norm_nonneg (u t)]
      have hu'_norm : ∀ t : ℝ, ‖u' t‖ = 1 := by
        intro t
        have hsq : ‖u' t‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [u', inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            conj_trivial, real_inner_self_eq_norm_sq, hn₀, hv, hnv, one_pow]
          rw [real_inner_comm n₀ v, hnv]
          have := Real.sin_sq_add_cos_sq t
          nlinarith
        nlinarith [norm_nonneg (u' t)]
      have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t =>
        ((Real.hasDerivAt_cos t).smul_const n₀).add ((Real.hasDerivAt_sin t).smul_const v)
      have hu'_deriv : ∀ t : ℝ, HasDerivAt u' (-u t) t := by
        intro t
        have h1 := ((Real.hasDerivAt_sin t).neg.smul_const n₀).add
          ((Real.hasDerivAt_cos t).smul_const v)
        have heq : (-Real.cos t) • n₀ + (-Real.sin t) • v = -u t := by
          simp only [u, neg_add, neg_smul]
        exact heq ▸ h1
      let h1 : ℝ → E := fun t => ψ (u t)
      let h1' : ℝ → E := fun t => fderiv ℝ ψ (u t) (u' t)
      have hh1_deriv : ∀ t : ℝ, HasDerivAt h1 (h1' t) t := fun t =>
        (hψ (u t) (hu_norm t)).2.2.hasFDerivAt.comp_hasDerivAt t (hu_deriv t)
      have htang : ∀ t : ℝ, inner ℝ (h1' t) (u t) = 0 := by
        intro t
        have hmax : IsMaxOn (fun τ => inner ℝ (h1 τ - h1 t) (u t)) Set.univ t := by
          intro τ _
          show inner ℝ (h1 τ - h1 t) (u t) ≤ inner ℝ (h1 t - h1 t) (u t)
          rw [sub_self, inner_zero_left]
          exact hsupp (h1 τ) (hM (h1 τ) (hψ (u τ) (hu_norm τ)).1).1 (u t) (hu_norm t)
        have hloc : IsLocalMax (fun τ => inner ℝ (h1 τ - h1 t) (u t)) t :=
          hmax.isLocalMax Filter.univ_mem
        have hd0 : HasDerivAt (fun τ => inner ℝ (h1 τ - h1 t) (u t)) (inner ℝ (h1' t) (u t)) t := by
          have hs1 : HasDerivAt (fun τ => h1 τ - h1 t) (h1' t) t :=
            (hh1_deriv t).sub_const (h1 t)
          simpa using hs1.inner ℝ (hasDerivAt_const t (u t))
        exact hloc.hasDerivAt_eq_zero hd0
      have hbound : ∀ t : ℝ, inner ℝ (h1' t) (u' t) ≤ R := by
        intro t
        have hmem : h1 t ∈ M := (hψ (u t) (hu_norm t)).1
        have hnh : n (h1 t) = u t := (hψ (u t) (hu_norm t)).2.1
        have hcomp : HasDerivAt (fun τ => n (h1 τ)) (fderiv ℝ n (h1 t) (h1' t)) t :=
          (hM (h1 t) hmem).2.2.hasFDerivAt.comp_hasDerivAt t (hh1_deriv t)
        have heq_fn : (fun τ => n (h1 τ)) = u := funext fun τ => (hψ (u τ) (hu_norm τ)).2.1
        rw [heq_fn] at hcomp
        have hfn : fderiv ℝ n (h1 t) (h1' t) = u' t := hcomp.unique (hu_deriv t)
        have hortho : inner ℝ (n (h1 t)) (h1' t) = 0 := by
          rw [hnh, real_inner_comm]; exact htang t
        have hsh := hshape (h1 t) hmem (h1' t) hortho
        rw [hfn] at hsh
        have hcs : inner ℝ (u' t) (h1' t) ≤ ‖u' t‖ * ‖h1' t‖ := real_inner_le_norm (u' t) (h1' t)
        rw [hu'_norm t, one_mul] at hcs
        have hnorm_le : ‖h1' t‖ ≤ R := by
          by_cases h0 : ‖h1' t‖ = 0
          · rw [h0]; exact hRpos.le
          · have hpos : 0 < ‖h1' t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            have hmul : m * ‖h1' t‖ ≤ 1 := by
              nlinarith
            exact (le_div_iff₀ hm).mpr (by linarith)
        have hcs2 : inner ℝ (h1' t) (u' t) ≤ ‖h1' t‖ * ‖u' t‖ := real_inner_le_norm (h1' t) (u' t)
        rw [hu'_norm t, mul_one] at hcs2
        exact hcs2.trans hnorm_le
      let g : ℝ → ℝ := fun t => inner ℝ (h1 t) (u t)
      let g' : ℝ → ℝ := fun t => inner ℝ (h1 t) (u' t)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
        intro t
        have := (hh1_deriv t).inner ℝ (hu_deriv t)
        simpa [g, g', htang t] using this
      have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (inner ℝ (h1' t) (u' t) - g t) t := by
        intro t
        have := (hh1_deriv t).inner ℝ (hu'_deriv t)
        simpa [g, g', inner_neg_right, sub_eq_add_neg, add_comm] using this
      let ff : ℝ → ℝ := fun t => R - g t + inner ℝ c (u t)
      let ff' : ℝ → ℝ := fun t => -g' t + inner ℝ c (u' t)
      have hff_deriv : ∀ t : ℝ, HasDerivAt ff (ff' t) t := fun t => by
        have h1d : HasDerivAt (fun τ => R - g τ) (-g' t) t :=
          (hg_deriv t).const_sub R
        have h2d : HasDerivAt (fun τ => inner ℝ c (u τ)) (inner ℝ c (u' t)) t := by
          simpa using (hasDerivAt_const t c).inner ℝ (hu_deriv t)
        exact h1d.add h2d
      have hff'_deriv : ∀ t : ℝ, HasDerivAt ff' (R - inner ℝ (h1' t) (u' t) - ff t) t := by
        intro t
        have h1d := (hg'_deriv t).neg
        have h2d : HasDerivAt (fun τ => inner ℝ c (u' τ)) (-inner ℝ c (u t)) t := by
          simpa [inner_neg_right] using (hasDerivAt_const t c).inner ℝ (hu'_deriv t)
        have heq : -(inner ℝ (h1' t) (u' t) - g t) + -inner ℝ c (u t) =
            R - inner ℝ (h1' t) (u' t) - ff t := by
          dsimp only [ff]; ring
        exact heq ▸ (h1d.add h2d)
      let F : ℝ → ℝ := fun t => ff' t * Real.sin (s - t) + ff t * Real.cos (s - t)
      have hF_deriv : ∀ t : ℝ, HasDerivAt F ((R - inner ℝ (h1' t) (u' t)) * Real.sin (s - t)) t := by
        intro t
        have hsub : HasDerivAt (fun τ => s - τ) (-1) t := (hasDerivAt_id t).const_sub s
        have hs_d : HasDerivAt (fun τ => Real.sin (s - τ)) (-Real.cos (s - t)) t := by
          have := hsub.sin
          have heq : Real.cos (s - t) * (-1) = -Real.cos (s - t) := by ring
          exact heq ▸ this
        have hc_d : HasDerivAt (fun τ => Real.cos (s - τ)) (Real.sin (s - t)) t := by
          have := hsub.cos
          have heq : -Real.sin (s - t) * (-1) = Real.sin (s - t) := by ring
          exact heq ▸ this
        have hsum := ((hff'_deriv t).mul hs_d).add ((hff_deriv t).mul hc_d)
        have heq : (R - inner ℝ (h1' t) (u' t) - ff t) * Real.sin (s - t) +
            ff' t * -Real.cos (s - t) +
            (ff' t * Real.cos (s - t) + ff t * Real.sin (s - t)) =
            (R - inner ℝ (h1' t) (u' t)) * Real.sin (s - t) := by ring
        exact heq ▸ hsum
      have hF_mono : MonotoneOn F (Set.Icc 0 s) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hF_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hF_deriv t).deriv]
            have hst : s - t ∈ Set.Icc 0 Real.pi := by
              have ht' := interior_subset ht
              exact ⟨by linarith [ht'.2], by linarith [ht'.1, hs.2]⟩
            exact mul_nonneg (sub_nonneg.mpr (hbound t)) (Real.sin_nonneg_of_mem_Icc hst))
      have h0s : F 0 ≤ F s := hF_mono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
      have hff0 : ff 0 = 0 := by
        have hu0 : u 0 = n₀ := by simp [u]
        have hh0 : h1 0 = x := by simp [h1, hu0, n₀, hψn x hx]
        simp only [ff, g, hu0, hh0, c, inner_sub_left, inner_smul_left, conj_trivial,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]
        ring
      have hff'0 : ff' 0 = 0 := by
        have hu0 : u 0 = n₀ := by simp [u]
        have hu'0 : u' 0 = v := by simp [u']
        have hh0 : h1 0 = x := by simp [h1, hu0, n₀, hψn x hx]
        simp only [ff', g', hu'0, hh0, c, inner_sub_left, inner_smul_left, conj_trivial, hnv,
          mul_zero, sub_zero]
        ring
      have hF0 : F 0 = 0 := by simp [F, hff0, hff'0]
      have hFs : F s = ff s := by simp [F]
      rw [hF0, hFs] at h0s
      dsimp only [ff, g, h1] at h0s
      linarith
    by_cases hyc : y = c
    · rw [hyc, sub_self, norm_zero]; exact hRpos.le
    · have hpos : 0 < ‖y - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
      set u := ‖y - c‖⁻¹ • (y - c)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hyc_eq : ‖y - c‖ = inner ℝ (y - c) u := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      suffices hle : inner ℝ y u ≤ inner ℝ c u + R by
        rw [hyc_eq, inner_sub_left]; linarith
      have hsupp_u : inner ℝ y u ≤ inner ℝ (ψ u) u := by
        have := hsupp y hy u hu
        rw [inner_sub_left] at this; linarith
      by_cases h1 : u = n₀
      · rw [h1] at hsupp_u ⊢
        have := hsupp y hy n₀ hn₀
        rw [hψn x hx] at this
        have hc : inner ℝ c n₀ = inner ℝ x n₀ - R := by
          simp only [c, inner_sub_left, inner_smul_left, conj_trivial,
            real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]
        rw [inner_sub_left] at this
        linarith
      · by_cases h2 : u = -n₀
        · obtain ⟨v, hv, hnv⟩ := exists_unit_ortho hd n₀
          have hcirc := hcircle v hv hnv Real.pi ⟨Real.pi_pos.le, le_rfl⟩
          have hup : Real.cos Real.pi • n₀ + Real.sin Real.pi • v = u := by
            rw [h2]; simp
          rw [hup] at hcirc
          exact hsupp_u.trans hcirc
        · set a := inner ℝ u n₀
          have ha_abs : |a| ≤ 1 := by
            calc |a| ≤ ‖u‖ * ‖n₀‖ := abs_real_inner_le_norm u n₀
              _ = 1 := by rw [hu, hn₀, mul_one]
          set w := u - a • n₀
          have hwnz : w ≠ 0 := by
            intro hw
            have hu_eq : u = a • n₀ := sub_eq_zero.mp hw
            have ha1 : |a| = 1 := by
              have := congrArg norm hu_eq
              rw [hu, norm_smul, Real.norm_eq_abs, hn₀, mul_one] at this
              exact this.symm
            rcases eq_or_eq_neg_of_abs_eq ha1 with ha | ha
            · exact h1 (by rw [ha, one_smul] at hu_eq; exact hu_eq)
            · exact h2 (by rw [ha, neg_one_smul] at hu_eq; exact hu_eq)
          have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwnz
          set v := ‖w‖⁻¹ • w
          have hv : ‖v‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
          have hnv : inner ℝ n₀ v = 0 := by
            have hself : inner ℝ n₀ n₀ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀, one_pow]
            have hnu : inner ℝ n₀ u = a := real_inner_comm u n₀
            change inner ℝ n₀ (‖w‖⁻¹ • (u - a • n₀)) = 0
            simp only [inner_smul_right, inner_sub_right, hself, mul_one, hnu, sub_self, mul_zero]
          set s := Real.arccos a
          have hs : s ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg a, Real.arccos_le_pi a⟩
          have hcos : Real.cos s = a := Real.cos_arccos (by linarith [(abs_le.mp ha_abs).1]) (abs_le.mp ha_abs).2
          have hwsq : ‖w‖ ^ 2 = 1 - a ^ 2 := by
            have hnu : inner ℝ n₀ u = a := real_inner_comm u n₀
            have hun : inner ℝ u n₀ = a := rfl
            rw [← real_inner_self_eq_norm_sq]
            simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
              conj_trivial, real_inner_self_eq_norm_sq, hu, hn₀, one_pow, mul_one, hnu, hun]
            ring
          have hsin : Real.sin s = ‖w‖ := by
            rw [Real.sin_arccos, ← hwsq, Real.sqrt_sq hwpos.le]
          have hus : Real.cos s • n₀ + Real.sin s • v = u := by
            rw [hcos, hsin]
            simp only [v, smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul, w, add_sub_cancel]
          have hcirc := hcircle v hv hnv s hs
          rw [hus] at hcirc
          exact hsupp_u.trans hcirc
  intro x hx y hy
  have hb1 : ‖y - (x - (1 / m) • n x)‖ ≤ 1 / m := hball x hx y (hM y hy).1
  have hb2 : ‖x - (y - (1 / m) • n y)‖ ≤ 1 / m := hball y hy x (hM x hx).1
  refine ⟨hunit x hx, hunit y hy, hb1, ?_⟩
  rw [one_mul]
  set R := 1 / m
  have hRpos : 0 < R := one_div_pos.mpr hm
  have hsq1 : ‖x - y‖ ^ 2 ≤ 2 * R * inner ℝ (x - y) (n x) := by
    have h1 : ‖(y - x) + R • n x‖ ^ 2 ≤ R ^ 2 := by
      have heq : y - (x - R • n x) = (y - x) + R • n x := by abel
      rw [← heq]
      nlinarith [norm_nonneg (y - (x - R • n x))]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hRpos.le,
      (hM x hx).2.1, mul_one, norm_sub_rev, inner_smul_right] at h1
    have hneg : inner ℝ (y - x) (n x) = -inner ℝ (x - y) (n x) := by
      rw [← neg_sub x y, inner_neg_left]
    rw [hneg] at h1
    linarith
  have hsq2 : ‖x - y‖ ^ 2 ≤ 2 * R * inner ℝ (y - x) (n y) := by
    have h2 : ‖(x - y) + R • n y‖ ^ 2 ≤ R ^ 2 := by
      have heq : x - (y - R • n y) = (x - y) + R • n y := by abel
      rw [← heq]
      nlinarith [norm_nonneg (x - (y - R • n y))]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hRpos.le,
      (hM y hy).2.1, mul_one, inner_smul_right] at h2
    have hneg : inner ℝ (x - y) (n y) = -inner ℝ (y - x) (n y) := by
      rw [← neg_sub y x, inner_neg_left]
    rw [hneg] at h2
    linarith
  have hadd : 2 * ‖x - y‖ ^ 2 ≤ 2 * R * inner ℝ (x - y) (n x - n y) := by
    have hneg : inner ℝ (y - x) (n y) = -inner ℝ (x - y) (n y) := by
      rw [← neg_sub x y, inner_neg_left]
    rw [hneg] at hsq2
    rw [inner_sub_right]
    linarith
  have hcs : inner ℝ (x - y) (n x - n y) ≤ ‖x - y‖ * ‖n x - n y‖ :=
    real_inner_le_norm (x - y) (n x - n y)
  have hcomb : ‖x - y‖ ^ 2 ≤ R * ‖x - y‖ * ‖n x - n y‖ := by
    nlinarith
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hle : ‖x - y‖ ≤ R * ‖n x - n y‖ := by nlinarith
    calc m * ‖x - y‖ ≤ m * (R * ‖n x - n y‖) := mul_le_mul_of_nonneg_left hle hm.le
      _ = ‖n x - n y‖ := by simp only [R]; field_simp [hm.ne']

private lemma part3 :
    ∀ m : ℝ, 0 < m →
      let E := EuclideanSpace ℝ (Fin 2)
      let K : Set E := Metric.closedBall 0 (1 / m)
      let M : Set E := Metric.sphere 0 (1 / m)
      let n : E → E := fun x => m • x
      let ψ : E → E := fun u => (1 / m) • u
      (∀ x ∈ M, x ∈ K ∧ ‖n x‖ = 1 ∧ DifferentiableAt ℝ n x) ∧
      (∀ x ∈ M, ∀ w, inner ℝ (n x) w = 0 → m * ‖w‖ ^ 2 ≤ inner ℝ (fderiv ℝ n x w) w) ∧
      (∀ u, ‖u‖ = 1 → ψ u ∈ M ∧ n (ψ u) = u ∧ DifferentiableAt ℝ ψ u) ∧
      (∀ x ∈ M, ψ (n x) = x) ∧
      (∀ x ∈ K, ∀ u, ‖u‖ = 1 → inner ℝ (x - ψ u) u ≤ 0) ∧
      (∃ x ∈ M, ∃ y ∈ M, x ≠ y) ∧
      (∀ x ∈ M, ∀ y ∈ M, ‖n x - n y‖ = 1 * m * ‖x - y‖) := by
  intro m hm E K M n ψ
  have hn_fderiv : ∀ x : E, fderiv ℝ n x = m • ContinuousLinearMap.id ℝ E := fun x =>
    ((hasFDerivAt_id x).const_smul m).fderiv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxn : ‖x‖ = 1 / m := by simpa [M, Metric.mem_sphere] using hx
    refine ⟨Metric.sphere_subset_closedBall hx, ?_, (hasFDerivAt_id x).const_smul m |>.differentiableAt⟩
    simp only [n, norm_smul, Real.norm_of_nonneg hm.le, hxn, mul_one_div_cancel hm.ne']
  · intro x _ w _
    rw [hn_fderiv x, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  · intro u hu
    refine ⟨?_, ?_, (hasFDerivAt_id u).const_smul (1 / m) |>.differentiableAt⟩
    · simp only [M, ψ, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (one_div_pos.mpr hm).le, hu, mul_one]
    · simp only [n, ψ, smul_smul, mul_one_div_cancel hm.ne', one_smul]
  · intro x _
    simp only [n, ψ, smul_smul, one_div_mul_cancel hm.ne', one_smul]
  · intro x hx u hu
    have hxn : ‖x‖ ≤ 1 / m := by simpa [K, Metric.mem_closedBall] using hx
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    have hcs : inner ℝ x u ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
    rw [hu, mul_one] at hcs
    linarith
  · let e : E := WithLp.toLp 2 ![1 / m, 0]
    have he : ‖e‖ = 1 / m := by
      rw [EuclideanSpace.norm_eq]
      simp only [e, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact Real.sqrt_sq (one_div_pos.mpr hm).le
    refine ⟨e, by simpa [M, Metric.mem_sphere] using he,
      -e, by simpa [M, Metric.mem_sphere] using he, ?_⟩
    intro h
    have h0 := congrArg (fun v : E => v 0) h
    change (1 / m : ℝ) = -(1 / m) at h0
    have hpos : 0 < 1 / m := one_div_pos.mpr hm
    linarith
  · intro x _ y _
    simp only [n, ← smul_sub, norm_smul, Real.norm_of_nonneg hm.le, one_mul]

section Spiral
abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def spiralR (θ : ℝ) : ℝ := 1 + θ / 10

private noncomputable def spiralG (θ : ℝ) : E2 :=
  WithLp.toLp 2 ![spiralR θ * Real.cos θ, spiralR θ * Real.sin θ]

private noncomputable def spiralG' (θ : ℝ) : E2 :=
  WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ,
                  (1 / 10 : ℝ) * Real.sin θ + spiralR θ * Real.cos θ]

private noncomputable def spiralG'' (θ : ℝ) : E2 :=
  WithLp.toLp 2 ![-(1 / 5 : ℝ) * Real.sin θ - spiralR θ * Real.cos θ,
                   (1 / 5 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ]

private noncomputable def spiralUn (θ : ℝ) : E2 :=
  WithLp.toLp 2 ![spiralR θ * Real.cos θ + (1 / 10 : ℝ) * Real.sin θ,
                  spiralR θ * Real.sin θ - (1 / 10 : ℝ) * Real.cos θ]

private noncomputable def spiralS (θ : ℝ) : ℝ :=
  Real.sqrt (spiralR θ ^ 2 + (1 / 10 : ℝ) ^ 2)

private noncomputable def spiralTheta (z : E2) : ℝ :=
  10 * (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)

private noncomputable def spiralM : Set E2 :=
  spiralG '' Set.Ioo 0 (4 * Real.pi)

private noncomputable def spiralN (z : E2) : E2 :=
  (spiralS (spiralTheta z))⁻¹ • spiralUn (spiralTheta z)

private lemma e2_inner (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma e2_norm_sq (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2_inner]; ring

private lemma e2_norm (u : E2) : ‖u‖ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
  rw [← e2_norm_sq, Real.sqrt_sq (norm_nonneg u)]

private lemma spiralR_pos {θ : ℝ} (hθ : 0 ≤ θ) : 0 < spiralR θ := by
  unfold spiralR; linarith

private lemma spiralS_pos (θ : ℝ) : 0 < spiralS θ :=
  Real.sqrt_pos.mpr (by positivity)

private lemma spiralG_norm {θ : ℝ} (hθ : 0 ≤ θ) : ‖spiralG θ‖ = spiralR θ := by
  rw [e2_norm]
  simp only [spiralG, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : (spiralR θ * Real.cos θ) ^ 2 + (spiralR θ * Real.sin θ) ^ 2 = spiralR θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ; nlinarith
  rw [h, Real.sqrt_sq (spiralR_pos hθ).le]

private lemma spiralTheta_spiralG {θ : ℝ} (hθ : 0 ≤ θ) : spiralTheta (spiralG θ) = θ := by
  unfold spiralTheta
  rw [← e2_norm, spiralG_norm hθ]
  unfold spiralR; ring

private lemma spiralUn_norm (θ : ℝ) : ‖spiralUn θ‖ = spiralS θ := by
  rw [e2_norm]
  unfold spiralS
  congr 1
  simp only [spiralUn, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := Real.sin_sq_add_cos_sq θ; nlinarith

private lemma spiralG'_norm_sq (θ : ℝ) : ‖spiralG' θ‖ ^ 2 = spiralS θ ^ 2 := by
  rw [e2_norm_sq, spiralS, Real.sq_sqrt (by positivity)]
  simp only [spiralG', Matrix.cons_val_zero, Matrix.cons_val_one]
  have := Real.sin_sq_add_cos_sq θ; nlinarith

private lemma inner_spiralG'_spiralUn (θ : ℝ) : inner ℝ (spiralG' θ) (spiralUn θ) = 0 := by
  rw [e2_inner]
  simp only [spiralG', spiralUn, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma inner_spiralG''_spiralUn (θ : ℝ) :
    inner ℝ (spiralG'' θ) (spiralUn θ) = -(spiralR θ ^ 2 + 2 * (1 / 10 : ℝ) ^ 2) := by
  rw [e2_inner]
  simp only [spiralG'', spiralUn, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := Real.sin_sq_add_cos_sq θ; nlinarith

private lemma hasDerivAt_spiralR (θ : ℝ) : HasDerivAt spiralR (1 / 10 : ℝ) θ := by
  have h : HasDerivAt (fun t : ℝ => (1 : ℝ) + t / 10) (0 + 1 / 10) θ :=
    (hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_id θ).div_const (10 : ℝ))
  exact (zero_add (1 / 10 : ℝ)) ▸ h

private lemma hasDerivAt_spiralG (θ : ℝ) : HasDerivAt spiralG (spiralG' θ) θ := by
  have hR := hasDerivAt_spiralR θ
  have h0 : HasDerivAt (fun t => spiralR t * Real.cos t)
      ((1 / 10 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ) θ := by
    have h := hR.mul (Real.hasDerivAt_cos θ)
    have heq : (1 / 10 : ℝ) * Real.cos θ + spiralR θ * (-Real.sin θ) =
        (1 / 10 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ := by ring
    exact heq ▸ h
  have h1 : HasDerivAt (fun t => spiralR t * Real.sin t)
      ((1 / 10 : ℝ) * Real.sin θ + spiralR θ * Real.cos θ) θ :=
    hR.mul (Real.hasDerivAt_sin θ)
  let gpi : ℝ → Fin 2 → ℝ := fun t => ![spiralR t * Real.cos t, spiralR t * Real.sin t]
  let g'pi : Fin 2 → ℝ :=
    ![(1 / 10 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ,
      (1 / 10 : ℝ) * Real.sin θ + spiralR θ * Real.cos θ]
  have hpi : HasDerivAt gpi g'pi θ :=
    hasDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact h0
      · exact h1
  let L := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt θ hpi

private lemma hasDerivAt_spiralG' (θ : ℝ) : HasDerivAt spiralG' (spiralG'' θ) θ := by
  have hR := hasDerivAt_spiralR θ
  have h0 : HasDerivAt (fun t => (1 / 10 : ℝ) * Real.cos t - spiralR t * Real.sin t)
      (-(1 / 5 : ℝ) * Real.sin θ - spiralR θ * Real.cos θ) θ := by
    have h := ((Real.hasDerivAt_cos θ).const_mul (1 / 10 : ℝ)).sub
      (hR.mul (Real.hasDerivAt_sin θ))
    have heq : (1 / 10 : ℝ) * -Real.sin θ - (1 / 10 * Real.sin θ + spiralR θ * Real.cos θ) =
        -(1 / 5 : ℝ) * Real.sin θ - spiralR θ * Real.cos θ := by ring
    exact heq ▸ h
  have h1 : HasDerivAt (fun t => (1 / 10 : ℝ) * Real.sin t + spiralR t * Real.cos t)
      ((1 / 5 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ) θ := by
    have h := ((Real.hasDerivAt_sin θ).const_mul (1 / 10 : ℝ)).add
      (hR.mul (Real.hasDerivAt_cos θ))
    have heq : (1 / 10 : ℝ) * Real.cos θ + (1 / 10 * Real.cos θ + spiralR θ * -Real.sin θ) =
        (1 / 5 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ := by ring
    exact heq ▸ h
  let gpi : ℝ → Fin 2 → ℝ := fun t =>
    ![(1 / 10 : ℝ) * Real.cos t - spiralR t * Real.sin t,
      (1 / 10 : ℝ) * Real.sin t + spiralR t * Real.cos t]
  let g'pi : Fin 2 → ℝ :=
    ![-(1 / 5 : ℝ) * Real.sin θ - spiralR θ * Real.cos θ,
       (1 / 5 : ℝ) * Real.cos θ - spiralR θ * Real.sin θ]
  have hpi : HasDerivAt gpi g'pi θ :=
    hasDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact h0
      · exact h1
  let L := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt θ hpi

private lemma contDiff_spiralG : ContDiff ℝ 2 spiralG := by
  have hR : ContDiff ℝ 2 spiralR := contDiff_const.add (contDiff_id.div_const 10)
  have hpi : ContDiff ℝ 2 (fun θ => ![spiralR θ * Real.cos θ, spiralR θ * Real.sin θ]) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hR.mul Real.contDiff_cos
      · exact hR.mul Real.contDiff_sin
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

private lemma contDiffAt_spiralTheta {z : E2} (hz : z ≠ 0) : ContDiffAt ℝ 2 spiralTheta z := by
  have hpos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
    rw [← e2_norm_sq]; positivity
  have hp0 : ContDiffAt ℝ 2 (fun w : E2 => w 0) z :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 2 (fun w : E2 => w 1) z :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffAt
  have hsq : ContDiffAt ℝ 2 (fun w : E2 => w 0 ^ 2 + w 1 ^ 2) z := (hp0.pow 2).add (hp1.pow 2)
  have hsqrt : ContDiffAt ℝ 2 (fun w : E2 => Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) z :=
    (Real.contDiffAt_sqrt hpos.ne').comp z hsq
  exact contDiffAt_const.mul (hsqrt.sub contDiffAt_const)

private lemma part4 :
    ∃ (M : Set E2) (n : E2 → E2),
      IsConnected M ∧
      RegularHypersurface M ∧
      CurvatureAtLeast M (1 / 3) ∧
      (∀ z ∈ M, UnitNormalAt M z (n z)) ∧
      ContinuousOn n M ∧
      (∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ n x = n y) ∧
      ¬∃ C : ℝ, 0 < C ∧ ∀ a ∈ M, ∀ b ∈ M, C * (1 / 3) * ‖a - b‖ ≤ ‖n a - n b‖ := by
  have hnz_of_mem : ∀ z ∈ spiralM, z ≠ 0 := by
    rintro _ ⟨θ, hθ, rfl⟩ h0
    have := congrArg norm h0
    rw [spiralG_norm hθ.1.le, norm_zero] at this
    linarith [spiralR_pos hθ.1.le]
  have hconn : IsConnected spiralM :=
    (isConnected_Ioo (by linarith [Real.pi_pos] : (0 : ℝ) < 4 * Real.pi)).image
      spiralG contDiff_spiralG.continuous.continuousOn
  have hreg : RegularHypersurface spiralM := by
    rintro x ⟨θ₀, hθ₀, rfl⟩
    let δ : ℝ := min (min (θ₀ / 20) ((4 * Real.pi - θ₀) / 20)) (1 / 20)
    have hδpos : 0 < δ := by
      apply lt_min
      · exact lt_min (by linarith [hθ₀.1]) (by linarith [hθ₀.2])
      · norm_num
    let U : Set E2 := Metric.ball (spiralG θ₀) δ
    let ff : E2 → ℝ := fun z =>
      Real.sin (spiralTheta z) * z 0 - Real.cos (spiralTheta z) * z 1
    have hU_nz : ∀ z ∈ U, z ≠ 0 := by
      intro z hz h0
      have hd : ‖spiralG θ₀ - z‖ < δ := by rw [norm_sub_rev]; simpa only [U, Metric.mem_ball, dist_eq_norm] using hz
      rw [h0, sub_zero, spiralG_norm hθ₀.1.le] at hd
      have hδle : δ ≤ 1 / 20 := min_le_right _ _
      have hr : 1 < spiralR θ₀ := by unfold spiralR; linarith [hθ₀.1]
      linarith
    have hθ_range : ∀ z ∈ U, |spiralTheta z - θ₀| < 1 / 2 ∧ spiralTheta z ∈ Set.Ioo 0 (4 * Real.pi) := by
      intro z hz
      have hd : ‖z - spiralG θ₀‖ < δ := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hz
      have hnd : |‖z‖ - ‖spiralG θ₀‖| ≤ ‖z - spiralG θ₀‖ := abs_norm_sub_norm_le z (spiralG θ₀)
      rw [spiralG_norm hθ₀.1.le] at hnd
      have htd : |spiralTheta z - θ₀| < 10 * δ := by
        have heq : spiralTheta z - θ₀ = 10 * (‖z‖ - spiralR θ₀) := by
          unfold spiralTheta spiralR; rw [← e2_norm]; ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        linarith
      have h1 : δ ≤ θ₀ / 20 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : δ ≤ (4 * Real.pi - θ₀) / 20 := (min_le_left _ _).trans (min_le_right _ _)
      have h3 : δ ≤ 1 / 20 := min_le_right _ _
      have ha := abs_lt.mp htd
      exact ⟨by linarith, by linarith, by linarith⟩
    have hcont : ContDiffOn ℝ 2 ff U := by
      intro z hz
      have hθd := contDiffAt_spiralTheta (hU_nz z hz)
      have hp0 : ContDiffAt ℝ 2 (fun w : E2 => w 0) z :=
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffAt
      have hp1 : ContDiffAt ℝ 2 (fun w : E2 => w 1) z :=
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffAt
      exact (((Real.contDiff_sin.contDiffAt.comp z hθd).mul hp0).sub
        ((Real.contDiff_cos.contDiffAt.comp z hθd).mul hp1)).contDiffWithinAt
    have hfderiv_ne : fderiv ℝ ff (spiralG θ₀) ≠ 0 := by
      intro hzero
      let v : E2 := WithLp.toLp 2 ![-Real.sin θ₀, Real.cos θ₀]
      have hline : HasDerivAt (fun t : ℝ => spiralG θ₀ + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add (spiralG θ₀)
      have hdf : HasDerivAt (fun t : ℝ => ff (spiralG θ₀ + t • v)) 0 0 := by
        have hdff := (hcont.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos))).differentiableAt (by norm_num)
        have hfb : HasFDerivAt ff (fderiv ℝ ff (spiralG θ₀)) (spiralG θ₀ + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]; exact hdff.hasFDerivAt
        have hc := hfb.comp_hasDerivAt 0 hline
        rw [hzero, zero_apply] at hc
        exact hc
      have hθv : HasDerivAt (fun t : ℝ => spiralTheta (spiralG θ₀ + t • v)) 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ => (spiralG θ₀ + t • v) 0 ^ 2 + (spiralG θ₀ + t • v) 1 ^ 2) 0 0 := by
          have ha : HasDerivAt (fun t : ℝ => spiralR θ₀ * Real.cos θ₀ + t * (-Real.sin θ₀)) (-Real.sin θ₀) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-Real.sin θ₀)).const_add (spiralR θ₀ * Real.cos θ₀)
          have hb : HasDerivAt (fun t : ℝ => spiralR θ₀ * Real.sin θ₀ + t * Real.cos θ₀) (Real.cos θ₀) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos θ₀)).const_add (spiralR θ₀ * Real.sin θ₀)
          have h := (ha.pow 2).add (hb.pow 2)
          have heq_f : (fun t : ℝ => (spiralG θ₀ + t • v) 0 ^ 2 + (spiralG θ₀ + t • v) 1 ^ 2) =
              fun t : ℝ => (spiralR θ₀ * Real.cos θ₀ + t * (-Real.sin θ₀)) ^ 2 +
                (spiralR θ₀ * Real.sin θ₀ + t * Real.cos θ₀) ^ 2 := by
            ext t; rfl
          have heq_d : ((2 : ℕ) : ℝ) * (spiralR θ₀ * Real.cos θ₀ + 0 * (-Real.sin θ₀)) ^ (2 - 1) * (-Real.sin θ₀) +
              ((2 : ℕ) : ℝ) * (spiralR θ₀ * Real.sin θ₀ + 0 * Real.cos θ₀) ^ (2 - 1) * Real.cos θ₀ = 0 := by
            push_cast; ring
          change HasDerivAt (fun t : ℝ => (spiralG θ₀ + t • v) 0 ^ 2 + (spiralG θ₀ + t • v) 1 ^ 2) 0 0
          rw [heq_f]
          have h' : HasDerivAt (fun t : ℝ => (spiralR θ₀ * Real.cos θ₀ + t * (-Real.sin θ₀)) ^ 2 +
              (spiralR θ₀ * Real.sin θ₀ + t * Real.cos θ₀) ^ 2) _ 0 := h
          exact h'.congr_deriv heq_d
        have hpos : (spiralG θ₀ + (0 : ℝ) • v) 0 ^ 2 + (spiralG θ₀ + (0 : ℝ) • v) 1 ^ 2 ≠ 0 := by
          rw [zero_smul, add_zero, ← e2_norm_sq, spiralG_norm hθ₀.1.le]
          exact (pow_pos (spiralR_pos hθ₀.1.le) 2).ne'
        have hsr := hsq.sqrt hpos
        simpa [spiralTheta] using (hsr.sub_const 1).const_mul 10
      have hffv : HasDerivAt (fun t : ℝ => ff (spiralG θ₀ + t • v)) (-1) 0 := by
        have hθ0 : spiralTheta (spiralG θ₀ + (0 : ℝ) • v) = θ₀ := by
          simp [spiralTheta_spiralG hθ₀.1.le]
        have hs : HasDerivAt (fun t : ℝ => Real.sin (spiralTheta (spiralG θ₀ + t • v))) 0 0 := by
          simpa using hθv.sin
        have hc : HasDerivAt (fun t : ℝ => Real.cos (spiralTheta (spiralG θ₀ + t • v))) 0 0 := by
          simpa using hθv.cos
        have hp0 : HasDerivAt (fun t : ℝ => (spiralG θ₀ + t • v) 0) (-Real.sin θ₀) 0 := by
          simpa [v] using ((hasDerivAt_id (0 : ℝ)).mul_const (-Real.sin θ₀)).const_add (spiralG θ₀ 0)
        have hp1 : HasDerivAt (fun t : ℝ => (spiralG θ₀ + t • v) 1) (Real.cos θ₀) 0 := by
          simpa [v] using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos θ₀)).const_add (spiralG θ₀ 1)
        have hd := (hs.mul hp0).sub (hc.mul hp1)
        have heq_d : 0 * (spiralG θ₀ + (0 : ℝ) • v) 0 +
            Real.sin (spiralTheta (spiralG θ₀ + (0 : ℝ) • v)) * (-Real.sin θ₀) -
            (0 * (spiralG θ₀ + (0 : ℝ) • v) 1 +
              Real.cos (spiralTheta (spiralG θ₀ + (0 : ℝ) • v)) * Real.cos θ₀) = -1 := by
          rw [hθ0]
          have := Real.sin_sq_add_cos_sq θ₀; nlinarith
        exact heq_d ▸ hd
      linarith [hdf.unique hffv]
    refine ⟨U, ff, Metric.isOpen_ball, Metric.mem_ball_self hδpos, hcont, hfderiv_ne, ?_⟩
    intro z hz
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      show Real.sin (spiralTheta (spiralG θ)) * (spiralG θ) 0 -
          Real.cos (spiralTheta (spiralG θ)) * (spiralG θ) 1 = 0
      rw [spiralTheta_spiralG hθ.1.le]
      change Real.sin θ * (spiralR θ * Real.cos θ) - Real.cos θ * (spiralR θ * Real.sin θ) = 0
      ring
    · intro hfz
      obtain ⟨habs, hθmem⟩ := hθ_range z hz
      set θ := spiralTheta z
      have hz_norm : ‖z‖ = spiralR θ := by
        unfold θ spiralTheta spiralR; rw [← e2_norm]; ring
      let tdir : E2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
      let lam : ℝ := inner ℝ z tdir
      have hlam_eq : z = lam • tdir := by
        have hsin0 : Real.sin θ * z 0 - Real.cos θ * z 1 = 0 := hfz
        have hsc := Real.sin_sq_add_cos_sq θ
        ext i; fin_cases i
        · show z 0 = (lam • tdir) 0
          simp only [lam, tdir, e2_inner, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -z 0 * hsc + Real.sin θ * hsin0
        · show z 1 = (lam • tdir) 1
          simp only [lam, tdir, e2_inner, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -z 1 * hsc - Real.cos θ * hsin0
      have hlam_pos : 0 < lam := by
        have hdot : inner ℝ (spiralG θ₀) tdir = spiralR θ₀ * Real.cos (θ - θ₀) := by
          rw [e2_inner]
          simp only [spiralG, tdir, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [Real.cos_sub]; ring
        have hcos_lb : (1 : ℝ) / 2 ≤ Real.cos (θ - θ₀) := by
          have : Real.cos (1 / 2) ≤ Real.cos (θ - θ₀) := by
            rw [← Real.cos_abs (θ - θ₀)]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
              ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ habs.le
          have hlb := Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))
          linarith
        have hdiff : |inner ℝ (z - spiralG θ₀) tdir| ≤ ‖z - spiralG θ₀‖ := by
          calc |inner ℝ (z - spiralG θ₀) tdir| ≤ ‖z - spiralG θ₀‖ * ‖tdir‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖z - spiralG θ₀‖ := by
                have ht : ‖tdir‖ = 1 := by
                  rw [e2_norm]
                  change Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 1
                  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
                rw [ht, mul_one]
        have hd : ‖z - spiralG θ₀‖ < 1 / 20 := by
          have hball : ‖z - spiralG θ₀‖ < δ := by
            simpa only [U, Metric.mem_ball, dist_eq_norm] using hz
          exact hball.trans_le (min_le_right _ _)
        have hsub : inner ℝ z tdir = inner ℝ (spiralG θ₀) tdir + inner ℝ (z - spiralG θ₀) tdir := by
          rw [inner_sub_left]; ring
        have hlb1 : (1 : ℝ) / 2 < inner ℝ (spiralG θ₀) tdir := by
          rw [hdot]; have : 1 < spiralR θ₀ := by unfold spiralR; linarith [hθ₀.1]
          nlinarith
        linarith [(abs_le.mp hdiff).1]
      have hlam_val : lam = spiralR θ := by
        have htdir : ‖tdir‖ = 1 := by
          rw [e2_norm]; simp [tdir, Real.cos_sq_add_sin_sq]
        have := congrArg norm hlam_eq
        rw [hz_norm, norm_smul, Real.norm_of_nonneg hlam_pos.le, htdir, mul_one] at this
        exact this.symm
      refine ⟨θ, hθmem, ?_⟩
      ext i; fin_cases i
      · have := congrArg (fun w : E2 => w 0) hlam_eq
        simp [spiralG, tdir, hlam_val] at this ⊢; exact this.symm
      · have := congrArg (fun w : E2 => w 1) hlam_eq
        simp [spiralG, tdir, hlam_val] at this ⊢; exact this.symm
  have hcurv : CurvatureAtLeast spiralM (1 / 3) := by
    intro γ I hI hγc hmaps hunit t ht
    let θf : ℝ → ℝ := fun s => spiralTheta (γ s)
    have hγ_eq : ∀ s ∈ I, γ s = spiralG (θf s) := by
      intro s hs
      obtain ⟨θ, hθ, hθeq⟩ := hmaps hs
      simp only [θf, ← hθeq, spiralTheta_spiralG hθ.1.le]
    have hθ_range : ∀ s ∈ I, θf s ∈ Set.Ioo 0 (4 * Real.pi) := by
      intro s hs
      obtain ⟨θ, hθ, hθeq⟩ := hmaps hs
      simpa only [θf, ← hθeq, spiralTheta_spiralG hθ.1.le] using hθ
    have hθ_c2_on : ContDiffOn ℝ 2 θf I := fun s hs =>
      ((contDiffAt_spiralTheta (hnz_of_mem (γ s) (hmaps hs))).comp s
        (hγc.contDiffAt (hI.mem_nhds hs))).contDiffWithinAt
    have hθ_d : DifferentiableAt ℝ θf t :=
      (hθ_c2_on.contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
    have hθ'_d : DifferentiableAt ℝ (deriv θf) t :=
      ((hθ_c2_on.deriv_of_isOpen hI (m := 1) (by norm_num)).differentiableOn (by norm_num)).differentiableAt
        (hI.mem_nhds ht)
    have hγ_ev : γ =ᶠ[nhds t] fun s => spiralG (θf s) := by
      filter_upwards [hI.mem_nhds ht] with s hs; exact hγ_eq s hs
    have hγ'_ev : deriv γ =ᶠ[nhds t] fun s => deriv θf s • spiralG' (θf s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hθs : DifferentiableAt ℝ θf s :=
        ((contDiffAt_spiralTheta (hnz_of_mem (γ s) (hmaps hs))).comp s
          (hγc.contDiffAt (hI.mem_nhds hs))).differentiableAt (by norm_num)
      have hev : γ =ᶠ[nhds s] fun r => spiralG (θf r) := by
        filter_upwards [hI.mem_nhds hs] with r hr; exact hγ_eq r hr
      have hd : HasDerivAt (fun r => spiralG (θf r)) (deriv θf s • spiralG' (θf s)) s :=
        (hasDerivAt_spiralG (θf s)).scomp s hθs.hasDerivAt
      exact (hd.congr_of_eventuallyEq hev).deriv
    have hγ'_t : deriv γ t = deriv θf t • spiralG' (θf t) := hγ'_ev.eq_of_nhds
    have hθ'_sq : deriv θf t ^ 2 * spiralS (θf t) ^ 2 = 1 := by
      have h1 : ‖deriv γ t‖ ^ 2 = 1 := by rw [hunit t ht, one_pow]
      rw [hγ'_t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, spiralG'_norm_sq] at h1
      exact h1
    have hγ''_t : deriv (deriv γ) t =
        deriv (deriv θf) t • spiralG' (θf t) + deriv θf t ^ 2 • spiralG'' (θf t) := by
      have h1 : HasDerivAt (fun s => spiralG' (θf s)) (deriv θf t • spiralG'' (θf t)) t :=
        (hasDerivAt_spiralG' (θf t)).scomp t hθ_d.hasDerivAt
      have h2 := hθ'_d.hasDerivAt.smul h1
      have h3 : HasDerivAt (deriv γ)
          (deriv θf t • (deriv θf t • spiralG'' (θf t)) + deriv (deriv θf) t • spiralG' (θf t)) t :=
        h2.congr_of_eventuallyEq hγ'_ev
      rw [h3.deriv, add_comm, smul_smul, sq]
    set θ := θf t
    have hθm : θ ∈ Set.Ioo 0 (4 * Real.pi) := hθ_range t ht
    have hSpos : 0 < spiralS θ := spiralS_pos θ
    have hnt_norm : ‖(spiralS θ)⁻¹ • spiralUn θ‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hSpos.le, spiralUn_norm,
        inv_mul_cancel₀ hSpos.ne']
    have hdot : inner ℝ (deriv (deriv γ) t) ((spiralS θ)⁻¹ • spiralUn θ) =
        -((spiralR θ ^ 2 + 2 * (1 / 10 : ℝ) ^ 2) / spiralS θ ^ 3) := by
      rw [hγ''_t, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, conj_trivial, conj_trivial, inner_spiralG'_spiralUn,
        inner_spiralG''_spiralUn]
      have hθsq : deriv θf t ^ 2 = (spiralS θ ^ 2)⁻¹ :=
        eq_inv_of_mul_eq_one_left hθ'_sq
      rw [hθsq]
      field_simp [hSpos.ne']
      ring
    have hcs : |inner ℝ (deriv (deriv γ) t) ((spiralS θ)⁻¹ • spiralUn θ)| ≤
        ‖deriv (deriv γ) t‖ := by
      calc |inner ℝ (deriv (deriv γ) t) ((spiralS θ)⁻¹ • spiralUn θ)|
          ≤ ‖deriv (deriv γ) t‖ * ‖(spiralS θ)⁻¹ • spiralUn θ‖ := abs_real_inner_le_norm _ _
        _ = ‖deriv (deriv γ) t‖ := by rw [hnt_norm, mul_one]
    have hS_lt : spiralS θ < 3 := by
      unfold spiralS spiralR
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h1 : (1 + θ / 10) ^ 2 + (1 / 10 : ℝ) ^ 2 < 9 := by nlinarith [hθm.1, hθm.2]
      calc Real.sqrt ((1 + θ / 10) ^ 2 + (1 / 10 : ℝ) ^ 2) < Real.sqrt 9 :=
            Real.sqrt_lt_sqrt (by positivity) h1
        _ = 3 := by norm_num
    have hlb : (1 : ℝ) / 3 ≤ (spiralR θ ^ 2 + 2 * (1 / 10 : ℝ) ^ 2) / spiralS θ ^ 3 := by
      have hnum : spiralS θ ^ 2 ≤ spiralR θ ^ 2 + 2 * (1 / 10 : ℝ) ^ 2 := by
        rw [spiralS, Real.sq_sqrt (by positivity)]; nlinarith
      have h1 : (spiralS θ)⁻¹ ≤ (spiralR θ ^ 2 + 2 * (1 / 10 : ℝ) ^ 2) / spiralS θ ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        calc (spiralS θ)⁻¹ * spiralS θ ^ 3 = spiralS θ ^ 2 := by field_simp [hSpos.ne']
          _ ≤ spiralR θ ^ 2 + 2 * (1 / 10 : ℝ) ^ 2 := hnum
      have h2 : (1 : ℝ) / 3 ≤ (spiralS θ)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hSpos hS_lt.le
      exact h2.trans h1
    rw [hdot, abs_neg, abs_of_pos (by positivity)] at hcs
    exact hlb.trans hcs
  have hunitN : ∀ z ∈ spiralM, UnitNormalAt spiralM z (spiralN z) := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hSpos : 0 < spiralS θ := spiralS_pos θ
    refine ⟨?_, fun γ I t hI ht hmaps hγt hdiff => ?_⟩
    · simp only [spiralN, spiralTheta_spiralG hθ.1.le, norm_smul, norm_inv,
        Real.norm_of_nonneg hSpos.le, spiralUn_norm, inv_mul_cancel₀ hSpos.ne']
    · let θf : ℝ → ℝ := fun s => spiralTheta (γ s)
      have hθ_d : DifferentiableAt ℝ θf t :=
        ((contDiffAt_spiralTheta (hnz_of_mem (γ t) (hmaps ht))).differentiableAt (by norm_num)).comp t hdiff
      have hγ_ev : γ =ᶠ[nhds t] fun s => spiralG (θf s) := by
        filter_upwards [hI.mem_nhds ht] with s hs
        obtain ⟨α, hα, hαeq⟩ := hmaps hs
        simp only [θf, ← hαeq, spiralTheta_spiralG hα.1.le]
      have hd : deriv γ t = deriv θf t • spiralG' (θf t) :=
        ((hasDerivAt_spiralG (θf t)).scomp t hθ_d.hasDerivAt |>.congr_of_eventuallyEq hγ_ev).deriv
      rw [hd, spiralN, spiralTheta_spiralG hθ.1.le]
      have hθt : θf t = θ := by simp [θf, hγt, spiralTheta_spiralG hθ.1.le]
      rw [hθt, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm, inner_spiralG'_spiralUn, mul_zero, mul_zero]
  have hcontN : ContinuousOn spiralN spiralM := by
    intro z hz
    have hθc : ContinuousAt spiralTheta z :=
      (contDiffAt_spiralTheta (hnz_of_mem z hz)).continuousAt
    have hRc : ContinuousAt (fun w : E2 => spiralR (spiralTheta w)) z :=
      continuousAt_const.add (hθc.div_const 10)
    have hSc : ContinuousAt (fun w : E2 => (spiralS (spiralTheta w))⁻¹) z :=
      (Real.continuous_sqrt.continuousAt.comp ((hRc.pow 2).add continuousAt_const)).inv₀
        (spiralS_pos _).ne'
    have hUnc : ContinuousAt (fun w : E2 => spiralUn (spiralTheta w)) z := by
      have hp : ContinuousAt (fun w : E2 =>
          ![spiralR (spiralTheta w) * Real.cos (spiralTheta w) + (1 / 10 : ℝ) * Real.sin (spiralTheta w),
            spiralR (spiralTheta w) * Real.sin (spiralTheta w) - (1 / 10 : ℝ) * Real.cos (spiralTheta w)]) z :=
        continuousAt_pi.mpr fun i => by
          fin_cases i
          · exact (hRc.mul (Real.continuous_cos.continuousAt.comp hθc)).add
              (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp hθc))
          · exact (hRc.mul (Real.continuous_sin.continuousAt.comp hθc)).sub
              (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp hθc))
      exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.continuousAt.comp hp
    exact (hSc.smul hUnc).continuousWithinAt
  have hpair : ∃ x ∈ spiralM, ∃ y ∈ spiralM, x ≠ y ∧ spiralN x = spiralN y := by
    let θ₁ : ℝ := Real.pi / 2
    have hθ₁ : θ₁ ∈ Set.Ioo 0 (4 * Real.pi) :=
      ⟨by dsimp only [θ₁]; linarith [Real.pi_pos], by dsimp only [θ₁]; linarith [Real.pi_pos]⟩
    let φ : ℝ → ℝ := fun θ => inner ℝ (spiralG' θ) (spiralUn θ₁)
    have hφ_cont : ContinuousOn φ (Set.Icc (2 * Real.pi) (5 * Real.pi / 2)) :=
      fun θ _ => ((hasDerivAt_spiralG' θ).continuousAt.inner continuousAt_const).continuousWithinAt
    have hφ_lo : 0 < φ (2 * Real.pi) := by
      simp only [φ, e2_inner, spiralG', spiralUn, θ₁, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.cos_two_pi, Real.sin_two_pi, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := spiralR_pos hθ₁.1.le
      have h2 := spiralR_pos (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
      nlinarith
    have hφ_hi : φ (5 * Real.pi / 2) < 0 := by
      have hc : Real.cos (5 * Real.pi / 2) = 0 := by
        rw [show (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_pi_div_two]
      have hs : Real.sin (5 * Real.pi / 2) = 1 := by
        rw [show (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_pi_div_two]
      simp only [φ, e2_inner, spiralG', spiralUn, θ₁, Real.cos_pi_div_two, Real.sin_pi_div_two,
        hc, hs, Matrix.cons_val_zero, Matrix.cons_val_one]
      unfold spiralR; linarith [Real.pi_pos]
    obtain ⟨θ₂, hθ₂_Icc, hφ0⟩ := intermediate_value_Icc'
      (by linarith [Real.pi_pos] : 2 * Real.pi ≤ 5 * Real.pi / 2) hφ_cont ⟨hφ_hi.le, hφ_lo.le⟩
    have hθ₂ : θ₂ ∈ Set.Ioo 0 (4 * Real.pi) :=
      ⟨by linarith [hθ₂_Icc.1, Real.pi_pos], by linarith [hθ₂_Icc.2, Real.pi_pos]⟩
    have hne : spiralG θ₁ ≠ spiralG θ₂ := by
      intro heq
      have := congrArg norm heq
      rw [spiralG_norm hθ₁.1.le, spiralG_norm hθ₂.1.le] at this
      unfold spiralR at this; dsimp only [θ₁] at this
      linarith [hθ₂_Icc.1, Real.pi_pos]
    have hneq : spiralN (spiralG θ₁) = spiralN (spiralG θ₂) := by
      simp only [spiralN, spiralTheta_spiralG hθ₁.1.le, spiralTheta_spiralG hθ₂.1.le]
      set n1 := (spiralS θ₁)⁻¹ • spiralUn θ₁
      set n2 := (spiralS θ₂)⁻¹ • spiralUn θ₂
      have hn1 : ‖n1‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (spiralS_pos θ₁).le, spiralUn_norm,
          inv_mul_cancel₀ (spiralS_pos θ₁).ne']
      have hn2 : ‖n2‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (spiralS_pos θ₂).le, spiralUn_norm,
          inv_mul_cancel₀ (spiralS_pos θ₂).ne']
      have hdet : spiralUn θ₁ 0 * spiralUn θ₂ 1 - spiralUn θ₁ 1 * spiralUn θ₂ 0 = 0 := by
        have h1 : spiralG' θ₂ 0 * spiralUn θ₁ 0 + spiralG' θ₂ 1 * spiralUn θ₁ 1 = 0 := by
          simpa [φ, e2_inner] using hφ0
        have h2 : spiralG' θ₂ 0 * spiralUn θ₂ 0 + spiralG' θ₂ 1 * spiralUn θ₂ 1 = 0 := by
          simpa [e2_inner] using inner_spiralG'_spiralUn θ₂
        have hgne : spiralG' θ₂ 0 ^ 2 + spiralG' θ₂ 1 ^ 2 ≠ 0 := by
          rw [← e2_norm_sq, spiralG'_norm_sq]; exact (pow_pos (spiralS_pos θ₂) 2).ne'
        have hmul : (spiralG' θ₂ 0 ^ 2 + spiralG' θ₂ 1 ^ 2) *
            (spiralUn θ₁ 0 * spiralUn θ₂ 1 - spiralUn θ₁ 1 * spiralUn θ₂ 0) = 0 := by
          linear_combination (spiralG' θ₂ 0 * spiralUn θ₂ 1 - spiralG' θ₂ 1 * spiralUn θ₂ 0) * h1 -
            (spiralG' θ₂ 0 * spiralUn θ₁ 1 - spiralG' θ₂ 1 * spiralUn θ₁ 0) * h2
        exact (mul_eq_zero.mp hmul).resolve_left hgne
      have hpos_dot : 0 < inner ℝ (spiralUn θ₁) (spiralUn θ₂) := by
        have hc_nn : 0 ≤ Real.cos θ₂ := by
          have : Real.cos θ₂ = Real.cos (θ₂ - 2 * Real.pi) := (Real.cos_sub_two_pi θ₂).symm
          rw [this]
          exact Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hθ₂_Icc.1, Real.pi_pos], by linarith [hθ₂_Icc.2]⟩
        have hs_nn : 0 ≤ Real.sin θ₂ := by
          have : Real.sin θ₂ = Real.sin (θ₂ - 2 * Real.pi) := (Real.sin_sub_two_pi θ₂).symm
          rw [this]
          exact Real.sin_nonneg_of_mem_Icc
            ⟨by linarith [hθ₂_Icc.1], by linarith [hθ₂_Icc.2, Real.pi_pos]⟩
        have hcs_pos : 0 < Real.cos θ₂ + Real.sin θ₂ := by
          have := Real.sin_sq_add_cos_sq θ₂; nlinarith
        rw [e2_inner]
        simp only [spiralUn, θ₁, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hr1 : 0 < spiralR θ₁ := spiralR_pos hθ₁.1.le
        have hr2 : spiralR θ₁ < spiralR θ₂ := by
          unfold spiralR; dsimp only [θ₁]; linarith [hθ₂_Icc.1, Real.pi_pos]
        have hgoal : (spiralR θ₁ * 0 + 1 / 10 * 1) * (spiralR θ₂ * Real.cos θ₂ + 1 / 10 * Real.sin θ₂) +
            (spiralR θ₁ * 1 - 1 / 10 * 0) * (spiralR θ₂ * Real.sin θ₂ - 1 / 10 * Real.cos θ₂) =
            (spiralR θ₁ * spiralR θ₂ + (1 / 10 : ℝ) ^ 2) * Real.sin θ₂ +
              (1 / 10 : ℝ) * (spiralR θ₂ - spiralR θ₁) * Real.cos θ₂ := by ring
        rw [hgoal]
        have hc1 : 0 < spiralR θ₁ * spiralR θ₂ + (1 / 10 : ℝ) ^ 2 := by nlinarith
        have hc2 : 0 < (1 / 10 : ℝ) * (spiralR θ₂ - spiralR θ₁) := by linarith
        by_cases hc0 : 0 < Real.cos θ₂
        · nlinarith
        · have hc_eq : Real.cos θ₂ = 0 := le_antisymm (not_lt.mp hc0) hc_nn
          have hs_pos : 0 < Real.sin θ₂ := by linarith
          nlinarith
      have hdot_eq : inner ℝ n1 n2 = 1 := by
        have hd_det : n1 0 * n2 1 - n1 1 * n2 0 = 0 := by
          simp only [n1, n2, PiLp.smul_apply, smul_eq_mul]
          linear_combination (spiralS θ₁)⁻¹ * (spiralS θ₂)⁻¹ * hdet
        have hlag : (inner ℝ n1 n2) ^ 2 + (n1 0 * n2 1 - n1 1 * n2 0) ^ 2 =
            ‖n1‖ ^ 2 * ‖n2‖ ^ 2 := by
          rw [e2_inner, e2_norm_sq, e2_norm_sq]; ring
        rw [hd_det, hn1, hn2] at hlag
        have hdn : 0 < inner ℝ n1 n2 := by
          have heq_in : inner ℝ n1 n2 =
              (spiralS θ₁)⁻¹ * ((spiralS θ₂)⁻¹ * inner ℝ (spiralUn θ₁) (spiralUn θ₂)) := by
            simp only [n1, n2, inner_smul_left, inner_smul_right, conj_trivial]
            ring
          rw [heq_in]
          have hs1 : 0 < (spiralS θ₁)⁻¹ := inv_pos.mpr (spiralS_pos θ₁)
          have hs2 : 0 < (spiralS θ₂)⁻¹ := inv_pos.mpr (spiralS_pos θ₂)
          exact mul_pos hs1 (mul_pos hs2 hpos_dot)
        nlinarith
      have hnsq : ‖n1 - n2‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hn1, hn2, hdot_eq]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (n1 - n2)]))
    exact ⟨spiralG θ₁, ⟨θ₁, hθ₁, rfl⟩, spiralG θ₂, ⟨θ₂, hθ₂, rfl⟩, hne, hneq⟩
  have hnoC : ¬∃ C : ℝ, 0 < C ∧ ∀ a ∈ spiralM, ∀ b ∈ spiralM,
      C * (1 / 3) * ‖a - b‖ ≤ ‖spiralN a - spiralN b‖ := by
    rintro ⟨C, hC, hbd⟩
    obtain ⟨x, hx, y, hy, hne, heq⟩ := hpair
    have h := hbd x hx y hy
    rw [heq, sub_self, norm_zero] at h
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith
  exact ⟨spiralM, spiralN, hconn, hreg, hcurv, hunitN, hcontN, hpair, hnoC⟩

end Spiral

end OMA.P_350227

theorem OMA.solution : type_of% @OMA.S_mo_350227_c2.main :=
  ⟨OMA.P_350227.part1, OMA.P_350227.part2, OMA.P_350227.part3, OMA.P_350227.part4⟩
