import OMAStatements.S_arxiv_2503_02225_c2

/-!
Proof of the corrected Unified Sharpness-Aware Minimization theorem (`arxiv-2503.02225-c2`).
All proofs are self-contained over Mathlib using finite product sums for stochastic expectations.
-/

namespace OMA.P_arxiv_2503_02225_c2

open OMA.S_arxiv_2503_02225_c2

private lemma lem_descent_ge (r δ : ℕ → ℝ) (g N : ℝ) (T : ℕ) (hT : 0 < T)
    (_hr : ∀ t, 0 ≤ r t) (hδ : ∀ t, 0 ≤ δ t) (hg : 1 ≤ g) (_hN : 0 ≤ N)
    (hstep : ∀ t < T, r t ≤ g * δ t - δ (t + 1) + N) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r ≤ g ^ T / T * δ 0 + N := by
  have hg_pos : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hg_ne : g ≠ 0 := hg_pos.ne'
  set w : ℕ → ℝ := fun t => (g ^ (t + 1))⁻¹
  have hw_pos : ∀ t, 0 < w t := fun t => inv_pos.mpr (pow_pos hg_pos _)
  set G : ℝ := ∑ t ∈ Finset.range T, w t
  have hG_lb : (T : ℝ) * (g ^ T)⁻¹ ≤ G := by
    calc (T : ℝ) * (g ^ T)⁻¹
        = ∑ _t ∈ Finset.range T, (g ^ T)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, w t := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' : t + 1 ≤ T := Finset.mem_range.mp ht
          exact inv_anti₀ (pow_pos hg_pos _) (pow_le_pow_right₀ hg ht')
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hG_pos : 0 < G := lt_of_lt_of_le (mul_pos hT_pos (inv_pos.mpr (pow_pos hg_pos T))) hG_lb
  set m : ℝ := (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r
  have hsum_step : ∑ t ∈ Finset.range T, w t * r t ≤ δ 0 + N * G := by
    have h1 : ∑ t ∈ Finset.range T, w t * r t ≤
        ∑ t ∈ Finset.range T, (((g ^ t)⁻¹ * δ t - (g ^ (t + 1))⁻¹ * δ (t + 1)) + w t * N) := by
      apply Finset.sum_le_sum
      intro t ht
      have hs := hstep t (Finset.mem_range.mp ht)
      have hmul := mul_le_mul_of_nonneg_left hs (hw_pos t).le
      have hrew : w t * (g * δ t - δ (t + 1) + N) =
          ((g ^ t)⁻¹ * δ t - (g ^ (t + 1))⁻¹ * δ (t + 1)) + w t * N := by
        dsimp only [w]
        rw [pow_succ]
        field_simp [hg_ne]
      linarith
    have htel : ∑ t ∈ Finset.range T, ((g ^ t)⁻¹ * δ t - (g ^ (t + 1))⁻¹ * δ (t + 1)) =
        δ 0 - (g ^ T)⁻¹ * δ T := by
      have h := Finset.sum_range_sub' (fun t => (g ^ t)⁻¹ * δ t) T
      simpa using h
    have hsplit : ∑ t ∈ Finset.range T, (((g ^ t)⁻¹ * δ t - (g ^ (t + 1))⁻¹ * δ (t + 1)) + w t * N) =
        (δ 0 - (g ^ T)⁻¹ * δ T) + N * G := by
      rw [Finset.sum_add_distrib, htel]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hdrop : 0 ≤ (g ^ T)⁻¹ * δ T := mul_nonneg (inv_pos.mpr (pow_pos hg_pos T)).le (hδ T)
    linarith
  have hm_sum : m * G ≤ ∑ t ∈ Finset.range T, w t * r t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have hmt : m ≤ r t := Finset.inf'_le r ht
    rw [mul_comm (w t) (r t)]
    exact mul_le_mul_of_nonneg_right hmt (hw_pos t).le
  have hm_le : m ≤ δ 0 / G + N := by
    have h : m * G ≤ δ 0 + N * G := le_trans hm_sum hsum_step
    have h2 : (m - N) * G ≤ δ 0 := by linarith
    have h3 : m - N ≤ δ 0 / G := (le_div_iff₀ hG_pos).mpr h2
    linarith
  have hdiv : δ 0 / G ≤ g ^ T / T * δ 0 := by
    have hlow_pos : 0 < (T : ℝ) * (g ^ T)⁻¹ := mul_pos hT_pos (inv_pos.mpr (pow_pos hg_pos T))
    calc δ 0 / G
        ≤ δ 0 / ((T : ℝ) * (g ^ T)⁻¹) := div_le_div_of_nonneg_left (hδ 0) hlow_pos hG_lb
      _ = g ^ T / T * δ 0 := by field_simp [hT_pos.ne', (pow_pos hg_pos T).ne']
  linarith

private lemma expAt_const {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (hpsum : ∑ w : Ω, p w = 1)
    (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (c : ℝ) (t : ℕ) :
    expAt p g ρ γ lam x0 (fun _ => c) t = c := by
  unfold expAt
  rw [← Finset.sum_mul]
  have hprod : ∑ ω : Fin t → Ω, ∏ s : Fin t, p (ω s) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin t) (w : Ω) => p w)]
    simp [hpsum]
  rw [hprod, one_mul]

private lemma expAt_zero {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (φ : E → ℝ) :
    expAt p g ρ γ lam x0 φ 0 = φ x0 := by
  simp [expAt, trajFin]

private lemma expAt_mono {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (φ ψ : E → ℝ) (t : ℕ)
    (h : ∀ x, φ x ≤ ψ x) :
    expAt p g ρ γ lam x0 φ t ≤ expAt p g ρ γ lam x0 ψ t := by
  unfold expAt
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left (h _)
  exact Finset.prod_nonneg fun s _ => hp (ω s)

private lemma expAt_nonneg {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (φ : E → ℝ) (t : ℕ)
    (h : ∀ x, 0 ≤ φ x) :
    0 ≤ expAt p g ρ γ lam x0 φ t := by
  unfold expAt
  exact Finset.sum_nonneg fun ω _ =>
    mul_nonneg (Finset.prod_nonneg fun s _ => hp (ω s)) (h _)

private lemma expAt_add {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (φ ψ : E → ℝ) (t : ℕ) :
    expAt p g ρ γ lam x0 (fun x => φ x + ψ x) t =
      expAt p g ρ γ lam x0 φ t + expAt p g ρ γ lam x0 ψ t := by
  unfold expAt
  simp only [mul_add, Finset.sum_add_distrib]

private lemma expAt_mul_left {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (c : ℝ) (φ : E → ℝ) (t : ℕ) :
    expAt p g ρ γ lam x0 (fun x => c * φ x) t = c * expAt p g ρ γ lam x0 φ t := by
  unfold expAt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

private lemma expAt_succ {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (φ : E → ℝ) (t : ℕ) :
    expAt p g ρ γ lam x0 φ (t + 1) =
      expAt p g ρ γ lam x0
        (fun x => ∑ w : Ω, p w * φ (samStep (g w) (ρ t) (γ t) (lam t) x)) t := by
  let e : (Fin t → Ω) × Ω ≃ (Fin (t + 1) → Ω) :=
    { toFun := fun q => Fin.snoc (α := fun _ => Ω) q.1 q.2
      invFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last t))
      left_inv := fun q => by
        ext i
        · simp [Fin.snoc_castSucc]
        · exact Fin.snoc_last (α := fun _ => Ω) q.2 q.1
      right_inv := fun ω => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact Fin.snoc_last (α := fun _ => Ω) (ω (Fin.last t)) (fun i => ω i.castSucc)
        · intro j
          simp [Fin.snoc_castSucc] }
  unfold expAt
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hprod : ∏ s : Fin (t + 1), p (e (ω, w) s) = (∏ s : Fin t, p (ω s)) * p w := by
    change ∏ s : Fin (t + 1), p (Fin.snoc (α := fun _ => Ω) ω w s) = (∏ s : Fin t, p (ω s)) * p w
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have htraj : trajFin g ρ γ lam x0 (t + 1) (e (ω, w)) =
      samStep (g w) (ρ t) (γ t) (lam t) (trajFin g ρ γ lam x0 t ω) := by
    change samStep (g (Fin.snoc (α := fun _ => Ω) ω w (Fin.last t))) (ρ t) (γ t) (lam t)
      (trajFin g ρ γ lam x0 t (fun i => Fin.snoc (α := fun _ => Ω) ω w i.castSucc)) = _
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hprod, htraj]
  ring

private lemma expAt_sq_ge {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (φ : E → ℝ) (t : ℕ) :
    (expAt p g ρ γ lam x0 φ t) ^ 2 ≤ expAt p g ρ γ lam x0 (fun x => (φ x) ^ 2) t := by
  have hprob : ∀ ω : Fin t → Ω, 0 ≤ ∏ s : Fin t, p (ω s) :=
    fun ω => Finset.prod_nonneg fun s _ => hp (ω s)
  have hsum : ∑ ω : Fin t → Ω, ∏ s : Fin t, p (ω s) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin t) (w : Ω) => p w)]
    simp [hpsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t → Ω))
    (fun ω => Real.sqrt (∏ s : Fin t, p (ω s)))
    (fun ω => Real.sqrt (∏ s : Fin t, p (ω s)) * φ (trajFin g ρ γ lam x0 t ω))
  have hlhs : ∑ ω : Fin t → Ω,
      Real.sqrt (∏ s : Fin t, p (ω s)) *
        (Real.sqrt (∏ s : Fin t, p (ω s)) * φ (trajFin g ρ γ lam x0 t ω)) =
      expAt p g ρ γ lam x0 φ t := by
    unfold expAt
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_assoc, Real.mul_self_sqrt (hprob ω)]
  have hr1 : ∑ ω : Fin t → Ω, (Real.sqrt (∏ s : Fin t, p (ω s))) ^ 2 = 1 := by
    calc ∑ ω : Fin t → Ω, (Real.sqrt (∏ s : Fin t, p (ω s))) ^ 2
        = ∑ ω : Fin t → Ω, ∏ s : Fin t, p (ω s) :=
          Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (hprob ω)
      _ = 1 := hsum
  have hr2 : ∑ ω : Fin t → Ω,
      (Real.sqrt (∏ s : Fin t, p (ω s)) * φ (trajFin g ρ γ lam x0 t ω)) ^ 2 =
      expAt p g ρ γ lam x0 (fun x => (φ x) ^ 2) t := by
    unfold expAt
    apply Finset.sum_congr rfl
    intro ω _
    rw [mul_pow, Real.sq_sqrt (hprob ω)]
  rw [hlhs, hr1, hr2, one_mul] at hcs
  exact hcs

private lemma lip_of_unb {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (gradF : E → E) (g : Ω → E → E) (L : ℝ)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖) :
    ∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖ := by
  intro x y
  rw [← hunb x, ← hunb y, ← Finset.sum_sub_distrib]
  calc ‖∑ w : Ω, (p w • g w x - p w • g w y)‖
      ≤ ∑ w : Ω, ‖p w • g w x - p w • g w y‖ := norm_sum_le _ _
    _ = ∑ w : Ω, p w * ‖g w x - g w y‖ := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hp w)]
    _ ≤ ∑ w : Ω, p w * (L * ‖x - y‖) := by
        apply Finset.sum_le_sum
        intro w _
        exact mul_le_mul_of_nonneg_left (hg_lip w x y) (hp w)
    _ = L * ‖x - y‖ := by
        rw [← Finset.sum_mul, hpsum, one_mul]

private lemma descent_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (f : E → ℝ) (gradF : E → E) (L : ℝ)
    (hgrad : ∀ x, HasGradientAt f (gradF x) x)
    (hlip : ∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) :
    ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  intro x y
  let d : E := y - x
  let h : ℝ → ℝ := fun t => f x + t * inner ℝ (gradF x) d + L / 2 * t ^ 2 * ‖d‖ ^ 2 - f (x + t • d)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h
      (inner ℝ (gradF x - gradF (x + t • d)) d + L * t * ‖d‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      have h1 : HasDerivAt (fun s : ℝ => s • d) ((1 : ℝ) • d) t :=
        (hasDerivAt_id t).smul_const d
      rw [one_smul] at h1
      exact h1.const_add x
    have hf_d : HasDerivAt (fun s : ℝ => f (x + s • d)) (inner ℝ (gradF (x + t • d)) d) t := by
      have hfg : HasFDerivAt f (innerSL ℝ (gradF (x + t • d))) (x + t • d) := hgrad (x + t • d)
      exact hfg.comp_hasDerivAt t hline
    have hq1 : HasDerivAt (fun s : ℝ => f x + s * inner ℝ (gradF x) d) (inner ℝ (gradF x) d) t := by
      have := ((hasDerivAt_id t).mul_const (inner ℝ (gradF x) d)).const_add (f x)
      simpa using this
    have hq2 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      refine this.congr_deriv ?_
      ring
    have hsub := (hq1.add hq2).sub hf_d
    refine hsub.congr_deriv ?_
    rw [inner_sub_left]
    ring
  have hh_mono : MonotoneOn h (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
    · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t).deriv]
      have hcs : -inner ℝ (gradF x - gradF (x + t • d)) d ≤
          ‖gradF x - gradF (x + t • d)‖ * ‖d‖ := by
        calc -inner ℝ (gradF x - gradF (x + t • d)) d
            ≤ |inner ℝ (gradF x - gradF (x + t • d)) d| := neg_le_abs _
          _ ≤ ‖gradF x - gradF (x + t • d)‖ * ‖d‖ := abs_real_inner_le_norm _ _
      have hl : ‖gradF x - gradF (x + t • d)‖ ≤ L * t * ‖d‖ := by
        have h0 := hlip x (x + t • d)
        have hd_eq : x - (x + t • d) = -(t • d) := by abel
        rw [hd_eq, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le] at h0
        linarith
      have hmul : ‖gradF x - gradF (x + t • d)‖ * ‖d‖ ≤ L * t * ‖d‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hl (norm_nonneg d)
        linarith [show L * t * ‖d‖ * ‖d‖ = L * t * ‖d‖ ^ 2 by ring]
      linarith
  have h01 : h 0 ≤ h 1 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : h 0 = 0 := by simp [h]
  have h1 : h 1 = f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2 - f y := by
    simp [h, d]
  linarith

private lemma lem_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradF : E → E) (L fInf : ℝ) (hL : 0 < L)
    (hfInf : ∀ x, fInf ≤ f x)
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2) :
    ∀ x, ‖gradF x‖ ^ 2 ≤ 2 * L * (f x - fInf) := by
  intro x
  have h := hdesc x (x - L⁻¹ • gradF x)
  have hinf := hfInf (x - L⁻¹ • gradF x)
  have hsub : x - L⁻¹ • gradF x - x = -(L⁻¹ • gradF x) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le] at h
  have hsimp2 : L⁻¹ * ‖gradF x‖ ^ 2 - L / 2 * (L⁻¹ * ‖gradF x‖) ^ 2 =
      1 / (2 * L) * ‖gradF x‖ ^ 2 := by
    field_simp [hL.ne']
    ring
  have hineq : 1 / (2 * L) * ‖gradF x‖ ^ 2 ≤ f x - fInf := by linarith
  have hmul := mul_le_mul_of_nonneg_left hineq (show 0 ≤ 2 * L by positivity)
  have hlhs : 2 * L * (1 / (2 * L) * ‖gradF x‖ ^ 2) = ‖gradF x‖ ^ 2 := by
    field_simp [hL.ne']
  linarith

private lemma perturb_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (ρ lam : ℝ) (hρ : 0 ≤ ρ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ‖(ρ * (1 - lam + lam / ‖v‖)) • v‖ ≤ ρ * ((1 - lam) * ‖v‖ + lam) := by
  have hcoeff : 0 ≤ ρ * (1 - lam + lam / ‖v‖) := by
    apply mul_nonneg hρ
    have h1 : 0 ≤ 1 - lam := by linarith
    have h2 : 0 ≤ lam / ‖v‖ := div_nonneg hlam0 (norm_nonneg v)
    linarith
  rw [norm_smul, Real.norm_of_nonneg hcoeff]
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    simp
    exact mul_nonneg hρ hlam0
  · have : ρ * (1 - lam + lam / ‖v‖) * ‖v‖ = ρ * ((1 - lam) * ‖v‖ + lam) := by
      field_simp [hv]
    exact this.le

private lemma lem_sam_grad {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (g : Ω → E → E) (L : ℝ) (hL : 0 < L)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖) :
    ∀ x ρ lam, 0 ≤ ρ → 0 ≤ lam → lam ≤ 1 →
      ∑ w : Ω, p w * ‖g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)‖ ^ 2 ≤
        4 * L ^ 2 * ρ ^ 2 * lam ^ 2 +
          2 * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) * ∑ w : Ω, p w * ‖g w x‖ ^ 2 := by
  intro x ρ lam hρ hlam0 hlam1
  have hpt : ∀ w : Ω, ‖g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)‖ ^ 2 ≤
      4 * L ^ 2 * ρ ^ 2 * lam ^ 2 +
        2 * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) * ‖g w x‖ ^ 2 := by
    intro w
    set δ := (ρ * (1 - lam + lam / ‖g w x‖)) • g w x
    have htri : ‖g w (x + δ)‖ ≤ ‖g w (x + δ) - g w x‖ + ‖g w x‖ := by
      have := norm_add_le (g w (x + δ) - g w x) (g w x)
      simpa [sub_add_cancel] using this
    have hlip_d : ‖g w (x + δ) - g w x‖ ≤ L * ρ * ((1 - lam) * ‖g w x‖ + lam) := by
      calc ‖g w (x + δ) - g w x‖
          ≤ L * ‖x + δ - x‖ := hg_lip w (x + δ) x
        _ = L * ‖δ‖ := by simp
        _ ≤ L * (ρ * ((1 - lam) * ‖g w x‖ + lam)) :=
            mul_le_mul_of_nonneg_left (perturb_norm_le (g w x) ρ lam hρ hlam0 hlam1) hL.le
        _ = L * ρ * ((1 - lam) * ‖g w x‖ + lam) := by ring
    have hsq1 : ‖g w (x + δ)‖ ^ 2 ≤ 2 * ‖g w (x + δ) - g w x‖ ^ 2 + 2 * ‖g w x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g w (x + δ) - g w x‖ - ‖g w x‖), norm_nonneg (g w (x + δ))]
    have hsq2 : ‖g w (x + δ) - g w x‖ ^ 2 ≤
        2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 * ‖g w x‖ ^ 2 + 2 * L ^ 2 * ρ ^ 2 * lam ^ 2 := by
      have hnonneg : 0 ≤ ‖g w (x + δ) - g w x‖ := norm_nonneg _
      have hs : ‖g w (x + δ) - g w x‖ ^ 2 ≤ (L * ρ * ((1 - lam) * ‖g w x‖ + lam)) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg ((1 - lam) * ‖g w x‖ - lam), sq_nonneg (L * ρ)]
    linarith
  calc ∑ w : Ω, p w * ‖g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)‖ ^ 2
      ≤ ∑ w : Ω, p w * (4 * L ^ 2 * ρ ^ 2 * lam ^ 2 +
          2 * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) * ‖g w x‖ ^ 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hp w)
    _ = (∑ w : Ω, p w) * (4 * L ^ 2 * ρ ^ 2 * lam ^ 2) +
          2 * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) * ∑ w : Ω, p w * ‖g w x‖ ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = 4 * L ^ 2 * ρ ^ 2 * lam ^ 2 +
          2 * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) * ∑ w : Ω, p w * ‖g w x‖ ^ 2 := by
        rw [hpsum, one_mul]

private lemma lem_sam_prod {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (gradF : E → E) (g : Ω → E → E) (L : ℝ) (hL : 0 < L)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖) :
    ∀ x ρ lam β, 0 ≤ ρ → 0 ≤ lam → lam ≤ 1 → 0 < β →
      (1 - β / 2) * ‖gradF x‖ ^ 2 - L ^ 2 * ρ ^ 2 * lam ^ 2 / β -
          L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * (∑ w : Ω, p w * ‖g w x‖ ^ 2) ≤
        ∑ w : Ω, p w * inner ℝ (g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)) (gradF x) := by
  intro x ρ lam β hρ hlam0 hlam1 hβ
  have hmain_id : ∑ w : Ω, p w * inner ℝ (g w x) (gradF x) = ‖gradF x‖ ^ 2 := by
    calc ∑ w : Ω, p w * inner ℝ (g w x) (gradF x)
        = ∑ w : Ω, inner ℝ (p w • g w x) (gradF x) :=
          Finset.sum_congr rfl fun w _ => by rw [inner_smul_left]; simp
      _ = inner ℝ (∑ w : Ω, p w • g w x) (gradF x) := (sum_inner _ _ _).symm
      _ = inner ℝ (gradF x) (gradF x) := by rw [hunb x]
      _ = ‖gradF x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hpt : ∀ w : Ω,
      - (β / 2) * ‖gradF x‖ ^ 2 - L ^ 2 * ρ ^ 2 * lam ^ 2 / β -
          L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * ‖g w x‖ ^ 2 ≤
        inner ℝ (g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x) - g w x) (gradF x) := by
    intro w
    set δ := (ρ * (1 - lam + lam / ‖g w x‖)) • g w x
    have hcs : -inner ℝ (g w (x + δ) - g w x) (gradF x) ≤
        ‖g w (x + δ) - g w x‖ * ‖gradF x‖ := by
      calc -inner ℝ (g w (x + δ) - g w x) (gradF x)
          ≤ |inner ℝ (g w (x + δ) - g w x) (gradF x)| := neg_le_abs _
        _ ≤ ‖g w (x + δ) - g w x‖ * ‖gradF x‖ := abs_real_inner_le_norm _ _
    have hlip_d : ‖g w (x + δ) - g w x‖ ≤ L * ρ * (1 - lam) * ‖g w x‖ + L * ρ * lam := by
      calc ‖g w (x + δ) - g w x‖
          ≤ L * ‖x + δ - x‖ := hg_lip w (x + δ) x
        _ = L * ‖δ‖ := by simp
        _ ≤ L * (ρ * ((1 - lam) * ‖g w x‖ + lam)) :=
            mul_le_mul_of_nonneg_left (perturb_norm_le (g w x) ρ lam hρ hlam0 hlam1) hL.le
        _ = L * ρ * (1 - lam) * ‖g w x‖ + L * ρ * lam := by ring
    have hy1 : L * ρ * (1 - lam) * ‖g w x‖ * ‖gradF x‖ ≤
        (β / 4) * ‖gradF x‖ ^ 2 + L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * ‖g w x‖ ^ 2 := by
      have hsq : 0 ≤ (β / 2 * ‖gradF x‖ - L * ρ * (1 - lam) * ‖g w x‖) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (β / 2 * ‖gradF x‖ - L * ρ * (1 - lam) * ‖g w x‖) ^ 2 / β :=
        div_nonneg hsq hβ.le
      have heq : (β / 2 * ‖gradF x‖ - L * ρ * (1 - lam) * ‖g w x‖) ^ 2 / β =
          (β / 4) * ‖gradF x‖ ^ 2 + L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * ‖g w x‖ ^ 2 -
            L * ρ * (1 - lam) * ‖g w x‖ * ‖gradF x‖ := by
        field_simp [hβ.ne']
        ring
      linarith
    have hy2 : L * ρ * lam * ‖gradF x‖ ≤
        (β / 4) * ‖gradF x‖ ^ 2 + L ^ 2 * ρ ^ 2 * lam ^ 2 / β := by
      have hsq : 0 ≤ (β / 2 * ‖gradF x‖ - L * ρ * lam) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (β / 2 * ‖gradF x‖ - L * ρ * lam) ^ 2 / β :=
        div_nonneg hsq hβ.le
      have heq : (β / 2 * ‖gradF x‖ - L * ρ * lam) ^ 2 / β =
          (β / 4) * ‖gradF x‖ ^ 2 + L ^ 2 * ρ ^ 2 * lam ^ 2 / β -
            L * ρ * lam * ‖gradF x‖ := by
        field_simp [hβ.ne']
        ring
      linarith
    have hm := mul_le_mul_of_nonneg_right hlip_d (norm_nonneg (gradF x))
    linarith
  have hsum_diff :
      -(β / 2) * ‖gradF x‖ ^ 2 - L ^ 2 * ρ ^ 2 * lam ^ 2 / β -
          L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * (∑ w : Ω, p w * ‖g w x‖ ^ 2) ≤
        ∑ w : Ω, p w *
          inner ℝ (g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x) - g w x) (gradF x) := by
    calc -(β / 2) * ‖gradF x‖ ^ 2 - L ^ 2 * ρ ^ 2 * lam ^ 2 / β -
            L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * (∑ w : Ω, p w * ‖g w x‖ ^ 2)
        = (∑ w : Ω, p w) * (-(β / 2) * ‖gradF x‖ ^ 2 - L ^ 2 * ρ ^ 2 * lam ^ 2 / β) -
            L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * (∑ w : Ω, p w * ‖g w x‖ ^ 2) := by
          rw [hpsum, one_mul]
      _ = ∑ w : Ω, p w * (-(β / 2) * ‖gradF x‖ ^ 2 - L ^ 2 * ρ ^ 2 * lam ^ 2 / β -
            L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * ‖g w x‖ ^ 2) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ w : Ω, p w *
            inner ℝ (g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x) - g w x) (gradF x) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hp w)
  have hsplit : ∑ w : Ω, p w * inner ℝ (g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)) (gradF x) =
      ∑ w : Ω, p w * inner ℝ (g w x) (gradF x) +
        ∑ w : Ω, p w *
          inner ℝ (g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x) - g w x) (gradF x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [inner_sub_left]; ring
  linarith

private lemma one_step_er {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (f : E → ℝ) (gradF : E → E) (g : Ω → E → E) (L fInf A B C : ℝ) (hL : 0 < L)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (her : SatisfiesER p g f gradF fInf A B C)
    (ρ γ lam : ℝ) (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x : E) :
    ∑ w : Ω, p w * (f (samStep (g w) ρ γ lam x) - fInf) ≤
      (f x - fInf) -
        γ * (1 - L * ρ / 2 -
          B * L * (ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ)) * ‖gradF x‖ ^ 2 +
        2 * A * γ * L * (ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ) * (f x - fInf) +
        γ * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * (lam ^ 2 + C * (1 - lam) ^ 2)) := by
  let gw : Ω → E := fun w => g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)
  have hstep_pt : ∀ w : Ω, f (samStep (g w) ρ γ lam x) - fInf ≤
      (f x - fInf) - γ * inner ℝ (gw w) (gradF x) + (L * γ ^ 2 / 2) * ‖gw w‖ ^ 2 := by
    intro w
    have hd := hdesc x (samStep (g w) ρ γ lam x)
    have hdiff : samStep (g w) ρ γ lam x - x = -(γ • gw w) := by
      simp [samStep, gw]
    rw [hdiff, inner_neg_right, inner_smul_right,
        norm_neg, norm_smul, Real.norm_of_nonneg hγ.le] at hd
    rw [real_inner_comm (gw w) (gradF x)] at hd
    linarith [show L / 2 * (γ * ‖gw w‖) ^ 2 = L * γ ^ 2 / 2 * ‖gw w‖ ^ 2 by ring]
  have hsum_step : ∑ w : Ω, p w * (f (samStep (g w) ρ γ lam x) - fInf) ≤
      (f x - fInf) - γ * (∑ w : Ω, p w * inner ℝ (gw w) (gradF x)) +
        (L * γ ^ 2 / 2) * (∑ w : Ω, p w * ‖gw w‖ ^ 2) := by
    calc ∑ w : Ω, p w * (f (samStep (g w) ρ γ lam x) - fInf)
        ≤ ∑ w : Ω, p w * ((f x - fInf) - γ * inner ℝ (gw w) (gradF x) +
            (L * γ ^ 2 / 2) * ‖gw w‖ ^ 2) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hstep_pt w) (hp w)
      _ = (∑ w : Ω, p w) * (f x - fInf) - γ * (∑ w : Ω, p w * inner ℝ (gw w) (gradF x)) +
            (L * γ ^ 2 / 2) * (∑ w : Ω, p w * ‖gw w‖ ^ 2) := by
          simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul]
          congr 1
          · congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
      _ = (f x - fInf) - γ * (∑ w : Ω, p w * inner ℝ (gw w) (gradF x)) +
            (L * γ ^ 2 / 2) * (∑ w : Ω, p w * ‖gw w‖ ^ 2) := by
          rw [hpsum, one_mul]
  have hgrad_bd := lem_sam_grad p hp hpsum g L hL hg_lip x ρ lam hρ hlam0 hlam1
  have hprod_bd :
      (1 - L * ρ / 2) * ‖gradF x‖ ^ 2 - L * ρ * lam ^ 2 -
          L * ρ * (1 - lam) ^ 2 * (∑ w : Ω, p w * ‖g w x‖ ^ 2) ≤
        ∑ w : Ω, p w * inner ℝ (gw w) (gradF x) := by
    by_cases hρ0 : ρ = 0
    · subst hρ0
      simp only [zero_mul, mul_zero, zero_div, sub_zero, add_zero, zero_smul, gw]
      have hid : ∑ w : Ω, p w * inner ℝ (g w x) (gradF x) = ‖gradF x‖ ^ 2 := by
        calc ∑ w : Ω, p w * inner ℝ (g w x) (gradF x)
            = ∑ w : Ω, inner ℝ (p w • g w x) (gradF x) :=
              Finset.sum_congr rfl fun w _ => by rw [inner_smul_left]; simp
          _ = inner ℝ (∑ w : Ω, p w • g w x) (gradF x) := (sum_inner _ _ _).symm
          _ = inner ℝ (gradF x) (gradF x) := by rw [hunb x]
          _ = ‖gradF x‖ ^ 2 := real_inner_self_eq_norm_sq _
      linarith
    · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
      have hβ : 0 < L * ρ := mul_pos hL hρpos
      have h := lem_sam_prod p hp hpsum gradF g L hL hunb hg_lip x ρ lam (L * ρ) hρ hlam0 hlam1 hβ
      have hs1 : L ^ 2 * ρ ^ 2 * lam ^ 2 / (L * ρ) = L * ρ * lam ^ 2 := by
        field_simp [hL.ne', hρpos.ne']
      have hs2 : L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / (L * ρ) = L * ρ * (1 - lam) ^ 2 := by
        field_simp [hL.ne', hρpos.ne']
      rw [hs1, hs2] at h
      exact h
  have h1 := mul_le_mul_of_nonneg_left hprod_bd hγ.le
  have h2 := mul_le_mul_of_nonneg_left hgrad_bd (show 0 ≤ L * γ ^ 2 / 2 by positivity)
  have hcoeff_er : 0 ≤ γ * L * (ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ) := by
    positivity
  have her_x := mul_le_mul_of_nonneg_left (her x) hcoeff_er
  linarith

private lemma one_step_pl_er {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (f : E → ℝ) (gradF : E → E) (g : Ω → E → E) (L fInf μ A B C : ℝ) (hL : 0 < L)
    (hμ : 0 < μ) (hBA : 0 < B * μ + A) (hA : 0 ≤ A)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (hpl : ∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2)
    (her : SatisfiesER p g f gradF fInf A B C)
    (lam ρ γ : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hρ : 0 ≤ ρ)
    (hγ : 0 < γ) (hγ_le : γ ≤ gammaStar L μ A B lam ρ) (x : E) :
    ∑ w : Ω, p w * (f (samStep (g w) ρ γ lam x) - fInf) ≤
      (1 - γ * μ) * (f x - fInf) +
        γ * L * (C * γ + ρ * (1 + 2 * γ * L ^ 2 * ρ) * (lam ^ 2 + C * (1 - lam) ^ 2)) := by
  have h1 := one_step_er p hp hpsum f gradF g L fInf A B C hL hunb hg_lip hdesc her ρ γ lam
    hρ hγ hlam0 hlam1 x
  set K := ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ
  have hK_nonneg : 0 ≤ K := by positivity
  have hpl_use : 2 * A * γ * L * K * (f x - fInf) ≤ (A / μ) * γ * L * K * ‖gradF x‖ ^ 2 := by
    have hc : 0 ≤ (A / μ) * γ * L * K := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hpl x) hc
    have heq : (A / μ) * γ * L * K * (2 * μ * (f x - fInf)) = 2 * A * γ * L * K * (f x - fInf) := by
      field_simp [hμ.ne']
    linarith
  have hdenom_pos : 0 < 2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) := by
    positivity
  have hγ_mul : γ * (2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1)) ≤
      μ - L * ρ * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2) :=
    (le_div_iff₀ hdenom_pos).mp hγ_le
  have hcoef_ge : 1 / 2 ≤ 1 - L * ρ / 2 - (B + A / μ) * L * K := by
    have hmu_ne : μ ≠ 0 := hμ.ne'
    have hkey : (L * ρ / 2 + (B + A / μ) * L * K) * (2 * μ) ≤ μ := by
      have heq : (L * ρ / 2 + (B + A / μ) * L * K) * (2 * μ) =
          L * ρ * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2) +
            γ * (2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1)) := by
        dsimp only [K]
        field_simp [hmu_ne]
        ring
      linarith
    nlinarith
  have hgrad_drop :
      -γ * (1 - L * ρ / 2 - (B + A / μ) * L * K) * ‖gradF x‖ ^ 2 ≤ -γ * μ * (f x - fInf) := by
    have hsq : 0 ≤ ‖gradF x‖ ^ 2 := sq_nonneg _
    have hstep1 : (1 / 2) * ‖gradF x‖ ^ 2 ≤
        (1 - L * ρ / 2 - (B + A / μ) * L * K) * ‖gradF x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef_ge hsq
    have hstep2 : γ * (1 / 2 * ‖gradF x‖ ^ 2) ≤
        γ * ((1 - L * ρ / 2 - (B + A / μ) * L * K) * ‖gradF x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hstep1 hγ.le
    have hstep3 := mul_le_mul_of_nonneg_left (hpl x) hγ.le
    linarith
  have hneigh : γ * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * (lam ^ 2 + C * (1 - lam) ^ 2)) =
      γ * L * (C * γ + ρ * (1 + 2 * γ * L ^ 2 * ρ) * (lam ^ 2 + C * (1 - lam) ^ 2)) := by
    ring
  linarith

private lemma thm_pl_const {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (f : E → ℝ) (gradF : E → E) (g : Ω → E → E) (L fInf μ A B C lam ρ γ : ℝ) (x0 : E)
    (hL : 0 < L) (hμ : 0 < μ) (hA : 0 ≤ A) (hBA : 0 < B * μ + A)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (hpl : ∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2)
    (her : SatisfiesER p g f gradF fInf A B C)
    (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ)
    (hγ : 0 < γ) (hγ_le : γ ≤ gammaStar L μ A B lam ρ) (hγμ : γ * μ ≤ 1) :
    ∀ t : ℕ,
      expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0 (fun x => f x - fInf) t ≤
        (1 - γ * μ) ^ t * (f x0 - fInf) + plNeigh L μ C lam ρ γ := by
  intro t
  induction t with
  | zero =>
    rw [expAt_zero]
    simp only [pow_zero, one_mul]
    have hN : 0 ≤ plNeigh L μ C lam ρ γ := by
      unfold plNeigh
      positivity
    linarith
  | succ t ih =>
    rw [expAt_succ]
    have hpt : ∀ x, ∑ w : Ω, p w * (f (samStep (g w) ρ γ lam x) - fInf) ≤
        (1 - γ * μ) * (f x - fInf) + γ * μ * plNeigh L μ C lam ρ γ := by
      intro x
      have h := one_step_pl_er p hp hpsum f gradF g L fInf μ A B C hL hμ hBA hA
        hunb hg_lip hdesc hpl her lam ρ γ hlam0 hlam1 hρ hγ hγ_le x
      have hneq : γ * μ * plNeigh L μ C lam ρ γ =
          γ * L * (C * γ + ρ * (1 + 2 * γ * L ^ 2 * ρ) * (lam ^ 2 + C * (1 - lam) ^ 2)) := by
        unfold plNeigh
        field_simp [hμ.ne']
      linarith
    have h1 := expAt_mono p hp g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0 _ _ t hpt
    rw [expAt_add, expAt_mul_left, expAt_const p hpsum] at h1
    have hcoef : 0 ≤ 1 - γ * μ := by linarith
    have h2 := mul_le_mul_of_nonneg_left ih hcoef
    have h3 : (1 - γ * μ) * ((1 - γ * μ) ^ t * (f x0 - fInf) + plNeigh L μ C lam ρ γ) +
        γ * μ * plNeigh L μ C lam ρ γ =
        (1 - γ * μ) ^ (t + 1) * (f x0 - fInf) + plNeigh L μ C lam ρ γ := by
      rw [pow_succ]
      ring
    linarith

private lemma thm_pl_dec {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (f : E → ℝ) (gradF : E → E) (g : Ω → E → E) (L fInf μ A B C lam : ℝ) (x0 : E)
    (hL : 0 < L) (hμ : 0 < μ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hBA : 0 < B * μ + A)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hfInf : ∀ x, fInf ≤ f x)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (hpl : ∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2)
    (her : SatisfiesER p g f gradF fInf A B C)
    (hρs : 0 < rhoStar L μ A B lam / 2)
    (hγs : 0 < gammaStar L μ A B lam (rhoStar L μ A B lam / 2)) :
    let ρs := rhoStar L μ A B lam / 2
    let γs := gammaStar L μ A B lam ρs
    let ρt : ℕ → ℝ := fun t => min (1 / (2 * (t : ℝ) + 1)) ρs
    let γt : ℕ → ℝ := fun t => min ((2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ)) γs
    ∃ (tStar : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ t : ℕ, max 1 tStar ≤ t →
        expAt p g ρt γt (fun _ => lam) x0 (fun x => f x - fInf) t ≤ M / (t : ℝ) := by
  intro ρs γs ρt γt
  set δ : ℕ → ℝ := fun t => expAt p g ρt γt (fun _ => lam) x0 (fun x => f x - fInf) t
  have hδ_nonneg : ∀ t, 0 ≤ δ t := fun t =>
    expAt_nonneg p hp g ρt γt (fun _ => lam) x0 _ t (fun x => sub_nonneg.mpr (hfInf x))
  have hγstar_mono : ∀ ρ, 0 ≤ ρ → ρ ≤ ρs → γs ≤ gammaStar L μ A B lam ρ := by
    intro ρ hρ hρ_le
    unfold gammaStar
    have hnum_ge : μ - L * ρs * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2) ≤
        μ - L * ρ * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2) := by
      have hc : 0 ≤ L * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2) := by positivity
      nlinarith
    have hden_pos : 0 < 2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) := by
      positivity
    have hden_le : 2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) ≤
        2 * L * (B * μ + A) * (2 * L ^ 2 * ρs ^ 2 * (1 - lam) ^ 2 + 1) := by
      have hsq : ρ ^ 2 ≤ ρs ^ 2 := by nlinarith
      have hc : 0 ≤ 2 * L * (B * μ + A) := by positivity
      have hc2 : 0 ≤ 2 * L ^ 2 * (1 - lam) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hsq, hc2]) hc
    have hnum_s_nonneg : 0 ≤ μ - L * ρs * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2) := by
      have hds : 0 < 2 * L * (B * μ + A) * (2 * L ^ 2 * ρs ^ 2 * (1 - lam) ^ 2 + 1) := by
        positivity
      have h := (lt_div_iff₀ hds).mp hγs
      rw [zero_mul] at h
      exact h.le
    exact div_le_div₀ (le_trans hnum_s_nonneg hnum_ge) hnum_ge hden_pos hden_le
  set R : ℝ := C * L
  set Q : ℝ := L * (1 + 2 * L ^ 2 / μ) * (lam ^ 2 + C * (1 - lam) ^ 2)
  have hR_nonneg : 0 ≤ R := by positivity
  have hQ_nonneg : 0 ≤ Q := by positivity
  have hstep : ∀ t : ℕ, δ (t + 1) ≤ (1 - γt t * μ) * δ t + Q * γt t * ρt t + R * (γt t) ^ 2 := by
    intro t
    have hρt_nn : 0 ≤ ρt t := le_min (by positivity) hρs.le
    have hγt_pos : 0 < γt t := lt_min (by positivity) hγs
    have hγt_le_star : γt t ≤ gammaStar L μ A B lam (ρt t) :=
      le_trans (min_le_right _ _) (hγstar_mono (ρt t) hρt_nn (min_le_right _ _))
    have hγρ_le : γt t * ρt t ≤ 1 / μ := by
      have h1 : γt t ≤ (2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ) := min_le_left _ _
      have h2 : ρt t ≤ 1 / (2 * (t : ℝ) + 1) := min_le_left _ _
      have hm : γt t * ρt t ≤
          (2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ) * (1 / (2 * (t : ℝ) + 1)) :=
        mul_le_mul h1 h2 hρt_nn (by positivity)
      have hsimp : (2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ) * (1 / (2 * (t : ℝ) + 1)) =
          1 / (((t : ℝ) + 1) ^ 2 * μ) := by
        have hne : (2 * (t : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne, hμ.ne']
      rw [hsimp] at hm
      have hsq : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) t]
      exact le_trans hm (div_le_div_of_nonneg_left zero_le_one hμ (by nlinarith only [hμ, hsq]))
    have hpt : ∀ x, ∑ w : Ω, p w * (f (samStep (g w) (ρt t) (γt t) lam x) - fInf) ≤
        (1 - γt t * μ) * (f x - fInf) + (Q * γt t * ρt t + R * (γt t) ^ 2) := by
      intro x
      have h := one_step_pl_er p hp hpsum f gradF g L fInf μ A B C hL hμ hBA hA
        hunb hg_lip hdesc hpl her lam (ρt t) (γt t) hlam0 hlam1
        hρt_nn hγt_pos hγt_le_star x
      have htail : γt t * L * (C * γt t + ρt t * (1 + 2 * γt t * L ^ 2 * ρt t) *
          (lam ^ 2 + C * (1 - lam) ^ 2)) ≤ Q * γt t * ρt t + R * (γt t) ^ 2 := by
        have hfac : 1 + 2 * γt t * L ^ 2 * ρt t ≤ 1 + 2 * L ^ 2 / μ := by
          have : 2 * L ^ 2 * (γt t * ρt t) ≤ 2 * L ^ 2 * (1 / μ) :=
            mul_le_mul_of_nonneg_left hγρ_le (by positivity)
          linarith [show 2 * γt t * L ^ 2 * ρt t = 2 * L ^ 2 * (γt t * ρt t) by ring,
            show 2 * L ^ 2 * (1 / μ) = 2 * L ^ 2 / μ by ring]
        have hL_bd : γt t * L * (ρt t * (1 + 2 * γt t * L ^ 2 * ρt t) *
            (lam ^ 2 + C * (1 - lam) ^ 2)) ≤ Q * γt t * ρt t := by
          have hm := mul_le_mul_of_nonneg_left hfac (show 0 ≤ L * (γt t * ρt t *
            (lam ^ 2 + C * (1 - lam) ^ 2)) by positivity)
          dsimp only [Q]
          linarith [show γt t * L * (ρt t * (1 + 2 * γt t * L ^ 2 * ρt t) *
              (lam ^ 2 + C * (1 - lam) ^ 2)) =
              L * (γt t * ρt t * (lam ^ 2 + C * (1 - lam) ^ 2)) *
                (1 + 2 * γt t * L ^ 2 * ρt t) by ring,
            show L * (1 + 2 * L ^ 2 / μ) * (lam ^ 2 + C * (1 - lam) ^ 2) * γt t * ρt t =
              L * (γt t * ρt t * (lam ^ 2 + C * (1 - lam) ^ 2)) *
                (1 + 2 * L ^ 2 / μ) by ring]
        dsimp only [R]
        linarith
      linarith
    change expAt p g ρt γt (fun _ => lam) x0 (fun x => f x - fInf) (t + 1) ≤ _
    rw [expAt_succ]
    have h1 := expAt_mono p hp g ρt γt (fun _ => lam) x0 _ _ t hpt
    rw [expAt_add, expAt_mul_left, expAt_const p hpsum] at h1
    dsimp only [δ]
    linarith only [h1]
  obtain ⟨tStar, htStar⟩ : ∃ tStar : ℕ, 1 / ρs ≤ (tStar : ℝ) ∧ 2 / (μ * γs) ≤ (tStar : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (max (1 / ρs) (2 / (μ * γs)))
    exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn⟩
  set K : ℝ := (Q * μ + 4 * R) / μ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  set M : ℝ := (tStar : ℝ) ^ 2 * δ tStar + K
  refine ⟨tStar, M, add_nonneg (mul_nonneg (sq_nonneg _) (hδ_nonneg _)) hK_nn, ?_⟩
  have hstep_sq : ∀ t : ℕ, tStar ≤ t → ((t : ℝ) + 1) ^ 2 * δ (t + 1) - (t : ℝ) ^ 2 * δ t ≤ K := by
    intro t ht
    have ht_real : (tStar : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have hρ_eq : ρt t = 1 / (2 * (t : ℝ) + 1) := by
      apply min_eq_left
      have h1 : 1 / ρs ≤ 2 * (t : ℝ) + 1 := by linarith [htStar.1]
      exact (div_le_iff₀ (by positivity : 0 < 2 * (t : ℝ) + 1)).mpr <| by
        have h := (div_le_iff₀ hρs).mp h1
        rw [mul_comm]
        exact h
    have hγ_eq : γt t = (2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ) := by
      apply min_eq_left
      have h1 : 2 / (μ * γs) ≤ (t : ℝ) + 1 := by linarith [htStar.2]
      have h2 : 2 ≤ ((t : ℝ) + 1) * (μ * γs) := (div_le_iff₀ (mul_pos hμ hγs)).mp h1
      have h3 : 2 * (t : ℝ) + 1 ≤ 2 * ((t : ℝ) + 1) := by linarith
      have h4 : 2 * (t : ℝ) + 1 ≤ ((t : ℝ) + 1) ^ 2 * μ * γs := by
        have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (t : ℝ) + 1 by positivity)
        linarith
      exact (div_le_iff₀ (by positivity : 0 < ((t : ℝ) + 1) ^ 2 * μ)).mpr (by linarith)
    have hs := hstep t
    rw [hρ_eq, hγ_eq] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ ((t : ℝ) + 1) ^ 2 by positivity)
    have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2t1_ne : 2 * (t : ℝ) + 1 ≠ 0 := by positivity
    have hcoef : ((t : ℝ) + 1) ^ 2 *
        (1 - (2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ) * μ) = (t : ℝ) ^ 2 := by
      field_simp [ht1_ne, hμ.ne']
      ring
    have hqterm : ((t : ℝ) + 1) ^ 2 *
        (Q * ((2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ)) * (1 / (2 * (t : ℝ) + 1))) =
        Q / μ := by
      field_simp [ht1_ne, h2t1_ne, hμ.ne']
    have hrterm : ((t : ℝ) + 1) ^ 2 *
        (R * ((2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ)) ^ 2) ≤ 4 * R / μ ^ 2 := by
      have hbd : (2 * (t : ℝ) + 1) ^ 2 ≤ 4 * ((t : ℝ) + 1) ^ 2 := by nlinarith
      have hden_pos : 0 < ((t : ℝ) + 1) ^ 2 * μ ^ 2 := by positivity
      have heq : ((t : ℝ) + 1) ^ 2 *
          (R * ((2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ)) ^ 2) =
          R * (2 * (t : ℝ) + 1) ^ 2 / (((t : ℝ) + 1) ^ 2 * μ ^ 2) := by
        field_simp [ht1_ne, hμ.ne']
      rw [heq]
      rw [div_le_div_iff₀ hden_pos (pow_pos hμ 2)]
      have h1 : R * (2 * (t : ℝ) + 1) ^ 2 ≤ R * (4 * ((t : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hbd hR_nonneg
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hμ.le 2)
      linarith only [h2]
    have hKeq : Q / μ + 4 * R / μ ^ 2 = K := by
      dsimp only [K]
      field_simp [hμ.ne']
    have hmul' : ((t : ℝ) + 1) ^ 2 * δ (t + 1) ≤
        ((t : ℝ) + 1) ^ 2 * (1 - (2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ) * μ) * δ t +
        ((t : ℝ) + 1) ^ 2 *
          (Q * ((2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ)) * (1 / (2 * (t : ℝ) + 1))) +
        ((t : ℝ) + 1) ^ 2 *
          (R * ((2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ)) ^ 2) := by
      linarith only [hmul]
    rw [hcoef, hqterm] at hmul'
    linarith only [hmul', hrterm, hKeq]
  have htel : ∀ k : ℕ, ((tStar + k : ℕ) : ℝ) ^ 2 * δ (tStar + k) ≤
      (tStar : ℝ) ^ 2 * δ tStar + (k : ℝ) * K := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep_sq (tStar + k) (Nat.le_add_right _ _)
      have hcast : ((tStar + k + 1 : ℕ) : ℝ) = ((tStar + k : ℕ) : ℝ) + 1 := by
        push_cast; ring
      have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [show tStar + (k + 1) = tStar + k + 1 by omega, hcast, hkcast]
      linarith only [ih, hs]
  intro t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htS : tStar ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmain := htel (t - tStar)
  rw [Nat.add_sub_cancel' htS] at hmain
  have hk_le : ((t - tStar : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have h1_le_t : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
  have hsq_bd : (t : ℝ) ^ 2 * δ t ≤ (t : ℝ) * M := by
    dsimp only [M]
    have hA1 : (tStar : ℝ) ^ 2 * δ tStar ≤ (t : ℝ) * ((tStar : ℝ) ^ 2 * δ tStar) :=
      le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (hδ_nonneg _)) h1_le_t
    have hA2 : ((t - tStar : ℕ) : ℝ) * K ≤ (t : ℝ) * K :=
      mul_le_mul_of_nonneg_right hk_le hK_nn
    linarith only [hmain, hA1, hA2]
  rw [le_div_iff₀ ht_pos]
  dsimp only [δ] at hsq_bd
  have h1 : (t : ℝ) * (expAt p g ρt γt (fun _ => lam) x0 (fun x => f x - fInf) t * (t : ℝ)) ≤
      (t : ℝ) * M := by
    linarith only [hsq_bd, show (t : ℝ) ^ 2 * expAt p g ρt γt (fun _ => lam) x0 (fun x => f x - fInf) t =
      (t : ℝ) * (expAt p g ρt γt (fun _ => lam) x0 (fun x => f x - fInf) t * (t : ℝ)) by ring]
  exact le_of_mul_le_mul_left h1 ht_pos

private lemma prop_nonconvex {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (f : E → ℝ) (gradF : E → E) (g : Ω → E → E) (L fInf A B C lam ρ γ : ℝ) (x0 : E)
    (T : ℕ) (hT : 0 < T)
    (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hfInf : ∀ x, fInf ≤ f x)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (her : SatisfiesER p g f gradF fInf A B C)
    (hρ : 0 ≤ ρ) (h4Lρ : 4 * L * ρ ≤ 1) (h8Bρ : 8 * B * L * (1 - lam) ^ 2 * ρ ≤ 1)
    (hγ : 0 < γ) (h8Bγ : 8 * B * L * γ ≤ 1) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          (fun x => ‖gradF x‖ ^ 2) t) ≤
      2 * (1 + 2 * A * γ * L * (ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ)) ^ T /
          ((T : ℝ) * γ) * (f x0 - fInf) +
        2 * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * (lam ^ 2 + C * (1 - lam) ^ 2)) := by
  set K := ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ
  set gfac := 1 + 2 * A * γ * L * K
  set N0 := γ * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * (lam ^ 2 + C * (1 - lam) ^ 2))
  have hK_nn : 0 ≤ K := by positivity
  have hN0_nn : 0 ≤ N0 := by positivity
  have hgfac_ge : 1 ≤ gfac := by
    dsimp only [gfac]
    have : 0 ≤ 2 * A * γ * L * K := by positivity
    linarith
  have hcoef : L * ρ / 2 + B * L * K ≤ 1 / 2 := by
    have h1 : L * ρ / 2 ≤ 1 / 8 := by linarith
    have h2 : B * L * ρ * (1 - lam) ^ 2 ≤ 1 / 8 := by linarith
    have h3 : B * L * γ ≤ 1 / 8 := by linarith
    have h4 : 2 * B * γ * L ^ 3 * ρ ^ 2 * (1 - lam) ^ 2 ≤ 1 / 8 := by
      have hsq : L ^ 2 * ρ ^ 2 ≤ 1 / 16 := by nlinarith [mul_nonneg hL.le hρ]
      have hblg : 0 ≤ B * L * γ * (1 - lam) ^ 2 := by positivity
      have hblg_le : B * L * γ * (1 - lam) ^ 2 ≤ 1 / 8 := by
        have hlam_sq : (1 - lam) ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg hB hL.le) hγ.le]
      nlinarith [show 2 * B * γ * L ^ 3 * ρ ^ 2 * (1 - lam) ^ 2 =
        2 * (L ^ 2 * ρ ^ 2) * (B * L * γ * (1 - lam) ^ 2) by ring]
    linarith [show B * L * K = B * L * ρ * (1 - lam) ^ 2 +
      2 * B * γ * L ^ 3 * ρ ^ 2 * (1 - lam) ^ 2 + B * L * γ by dsimp only [K]; ring]
  set δ : ℕ → ℝ := fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
    (fun x => f x - fInf) t
  set r : ℕ → ℝ := fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
    (fun x => ‖gradF x‖ ^ 2) t
  have hrec : ∀ t < T, r t ≤ gfac * (2 / γ * δ t) - 2 / γ * δ (t + 1) + 2 / γ * N0 := by
    intro t _
    have hpt : ∀ x, ∑ w : Ω, p w * (f (samStep (g w) ρ γ lam x) - fInf) ≤
        gfac * (f x - fInf) - (γ / 2) * ‖gradF x‖ ^ 2 + N0 := by
      intro x
      have h := one_step_er p hp hpsum f gradF g L fInf A B C hL hunb hg_lip hdesc her
        ρ γ lam hρ hγ hlam0 hlam1 x
      have hgrad_bd : (γ / 2) * ‖gradF x‖ ^ 2 ≤ γ * (1 - L * ρ / 2 - B * L * K) * ‖gradF x‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith
      dsimp only [gfac, N0, K]
      linarith
    have h1 : δ (t + 1) ≤ gfac * δ t - (γ / 2) * r t + N0 := by
      change expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0 (fun x => f x - fInf) (t + 1) ≤ _
      rw [expAt_succ]
      have hm := expAt_mono p hp g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0 _ _ t hpt
      rw [expAt_add, expAt_const p hpsum] at hm
      have heq_sub : expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          (fun x => gfac * (f x - fInf) - γ / 2 * ‖gradF x‖ ^ 2) t =
          gfac * δ t - (γ / 2) * r t := by
        have hadd := expAt_add p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          (fun x => gfac * (f x - fInf)) (fun x => -(γ / 2) * ‖gradF x‖ ^ 2) t
        have hm1 := expAt_mul_left p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          gfac (fun x => f x - fInf) t
        have hm2 := expAt_mul_left p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          (-(γ / 2)) (fun x => ‖gradF x‖ ^ 2) t
        have : (fun x => gfac * (f x - fInf) - γ / 2 * ‖gradF x‖ ^ 2) =
            (fun x => gfac * (f x - fInf) + (-(γ / 2)) * ‖gradF x‖ ^ 2) := by
          ext x; ring
        rw [this, hadd, hm1, hm2]; ring
      rw [heq_sub] at hm
      exact hm
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / γ by positivity)
    have hrew : 2 / γ * (gfac * δ t - (γ / 2) * r t + N0) =
        gfac * (2 / γ * δ t) - r t + 2 / γ * N0 := by
      field_simp [hγ.ne']
    linarith only [hmul, hrew]
  have hdec := lem_descent_ge r (fun t => 2 / γ * δ t) gfac (2 / γ * N0) T hT
    (fun t => expAt_nonneg p hp _ _ _ _ x0 _ t fun x => sq_nonneg _)
    (fun t => mul_nonneg (by positivity)
      (expAt_nonneg p hp _ _ _ _ x0 _ t fun x => sub_nonneg.mpr (hfInf x)))
    hgfac_ge (by positivity) hrec
  have hδ0 : δ 0 = f x0 - fInf := expAt_zero p g _ _ _ x0 _
  rw [hδ0] at hdec
  have hrew1 : gfac ^ T / (T : ℝ) * (2 / γ * (f x0 - fInf)) =
      2 * gfac ^ T / ((T : ℝ) * γ) * (f x0 - fInf) := by
    field_simp [hγ.ne', (Nat.cast_pos.mpr hT).ne']
  have hrew2 : 2 / γ * N0 =
      2 * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * (lam ^ 2 + C * (1 - lam) ^ 2)) := by
    dsimp only [N0]
    field_simp [hγ.ne']
  linarith

private lemma thm_nonconvex {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
    (f : E → ℝ) (gradF : E → E) (g : Ω → E → E) (L fInf A B C lam ε : ℝ) (x0 : E)
    (T : ℕ) (hT : 0 < T)
    (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hε : 0 < ε)
    (hfInf : ∀ x, fInf ≤ f x)
    (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
    (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (hsmooth : ∀ x, ‖gradF x‖ ^ 2 ≤ 2 * L * (f x - fInf))
    (her : SatisfiesER p g f gradF fInf A B C)
    (hT_ge : let δ0 := f x0 - fInf
      let M1 := 96 * B
      let M2 := 144 * A * L ^ 2 * (1 - lam) ^ 2
      let M3 := 5184 * L * A ^ 2 * (1 - lam) ^ 4 * δ0 / ε ^ 2
      let M4 := 864 * δ0 * A / ε ^ 2
      let M5 := 144 * C / ε ^ 2
      let M6 := 288 * L ^ 2 * (C * (1 - lam) ^ 2 + lam ^ 2) / ε ^ 2
      (δ0 * L / ε ^ 2) * max M1 (max M2 (max M3 (max M4 (max M5 M6)))) ≤ (T : ℝ)) :
    ∃ ρ γ : ℝ, 0 ≤ ρ ∧ 0 < γ ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          (fun x => ‖gradF x‖) t) ≤ ε := by
  set δ0 := f x0 - fInf
  have hδ0_nn : 0 ≤ δ0 := sub_nonneg.mpr (hfInf x0)
  by_cases hδ0_zero : δ0 = 0
  · refine ⟨0, 1, le_rfl, zero_lt_one, ?_⟩
    have h0 : ‖gradF x0‖ = 0 := by
      have hs := hsmooth x0
      have hd0 : f x0 - fInf = 0 := hδ0_zero
      rw [hd0, mul_zero] at hs
      exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
    have hle := Finset.inf'_le
      (fun t => expAt p g (fun _ => 0) (fun _ => 1) (fun _ => lam) x0 (fun x => ‖gradF x‖) t)
      (Finset.mem_range.mpr hT)
    rw [expAt_zero, h0] at hle
    exact le_trans hle hε.le
  · have hδ0_pos : 0 < δ0 := lt_of_le_of_ne hδ0_nn (Ne.symm hδ0_zero)
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    set S := C * (1 - lam) ^ 2 + lam ^ 2
    have hS_nn : 0 ≤ S := by positivity
    set γ : ℝ := 12 * δ0 / ((T : ℝ) * ε ^ 2)
    have hγ_pos : 0 < γ := by positivity
    set r1 : ℝ := 1 / (4 * L)
    set r2 : ℝ := if B * (1 - lam) ^ 2 = 0 then 1 else 1 / (8 * B * L * (1 - lam) ^ 2)
    set r3 : ℝ := 1 / Real.sqrt (T : ℝ)
    set r4 : ℝ := if S = 0 then 1 else ε ^ 2 / (12 * L * S)
    set ρ : ℝ := min r1 (min r2 (min r3 r4))
    have hρ_pos : 0 < ρ := by
      apply lt_min (by positivity)
      apply lt_min
      · dsimp only [r2]; split_ifs with h
        · exact zero_lt_one
        · have hpos : 0 < B * (1 - lam) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
          have hden : 0 < 8 * B * L * (1 - lam) ^ 2 := by
            have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hL) hpos
            linarith only [this, show 8 * B * L * (1 - lam) ^ 2 = 8 * L * (B * (1 - lam) ^ 2) by ring]
          exact div_pos zero_lt_one hden
      · apply lt_min (by positivity)
        · dsimp only [r4]; split_ifs with h
          · exact zero_lt_one
          · have : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm h)
            positivity
    have hρ_r1 : ρ ≤ r1 := min_le_left _ _
    have hρ_r2 : ρ ≤ r2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ_r3 : ρ ≤ r3 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hρ_r4 : ρ ≤ r4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hρ_le1 : ρ ≤ 1 := by
      have hsq : 1 ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT_ge1
      exact le_trans hρ_r3 ((div_le_one (by positivity)).mpr hsq)
    have h4Lρ : 4 * L * ρ ≤ 1 := by
      have := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp hρ_r1
      linarith
    have h8Bρ : 8 * B * L * (1 - lam) ^ 2 * ρ ≤ 1 := by
      dsimp only [r2] at hρ_r2
      split_ifs at hρ_r2 with h
      · have : 8 * B * L * (1 - lam) ^ 2 * ρ = 8 * L * ρ * (B * (1 - lam) ^ 2) := by ring
        rw [this, h, mul_zero]; exact zero_le_one
      · have hpos : 0 < 8 * B * L * (1 - lam) ^ 2 := by
          have : 0 < B * (1 - lam) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
          nlinarith
        have := (le_div_iff₀ hpos).mp hρ_r2
        linarith
    have hfac_pos : 0 ≤ δ0 * L / ε ^ 2 := by positivity
    have hM1 : (δ0 * L / ε ^ 2) * (96 * B) ≤ (T : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hfac_pos) hT_ge
    have hM2 : (δ0 * L / ε ^ 2) * (144 * A * L ^ 2 * (1 - lam) ^ 2) ≤ (T : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_max_left _ _) (le_max_right _ _)) hfac_pos) hT_ge
    have hM3 : (δ0 * L / ε ^ 2) * (5184 * L * A ^ 2 * (1 - lam) ^ 4 * δ0 / ε ^ 2) ≤ (T : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hfac_pos) hT_ge
    have hM4 : (δ0 * L / ε ^ 2) * (864 * δ0 * A / ε ^ 2) ≤ (T : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
          (le_max_right _ _)) hfac_pos) hT_ge
    have hM5 : (δ0 * L / ε ^ 2) * (144 * C / ε ^ 2) ≤ (T : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hfac_pos) hT_ge
    have hM6 : (δ0 * L / ε ^ 2) * (288 * L ^ 2 * S / ε ^ 2) ≤ (T : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) le_rfl) hfac_pos) hT_ge
    have h8Bγ : 8 * B * L * γ ≤ 1 := by
      dsimp only [γ]
      have h1 : 96 * B * L * δ0 ≤ (T : ℝ) * ε ^ 2 := by
        have := (div_le_iff₀ (pow_pos hε 2)).mp
          (by linarith [show δ0 * L / ε ^ 2 * (96 * B) = 96 * B * L * δ0 / ε ^ 2 by ring] :
            96 * B * L * δ0 / ε ^ 2 ≤ (T : ℝ))
        linarith
      rw [show 8 * B * L * (12 * δ0 / ((T : ℝ) * ε ^ 2)) =
        96 * B * L * δ0 / ((T : ℝ) * ε ^ 2) by ring]
      exact (div_le_one (by positivity)).mpr h1
    have hprop := prop_nonconvex p hp hpsum f gradF g L fInf A B C lam ρ γ x0 T hT
      hL hA hB hC hlam0 hlam1 hfInf hunb hg_lip hdesc her hρ_pos.le h4Lρ h8Bρ hγ_pos h8Bγ
    set x := 2 * A * γ * L * (ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ)
    have hTx : (T : ℝ) * x ≤ 1 := by
      have ht1 : 2 * (T : ℝ) * A * L * γ * ρ * (1 - lam) ^ 2 ≤ 1 / 3 := by
        have hsqrt_ge : 72 * L * A * (1 - lam) ^ 2 * δ0 / ε ^ 2 ≤ Real.sqrt (T : ℝ) := by
          have hsq_le : (72 * L * A * (1 - lam) ^ 2 * δ0 / ε ^ 2) ^ 2 ≤ (T : ℝ) := by
            have heq : (72 * L * A * (1 - lam) ^ 2 * δ0 / ε ^ 2) ^ 2 =
                δ0 * L / ε ^ 2 * (5184 * L * A ^ 2 * (1 - lam) ^ 4 * δ0 / ε ^ 2) := by
              field_simp [hε.ne']; ring
            linarith
          exact Real.le_sqrt_of_sq_le hsq_le
        have hρ_bound : ρ ≤ 1 / Real.sqrt (T : ℝ) := hρ_r3
        have hmul := mul_le_mul_of_nonneg_left hρ_bound
          (show 0 ≤ 2 * (T : ℝ) * A * L * γ * (1 - lam) ^ 2 by positivity)
        have hsimp : 2 * (T : ℝ) * A * L * γ * (1 - lam) ^ 2 * (1 / Real.sqrt (T : ℝ)) =
            (24 * L * A * (1 - lam) ^ 2 * δ0 / ε ^ 2) / Real.sqrt (T : ℝ) := by
          dsimp only [γ]
          field_simp [hT_pos.ne', hε.ne', (Real.sqrt_pos.mpr hT_pos).ne']
          ring
        have hbd : (24 * L * A * (1 - lam) ^ 2 * δ0 / ε ^ 2) / Real.sqrt (T : ℝ) ≤ 1 / 3 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hT_pos)]
          have hdiv : 24 * L * A * (1 - lam) ^ 2 * δ0 / ε ^ 2 =
              (1 / 3) * (72 * L * A * (1 - lam) ^ 2 * δ0 / ε ^ 2) := by ring
          linarith only [hsqrt_ge, hdiv]
        linarith only [hmul, hsimp, hbd]
      have ht3 : 2 * (T : ℝ) * A * L * γ ^ 2 ≤ 1 / 3 := by
        have hsimp : 2 * (T : ℝ) * A * L * γ ^ 2 =
            288 * A * L * δ0 ^ 2 / ((T : ℝ) * ε ^ 4) := by
          dsimp only [γ]
          field_simp [hT_pos.ne', hε.ne']
          ring
        have h1 : 864 * A * L * δ0 ^ 2 ≤ (T : ℝ) * ε ^ 4 := by
          have := (div_le_iff₀ (pow_pos hε 4)).mp
            (by linarith [show δ0 * L / ε ^ 2 * (864 * δ0 * A / ε ^ 2) =
              864 * A * L * δ0 ^ 2 / ε ^ 4 by ring] :
              864 * A * L * δ0 ^ 2 / ε ^ 4 ≤ (T : ℝ))
          linarith only [this]
        have hbd : 288 * A * L * δ0 ^ 2 / ((T : ℝ) * ε ^ 4) ≤ 1 / 3 := by
          rw [div_le_iff₀ (by positivity)]
          linarith only [h1]
        linarith only [hsimp, hbd]
      have ht2 : 4 * (T : ℝ) * A * L ^ 3 * γ ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 ≤ 1 / 3 := by
        have hLρsq : L ^ 2 * ρ ^ 2 ≤ 1 / 16 := by
          have := mul_le_mul h4Lρ h4Lρ (by positivity) (by norm_num)
          linarith only [this, show 4 * L * ρ * (4 * L * ρ) = 16 * (L ^ 2 * ρ ^ 2) by ring]
        have hlsq : (1 - lam) ^ 2 ≤ 1 := by nlinarith only [hlam0, hlam1]
        have hfac_nn : 0 ≤ 2 * (T : ℝ) * A * L * γ ^ 2 := by positivity
        have h1 : 2 * (L ^ 2 * ρ ^ 2) * (1 - lam) ^ 2 ≤ 1 / 8 := by
          have := mul_le_mul hLρsq hlsq (sq_nonneg _) (by norm_num)
          linarith only [this]
        have h2 := mul_le_mul h1 ht3 hfac_nn (by norm_num)
        linarith only [h2, show 2 * (L ^ 2 * ρ ^ 2) * (1 - lam) ^ 2 * (2 * (T : ℝ) * A * L * γ ^ 2) =
          4 * (T : ℝ) * A * L ^ 3 * γ ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 by ring]
      have hTx_eq : (T : ℝ) * x =
          2 * (T : ℝ) * A * L * γ * ρ * (1 - lam) ^ 2 +
            4 * (T : ℝ) * A * L ^ 3 * γ ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 +
            2 * (T : ℝ) * A * L * γ ^ 2 := by
        dsimp only [x]; ring
      linarith only [ht1, ht2, ht3, hTx_eq]
    have hexp_bd : (1 + x) ^ T ≤ 3 := by
      have hx_nn : 0 ≤ x := by positivity
      have h1x : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
      calc (1 + x) ^ T
          ≤ (Real.exp x) ^ T := pow_le_pow_left₀ (by linarith only [hx_nn]) h1x T
        _ = Real.exp ((T : ℝ) * x) := (Real.exp_nat_mul x T).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hTx
        _ ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hterm1 : 2 * (1 + x) ^ T / ((T : ℝ) * γ) * δ0 ≤ ε ^ 2 / 2 := by
      have hnum : 2 * (1 + x) ^ T ≤ 2 * 3 := by linarith only [hexp_bd]
      have hm := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnum (mul_pos hT_pos hγ_pos).le) hδ0_pos.le
      have hsimp : 2 * 3 / ((T : ℝ) * γ) * δ0 = ε ^ 2 / 2 := by
        dsimp only [γ]
        field_simp [hT_pos.ne', hε.ne', hδ0_pos.ne']
        ring
      linarith only [hm, hsimp]
    have hterm2 : 2 * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * S) ≤ ε ^ 2 / 2 := by
      have h2a : 2 * L * C * γ ≤ ε ^ 2 / 6 := by
        have hsimp : 2 * L * C * γ = 24 * L * C * δ0 / ((T : ℝ) * ε ^ 2) := by
          dsimp only [γ]; field_simp [hT_pos.ne', hε.ne']; ring
        have hM5' : 144 * L * C * δ0 / ε ^ 4 ≤ (T : ℝ) := by
          have heq : δ0 * L / ε ^ 2 * (144 * C / ε ^ 2) = 144 * L * C * δ0 / ε ^ 4 := by ring
          rw [← heq]; exact hM5
        have h1 : 144 * L * C * δ0 ≤ (T : ℝ) * ε ^ 4 := (div_le_iff₀ (pow_pos hε 4)).mp hM5'
        rw [hsimp, div_le_iff₀ (mul_pos hT_pos (pow_pos hε 2))]
        have heq : ε ^ 2 / 6 * ((T : ℝ) * ε ^ 2) = (T : ℝ) * ε ^ 4 / 6 := by ring
        linarith only [h1, heq]
      have h2b : 2 * L * ρ * S ≤ ε ^ 2 / 6 := by
        dsimp only [r4] at hρ_r4
        split_ifs at hρ_r4 with h
        · rw [h, mul_zero]; positivity
        · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm h)
          have hden : 0 < 12 * L * S := mul_pos (mul_pos (by norm_num) hL) hSpos
          have hm := (le_div_iff₀ hden).mp hρ_r4
          linarith only [hm, show ρ * (12 * L * S) = 6 * (2 * L * ρ * S) by ring]
      have h2c : 4 * L ^ 3 * γ * ρ ^ 2 * S ≤ ε ^ 2 / 6 := by
        have hρsq : ρ ^ 2 ≤ 1 := by
          have := mul_le_mul hρ_le1 hρ_le1 hρ_pos.le zero_le_one
          linarith only [this, show ρ * ρ = ρ ^ 2 by ring]
        have hstep : 4 * L ^ 3 * γ * ρ ^ 2 * S ≤ 4 * L ^ 3 * γ * S := by
          have hc : 0 ≤ 4 * L ^ 3 * γ * S := by positivity
          have hm := mul_le_mul_of_nonneg_left hρsq hc
          linarith only [hm, show 4 * L ^ 3 * γ * S * ρ ^ 2 = 4 * L ^ 3 * γ * ρ ^ 2 * S by ring]
        have hsimp : 4 * L ^ 3 * γ * S = 48 * L ^ 3 * S * δ0 / ((T : ℝ) * ε ^ 2) := by
          dsimp only [γ]; field_simp [hT_pos.ne', hε.ne']; ring
        have hM6' : 288 * L ^ 3 * S * δ0 / ε ^ 4 ≤ (T : ℝ) := by
          have heq : δ0 * L / ε ^ 2 * (288 * L ^ 2 * S / ε ^ 2) = 288 * L ^ 3 * S * δ0 / ε ^ 4 := by ring
          rw [← heq]; exact hM6
        have h1 : 288 * L ^ 3 * S * δ0 ≤ (T : ℝ) * ε ^ 4 := (div_le_iff₀ (pow_pos hε 4)).mp hM6'
        have hbd : 48 * L ^ 3 * S * δ0 / ((T : ℝ) * ε ^ 2) ≤ ε ^ 2 / 6 := by
          rw [div_le_iff₀ (mul_pos hT_pos (pow_pos hε 2))]
          have heq : ε ^ 2 / 6 * ((T : ℝ) * ε ^ 2) = (T : ℝ) * ε ^ 4 / 6 := by ring
          linarith only [h1, heq]
        linarith only [hstep, hsimp, hbd]
      have heq_t2 : 2 * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * S) =
          2 * L * C * γ + 2 * L * ρ * S + 4 * L ^ 3 * γ * ρ ^ 2 * S := by ring
      linarith only [h2a, h2b, h2c, heq_t2]
    have hinf_sq : (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          (fun x => ‖gradF x‖ ^ 2) t) ≤ ε ^ 2 := by
      have : lam ^ 2 + C * (1 - lam) ^ 2 = S := by dsimp only [S]; ring
      rw [this] at hprop
      have hd0eq : f x0 - fInf = δ0 := rfl
      rw [hd0eq] at hprop
      linarith only [hprop, hterm1, hterm2]
    obtain ⟨t0, ht0_mem, ht0_eq⟩ := Finset.exists_mem_eq_inf'
      (Finset.nonempty_range_iff.mpr hT.ne')
      (fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
        (fun x => ‖gradF x‖ ^ 2) t)
    refine ⟨ρ, γ, hρ_pos.le, hγ_pos, ?_⟩
    have ht0_sq : expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
        (fun x => ‖gradF x‖ ^ 2) t0 ≤ ε ^ 2 := by
      linarith only [hinf_sq, ht0_eq]
    have hcs := expAt_sq_ge p hp hpsum g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
      (fun x => ‖gradF x‖) t0
    have hnn := expAt_nonneg p hp g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
      (fun x => ‖gradF x‖) t0 (fun x => norm_nonneg _)
    have ht0_le : expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
        (fun x => ‖gradF x‖) t0 ≤ ε :=
      le_of_sq_le_sq (le_trans hcs ht0_sq) hε.le
    exact le_trans (Finset.inf'_le _ ht0_mem) ht0_le

private lemma prop_B1_arbitrary {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (hn : 0 < n) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (fi : Fin n → E → ℝ) (gi : Fin n → E → E) (Li : Fin n → ℝ) (fInf_i : Fin n → ℝ)
    (hLi : ∀ i, 0 < Li i)
    (hgi : ∀ i x, HasGradientAt (fi i) (gi i x) x)
    (hInf_i : ∀ i x, fInf_i i ≤ fi i x)
    (hlip_i : ∀ i x y, ‖gi i x - gi i y‖ ≤ Li i * ‖x - y‖)
    (fInf : ℝ) (v : Ω → Fin n → ℝ) :
    let f : E → ℝ := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let gradF : E → E := fun x => (1 / (n : ℝ)) • ∑ i : Fin n, gi i x
    let sigStar : ℝ := (∑ i : Fin n, (fInf - fInf_i i)) / (n : ℝ)
    let A := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i => Li i * ∑ w : Ω, p w * (v w i) ^ 2)
    SatisfiesER p (fun w x => (1 / (n : ℝ)) • ∑ i : Fin n, v w i • gi i x)
      f gradF fInf A 0 (2 * A * sigStar) := by
  intro f gradF sigStar A x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgi_sq : ∀ i : Fin n, ‖gi i x‖ ^ 2 ≤ 2 * Li i * (fi i x - fInf_i i) := fun i =>
    lem_smooth (fi i) (gi i) (Li i) (fInf_i i) (hLi i) (hInf_i i)
      (descent_lemma (fi i) (gi i) (Li i) (hgi i) (hlip_i i)) x
  have hpt : ∀ w : Ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n, v w i • gi i x‖ ^ 2 ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, (v w i) ^ 2 * ‖gi i x‖ ^ 2 := by
    intro w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have htri : ‖∑ i : Fin n, v w i • gi i x‖ ≤ ∑ i : Fin n, |v w i| * ‖gi i x‖ := by
      calc ‖∑ i : Fin n, v w i • gi i x‖
          ≤ ∑ i : Fin n, ‖v w i • gi i x‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |v w i| * ‖gi i x‖ :=
            Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => |v w i| * ‖gi i x‖)
    have h1 : (∑ i : Fin n, (1 : ℝ) * (|v w i| * ‖gi i x‖)) = ∑ i : Fin n, |v w i| * ‖gi i x‖ :=
      Finset.sum_congr rfl fun i _ => one_mul _
    have h2 : ∑ _i : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
    have h3 : ∑ i : Fin n, (|v w i| * ‖gi i x‖) ^ 2 = ∑ i : Fin n, (v w i) ^ 2 * ‖gi i x‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs]
    rw [h1, h2, h3] at hcs
    have hsq : ‖∑ i : Fin n, v w i • gi i x‖ ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, (v w i) ^ 2 * ‖gi i x‖ ^ 2 := by
      have hnn := norm_nonneg (∑ i : Fin n, v w i • gi i x)
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / (n : ℝ)) ^ 2 by positivity)
    have heq : (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * ∑ i : Fin n, (v w i) ^ 2 * ‖gi i x‖ ^ 2) =
        (1 / (n : ℝ)) * ∑ i : Fin n, (v w i) ^ 2 * ‖gi i x‖ ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  calc ∑ w : Ω, p w * ‖(1 / (n : ℝ)) • ∑ i : Fin n, v w i • gi i x‖ ^ 2
      ≤ ∑ w : Ω, p w * ((1 / (n : ℝ)) * ∑ i : Fin n, (v w i) ^ 2 * ‖gi i x‖ ^ 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hp w)
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, (∑ w : Ω, p w * (v w i) ^ 2) * ‖gi i x‖ ^ 2 := by
        calc ∑ w : Ω, p w * ((1 / (n : ℝ)) * ∑ i : Fin n, (v w i) ^ 2 * ‖gi i x‖ ^ 2)
            = (1 / (n : ℝ)) * ∑ w : Ω, ∑ i : Fin n, p w * (v w i) ^ 2 * ‖gi i x‖ ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by
                simp only [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ w : Ω, p w * (v w i) ^ 2 * ‖gi i x‖ ^ 2 := by
              rw [Finset.sum_comm]
          _ = (1 / (n : ℝ)) * ∑ i : Fin n, (∑ w : Ω, p w * (v w i) ^ 2) * ‖gi i x‖ ^ 2 := by
              congr 1
              exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, 2 * A * (fi i x - fInf_i i) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        have hsum_nn : 0 ≤ ∑ w : Ω, p w * (v w i) ^ 2 :=
          Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (sq_nonneg _)
        have hleA : Li i * ∑ w : Ω, p w * (v w i) ^ 2 ≤ A :=
          Finset.le_sup' (fun j => Li j * ∑ w : Ω, p w * (v w j) ^ 2) (Finset.mem_univ i)
        have h1 := mul_le_mul_of_nonneg_left (hgi_sq i) hsum_nn
        have h2 : (∑ w : Ω, p w * (v w i) ^ 2) * (2 * Li i * (fi i x - fInf_i i)) =
            2 * (Li i * ∑ w : Ω, p w * (v w i) ^ 2) * (fi i x - fInf_i i) := by ring
        have h3 := mul_le_mul_of_nonneg_right hleA (sub_nonneg.mpr (hInf_i i x))
        linarith
    _ = 2 * A * (f x - fInf) + 0 * ‖gradF x‖ ^ 2 + 2 * A * sigStar := by
        dsimp only [f, sigStar]
        have hdiff : ∑ i : Fin n, (fi i x - fInf_i i) =
            (∑ i : Fin n, fi i x) - (n : ℝ) * fInf + ∑ i : Fin n, (fInf - fInf_i i) := by
          have : ∑ i : Fin n, (fi i x - fInf_i i) =
              ∑ i : Fin n, ((fi i x - fInf) + (fInf - fInf_i i)) :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum, hdiff]
        field_simp [hn_pos.ne']
        ring

private lemma prop_B2_nice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) (τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (fi : Fin n → E → ℝ) (gi : Fin n → E → E) (Li : Fin n → ℝ) (fInf_i : Fin n → ℝ)
    (hLi : ∀ i, 0 < Li i)
    (hgi : ∀ i x, HasGradientAt (fi i) (gi i x) x)
    (hInf_i : ∀ i x, fInf_i i ≤ fi i x)
    (hlip_i : ∀ i x y, ‖gi i x - gi i y‖ ≤ Li i * ‖x - y‖)
    (fInf : ℝ) :
    let f : E → ℝ := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let gradF : E → E := fun x => (1 / (n : ℝ)) • ∑ i : Fin n, gi i x
    let sigStar : ℝ := (∑ i : Fin n, (fInf - fInf_i i)) / (n : ℝ)
    let cards := (Finset.univ : Finset (Fin n)).powersetCard τ
    let Lmax := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Li
    let A := ((n : ℝ) - τ) / ((τ : ℝ) * ((n : ℝ) - 1)) * Lmax
    let B := (n : ℝ) * ((τ : ℝ) - 1) / ((τ : ℝ) * ((n : ℝ) - 1))
    SatisfiesER (fun S : {S // S ∈ cards} => (1 : ℝ) / (cards.card : ℝ))
      (fun S x => (1 / (τ : ℝ)) • ∑ i ∈ S.val, gi i x)
      f gradF fInf A B (2 * A * sigStar) := by
  intro f gradF sigStar cards Lmax A B x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr h2
    linarith
  have hcard_eq : cards.card = n.choose τ := by
    simp [cards, Finset.card_powersetCard]
  have hcard_pos : 0 < cards.card := by
    rw [hcard_eq]; exact Nat.choose_pos hτn
  have hcard_rpos : (0 : ℝ) < (cards.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hcount1 : ∀ i : Fin n,
      (cards.filter (fun S => i ∈ S)).card = (n - 1).choose (τ - 1) := by
    intro i
    have hbij : (cards.filter (fun S => i ∈ S)).card =
        ((Finset.univ.erase i : Finset (Fin n)).powersetCard (τ - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, cards, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        simp only [Finset.mem_powersetCard]
        refine ⟨fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩, ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1]
      · intro S1 hS1 S2 hS2 heq
        simp only [Finset.mem_filter] at hS1 hS2
        rw [← Finset.insert_erase hS1.2, ← Finset.insert_erase hS2.2, heq]
      · intro T hT
        simp only [Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
        simp only [Finset.mem_filter, cards, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by rw [Finset.card_insert_of_notMem hiT, hT.2]; omega, Finset.mem_insert_self i T⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
  have hcount2 : ∀ i j : Fin n, i ≠ j → 2 ≤ τ →
      (cards.filter (fun S => i ∈ S ∧ j ∈ S)).card = (n - 2).choose (τ - 2) := by
    intro i j hij hτ2
    have hbij : (cards.filter (fun S => i ∈ S ∧ j ∈ S)).card =
        (((Finset.univ.erase i).erase j : Finset (Fin n)).powersetCard (τ - 2)).card := by
      refine Finset.card_bij (fun S _ => (S.erase i).erase j) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, cards, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        simp only [Finset.mem_powersetCard]
        refine ⟨fun k hk => ?_, ?_⟩
        · rw [Finset.mem_erase, Finset.mem_erase] at hk ⊢
          exact ⟨hk.1, hk.2.1, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hS.2.2⟩),
              Finset.card_erase_of_mem hS.2.1, hS.1]
          omega
      · intro S1 hS1 S2 hS2 heq
        simp only [Finset.mem_filter] at hS1 hS2
        have hj1 : j ∈ S1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hS1.2.2⟩
        have hj2 : j ∈ S2.erase i := Finset.mem_erase.mpr ⟨hij.symm, hS2.2.2⟩
        have heq1 : S1.erase i = S2.erase i := by
          rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
        rw [← Finset.insert_erase hS1.2.1, ← Finset.insert_erase hS2.2.1, heq1]
      · intro T hT
        simp only [Finset.mem_powersetCard] at hT
        have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
        have hijT : i ∉ insert j T := by simp [hij, hiT]
        refine ⟨insert i (insert j T), ?_, ?_⟩
        · simp only [Finset.mem_filter, cards, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          refine ⟨?_, Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
          rw [Finset.card_insert_of_notMem hijT, Finset.card_insert_of_notMem hjT, hT.2]
          omega
        · rw [Finset.erase_insert hijT, Finset.erase_insert hjT]
    rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    congr 1
  have hnorm_sum : ∑ S ∈ cards, ‖(1 / (τ : ℝ)) • ∑ i ∈ S, gi i x‖ ^ 2 =
      (1 / (τ : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * inner ℝ (gi i x) (gi j x) := by
    calc ∑ S ∈ cards, ‖(1 / (τ : ℝ)) • ∑ i ∈ S, gi i x‖ ^ 2
        = (1 / (τ : ℝ)) ^ 2 * ∑ S ∈ cards, ‖∑ i ∈ S, gi i x‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      _ = (1 / (τ : ℝ)) ^ 2 * ∑ S ∈ cards, ∑ i ∈ S, ∑ j ∈ S, inner ℝ (gi i x) (gi j x) := by
          congr 1
          apply Finset.sum_congr rfl
          intro S _
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
      _ = (1 / (τ : ℝ)) ^ 2 * ∑ S ∈ cards, ∑ i : Fin n, ∑ j : Fin n,
            if i ∈ S ∧ j ∈ S then inner ℝ (gi i x) (gi j x) else 0 := by
          congr 1
          apply Finset.sum_congr rfl
          intro S _
          have : ∀ i ∈ S, ∑ j ∈ S, inner ℝ (gi i x) (gi j x) =
              ∑ j : Fin n, if i ∈ S ∧ j ∈ S then inner ℝ (gi i x) (gi j x) else 0 := by
            intro i hi
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun j _ => rfl
            ext j; simp [hi]
          rw [Finset.sum_congr rfl this]
          symm
          calc ∑ i : Fin n, ∑ j : Fin n, (if i ∈ S ∧ j ∈ S then inner ℝ (gi i x) (gi j x) else 0)
              = ∑ i ∈ Finset.univ.filter (fun i => i ∈ S),
                  ∑ j : Fin n, (if i ∈ S ∧ j ∈ S then inner ℝ (gi i x) (gi j x) else 0) := by
                symm
                apply Finset.sum_subset (Finset.filter_subset _ _)
                intro i _ hi
                have hni : i ∉ S := by simpa using hi
                simp [hni]
            _ = ∑ i ∈ S, ∑ j : Fin n, (if i ∈ S ∧ j ∈ S then inner ℝ (gi i x) (gi j x) else 0) := by
                congr 1; ext i; simp
      _ = (1 / (τ : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            ((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * inner ℝ (gi i x) (gi j x) := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsum_sub : ∑ S : {S // S ∈ cards}, (1 : ℝ) / (cards.card : ℝ) *
      ‖(1 / (τ : ℝ)) • ∑ i ∈ S.val, gi i x‖ ^ 2 =
      (1 / (cards.card : ℝ)) * ∑ S ∈ cards, ‖(1 / (τ : ℝ)) • ∑ i ∈ S, gi i x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_coe_sort cards (fun S => (1 : ℝ) / (cards.card : ℝ) *
      ‖(1 / (τ : ℝ)) • ∑ i ∈ S, gi i x‖ ^ 2)
  have hprob1 : (n - 1).choose (τ - 1) / (n.choose τ : ℝ) = (τ : ℝ) / (n : ℝ) := by
    have hnat : n * (n - 1).choose (τ - 1) = τ * n.choose τ := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (τ - 1)
      rw [show n - 1 + 1 = n by omega, show τ - 1 + 1 = τ by omega] at h
      linarith
    have hcast : (n : ℝ) * ((n - 1).choose (τ - 1) : ℝ) = (τ : ℝ) * (n.choose τ : ℝ) := by
      exact_mod_cast hnat
    have hcnz : (n.choose τ : ℝ) ≠ 0 := by rw [← hcard_eq]; exact hcard_rpos.ne'
    rw [div_eq_div_iff hcnz hn_pos.ne']
    linarith
  have hprob2 : ∀ i j : Fin n, i ≠ j →
      ((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) / (cards.card : ℝ) =
        (τ : ℝ) * ((τ : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro i j hij
    rw [hcard_eq]
    by_cases hτ2 : 2 ≤ τ
    · rw [hcount2 i j hij hτ2]
      have hnat1 : n * (n - 1).choose (τ - 1) = τ * n.choose τ := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (τ - 1)
        rw [show n - 1 + 1 = n by omega, show τ - 1 + 1 = τ by omega] at h
        linarith
      have hnat2 : (n - 1) * (n - 2).choose (τ - 2) = (τ - 1) * (n - 1).choose (τ - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 2) (τ - 2)
        rw [show n - 2 + 1 = n - 1 by omega, show τ - 2 + 1 = τ - 1 by omega] at h
        linarith
      have hnat : n * (n - 1) * (n - 2).choose (τ - 2) = τ * (τ - 1) * n.choose τ := by
        calc n * (n - 1) * (n - 2).choose (τ - 2)
            = n * ((n - 1) * (n - 2).choose (τ - 2)) := by ring
          _ = n * ((τ - 1) * (n - 1).choose (τ - 1)) := by rw [hnat2]
          _ = (τ - 1) * (n * (n - 1).choose (τ - 1)) := by ring
          _ = (τ - 1) * (τ * n.choose τ) := by rw [hnat1]
          _ = τ * (τ - 1) * n.choose τ := by ring
      have hcast : (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose (τ - 2) : ℝ) =
          (τ : ℝ) * ((τ : ℝ) - 1) * (n.choose τ : ℝ) := by
        have := congr_arg (fun m : ℕ => (m : ℝ)) hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ τ)] at this
        linarith
      have hcnz : (n.choose τ : ℝ) ≠ 0 := by rw [← hcard_eq]; exact hcard_rpos.ne'
      rw [div_eq_div_iff hcnz (mul_pos hn_pos hn1_pos).ne']
      linarith
    · have hτ_eq : τ = 1 := by omega
      subst hτ_eq
      have hempty : cards.filter (fun S => i ∈ S ∧ j ∈ S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        simp only [Finset.mem_filter, cards, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        have hsub : ({i, j} : Finset (Fin n)) ⊆ S := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> [exact hS.2.1; exact hS.2.2]
        have hcl := Finset.card_le_card hsub
        rw [Finset.card_pair hij, hS.1] at hcl
        omega
      rw [hempty, Finset.card_empty]
      simp
  -- Combine diagonal and off-diagonal sums
  set c1 : ℝ := (τ : ℝ) / (n : ℝ)
  set c2 : ℝ := (τ : ℝ) * ((τ : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  have hcomb : ∑ S : {S // S ∈ cards}, (1 : ℝ) / (cards.card : ℝ) *
      ‖(1 / (τ : ℝ)) • ∑ i ∈ S.val, gi i x‖ ^ 2 =
      (1 / (τ : ℝ)) ^ 2 * ((c1 - c2) * ∑ i : Fin n, ‖gi i x‖ ^ 2 +
        c2 * ‖∑ i : Fin n, gi i x‖ ^ 2) := by
    rw [hsum_sub, hnorm_sum]
    have hpull : (1 / (cards.card : ℝ)) * ((1 / (τ : ℝ)) ^ 2 *
        ∑ i : Fin n, ∑ j : Fin n,
          ((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * inner ℝ (gi i x) (gi j x)) =
        (1 / (τ : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) / (cards.card : ℝ)) *
            inner ℝ (gi i x) (gi j x) := by
      have : (1 / (cards.card : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          ((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * inner ℝ (gi i x) (gi j x) =
          ∑ i : Fin n, ∑ j : Fin n,
            (((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) / (cards.card : ℝ)) *
              inner ℝ (gi i x) (gi j x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [show (1 / (cards.card : ℝ)) * ((1 / (τ : ℝ)) ^ 2 *
          ∑ i : Fin n, ∑ j : Fin n,
            ((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * inner ℝ (gi i x) (gi j x)) =
        (1 / (τ : ℝ)) ^ 2 * ((1 / (cards.card : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n,
            ((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * inner ℝ (gi i x) (gi j x)) by ring,
        this]
    rw [hpull]
    congr 1
    have hterm_eq : ∀ i j : Fin n,
        (((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) / (cards.card : ℝ)) *
          inner ℝ (gi i x) (gi j x) =
        (if i = j then (c1 - c2) * ‖gi i x‖ ^ 2 else 0) + c2 * inner ℝ (gi i x) (gi j x) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ↓reduceIte, real_inner_self_eq_norm_sq]
        have : ((cards.filter (fun S => i ∈ S)).card : ℝ) / (cards.card : ℝ) = c1 := by
          rw [hcount1 i, hcard_eq]; exact hprob1
        rw [this]; ring
      · simp only [hij, ↓reduceIte, zero_add]
        rw [hprob2 i j hij]
    calc ∑ i : Fin n, ∑ j : Fin n,
            (((cards.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) / (cards.card : ℝ)) *
              inner ℝ (gi i x) (gi j x)
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then (c1 - c2) * ‖gi i x‖ ^ 2 else 0) + c2 * inner ℝ (gi i x) (gi j x)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm_eq i j
      _ = (c1 - c2) * ∑ i : Fin n, ‖gi i x‖ ^ 2 +
            c2 * ∑ i : Fin n, ∑ j : Fin n, inner ℝ (gi i x) (gi j x) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
      _ = (c1 - c2) * ∑ i : Fin n, ‖gi i x‖ ^ 2 + c2 * ‖∑ i : Fin n, gi i x‖ ^ 2 := by
          congr 2
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          exact Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
  have hcoef1 : (1 / (τ : ℝ)) ^ 2 * (c1 - c2) =
      ((n : ℝ) - τ) / ((τ : ℝ) * ((n : ℝ) - 1)) * (1 / (n : ℝ)) := by
    dsimp only [c1, c2]
    field_simp [hτ_pos.ne', hn_pos.ne', hn1_pos.ne']
    ring
  have hcoef2 : (1 / (τ : ℝ)) ^ 2 * c2 * (n : ℝ) ^ 2 = B := by
    dsimp only [c2, B]
    field_simp [hτ_pos.ne', hn_pos.ne', hn1_pos.ne']
  have hgrad_norm : ‖∑ i : Fin n, gi i x‖ ^ 2 = (n : ℝ) ^ 2 * ‖gradF x‖ ^ 2 := by
    dsimp only [gradF]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [hn_pos.ne']
  have hsum_gi : ∑ i : Fin n, ‖gi i x‖ ^ 2 ≤ 2 * Lmax * ∑ i : Fin n, (fi i x - fInf_i i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hsm := lem_smooth (fi i) (gi i) (Li i) (fInf_i i) (hLi i) (hInf_i i)
      (descent_lemma (fi i) (gi i) (Li i) (hgi i) (hlip_i i)) x
    have hle : Li i ≤ Lmax := Finset.le_sup' Li (Finset.mem_univ i)
    have hdiff_nn : 0 ≤ fi i x - fInf_i i := sub_nonneg.mpr (hInf_i i x)
    nlinarith
  have hcf_nn : 0 ≤ ((n : ℝ) - τ) / ((τ : ℝ) * ((n : ℝ) - 1)) * (1 / (n : ℝ)) := by
    have : (τ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hτn
    apply mul_nonneg (div_nonneg (by linarith) (mul_pos hτ_pos hn1_pos).le) (by positivity)
  rw [hcomb]
  have hrew : (1 / (τ : ℝ)) ^ 2 * ((c1 - c2) * ∑ i : Fin n, ‖gi i x‖ ^ 2 +
      c2 * ‖∑ i : Fin n, gi i x‖ ^ 2) =
      ((n : ℝ) - τ) / ((τ : ℝ) * ((n : ℝ) - 1)) * (1 / (n : ℝ)) * ∑ i : Fin n, ‖gi i x‖ ^ 2 +
        B * ‖gradF x‖ ^ 2 := by
    rw [hgrad_norm]
    calc (1 / (τ : ℝ)) ^ 2 * ((c1 - c2) * ∑ i : Fin n, ‖gi i x‖ ^ 2 +
            c2 * ((n : ℝ) ^ 2 * ‖gradF x‖ ^ 2))
        = ((1 / (τ : ℝ)) ^ 2 * (c1 - c2)) * ∑ i : Fin n, ‖gi i x‖ ^ 2 +
            ((1 / (τ : ℝ)) ^ 2 * c2 * (n : ℝ) ^ 2) * ‖gradF x‖ ^ 2 := by ring
      _ = ((n : ℝ) - τ) / ((τ : ℝ) * ((n : ℝ) - 1)) * (1 / (n : ℝ)) * ∑ i : Fin n, ‖gi i x‖ ^ 2 +
            B * ‖gradF x‖ ^ 2 := by rw [hcoef1, hcoef2]
  rw [hrew]
  have hbound := mul_le_mul_of_nonneg_left hsum_gi hcf_nn
  have hlast : ((n : ℝ) - τ) / ((τ : ℝ) * ((n : ℝ) - 1)) * (1 / (n : ℝ)) *
      (2 * Lmax * ∑ i : Fin n, (fi i x - fInf_i i)) =
      2 * A * (f x - fInf) + 2 * A * sigStar := by
    dsimp only [A, f, sigStar]
    have hdiff : ∑ i : Fin n, (fi i x - fInf_i i) =
        (∑ i : Fin n, fi i x) - (n : ℝ) * fInf + ∑ i : Fin n, (fInf - fInf_i i) := by
      have : ∑ i : Fin n, (fi i x - fInf_i i) =
          ∑ i : Fin n, ((fi i x - fInf) + (fInf - fInf_i i)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hdiff]
    field_simp [hn_pos.ne', hτ_pos.ne', hn1_pos.ne']
  linarith

end OMA.P_arxiv_2503_02225_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_02225_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r δ g N T hT hr hδ hg hN hstep
    exact OMA.P_arxiv_2503_02225_c2.lem_descent_ge r δ g N T hT hr hδ hg.le hN hstep
  · exact OMA.P_arxiv_2503_02225_c2.lem_descent_ge
  · intro E Ω _ _ _ _ p hp hpsum f gradF g L fInf hL hgrad hfInf hunb hg_lip
    have hlip := OMA.P_arxiv_2503_02225_c2.lip_of_unb p hp hpsum gradF g L hunb hg_lip
    have hdesc := OMA.P_arxiv_2503_02225_c2.descent_lemma f gradF L hgrad hlip
    have hsmooth := OMA.P_arxiv_2503_02225_c2.lem_smooth f gradF L fInf hL hfInf hdesc
    refine ⟨hdesc, hsmooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_arxiv_2503_02225_c2.lem_sam_grad p hp hpsum g L hL hg_lip
    · exact OMA.P_arxiv_2503_02225_c2.lem_sam_prod p hp hpsum gradF g L hL hunb hg_lip
    · intro μ A B C lam ρ γ x0 hμ _ _ hC hBA hlam0 hlam1 hpl her hρ hρ_le hγ hγ_le hγμ t
      have hA : 0 ≤ A := by assumption
      exact OMA.P_arxiv_2503_02225_c2.thm_pl_const p hp hpsum f gradF g L fInf μ A B C lam ρ γ x0
        hL hμ hA hBA hlam0 hlam1 hunb hg_lip hdesc hpl her hC hρ hγ hγ_le hγμ t
    · intro μ A B C ρ γ x0 hμ hA _ hC hBA hpl her hρ hρ_le hγ hγ_le hγμ t
      have h := OMA.P_arxiv_2503_02225_c2.thm_pl_const p hp hpsum f gradF g L fInf μ A B C 0 ρ γ x0
        hL hμ hA hBA le_rfl zero_le_one hunb hg_lip hdesc hpl her hC hρ hγ
        (by simpa [OMA.S_arxiv_2503_02225_c2.gammaStar] using hγ_le) hγμ t
      have hN : OMA.S_arxiv_2503_02225_c2.plNeigh L μ C 0 ρ γ =
          (L * C / μ) * (γ + ρ * (1 + 2 * γ * L ^ 2 * ρ)) := by
        unfold OMA.S_arxiv_2503_02225_c2.plNeigh; ring
      rw [hN] at h
      exact h
    · intro μ A B C ρ γ x0 hμ hA _ hC hBA hpl her hρ hρ_le hγ hγ_le hγμ t
      have hγ_star : γ ≤ OMA.S_arxiv_2503_02225_c2.gammaStar L μ A B 1 ρ := by
        unfold OMA.S_arxiv_2503_02225_c2.gammaStar
        have heq : (μ - L * ρ * (μ + 2 * (B * μ + A) * (1 - 1) ^ 2)) /
            (2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 * (1 - 1) ^ 2 + 1)) =
            μ * (1 - L * ρ) / (2 * L * (B * μ + A)) := by
          field_simp [hL.ne', hBA.ne']; ring
        rw [heq]; exact hγ_le
      have h := OMA.P_arxiv_2503_02225_c2.thm_pl_const p hp hpsum f gradF g L fInf μ A B C 1 ρ γ x0
        hL hμ hA hBA zero_le_one le_rfl hunb hg_lip hdesc hpl her hC hρ hγ hγ_star hγμ t
      have hN : OMA.S_arxiv_2503_02225_c2.plNeigh L μ C 1 ρ γ =
          (L / μ) * (C * γ + ρ * (1 + 2 * γ * L ^ 2 * ρ)) := by
        unfold OMA.S_arxiv_2503_02225_c2.plNeigh; ring
      rw [hN] at h
      exact h
    · intro μ A B C lam x0 hμ hA _ hC hBA hlam0 hlam1 hpl her _ _ _ _ hρs hγs _
      exact OMA.P_arxiv_2503_02225_c2.thm_pl_dec p hp hpsum f gradF g L fInf μ A B C lam x0
        hL hμ hA hC hBA hlam0 hlam1 hfInf hunb hg_lip hdesc hpl her hρs hγs
    · intro A B C lam ρ γ x0 T hT hA hB hC hlam0 hlam1 her hρ h4Lρ h8Bρ hγ h8Bγ
      exact OMA.P_arxiv_2503_02225_c2.prop_nonconvex p hp hpsum f gradF g L fInf A B C lam ρ γ x0
        T hT hL hA hB hC hlam0 hlam1 hfInf hunb hg_lip hdesc her hρ h4Lρ h8Bρ hγ h8Bγ
    · intro A B C lam ε x0 T hT hA hB hC hlam0 hlam1 hε her _ _ _ _ _ _ _ hT_ge
      exact OMA.P_arxiv_2503_02225_c2.thm_nonconvex p hp hpsum f gradF g L fInf A B C lam ε x0
        T hT hL hA hB hC hlam0 hlam1 hε hfInf hunb hg_lip hdesc hsmooth her hT_ge
  · intro E _ _ _ f gradF L fInf μ lam ρ γ x0 hL hμ hlam0 hlam1 hgrad hfInf hlip hpl
      hρ hρ_le hγ hγ_le t
    by_cases hconst : ∀ x, f x = fInf
    · simp only [hconst, sub_self, mul_zero, zero_add]
      positivity
    · push Not at hconst
      obtain ⟨x1, hx1⟩ := hconst
      have hpos : 0 < f x1 - fInf := sub_pos.mpr (lt_of_le_of_ne (hfInf x1) (Ne.symm hx1))
      have hdesc := OMA.P_arxiv_2503_02225_c2.descent_lemma f gradF L hgrad hlip
      have hsmooth := OMA.P_arxiv_2503_02225_c2.lem_smooth f gradF L fInf hL hfInf hdesc
      have hμL : μ ≤ L := by
        have h1 := hpl x1
        have h2 := hsmooth x1
        nlinarith
      have hγ_le_inv : γ ≤ 1 / (2 * L) := by
        have hnum : 1 - L * ρ * (1 + 2 * (1 - lam) ^ 2) ≤ 1 := by
          have : 0 ≤ L * ρ * (1 + 2 * (1 - lam) ^ 2) := by positivity
          linarith
        have hden : 2 * L ≤ 2 * L * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) := by
          have : 0 ≤ 2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 := by positivity
          nlinarith
        exact le_trans hγ_le (div_le_div₀ zero_le_one hnum (by positivity) hden)
      have hγμ : γ * μ ≤ 1 := by
        have h1 : γ * μ ≤ 1 / (2 * L) * L := mul_le_mul hγ_le_inv hμL hμ.le (by positivity)
        have h2 : 1 / (2 * L) * L = 1 / 2 := by field_simp [hL.ne']
        linarith
      have hγ_star : γ ≤ OMA.S_arxiv_2503_02225_c2.gammaStar L μ 0 1 lam ρ := by
        unfold OMA.S_arxiv_2503_02225_c2.gammaStar
        have heq : (μ - L * ρ * (μ + 2 * (1 * μ + 0) * (1 - lam) ^ 2)) /
            (2 * L * (1 * μ + 0) * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1)) =
            (1 - L * ρ * (1 + 2 * (1 - lam) ^ 2)) /
              (2 * L * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1)) := by
          field_simp [hL.ne', hμ.ne']; ring
        rw [heq]; exact hγ_le
      have her : OMA.S_arxiv_2503_02225_c2.SatisfiesER (fun _ : Unit => (1 : ℝ))
          (fun (_ : Unit) => gradF) f gradF fInf 0 1 0 := by
        intro x; simp
      have h := OMA.P_arxiv_2503_02225_c2.thm_pl_const (fun _ : Unit => (1 : ℝ))
        (fun _ => zero_le_one) (by simp) f gradF (fun _ => gradF) L fInf μ 0 1 0 lam ρ γ x0
        hL hμ le_rfl (by linarith) hlam0 hlam1 (fun x => by simp) (fun _ => hlip) hdesc hpl her
        le_rfl hρ hγ hγ_star hγμ t
      have hexp : OMA.S_arxiv_2503_02225_c2.expAt (fun _ : Unit => (1 : ℝ))
          (fun (_ : Unit) => gradF) (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
          (fun x => f x - fInf) t =
          f (OMA.S_arxiv_2503_02225_c2.trajFin (fun (_ : Unit) => gradF) (fun _ => ρ)
            (fun _ => γ) (fun _ => lam) x0 t (fun _ => ())) - fInf := by
        unfold OMA.S_arxiv_2503_02225_c2.expAt
        have huniq : (Finset.univ : Finset (Fin t → Unit)) = {fun _ => ()} := by
          ext ω; simp [Subsingleton.elim ω (fun _ => ())]
        rw [huniq]; simp
      have hN : OMA.S_arxiv_2503_02225_c2.plNeigh L μ 0 lam ρ γ =
          L * ρ * (1 + 2 * γ * L ^ 2 * ρ) * lam ^ 2 / μ := by
        unfold OMA.S_arxiv_2503_02225_c2.plNeigh; ring
      rw [hexp, hN] at h
      exact h
  · intro E Ω _ _ _ _ n hn p hp _ fi gi Li fInf_i hLi hgi hInf_i hlip_i fInf _ _
    refine ⟨?_, ?_, ?_⟩
    · intro v _
      exact OMA.P_arxiv_2503_02225_c2.prop_B1_arbitrary n hn p hp fi gi Li fInf_i
        hLi hgi hInf_i hlip_i fInf v
    · intro q hq _ _ x
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      set A := (1 / (n : ℝ)) * (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i => Li i / q i)
      have hgi_sq : ∀ i : Fin n, ‖gi i x‖ ^ 2 ≤ 2 * Li i * (fi i x - fInf_i i) := fun i =>
        OMA.P_arxiv_2503_02225_c2.lem_smooth (fi i) (gi i) (Li i) (fInf_i i) (hLi i) (hInf_i i)
          (OMA.P_arxiv_2503_02225_c2.descent_lemma (fi i) (gi i) (Li i) (hgi i) (hlip_i i)) x
      calc ∑ i : Fin n, q i * ‖(1 / ((n : ℝ) * q i)) • gi i x‖ ^ 2
          = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, (1 / q i) * ‖gi i x‖ ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            have hqi : 0 < q i := hq i
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
            field_simp [hn_pos.ne', hqi.ne']
        _ ≤ (1 / (n : ℝ) ^ 2) * ∑ i : Fin n,
              2 * ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
                (fun j => Li j / q j)) * (fi i x - fInf_i i) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro i _
            have hqi : 0 < q i := hq i
            have h1 := mul_le_mul_of_nonneg_left (hgi_sq i) (show 0 ≤ 1 / q i by positivity)
            have hle := Finset.le_sup' (fun j => Li j / q j) (Finset.mem_univ i)
            have h2 := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (hInf_i i x))
            have heq : (1 / q i) * (2 * Li i * (fi i x - fInf_i i)) =
                2 * (Li i / q i) * (fi i x - fInf_i i) := by
              field_simp [hqi.ne']
            linarith
        _ = 2 * A * ((∑ i : Fin n, fi i x) / (n : ℝ) - fInf) +
              0 * ‖(1 / (n : ℝ)) • ∑ i : Fin n, gi i x‖ ^ 2 +
              2 * A * ((∑ i : Fin n, (fInf - fInf_i i)) / (n : ℝ)) := by
            dsimp only [A]
            have hdiff : ∑ i : Fin n, (fi i x - fInf_i i) =
                (∑ i : Fin n, fi i x) - (n : ℝ) * fInf + ∑ i : Fin n, (fInf - fInf_i i) := by
              have : ∑ i : Fin n, (fi i x - fInf_i i) =
                  ∑ i : Fin n, ((fi i x - fInf) + (fInf - fInf_i i)) :=
                Finset.sum_congr rfl fun i _ => by ring
              rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              simp [Finset.sum_const, nsmul_eq_mul]
            rw [← Finset.mul_sum, hdiff]
            field_simp [hn_pos.ne']
            ring
    · intro h2 τ hτ1 hτn
      exact OMA.P_arxiv_2503_02225_c2.prop_B2_nice n hn h2 τ hτ1 hτn
        fi gi Li fInf_i hLi hgi hInf_i hlip_i fInf
