import OMAStatements.S_arxiv_1911_12994_c2
import Mathlib

/-!
Proof of arxiv-1911.12994-c2. The theorem is due to I. Beschastnyi, U. Boscain and M. Sigalotti,
https://arxiv.org/abs/1911.12994 (Theorems 1.2 and 1.3, here on ℝ^m × ℝ^n).

Classical part: as long as the first position `x` stays in a ball inside `Ω`, the force in the
direction `x` is `-d₁V`, bounded independently of the control, so `x` needs a positive time,
uniform in the control, to leave the ball.

Quantum part (a variant of the argument of the paper without the WKB approximation): let `χ` be a
bump function supported in `Ω`, and let `T η = χ ⊗ η` from `L²(ℝ^n)` to `L²(ℝ^m × ℝ^n)`. The
imaginary part of `⟪H_u f, T T* f⟫` is at most `C ‖f‖²` with `C` independent of `u`: the Laplacian in
`y` and the function `W(x₀, y)` contribute nothing, the Laplacian in `x` falls on `χ`, and the
variation of `V` in `x` is bounded on the support of `χ`. Hence `‖T* ψ(t)‖²` changes at a rate at most
`2C` along every solution. Time averages of a weak solution lie in the domain of the adjoint, and
essential self-adjointness allows to approximate them by test functions. A state `χ ⊗ η` has
`‖T* ψ‖ > 0`, and a state `χ' ⊗ η` with `χ'` of disjoint support has `T* ψ = 0`.
-/

open OMA.S_arxiv_1911_12994_c2
open MeasureTheory Set Complex Filter Topology
open scoped ContDiff NNReal ENNReal InnerProductSpace Laplacian Gradient
lemma split_bound {F : Type*} [NormedAddCommGroup F] (g : ℝ → F) (C : ℝ) (S : Finset ℝ) :
    ∀ a b : ℝ, a ≤ b → (∀ c d, a ≤ c → c < d → d ≤ b → (∀ t ∈ Ioo c d, t ∉ S) →
      ‖g d - g c‖ ≤ C * (d - c)) → ‖g b - g a‖ ≤ C * (b - a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab h
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · exact h a b le_rfl hlt le_rfl (by simp)
  | insert s S hs ih =>
    intro a b hab h
    by_cases hsab : s ∈ Ioo a b
    · have h1 := ih a s hsab.1.le (fun c d hac hcd hds hS =>
        h c d hac hcd (hds.trans hsab.2.le) (by
          intro t ht
          rw [Finset.mem_insert, not_or]
          exact ⟨(ht.2.trans_le hds).ne, hS t ht⟩))
      have h2 := ih s b hsab.2.le (fun c d hac hcd hds hS =>
        h c d (hsab.1.le.trans hac) hcd hds (by
          intro t ht
          rw [Finset.mem_insert, not_or]
          exact ⟨(hac.trans_lt ht.1).ne', hS t ht⟩))
      calc ‖g b - g a‖ = ‖(g b - g s) + (g s - g a)‖ := by congr 1; abel
        _ ≤ ‖g b - g s‖ + ‖g s - g a‖ := norm_add_le _ _
        _ ≤ C * (b - s) + C * (s - a) := add_le_add h2 h1
        _ = C * (b - a) := by ring
    · refine ih a b hab (fun c d hac hcd hdb hS => h c d hac hcd hdb ?_)
      intro t ht
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hS t ht⟩
      rintro rfl
      exact hsab ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩

lemma mvt_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g g' : ℝ → F) (C a b : ℝ)
    (hab : a < b) (hc : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Ioo a b, ‖g' t‖ ≤ C) : ‖g b - g a‖ ≤ C * (b - a) := by
  have h1 : ∀ p ∈ Ioo a b ×ˢ Ioo a b, ‖g p.2 - g p.1‖ ≤ C * ‖p.2 - p.1‖ := by
    intro p hp
    exact (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hb hp.1 hp.2
  have hmem : ((a, b) : ℝ × ℝ) ∈ closure (Ioo a b ×ˢ Ioo a b) := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
    exact ⟨left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le⟩
  have hsub : Ioo a b ×ˢ Ioo a b ⊆ Icc a b ×ˢ Icc a b :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => ‖g p.2 - g p.1‖) (Icc a b ×ˢ Icc a b) := by
    refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
    · exact hc.comp continuousOn_snd (fun p hp => hp.2)
    · exact hc.comp continuousOn_fst (fun p hp => hp.1)
  have := ContinuousWithinAt.closure_le hmem
    ((hc2 (a, b) ⟨left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le⟩).mono hsub)
    (by fun_prop : ContinuousWithinAt (fun p : ℝ × ℝ => C * ‖p.2 - p.1‖) _ _) h1
  simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab)] using this

lemma grad_fst_bound {m n : ℕ} {V W : M m n → ℝ} {Ω : Set (E m)} (hΩ : IsOpen Ω)
    (hW : ∀ y : E n, ∀ x ∈ Ω, ∀ x' ∈ Ω, W (x, y) = W (x', y))
    {c : E m → ℝ}
    (hV : ∀ x ∈ Ω, ∀ y : E n, ‖fderiv ℝ (fun x' : E m => V (x', y)) x‖ ≤ c x)
    (u : ℝ) (z : M m n) (hz : z.1 ∈ Ω) : ‖(-grad V z - u • grad W z).1‖ ≤ c z.1 := by
  have h0 : fderiv ℝ (fun x' : E m => W (x', z.2)) z.1 = 0 := by
    have : (fun x' : E m => W (x', z.2)) =ᶠ[𝓝 z.1] fun _ => W (z.1, z.2) := by
      filter_upwards [hΩ.mem_nhds hz] with x hx
      exact hW z.2 x hx z.1 hz
    rw [this.fderiv_eq]
    simp
  have h1 : (-grad V z - u • grad W z).1 = -(∇ (fun x : E m => V (x, z.2)) z.1) := by
    have : ∇ (fun x : E m => W (x, z.2)) z.1 = 0 := by
      unfold gradient
      rw [h0, map_zero]
    simp [grad, this]
  rw [h1, norm_neg]
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  exact hV z.1 hz z.2

lemma classical_stay {m n : ℕ} {V W : M m n → ℝ} {Ω : Set (E m)} (hΩ : IsOpen Ω)
    (hW : ∀ y : E n, ∀ x ∈ Ω, ∀ x' ∈ Ω, W (x, y) = W (x', y))
    {c : E m → ℝ}
    (hV : ∀ x ∈ Ω, ∀ y : E n, ‖fderiv ℝ (fun x' : E m => V (x', y)) x‖ ≤ c x)
    {x₀ : E m} {r K : ℝ} (hr : 0 < r) (hball : Metric.closedBall x₀ r ⊆ Ω) (hK : 0 ≤ K)
    (hcK : ∀ x ∈ Metric.closedBall x₀ r, c x ≤ K)
    {u : ℝ → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : (1 + K) * s ≤ r / 4)
    {l : ℝ → M m n × M m n} (hl : IsClassicalSolution V W u s l)
    (hx0 : ‖(l 0).1.1 - x₀‖ < r / 4) (hp0 : ‖(l 0).2.1‖ < 1) :
    ‖(l s).1.1 - x₀‖ ≤ r := by
  obtain ⟨hlc, S, hS⟩ := hl
  let Px : (M m n × M m n) →L[ℝ] E m :=
    (ContinuousLinearMap.fst ℝ (E m) (E n)).comp (ContinuousLinearMap.fst ℝ (M m n) (M m n))
  let Pp : (M m n × M m n) →L[ℝ] E m :=
    (ContinuousLinearMap.fst ℝ (E m) (E n)).comp (ContinuousLinearMap.snd ℝ (M m n) (M m n))
  obtain ⟨X, hX⟩ : ∃ X : ℝ → E m, X = fun t => (l t).1.1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → E m, P = fun t => (l t).2.1 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → E m, g = fun t => (-grad V (l t).1 - u t • grad W (l t).1).1 :=
    ⟨_, rfl⟩
  have hxc : ContinuousOn X (Icc 0 s) := by
    rw [hX]; exact Px.continuous.comp_continuousOn hlc
  have hpc : ContinuousOn P (Icc 0 s) := by
    rw [hP]; exact Pp.continuous.comp_continuousOn hlc
  have hxd : ∀ t ∈ Ioo 0 s, t ∉ S → HasDerivAt X (P t) t := by
    intro t ht htS
    rw [hX, hP]
    exact Px.hasFDerivAt.comp_hasDerivAt t (hS t ht htS)
  have hpd : ∀ t ∈ Ioo 0 s, t ∉ S → HasDerivAt P (g t) t := by
    intro t ht htS
    rw [hP, hg]
    exact Pp.hasFDerivAt.comp_hasDerivAt t (hS t ht htS)
  have hgb : ∀ t, X t ∈ Metric.closedBall x₀ r → ‖g t‖ ≤ K := by
    intro t ht
    have h1 : (l t).1.1 = X t := by rw [hX]
    have h2 := grad_fst_bound hΩ hW hV (u t) (l t).1 (by rw [h1]; exact hball ht)
    rw [h1] at h2
    rw [hg]
    exact h2.trans (hcK _ ht)
  have hX0 : ‖X 0 - x₀‖ < r / 4 := by rw [hX]; exact hx0
  have hP0 : ‖P 0‖ < 1 := by rw [hP]; exact hp0
  suffices hgoal : ‖X s - x₀‖ ≤ r by rw [hX] at hgoal; exact hgoal
  clear_value Px Pp
  clear hX hP hg hS hlc hx0 hp0
  by_contra hcon
  rw [not_le] at hcon
  set B : Set ℝ := Icc 0 s ∩ (fun t => ‖X t - x₀‖) ⁻¹' Ici r with hB
  have hBcl : IsClosed B :=
    ContinuousOn.preimage_isClosed_of_isClosed (hxc.sub continuousOn_const).norm isClosed_Icc
      isClosed_Ici
  have hBne : B.Nonempty := ⟨s, right_mem_Icc.2 hs0, hcon.le⟩
  have hBbd : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  have hmem := hBcl.csInf_mem hBne hBbd
  set τ := sInf B with hτ
  have hτs : τ ≤ s := hmem.1.2
  have hτ0 : 0 ≤ τ := hmem.1.1
  have hlt : ∀ t, 0 ≤ t → t < τ → ‖X t - x₀‖ < r := by
    intro t ht0 htτ
    by_contra h
    rw [not_lt] at h
    have : t ∈ B := ⟨⟨ht0, htτ.le.trans hτs⟩, h⟩
    exact absurd (csInf_le hBbd this) (not_le.2 htτ)
  have hp : ∀ t, 0 ≤ t → t ≤ τ → ‖P t‖ ≤ 1 + K := by
    intro t ht0 htτ
    have h1 := split_bound P K S 0 t ht0 (by
      intro a b ha hab hbt hSab
      refine mvt_Ioo P g K a b hab
        (hpc.mono (Icc_subset_Icc ha (hbt.trans (htτ.trans hτs)))) ?_ ?_
      · intro t' ht'
        exact hpd t' ⟨ha.trans_lt ht'.1, ht'.2.trans_le (hbt.trans (htτ.trans hτs))⟩ (hSab t' ht')
      · intro t' ht'
        have hin : X t' ∈ Metric.closedBall x₀ r := by
          rw [mem_closedBall_iff_norm]
          exact (hlt t' (ha.trans ht'.1.le) (ht'.2.trans_le (hbt.trans htτ))).le
        exact hgb t' hin)
    have h2 : ‖P t‖ ≤ ‖P t - P 0‖ + ‖P 0‖ := by
      simpa using norm_add_le (P t - P 0) (P 0)
    have h3 : K * (t - 0) ≤ K := by nlinarith
    linarith
  have hx := split_bound X (1 + K) S 0 τ hτ0 (by
      intro a b ha hab hbt hSab
      refine mvt_Ioo X P (1 + K) a b hab
        (hxc.mono (Icc_subset_Icc ha (hbt.trans hτs))) ?_ ?_
      · intro t' ht'
        exact hxd t' ⟨ha.trans_lt ht'.1, ht'.2.trans_le (hbt.trans hτs)⟩ (hSab t' ht')
      · intro t' ht'
        exact hp t' (ha.trans ht'.1.le) (ht'.2.le.trans hbt))
  have h4 : ‖X τ - x₀‖ ≤ ‖X τ - X 0‖ + ‖X 0 - x₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h5 : r ≤ ‖X τ - x₀‖ := hmem.2
  have h6 : (1 + K) * (τ - 0) ≤ (1 + K) * s := by nlinarith
  linarith

lemma Tc_pos {m n : ℕ} (hm : 0 < m) {V W : M m n → ℝ} {Ω : Set (E m)} (hΩ : IsOpen Ω)
    (hW : ∀ y : E n, ∀ x ∈ Ω, ∀ x' ∈ Ω, W (x, y) = W (x', y))
    {c : E m → ℝ}
    (hV : ∀ x ∈ Ω, ∀ y : E n, ‖fderiv ℝ (fun x' : E m => V (x', y)) x‖ ≤ c x)
    {x₀ : E m} {r K : ℝ} (hr : 0 < r) (hball : Metric.closedBall x₀ r ⊆ Ω) (hK : 0 ≤ K)
    (hcK : ∀ x ∈ Metric.closedBall x₀ r, c x ≤ K) : 0 < Tc V W := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set δ : ℝ := min 1 (r / (4 * (1 + K))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ0
  refine lt_of_lt_of_le hpos (le_sInf ?_)
  rintro _ ⟨T, rfl, Υ, hΥ, hcl⟩
  by_contra hT
  rw [not_le, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at hT
  have hop1 : IsOpen {l : M m n × M m n | ‖l.1.1 - x₀‖ < r / 4} :=
    isOpen_lt (by fun_prop) continuous_const
  have hop2 : IsOpen {l : M m n × M m n | ‖l.2.1‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨l₀, hl₀, hl₀Υ⟩ := hΥ.inter_open_nonempty _ (hop1.inter hop2)
    ⟨((x₀, 0), (0, 0)), by
      constructor
      · change ‖x₀ - x₀‖ < r / 4
        rw [sub_self, norm_zero]; positivity
      · change ‖(0 : E m)‖ < 1
        rw [norm_zero]; exact one_pos⟩
  have hsub : closure (classicalReach V W T l₀) ⊆
      {l : M m n × M m n | ‖l.1.1 - x₀‖ ≤ r} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const)
    rintro μ ⟨s, hs0, hsT, u, -, l, hl, h0, rfl⟩
    have hsδ : s ≤ δ := hsT.trans hT.le
    refine classical_stay hΩ hW hV hr hball hK hcK hs0 (hsδ.trans (min_le_left _ _)) ?_ hl
      (by rw [h0]; exact hl₀.1) (by rw [h0]; exact hl₀.2)
    have h1 : s ≤ r / (4 * (1 + K)) := hsδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  rw [hcl l₀ hl₀Υ] at hsub
  obtain ⟨v, hv⟩ := exists_norm_eq (E m) (show (0 : ℝ) ≤ 2 * r by positivity)
  have := hsub (mem_univ (((x₀ + v, 0), (0, 0)) : M m n × M m n))
  change ‖x₀ + v - x₀‖ ≤ r at this
  rw [add_sub_cancel_left, hv] at this
  linarith
lemma weak_flow_cont {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Set (H × H))
    (hG : ∀ q : H × H, (∀ p ∈ G, ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ) → q ∈ closure G)
    (A : H →L[ℂ] H) (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (C R : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ G, |(⟪p.2, A p.1⟫_ℂ).im| ≤ C * ‖p.1‖ ^ 2)
    (ψ : ℝ → H) (c d : ℝ) (hcd : c < d) (hψ : Continuous ψ) (hR : ∀ t, ‖ψ t‖ ≤ R)
    (hw : ∀ t ∈ Ioo c d, ∀ p ∈ G,
      HasDerivAt (fun τ => ⟪p.1, ψ τ⟫_ℂ) (-I * ⟪p.2, ψ t⟫_ℂ) t) :
    ‖(⟪ψ d, A (ψ d)⟫_ℂ).re - (⟪ψ c, A (ψ c)⟫_ℂ).re‖ ≤ 2 * C * R ^ 2 * (d - c) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  let F : ℝ → H := fun x => ∫ τ in (0 : ℝ)..x, ψ τ
  have hF : ∀ x, HasDerivAt F (ψ x) x := fun x => hψ.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hFsub : ∀ a b, F b - F a = ∫ τ in a..b, ψ τ := fun a b =>
    intervalIntegral.integral_interval_sub_left (hψ.intervalIntegrable _ _)
      (hψ.intervalIntegrable _ _)
  let Φ : ℝ → ℝ → H := fun ε t => ε⁻¹ • (F (t + ε) - F t)
  have hclosed : ∀ q ∈ closure G, |(⟪q.2, A q.1⟫_ℂ).im| ≤ C * ‖q.1‖ ^ 2 := by
    have hcl : IsClosed {q : H × H | |(⟪q.2, A q.1⟫_ℂ).im| ≤ C * ‖q.1‖ ^ 2} := by
      refine isClosed_le ?_ (by fun_prop)
      exact (Complex.continuous_im.comp (by fun_prop)).abs
    exact fun q hq => closure_minimal (fun p hp => hC p hp) hcl hq
  have hΦR : ∀ ε, 0 < ε → ∀ t, ‖Φ ε t‖ ≤ R := by
    intro ε hε t
    have h1 : ‖F (t + ε) - F t‖ ≤ R * |t + ε - t| := by
      rw [hFsub]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun τ _ => hR τ)
    have h2 : ‖Φ ε t‖ = ε⁻¹ * ‖F (t + ε) - F t‖ := by
      simp only [Φ]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [h2, inv_mul_le_iff₀ hε]
    rw [add_sub_cancel_left, abs_of_pos hε] at h1
    linarith
  have hΦd : ∀ ε t, HasDerivAt (Φ ε) (ε⁻¹ • (ψ (t + ε) - ψ t)) t := by
    intro ε t
    exact (((hF (t + ε)).comp_add_const t ε).sub (hF t)).const_smul _
  have hmem : ∀ ε, 0 < ε → ∀ t, c ≤ t → t + ε ≤ d →
      (Φ ε t, I • (ε⁻¹ • (ψ (t + ε) - ψ t))) ∈ closure G := by
    intro ε hε t hct htd
    apply hG
    intro p hp
    have h1 : ∫ τ in t..(t + ε), -I * ⟪p.2, ψ τ⟫_ℂ = ⟪p.1, ψ (t + ε)⟫_ℂ - ⟪p.1, ψ t⟫_ℂ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (E := ℂ)
        (f := fun τ => ⟪p.1, ψ τ⟫_ℂ) (f' := fun τ => -I * ⟪p.2, ψ τ⟫_ℂ) (by linarith) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · intro x hx
        exact hw x ⟨hct.trans_lt hx.1, hx.2.trans_le htd⟩ p hp
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : ∫ τ in t..(t + ε), ⟪p.2, ψ τ⟫_ℂ = ⟪p.2, F (t + ε) - F t⟫_ℂ := by
      rw [hFsub]
      have h20 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) (a := t)
        (b := t + ε) (innerSL ℂ p.2) (hψ.intervalIntegrable t (t + ε))
      simpa only [innerSL_apply_apply] using h20
    rw [intervalIntegral.integral_const_mul, h2, ← inner_sub_right] at h1
    have h3 : ⟪p.2, F (t + ε) - F t⟫_ℂ = I * ⟪p.1, ψ (t + ε) - ψ t⟫_ℂ := by
      rw [← h1, ← mul_assoc, mul_neg, I_mul_I]
      simp
    simp only [Φ]
    rw [inner_smul_right, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right,
      inner_smul_right, h3]
    ring
  have hstep : ∀ ε, 0 < ε → ε < d - c →
      ‖(⟪Φ ε (d - ε), A (Φ ε (d - ε))⟫_ℂ).re - (⟪Φ ε c, A (Φ ε c)⟫_ℂ).re‖
        ≤ 2 * C * R ^ 2 * (d - c) := by
    intro ε hε hεd
    have hder : ∀ t, HasDerivAt (fun t => (⟪Φ ε t, A (Φ ε t)⟫_ℂ).re)
        (⟪Φ ε t, A (ε⁻¹ • (ψ (t + ε) - ψ t))⟫_ℂ + ⟪ε⁻¹ • (ψ (t + ε) - ψ t), A (Φ ε t)⟫_ℂ).re t := by
      intro t
      have h1 := (hΦd ε t)
      have h2 : HasDerivAt (fun t => A (Φ ε t)) (A (ε⁻¹ • (ψ (t + ε) - ψ t))) t :=
        (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1.inner ℂ h2)
    have hbd : ∀ t ∈ Ico c (d - ε),
        ‖(⟪Φ ε t, A (ε⁻¹ • (ψ (t + ε) - ψ t))⟫_ℂ +
          ⟪ε⁻¹ • (ψ (t + ε) - ψ t), A (Φ ε t)⟫_ℂ).re‖ ≤ 2 * C * R ^ 2 := by
      intro t ht
      have h1 := hclosed _ (hmem ε hε t ht.1 (by linarith [ht.2]))
      simp only at h1
      set w := ε⁻¹ • (ψ (t + ε) - ψ t)
      have h2 : ⟪Φ ε t, A w⟫_ℂ = (starRingEnd ℂ) ⟪w, A (Φ ε t)⟫_ℂ := by
        rw [← hA, inner_conj_symm]
      have h3 : (⟪I • w, A (Φ ε t)⟫_ℂ).im = -(⟪w, A (Φ ε t)⟫_ℂ).re := by
        rw [inner_smul_left]
        simp
      rw [h3, abs_neg] at h1
      have h4 : (⟪Φ ε t, A w⟫_ℂ + ⟪w, A (Φ ε t)⟫_ℂ).re = 2 * (⟪w, A (Φ ε t)⟫_ℂ).re := by
        rw [h2, add_re, conj_re]; ring
      rw [h4, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
      have h5 : C * ‖Φ ε t‖ ^ 2 ≤ C * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hΦR ε hε t) 2) hC0
      linarith
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := c) (b := d - ε)
      (fun t _ => (hder t).hasDerivWithinAt) hbd (d - ε) (right_mem_Icc.2 (by linarith))
    refine this.trans ?_
    have h6 : 0 ≤ 2 * C * R ^ 2 := by positivity
    nlinarith
  have hl1 : Tendsto (fun ε => Φ ε c) (𝓝[>] 0) (𝓝 (ψ c)) := (hF c).tendsto_slope_zero_right
  have hl2 : Tendsto (fun ε => Φ ε (d - ε)) (𝓝[>] 0) (𝓝 (ψ d)) := by
    have h1 : HasDerivAt (fun t => -F (d - t)) (ψ d) 0 := by
      have h0 : HasDerivAt F (ψ d) (d - 0) := by simpa using hF d
      have h3 := (h0.comp_const_sub d 0).neg
      rw [neg_neg] at h3
      exact h3
    have h2 := h1.tendsto_slope_zero_right
    refine h2.congr ?_
    intro ε
    simp only [Φ, zero_add, sub_zero, sub_add_cancel]
    congr 1
    abel
  have hq : Continuous (fun x : H => (⟪x, A x⟫_ℂ).re) :=
    Complex.continuous_re.comp (by fun_prop)
  have hlim : Tendsto (fun ε => ‖(⟪Φ ε (d - ε), A (Φ ε (d - ε))⟫_ℂ).re -
      (⟪Φ ε c, A (Φ ε c)⟫_ℂ).re‖) (𝓝[>] 0)
      (𝓝 ‖(⟪ψ d, A (ψ d)⟫_ℂ).re - (⟪ψ c, A (ψ c)⟫_ℂ).re‖) :=
    (((hq.tendsto _).comp hl2).sub ((hq.tendsto _).comp hl1)).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hcd)] with ε hε
  exact hstep ε hε.1 hε.2

lemma weak_flow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Set (H × H))
    (hG : ∀ q : H × H, (∀ p ∈ G, ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ) → q ∈ closure G)
    (A : H →L[ℂ] H) (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (C R : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ G, |(⟪p.2, A p.1⟫_ℂ).im| ≤ C * ‖p.1‖ ^ 2)
    (ψ : ℝ → H) (c d : ℝ) (hcd : c < d) (hψ : ContinuousOn ψ (Icc c d))
    (hR : ∀ t ∈ Icc c d, ‖ψ t‖ ≤ R)
    (hw : ∀ t ∈ Ioo c d, ∀ p ∈ G,
      HasDerivAt (fun τ => ⟪p.1, ψ τ⟫_ℂ) (-I * ⟪p.2, ψ t⟫_ℂ) t) :
    ‖(⟪ψ d, A (ψ d)⟫_ℂ).re - (⟪ψ c, A (ψ c)⟫_ℂ).re‖ ≤ 2 * C * R ^ 2 * (d - c) := by
  let Ψ : ℝ → H := IccExtend hcd.le ((Icc c d).domRestrict ψ)
  have hΨ : ∀ t ∈ Icc c d, Ψ t = ψ t := fun t ht => IccExtend_of_mem hcd.le _ ht
  have hΨc : Continuous Ψ := (continuousOn_iff_continuous_domRestrict.1 hψ).Icc_extend'
  have := weak_flow_cont G hG A hA C R hC0 hC Ψ c d hcd hΨc
    (fun t => hR _ (projIcc c d hcd.le t).2) (by
      intro t ht p hp
      rw [hΨ t (Ioo_subset_Icc_self ht)]
      refine (hw t ht p hp).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      rw [hΨ τ (Ioo_subset_Icc_self hτ)])
  rwa [hΨ d (right_mem_Icc.2 hcd.le), hΨ c (left_mem_Icc.2 hcd.le)] at this
/-- Integral of a function on `ℝ^m × ℝ^n` over the first variable. -/
noncomputable def Jx {m n : ℕ} (f : M m n → ℂ) (y : E n) : ℂ := ∫ x : E m, f (x, y)

lemma cs_slice_y {m n : ℕ} {f : M m n → ℂ} (hc : HasCompactSupport f) (y : E n) :
    HasCompactSupport (fun x : E m => f (x, y)) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) ?_
  intro x hx
  by_contra h
  exact hx ⟨(x, y), subset_tsupport _ h, rfl⟩

lemma cs_slice_x {m n : ℕ} {f : M m n → ℂ} (hc : HasCompactSupport f) (x : E m) :
    HasCompactSupport (fun y : E n => f (x, y)) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) ?_
  intro y hy
  by_contra h
  exact hy ⟨(x, y), subset_tsupport _ h, rfl⟩

lemma Jx_cont {m n : ℕ} {f : M m n → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (Jx f) := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := fun (y : E n) (x : E m) => f (x, y))
    (hc.isCompact.image continuous_fst) ?_ ?_
  · exact Continuous.continuousOn (hf.comp continuous_swap)
  · intro y x _ hx
    by_contra h
    exact hx ⟨(x, y), subset_tsupport _ h, rfl⟩

lemma Jx_cs {m n : ℕ} {f : M m n → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (Jx f) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) ?_
  intro y hy
  unfold Jx
  have : ∀ x : E m, f (x, y) = 0 := by
    intro x
    by_contra h
    exact hy ⟨(x, y), subset_tsupport _ h, rfl⟩
  simp [this]

/-- Fubini for the product of two integrals over the first variable. -/
lemma fub {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hre : ∀ x, (starRingEnd ℂ) (χ x) = χ x)
    {f g : M m n → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ y : E n, (starRingEnd ℂ) (Jx (fun z => χ z.1 * f z) y) * Jx (fun z => χ z.1 * g z) y =
      ∫ x : E m, χ x * ∫ x' : E m, χ x' * ∫ y : E n, (starRingEnd ℂ) (f (x, y)) * g (x', y) := by
  have hG : Continuous (Jx (fun z : M m n => χ z.1 * g z)) :=
    Jx_cont (by fun_prop) hgc.mul_left
  have h1 : ∀ y : E n, (starRingEnd ℂ) (Jx (fun z => χ z.1 * f z) y) *
      Jx (fun z => χ z.1 * g z) y =
      ∫ x : E m, χ x * ((starRingEnd ℂ) (f (x, y)) * Jx (fun z => χ z.1 * g z) y) := by
    intro y
    rw [Jx, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, hre]
    ring
  simp_rw [h1]
  rw [integral_integral_swap_of_hasCompactSupport]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_const_mul]
    congr 1
    have h2 : ∀ y : E n, (starRingEnd ℂ) (f (x, y)) * Jx (fun z => χ z.1 * g z) y =
        ∫ x' : E m, χ x' * ((starRingEnd ℂ) (f (x, y)) * g (x', y)) := by
      intro y
      rw [Jx, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      simp only
      ring
    simp_rw [h2]
    rw [integral_integral_swap_of_hasCompactSupport]
    · refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      simp only
      rw [integral_const_mul]
    · unfold Function.uncurry
      fun_prop
    · refine HasCompactSupport.intro
        ((hgc.isCompact.image continuous_snd).prod (hgc.isCompact.image continuous_fst)) ?_
      rintro ⟨y, x'⟩ hq
      have : g (x', y) = 0 := by
        by_contra h
        exact hq ⟨⟨(x', y), subset_tsupport _ h, rfl⟩, ⟨(x', y), subset_tsupport _ h, rfl⟩⟩
      simp [Function.uncurry, this]
  · unfold Function.uncurry
    fun_prop
  · refine HasCompactSupport.intro
      ((hfc.isCompact.image continuous_snd).prod (hfc.isCompact.image continuous_fst)) ?_
    rintro ⟨y, x⟩ hq
    have : f (x, y) = 0 := by
      by_contra h
      exact hq ⟨⟨(x, y), subset_tsupport _ h, rfl⟩, ⟨(x, y), subset_tsupport _ h, rfl⟩⟩
    simp [Function.uncurry, this]

lemma ibp_mul {k : ℕ} {f g : E k → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, f x * (Δ g) x = ∫ x, (Δ f) x * g x := by
  have := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := (volume : Measure (E k)))
    (hfc.toSchwartzMap hf) (hgc.toSchwartzMap hg)
  have h1 : (⇑(hfc.toSchwartzMap hf) : E k → ℂ) = f := rfl
  have h2 : (⇑(hgc.toSchwartzMap hg) : E k → ℂ) = g := rfl
  simp only [SchwartzMap.laplacian_apply, h1, h2] at this
  exact this

lemma ibp_conj {k : ℕ} {f g : E k → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, (starRingEnd ℂ) (f x) * (Δ g) x = ∫ x, (starRingEnd ℂ) ((Δ f) x) * g x := by
  have := SchwartzMap.integral_bilinear_laplacian_right_eq_left (μ := (volume : Measure (E k)))
    (hfc.toSchwartzMap hf) (hgc.toSchwartzMap hg)
    ((ContinuousLinearMap.mul ℝ ℂ).comp (conjCLE : ℂ →L[ℝ] ℂ))
  have h1 : (⇑(hfc.toSchwartzMap hf) : E k → ℂ) = f := rfl
  have h2 : (⇑(hgc.toSchwartzMap hg) : E k → ℂ) = g := rfl
  simp only [SchwartzMap.laplacian_apply, h1, h2] at this
  exact this

/-- The Laplacian in the variable `x`. -/
noncomputable def L1 {m n : ℕ} (f : M m n → ℂ) (z : M m n) : ℂ :=
  (Δ (fun x : E m => f (x, z.2))) z.1

/-- The Laplacian in the variable `y`. -/
noncomputable def L2 {m n : ℕ} (f : M m n → ℂ) (z : M m n) : ℂ :=
  (Δ (fun y : E n => f (z.1, y))) z.2

lemma lap_formula {k : ℕ} {g : E k → ℂ} (x : E k) (hg : ContDiff ℝ ∞ g) :
    (Δ g) x = ∑ i, fderiv ℝ (fun w => fderiv ℝ g w (stdOrthonormalBasis ℝ (E k) i)) x
      (stdOrthonormalBasis ℝ (E k) i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply]
  · simp
  · exact (hg.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero x
  · fun_prop

lemma slice_formula {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℂ} (hf : ContDiff ℝ ∞ f) (i : E k →L[ℝ] F) (a : F) (x : E k) :
    (Δ (fun x => f (a + i x))) x = ∑ j, fderiv ℝ (fun w => fderiv ℝ f w
      (i (stdOrthonormalBasis ℝ (E k) j))) (a + i x) (i (stdOrthonormalBasis ℝ (E k) j)) := by
  have hcomp : ∀ {h : F → ℂ}, Differentiable ℝ h → ∀ x v,
      fderiv ℝ (fun x => h (a + i x)) x v = fderiv ℝ h (a + i x) (i v) := by
    intro h hh x v
    have h1 : HasFDerivAt (fun x => a + i x) i x := i.hasFDerivAt.const_add a
    have h2 := (hh (a + i x)).hasFDerivAt.comp x h1
    have h3 : fderiv ℝ (fun x => h (a + i x)) x = (fderiv ℝ h (a + i x)).comp i := h2.fderiv
    rw [h3]; rfl
  rw [lap_formula x (show ContDiff ℝ ∞ (fun x => f (a + i x)) from
    hf.comp (contDiff_const.add i.contDiff))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have h4 : (fun w => fderiv ℝ (fun x => f (a + i x)) w (stdOrthonormalBasis ℝ (E k) j)) =
      fun w => (fun w' => fderiv ℝ f w' (i (stdOrthonormalBasis ℝ (E k) j))) (a + i w) := by
    funext w
    exact hcomp hf1 w _
  rw [h4]
  exact hcomp (h := fun w' => fderiv ℝ f w' (i (stdOrthonormalBasis ℝ (E k) j)))
    (((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)) x _

lemma L2_formula {m n : ℕ} {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) :
    L2 f = fun z => ∑ j, fderiv ℝ (fun w => fderiv ℝ f w
      (ContinuousLinearMap.inr ℝ (E m) (E n) (stdOrthonormalBasis ℝ (E n) j))) z
      (ContinuousLinearMap.inr ℝ (E m) (E n) (stdOrthonormalBasis ℝ (E n) j)) := by
  funext z
  have := slice_formula hf (ContinuousLinearMap.inr ℝ (E m) (E n)) (z.1, 0) z.2
  simpa [L2] using this

lemma L1_formula {m n : ℕ} {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) :
    L1 f = fun z => ∑ j, fderiv ℝ (fun w => fderiv ℝ f w
      (ContinuousLinearMap.inl ℝ (E m) (E n) (stdOrthonormalBasis ℝ (E m) j))) z
      (ContinuousLinearMap.inl ℝ (E m) (E n) (stdOrthonormalBasis ℝ (E m) j)) := by
  funext z
  have := slice_formula hf (ContinuousLinearMap.inl ℝ (E m) (E n)) (0, z.2) z.1
  simpa [L1] using this

lemma sumform_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
    {f : F → ℂ} (hf : ContDiff ℝ ∞ f) (v : ι → F) :
    Continuous (fun z => ∑ j, fderiv ℝ (fun w => fderiv ℝ f w (v j)) z (v j)) := by
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : ContDiff ℝ ∞ (fun w => fderiv ℝ f w (v j)) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const

lemma sumform_cs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
    {f : F → ℂ} (hf : HasCompactSupport f) (v : ι → F) :
    HasCompactSupport (fun z => ∑ j, fderiv ℝ (fun w => fderiv ℝ f w (v j)) z (v j)) := by
  refine HasCompactSupport.intro hf.isCompact ?_
  intro z hz
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : tsupport (fun z => fderiv ℝ (fun w => fderiv ℝ f w (v j)) z (v j)) ⊆ tsupport f :=
    (tsupport_fderiv_apply_subset ℝ (v j)).trans (tsupport_fderiv_apply_subset ℝ (v j))
  exact image_eq_zero_of_notMem_tsupport
    (f := fun z => fderiv ℝ (fun w => fderiv ℝ f w (v j)) z (v j)) (fun h => hz (h1 h))

lemma L1_cont {m n : ℕ} {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (L1 f) := by
  rw [L1_formula hf]; exact sumform_cont hf _
lemma L2_cont {m n : ℕ} {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (L2 f) := by
  rw [L2_formula hf]; exact sumform_cont hf _
lemma L1_cs {m n : ℕ} {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasCompactSupport (L1 f) := by
  rw [L1_formula hf]; exact sumform_cs hc _
lemma L2_cs {m n : ℕ} {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasCompactSupport (L2 f) := by
  rw [L2_formula hf]; exact sumform_cs hc _

lemma lap_cont {k : ℕ} {g : E k → ℂ} (hg : ContDiff ℝ ∞ g) : Continuous (Δ g) := by
  have : (Δ g) = fun x => ∑ i, fderiv ℝ (fun w => fderiv ℝ g w (stdOrthonormalBasis ℝ (E k) i)) x
      (stdOrthonormalBasis ℝ (E k) i) := funext fun x => lap_formula x hg
  rw [this]; exact sumform_cont hg _

lemma lap_cs {k : ℕ} {g : E k → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    HasCompactSupport (Δ g) := by
  have : (Δ g) = fun x => ∑ i, fderiv ℝ (fun w => fderiv ℝ g w (stdOrthonormalBasis ℝ (E k) i)) x
      (stdOrthonormalBasis ℝ (E k) i) := funext fun x => lap_formula x hg
  rw [this]; exact sumform_cs hc _

/-- The transversal part of the Laplacian does not contribute to the commutator. -/
lemma im_L2 {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ)
    (hre : ∀ x, (starRingEnd ℂ) (χ x) = χ x)
    {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ y : E n, (starRingEnd ℂ) (Jx (fun z => χ z.1 * L2 f z) y) *
      Jx (fun z => χ z.1 * f z) y).im = 0 := by
  have h1 := fub hχ hre (L2_cont hf) (L2_cs hf hc) hf.continuous hc
  have h2 := fub hχ hre hf.continuous hc (L2_cont hf) (L2_cs hf hc)
  have h3 : ∀ x x' : E m, ∫ y : E n, (starRingEnd ℂ) (L2 f (x, y)) * f (x', y) =
      ∫ y : E n, (starRingEnd ℂ) (f (x, y)) * L2 f (x', y) := by
    intro x x'
    exact (ibp_conj (f := fun y => f (x, y)) (g := fun y => f (x', y))
      (hf.comp (contDiff_prodMk_right x)) (cs_slice_x hc x)
      (hf.comp (contDiff_prodMk_right x')) (cs_slice_x hc x')).symm
  simp_rw [h3] at h1
  rw [← h2] at h1
  have h4 : (starRingEnd ℂ) (∫ y : E n, (starRingEnd ℂ) (Jx (fun z => χ z.1 * L2 f z) y) *
      Jx (fun z => χ z.1 * f z) y) = ∫ y : E n, (starRingEnd ℂ) (Jx (fun z => χ z.1 * L2 f z) y) *
      Jx (fun z => χ z.1 * f z) y := by
    conv_rhs => rw [h1]
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [map_mul, conj_conj]
    ring
  exact conj_eq_iff_im.1 h4
lemma cs_real {k : ℕ} {f g : E k → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, f x ^ 2) * ∫ x, g x ^ 2 := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (E k)))
    Real.HolderConjugate.two_two (ae_of_all _ hf0) (ae_of_all _ hg0)
    (hf.memLp_of_hasCompactSupport hfc) (hg.memLp_of_hasCompactSupport hgc)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ ∫ x, f x * g x := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  have hA : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  calc (∫ x, f x * g x) ^ 2 ≤ (√(∫ x, f x ^ 2) * √(∫ x, g x ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

lemma op_cont {m n : ℕ} {U : M m n → ℝ} (hU : Continuous U) {f : M m n → ℂ}
    (hf : ContDiff ℝ ∞ f) : Continuous (schrodingerOp U f) := by
  have h1 := L1_cont hf
  have h2 := L2_cont hf
  have h3 := hf.continuous
  have : schrodingerOp U f = fun z => -(1 / 2) * (L1 f z + L2 f z) + (U z : ℂ) * f z := rfl
  rw [this]
  fun_prop

lemma op_cs {m n : ℕ} {U : M m n → ℝ} {f : M m n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : HasCompactSupport (schrodingerOp U f) := by
  have : schrodingerOp U f = fun z => -(1 / 2) * (L1 f z + L2 f z) + (U z : ℂ) * f z := rfl
  rw [this]
  exact (((L1_cs hf hc).add (L2_cs hf hc)).mul_left).add hc.mul_left

lemma int_y {m n : ℕ} {f : M m n → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (y : E n) :
    Integrable (fun x : E m => f (x, y)) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (cs_slice_y hc y)

lemma int3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ : α → ℂ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (a b c : ℂ) :
    ∫ x, (a * f₁ x + b * f₂ x + c * f₃ x) ∂μ =
      a * ∫ x, f₁ x ∂μ + b * ∫ x, f₂ x ∂μ + c * ∫ x, f₃ x ∂μ := by
  have h12 : Integrable (fun x => a * f₁ x + b * f₂ x) μ := (h₁.const_mul a).add (h₂.const_mul b)
  rw [integral_add h12 (h₃.const_mul c), integral_add (h₁.const_mul a) (h₂.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

set_option maxHeartbeats 2000000 in
/-- The commutator bound, uniform in the value `u` of the control. -/
lemma comm_bound {m n : ℕ} {χ : E m → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hre : ∀ x, (starRingEnd ℂ) (χ x) = χ x) {V W : M m n → ℝ} (hV : Continuous V)
    (hW : Continuous W) {x₀ : E m} {K : ℝ} (hK : 0 ≤ K)
    (hVK : ∀ x, χ x ≠ 0 → ∀ y : E n, |V (x, y) - V (x₀, y)| ≤ K)
    (hWK : ∀ x, χ x ≠ 0 → ∀ y : E n, W (x, y) = W (x₀, y)) (u : ℝ)
    {f : M m n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    |(∫ y : E n, (starRingEnd ℂ)
      (Jx (fun z => χ z.1 * schrodingerOp (fun z => V z + u * W z) f z) y) *
      Jx (fun z => χ z.1 * f z) y).im| ≤
      (∫ x, (‖(Δ χ) x‖ / 2 + (K + 1) * ‖χ x‖) ^ 2) * ∫ z : M m n, ‖f z‖ ^ 2 := by
  have hχ0 := hχ.continuous
  have hf0 := hf.continuous
  obtain ⟨D, hD⟩ : ∃ D : E m → ℂ, D = Δ χ := ⟨_, rfl⟩
  have hΔ : Continuous D := by rw [hD]; exact lap_cont hχ
  have hΔc : HasCompactSupport D := by rw [hD]; exact lap_cs hχ hχc
  have hL1 := L1_cont hf
  have hL2 := L2_cont hf
  have hL1c := L1_cs hf hc
  have hL2c := L2_cs hf hc
  set U : M m n → ℝ := fun z => V z + u * W z with hU
  have hUc : Continuous U := by fun_prop
  have hOp := op_cont hUc hf
  have hOpc := op_cs (U := U) hf hc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : E m → ℝ, ρ = fun x => ‖D x‖ / 2 + (K + 1) * ‖χ x‖ := ⟨_, rfl⟩
  have hρc : Continuous ρ := by rw [hρ]; fun_prop
  have hρcs : HasCompactSupport ρ := by
    refine HasCompactSupport.intro (hΔc.isCompact.union hχc.isCompact) ?_
    intro x hx
    rw [mem_union, not_or] at hx
    rw [hρ]
    simp [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]
  have hρ0 : ∀ x, 0 ≤ ρ x := by intro x; rw [hρ]; positivity
  have hρχ : ∀ x, ‖χ x‖ ≤ ρ x := by
    intro x; rw [hρ]; simp only
    nlinarith [norm_nonneg (D x), mul_nonneg hK (norm_nonneg (χ x))]
  obtain ⟨b, hb⟩ : ∃ b, b = Jx (fun z : M m n => χ z.1 * f z) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ b, b = Jx (fun z : M m n => χ z.1 * L2 f z) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ b, b = Jx (fun z : M m n => χ z.1 * schrodingerOp U f z) := ⟨_, rfl⟩
  have hbc : Continuous b := by rw [hb]; exact Jx_cont (by fun_prop) hc.mul_left
  have hbcs : HasCompactSupport b := by rw [hb]; exact Jx_cs hc.mul_left
  have hc2c : Continuous c2 := by rw [hc2]; exact Jx_cont (by fun_prop) hL2c.mul_left
  have hhc : Continuous h := by rw [hh]; exact Jx_cont (by fun_prop) hOpc.mul_left
  obtain ⟨r, hr⟩ : ∃ r : E n → ℂ, r = fun y => h y + (1 / 2) * c2 y - (U (x₀, y) : ℂ) * b y :=
    ⟨_, rfl⟩
  have hrc : Continuous r := by rw [hr]; fun_prop
  have hrint : ∀ y, r y = ∫ x : E m,
      (-(1 / 2) * D x + χ x * ((U (x, y) - U (x₀, y) : ℝ) : ℂ)) * f (x, y) := by
    intro y
    have i1 : Integrable (fun x : E m => χ x * L1 f (x, y)) :=
      int_y (f := fun z : M m n => χ z.1 * L1 f z) (by fun_prop) hL1c.mul_left y
    have i2 : Integrable (fun x : E m => χ x * L2 f (x, y)) :=
      int_y (f := fun z : M m n => χ z.1 * L2 f z) (by fun_prop) hL2c.mul_left y
    have i3 : Integrable (fun x : E m => χ x * ((U (x, y) : ℂ) * f (x, y))) :=
      int_y (f := fun z : M m n => χ z.1 * ((U z : ℂ) * f z)) (by fun_prop)
        (HasCompactSupport.mul_left (f := fun z : M m n => χ z.1)
          (HasCompactSupport.mul_left (f := fun z : M m n => (U z : ℂ)) hc)) y
    have i4 : Integrable (fun x : E m => χ x * f (x, y)) :=
      int_y (f := fun z : M m n => χ z.1 * f z) (by fun_prop) hc.mul_left y
    have i5 : Integrable (fun x : E m => D x * f (x, y)) :=
      int_y (f := fun z : M m n => D z.1 * f z) (by fun_prop)
        (HasCompactSupport.mul_left (f := fun z : M m n => D z.1) hc) y
    have e1 : h y = -(1 / 2) * (∫ x : E m, χ x * L1 f (x, y)) +
        -(1 / 2) * (∫ x : E m, χ x * L2 f (x, y)) +
        ∫ x : E m, χ x * ((U (x, y) : ℂ) * f (x, y)) := by
      have e0 := int3 i1 i2 i3 (-(1 / 2)) (-(1 / 2)) 1
      rw [one_mul] at e0
      rw [← e0, hh, Jx]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [schrodingerOp, lap, L1, L2]
      ring
    have e2 : ∫ x : E m, χ x * L1 f (x, y) = ∫ x : E m, D x * f (x, y) := by
      rw [hD]
      exact ibp_mul (g := fun x => f (x, y)) hχ hχc (hf.comp (contDiff_prodMk_left y)) (cs_slice_y hc y)
    have e3 : r y = -(1 / 2) * (∫ x : E m, D x * f (x, y)) +
        (∫ x : E m, χ x * ((U (x, y) : ℂ) * f (x, y))) -
        (U (x₀, y) : ℂ) * ∫ x : E m, χ x * f (x, y) := by
      rw [hr]
      simp only
      rw [e1, e2, hc2, hb, Jx, Jx]
      ring
    have e4 := int3 i5 i3 i4 (-(1 / 2)) 1 (-(U (x₀, y) : ℂ))
    have e5 : r y = -(1 / 2) * (∫ x : E m, D x * f (x, y)) +
        1 * (∫ x : E m, χ x * ((U (x, y) : ℂ) * f (x, y))) +
        -(U (x₀, y) : ℂ) * ∫ x : E m, χ x * f (x, y) := by rw [e3]; ring
    rw [e5, ← e4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    push_cast
    ring
  have hfn : ∀ y, Continuous (fun x : E m => ‖f (x, y)‖) := fun y => by fun_prop
  have hfncs : ∀ y, HasCompactSupport (fun x : E m => ‖f (x, y)‖) := fun y =>
    (cs_slice_y hc y).norm
  have iρ : ∀ y, Integrable (fun x : E m => ρ x * ‖f (x, y)‖) := fun y =>
    (hρc.mul (hfn y)).integrable_of_hasCompactSupport (hfncs y).mul_left
  have hrb : ∀ y, ‖r y‖ ≤ ∫ x : E m, ρ x * ‖f (x, y)‖ := by
    intro y
    rw [hrint y]
    refine norm_integral_le_of_norm_le (iρ y) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖-(1 / 2) * D x‖ = ‖D x‖ / 2 := by
      rw [norm_mul]; norm_num; ring
    have h2 : ‖χ x * ((U (x, y) - U (x₀, y) : ℝ) : ℂ)‖ ≤ ‖χ x‖ * K := by
      by_cases hx : χ x = 0
      · simp [hx]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have : U (x, y) - U (x₀, y) = V (x, y) - V (x₀, y) := by
          simp only [hU, hWK x hx y]; ring
        rw [this]
        exact hVK x hx y
    rw [h1, hρ]
    simp only
    nlinarith [norm_nonneg (χ x)]
  have hbb : ∀ y, ‖b y‖ ≤ ∫ x : E m, ρ x * ‖f (x, y)‖ := by
    intro y
    rw [hb, Jx]
    refine norm_integral_le_of_norm_le (iρ y) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hρχ x) (norm_nonneg _)
  have hprod : ∀ y, ‖r y‖ * ‖b y‖ ≤ (∫ x, ρ x ^ 2) * ∫ x : E m, ‖f (x, y)‖ ^ 2 := by
    intro y
    have h1 := cs_real hρc hρcs hρ0 (hfn y) (hfncs y) (fun x => norm_nonneg _)
    refine le_trans ?_ h1
    rw [sq]
    exact mul_le_mul (hrb y) (hbb y) (norm_nonneg _) ((norm_nonneg _).trans (hrb y))
  have hf2 : Integrable (fun z : M m n => ‖f z‖ ^ 2) ((volume : Measure (E m)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hc.comp_left (g := fun w : ℂ => ‖w‖ ^ 2) (by simp)
  have j1 : Integrable (fun y => (starRingEnd ℂ) (r y) * b y) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hbcs.mul_left
  have j2 : Integrable (fun y => (starRingEnd ℂ) (c2 y) * b y) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hbcs.mul_left
  have j3 : Integrable (fun y => ((U (x₀, y) * Complex.normSq (b y) : ℝ) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := Complex.continuous_normSq
      fun_prop
    · refine HasCompactSupport.intro hbcs.isCompact fun y hy => ?_
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hsplit : ∫ y, (starRingEnd ℂ) (h y) * b y = (∫ y, (starRingEnd ℂ) (r y) * b y) +
      -(1 / 2) * (∫ y, (starRingEnd ℂ) (c2 y) * b y) +
      ∫ y, ((U (x₀, y) * Complex.normSq (b y) : ℝ) : ℂ) := by
    have e4 := int3 j1 j2 j3 1 (-(1 / 2)) 1
    rw [one_mul, one_mul] at e4
    rw [← e4]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : h y = r y - (1 / 2) * c2 y + (U (x₀, y) : ℂ) * b y := by rw [hr]; ring
    simp only
    rw [this]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal]
    ring
  have hc2b : (∫ y, (starRingEnd ℂ) (c2 y) * b y).im = 0 := by
    rw [hc2, hb]; exact im_L2 hχ0 hre hf hc
  have him : (∫ y, (starRingEnd ℂ) (h y) * b y).im = (∫ y, (starRingEnd ℂ) (r y) * b y).im := by
    rw [hsplit, integral_complex_ofReal]
    have : (-(1 / 2) * (∫ y, (starRingEnd ℂ) (c2 y) * b y) : ℂ).im = 0 := by
      have h12 : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h12, im_ofReal_mul, hc2b, mul_zero]
    rw [add_im, add_im, this, ofReal_im]
    ring
  have hfinal : |(∫ y, (starRingEnd ℂ) (h y) * b y).im| ≤
      (∫ x, ρ x ^ 2) * ∫ z : M m n, ‖f z‖ ^ 2 := by
    rw [him]
    refine (Complex.abs_im_le_norm _).trans ?_
    have h1 : ‖∫ y, (starRingEnd ℂ) (r y) * b y‖ ≤
        ∫ y, (∫ x, ρ x ^ 2) * ∫ x : E m, ‖f (x, y)‖ ^ 2 := by
      refine norm_integral_le_of_norm_le (hf2.integral_prod_right.const_mul _)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact hprod y
    refine h1.trans (le_of_eq ?_)
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_symm _ hf2]
  rw [hh, hb, hρ, hD] at hfinal
  exact hfinal

lemma nsq {α : Type*} [MeasurableSpace α] {μ : Measure α} (φ : Lp ℂ 2 μ) :
    ‖φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂μ := by
  have h1 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h1, L2.inner_def]
  have h2 : ∀ x, ⟪φ x, φ x⟫_ℂ = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [h2]
  rw [integral_complex_ofReal, ofReal_re]

lemma ten_memLp {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (η : Lp ℂ 2 (volume : Measure (E n))) :
    MemLp (fun z : M m n => χ z.1 * η z.2) 2 volume := by
  have hm : AEStronglyMeasurable (fun z : M m n => χ z.1 * η z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact (hχ.aestronglyMeasurable.comp_fst).mul (Lp.aestronglyMeasurable η).comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 : Integrable (fun x => ‖χ x‖ ^ 2) (volume : Measure (E m)) :=
    (memLp_two_iff_integrable_sq_norm hχ.aestronglyMeasurable).1
      (hχ.memLp_of_hasCompactSupport hχc)
  have h2 : Integrable (fun y => ‖η y‖ ^ 2) (volume : Measure (E n)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable η)).1 (Lp.memLp η)
  have h3 := h1.mul_prod h2
  rw [← Measure.volume_eq_prod] at h3
  refine h3.congr (Eventually.of_forall fun z => ?_)
  simp only
  rw [norm_mul, mul_pow]

/-- The function `χ ⊗ η` as an element of `L²(ℝ^m × ℝ^n)`. -/
noncomputable def ten0 {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (η : Lp ℂ 2 (volume : Measure (E n))) : L2M m n := (ten_memLp hχ hχc η).toLp _

lemma ten0_coe {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (η : Lp ℂ 2 (volume : Measure (E n))) :
    (ten0 hχ hχc η : L2M m n) =ᵐ[volume] fun z => χ z.1 * η z.2 :=
  (ten_memLp hχ hχc η).coeFn_toLp

lemma ten0_add {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (η₁ η₂ : Lp ℂ 2 (volume : Measure (E n))) :
    (ten0 hχ hχc (η₁ + η₂) : L2M m n) = ten0 hχ hχc η₁ + ten0 hχ hχc η₂ := by
  have h1 : ∀ᵐ z : M m n, (η₁ + η₂) z.2 = η₁ z.2 + η₂ z.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add η₁ η₂)
  apply Lp.ext
  filter_upwards [h1, ten0_coe (m := m) hχ hχc (η₁ + η₂), ten0_coe (m := m) hχ hχc η₁,
    ten0_coe (m := m) hχ hχc η₂,
    Lp.coeFn_add (ten0 hχ hχc η₁ : L2M m n) (ten0 hχ hχc η₂)] with z h1 h2 h3 h4 h5
  rw [h2, h5, Pi.add_apply, h3, h4, h1]
  ring

lemma ten0_smul {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (a : ℂ) (η : Lp ℂ 2 (volume : Measure (E n))) :
    (ten0 hχ hχc (a • η) : L2M m n) = a • ten0 hχ hχc η := by
  have h1 : ∀ᵐ z : M m n, (a • η) z.2 = a • η z.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul a η)
  apply Lp.ext
  filter_upwards [h1, ten0_coe (m := m) hχ hχc (a • η), ten0_coe (m := m) hχ hχc η,
    Lp.coeFn_smul a (ten0 hχ hχc η : L2M m n)] with z h1 h2 h3 h5
  rw [h2, h5, Pi.smul_apply, h3, h1]
  simp only [smul_eq_mul]
  ring

lemma ten0_norm {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (η : Lp ℂ 2 (volume : Measure (E n))) :
    ‖(ten0 hχ hχc η : L2M m n)‖ ≤ √(∫ x, ‖χ x‖ ^ 2) * ‖η‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _), nsq, nsq]
  have h1 := integral_prod_mul (μ := (volume : Measure (E m))) (ν := (volume : Measure (E n)))
    (fun x => ‖χ x‖ ^ 2) (fun y => ‖η y‖ ^ 2)
  rw [← h1, ← Measure.volume_eq_prod]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [ten0_coe (m := m) hχ hχc η] with z hz
  rw [hz, norm_mul, mul_pow]

/-- The operator `η ↦ χ ⊗ η` from `L²(ℝ^n)` to `L²(ℝ^m × ℝ^n)`. -/
noncomputable def ten {m n : ℕ} (χ : E m → ℂ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Lp ℂ 2 (volume : Measure (E n)) →L[ℂ] L2M m n :=
  LinearMap.mkContinuous
    { toFun := ten0 hχ hχc
      map_add' := ten0_add hχ hχc
      map_smul' := ten0_smul hχ hχc }
    (√(∫ x, ‖χ x‖ ^ 2)) (ten0_norm hχ hχc)

lemma ten_coe {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (η : Lp ℂ 2 (volume : Measure (E n))) :
    (ten χ hχ hχc η : L2M m n) =ᵐ[volume] fun z => χ z.1 * η z.2 :=
  ten0_coe hχ hχc η

lemma ten_ne_zero {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {x₀ : E m} (hx : χ x₀ ≠ 0) {g : E n → ℂ} (hg : Continuous g) {y₀ : E n} (hy : g y₀ ≠ 0)
    {η : Lp ℂ 2 (volume : Measure (E n))} (hη : η =ᵐ[volume] g) : ten (n := n) χ hχ hχc η ≠ 0 := by
  intro h0
  have h1 : ∀ᵐ z : M m n, η z.2 = g z.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hη
  have h2 : (fun z : M m n => χ z.1 * g z.2) =ᵐ[volume] fun _ => (0 : ℂ) := by
    have h3 := ten_coe (n := n) hχ hχc η
    rw [h0] at h3
    filter_upwards [h1, h3, Lp.coeFn_zero ℂ 2 (volume : Measure (M m n))] with z h1 h3 h4
    rw [← h1, ← h3, h4]
    rfl
  have h5 := (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 h2
  have h6 := congrFun h5 (x₀, y₀)
  exact mul_ne_zero hx hy h6

lemma ten_adj {m n : ℕ} {χ : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hre : ∀ x, (starRingEnd ℂ) (χ x) = χ x) {f : M m n → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) {φ : L2M m n} (hφ : φ =ᵐ[volume] f) :
    (ContinuousLinearMap.adjoint (ten (n := n) χ hχ hχc) φ : Lp ℂ 2 (volume : Measure (E n)))
      =ᵐ[volume] Jx (fun z => χ z.1 * f z) := by
  have hJ : MemLp (Jx (fun z : M m n => χ z.1 * f z)) 2 volume :=
    (Jx_cont (by fun_prop) hc.mul_left).memLp_of_hasCompactSupport (Jx_cs hc.mul_left)
  suffices h : ContinuousLinearMap.adjoint (ten (n := n) χ hχ hχc) φ = hJ.toLp _ by
    rw [h]; exact hJ.coeFn_toLp
  refine ext_inner_right ℂ fun η => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  have hint : Integrable (fun z : M m n => (starRingEnd ℂ) (f z) * (χ z.1 * η z.2))
      ((volume : Measure (E m)).prod volume) := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) φ (ten (n := n) χ hχ hχc η)
    have h3 : Integrable (fun z : M m n => (starRingEnd ℂ) (f z) * (χ z.1 * η z.2)) volume := by
      refine h1.congr ?_
      filter_upwards [hφ, ten_coe hχ hχc η] with z h1 h2
      rw [h1, h2, RCLike.inner_apply]
      ring
    rwa [Measure.volume_eq_prod] at h3
  calc ∫ z, ⟪φ z, ten (n := n) χ hχ hχc η z⟫_ℂ
      = ∫ z : M m n, (starRingEnd ℂ) (f z) * (χ z.1 * η z.2) := by
        refine integral_congr_ae ?_
        filter_upwards [hφ, ten_coe hχ hχc η] with z h1 h2
        rw [h1, h2, RCLike.inner_apply]
        ring
    _ = ∫ y : E n, ∫ x : E m, (starRingEnd ℂ) (f (x, y)) * (χ x * η y) := by
        rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
    _ = ∫ y, ⟪(hJ.toLp _ : Lp ℂ 2 (volume : Measure (E n))) y, η y⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [hJ.coeFn_toLp] with y h1
        rw [h1, RCLike.inner_apply, Jx, ← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [map_mul, hre]
        ring

lemma ten_orth {m n : ℕ} {χ χ' : E m → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχ' : Continuous χ') (hχc' : HasCompactSupport χ') (h : ∀ x, χ x = 0 ∨ χ' x = 0)
    (η : Lp ℂ 2 (volume : Measure (E n))) :
    ContinuousLinearMap.adjoint (ten (n := n) χ hχ hχc) (ten χ' hχ' hχc' η) = 0 := by
  refine ext_inner_right ℂ fun η' => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, inner_zero_left]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ten_coe hχ hχc η', ten_coe hχ' hχc' η] with z h1 h2
  rw [h1, h2, RCLike.inner_apply]
  rcases h z.1 with h | h <;> simp [h]
lemma flow_bound {m n : ℕ} {V W : M m n → ℝ}
    (hsa : ∀ u : ℝ, EssentiallySelfAdjoint (fun z => V z + u * W z))
    (A : L2M m n →L[ℂ] L2M m n) (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (C R : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, ∀ p ∈ opGraph (fun z => V z + u * W z),
      |(⟪p.2, A p.1⟫_ℂ).im| ≤ C * ‖p.1‖ ^ 2)
    {u : ℝ → ℝ} {s : ℝ} {ψ : ℝ → L2M m n} (hu : PiecewiseConstant u)
    (hψ : IsQuantumSolution V W u s ψ) (hR : ∀ t ∈ Icc 0 s, ‖ψ t‖ ≤ R) {t : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) :
    ‖(⟪ψ t, A (ψ t)⟫_ℂ).re - (⟪ψ 0, A (ψ 0)⟫_ℂ).re‖ ≤ 2 * C * R ^ 2 * t := by
  classical
  obtain ⟨S1, h1⟩ := hu
  obtain ⟨hc, S2, h2⟩ := hψ
  have h3 := split_bound (fun t => (⟪ψ t, A (ψ t)⟫_ℂ).re) (2 * C * R ^ 2) (S1 ∪ S2) 0 t ht0 (by
    intro a b ha hab hbt hS
    obtain ⟨v, hv⟩ := h1 a b (fun τ hτ h => hS τ hτ (Finset.mem_union_left _ h))
    refine weak_flow (opGraph (fun z => V z + v * W z)) ?_ A hA C R hC0 (hC v) ψ a b hab
      (hc.mono (Icc_subset_Icc ha (hbt.trans hts)))
      (fun τ hτ => hR τ ⟨ha.trans hτ.1, hτ.2.trans (hbt.trans hts)⟩) ?_
    · intro q hq
      have h4 := hsa v
      unfold EssentiallySelfAdjoint at h4
      rw [h4]
      exact hq
    · intro τ hτ p hp
      have h4 := h2 τ ⟨ha.trans_lt hτ.1, hτ.2.trans_le (hbt.trans hts)⟩
        (fun h => hS τ hτ (Finset.mem_union_right _ h))
      rw [hv τ hτ] at h4
      exact h4 p hp)
  simpa using h3

lemma norm_const {m n : ℕ} {V W : M m n → ℝ}
    (hsa : ∀ u : ℝ, EssentiallySelfAdjoint (fun z => V z + u * W z))
    {u : ℝ → ℝ} {s : ℝ} {ψ : ℝ → L2M m n} (hu : PiecewiseConstant u)
    (hψ : IsQuantumSolution V W u s ψ) (h0 : ‖ψ 0‖ = 1) : ∀ t ∈ Icc 0 s, ‖ψ t‖ ≤ 1 := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.1
  intro t ht
  have h1 := flow_bound hsa (ContinuousLinearMap.id ℂ _) (fun x y => rfl) 0 R le_rfl (by
    intro v p hp
    have h2 : p ∈ adjointGraph (fun z => V z + v * W z) := by
      have h4 := hsa v
      unfold EssentiallySelfAdjoint at h4
      rw [← h4]
      exact subset_closure hp
    have h3 : ⟪p.2, p.1⟫_ℂ = ⟪p.1, p.2⟫_ℂ := h2 p hp
    have h5 : (starRingEnd ℂ) ⟪p.2, p.1⟫_ℂ = ⟪p.2, p.1⟫_ℂ := by rw [inner_conj_symm, h3]
    have h6 : (⟪p.2, p.1⟫_ℂ).im = 0 := conj_eq_iff_im.1 h5
    rw [ContinuousLinearMap.id_apply, h6]
    simp) hu hψ hR ht.1 ht.2
  have h2 : ∀ x : L2M m n, (⟪x, (ContinuousLinearMap.id ℂ (L2M m n)) x⟫_ℂ).re = ‖x‖ ^ 2 := by
    intro x
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2, h2, h0] at h1
  simp only [mul_zero, zero_mul] at h1
  have h3 := norm_le_zero_iff.1 h1
  nlinarith [norm_nonneg (ψ t)]

lemma comm_class {m n : ℕ} {χ : E m → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hre : ∀ x, (starRingEnd ℂ) (χ x) = χ x) {V W : M m n → ℝ} (hV : Continuous V)
    (hW : Continuous W) {x₀ : E m} {K : ℝ} (hK : 0 ≤ K)
    (hVK : ∀ x, χ x ≠ 0 → ∀ y : E n, |V (x, y) - V (x₀, y)| ≤ K)
    (hWK : ∀ x, χ x ≠ 0 → ∀ y : E n, W (x, y) = W (x₀, y)) (u : ℝ) :
    ∀ p ∈ opGraph (fun z => V z + u * W z),
      |(⟪p.2, ((ten (n := n) χ hχ.continuous hχc).comp
        (ContinuousLinearMap.adjoint (ten (n := n) χ hχ.continuous hχc))) p.1⟫_ℂ).im| ≤
      (∫ x, (‖(Δ χ) x‖ / 2 + (K + 1) * ‖χ x‖) ^ 2) * ‖p.1‖ ^ 2 := by
  rintro p ⟨f, hf, hc, h1, h2⟩
  have hUc : Continuous (fun z => V z + u * W z) := by fun_prop
  have h3 := comm_bound hχ hχc hre hV hW hK hVK hWK u hf hc
  have h4 := ten_adj hχ.continuous hχc hre hf.continuous hc h1
  have h5 := ten_adj hχ.continuous hχc hre (op_cont hUc hf) (op_cs hf hc) h2
  have h6 : ∫ z : M m n, ‖f z‖ ^ 2 = ‖p.1‖ ^ 2 := by
    rw [nsq]
    refine integral_congr_ae ?_
    filter_upwards [h1] with z hz
    rw [hz]
  rw [h6] at h3
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  have h7 : ∫ y, ⟪(ContinuousLinearMap.adjoint (ten (n := n) χ hχ.continuous hχc) p.2 :
        Lp ℂ 2 (volume : Measure (E n))) y,
      (ContinuousLinearMap.adjoint (ten (n := n) χ hχ.continuous hχc) p.1 :
        Lp ℂ 2 (volume : Measure (E n))) y⟫_ℂ =
      ∫ y : E n, (starRingEnd ℂ)
        (Jx (fun z => χ z.1 * schrodingerOp (fun z => V z + u * W z) f z) y) *
        Jx (fun z => χ z.1 * f z) y := by
    refine integral_congr_ae ?_
    filter_upwards [h4, h5] with y h4 h5
    rw [h4, h5, RCLike.inner_apply]
    ring
  rw [h7]
  exact h3

lemma exists_bump {k : ℕ} (x₀ : E k) {r : ℝ} (hr : 0 < r) : ∃ χ : E k → ℂ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ (∀ x, (starRingEnd ℂ) (χ x) = χ x) ∧ χ x₀ ≠ 0 ∧
    ∀ x, χ x ≠ 0 → ‖x - x₀‖ < r := by
  let f : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun x => (f x : ℂ), ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp), fun x => conj_ofReal _,
    ?_, ?_⟩
  · have : f x₀ = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [this]
  · intro x hx
    have h1 : f x ≠ 0 := by
      intro h; apply hx; simp [h]
    have h2 : x ∈ Function.support f := h1
    rw [f.support_eq] at h2
    exact mem_ball_iff_norm.1 h2

set_option maxHeartbeats 2000000 in
lemma Tq_pos {m n : ℕ} (hm : 0 < m) {V W : M m n → ℝ} (hVs : ContDiff ℝ ∞ V)
    (hWs : ContDiff ℝ ∞ W)
    (hsa : ∀ u : ℝ, EssentiallySelfAdjoint (fun z => V z + u * W z)) {Ω : Set (E m)}
    (hW : ∀ y : E n, ∀ x ∈ Ω, ∀ x' ∈ Ω, W (x, y) = W (x', y))
    {c : E m → ℝ}
    (hV : ∀ x ∈ Ω, ∀ y : E n, ‖fderiv ℝ (fun x' : E m => V (x', y)) x‖ ≤ c x)
    {x₀ : E m} {r K : ℝ} (hr : 0 < r) (hball : Metric.closedBall x₀ r ⊆ Ω) (hK : 0 ≤ K)
    (hcK : ∀ x ∈ Metric.closedBall x₀ r, c x ≤ K) : 0 < Tq V W := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨χ, hχ, hχc, hre, hχ0, hχs⟩ := exists_bump x₀ hr
  obtain ⟨v, hv⟩ := exists_norm_eq (E m) (show (0 : ℝ) ≤ 2 * r by positivity)
  obtain ⟨χ', hχ', hχc', -, hχ0', hχs'⟩ := exists_bump (x₀ + v) hr
  obtain ⟨g, hg, hgc, -, hg0, -⟩ := exists_bump (0 : E n) one_pos
  have hgL : MemLp g 2 (volume : Measure (E n)) := hg.continuous.memLp_of_hasCompactSupport hgc
  set η : Lp ℂ 2 (volume : Measure (E n)) := hgL.toLp g with hη
  have hηg : η =ᵐ[volume] g := hgL.coeFn_toLp
  have hx₀ : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr.le
  have hin : ∀ x, χ x ≠ 0 → x ∈ Metric.closedBall x₀ r := fun x hx =>
    mem_closedBall_iff_norm.2 (hχs x hx).le
  have hVK : ∀ x, χ x ≠ 0 → ∀ y : E n, |V (x, y) - V (x₀, y)| ≤ K * r := by
    intro x hx y
    have hd : Differentiable ℝ (fun x' : E m => V (x', y)) :=
      (hVs.comp (contDiff_prodMk_left y)).differentiable (by simp)
    have h1 := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x' : E m => V (x', y)) (C := K) (fun z _ => hd z)
      (fun z hz => (hV z (hball hz) y).trans (hcK z hz)) hx₀ (hin x hx)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hχs x hx).le hK)
  have hWK : ∀ x, χ x ≠ 0 → ∀ y : E n, W (x, y) = W (x₀, y) := fun x hx y =>
    hW y x (hball (hin x hx)) x₀ (hball hx₀)
  have hKr : 0 ≤ K * r := by positivity
  have hcomm := comm_class hχ hχc hre hVs.continuous hWs.continuous hKr hVK hWK
  set T := ten (n := n) χ hχ.continuous hχc with hT
  set T' := ten (n := n) χ' hχ'.continuous hχc' with hT'
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∫ x, (‖(Δ χ) x‖ / 2 + (K * r + 1) * ‖χ x‖) ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; exact integral_nonneg fun x => sq_nonneg _
  rw [← hCdef] at hcomm
  set A : L2M m n →L[ℂ] L2M m n := T.comp (ContinuousLinearMap.adjoint T) with hAdef
  have hAq : ∀ x, (⟪x, A x⟫_ℂ).re = ‖ContinuousLinearMap.adjoint T x‖ ^ 2 := by
    intro x
    rw [hAdef, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hAs : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
    intro x y
    rw [hAdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right]
  have hTη : T η ≠ 0 := ten_ne_zero hχ.continuous hχc hχ0 hg.continuous hg0 hηg
  have hTη' : T' η ≠ 0 := ten_ne_zero hχ'.continuous hχc' hχ0' hg.continuous hg0 hηg
  have horth : ContinuousLinearMap.adjoint T (T' η) = 0 := by
    refine ten_orth hχ.continuous hχc hχ'.continuous hχc' (fun x => ?_) η
    by_contra h
    rw [not_or] at h
    have h1 := hχs x h.1
    have h2 := hχs' x h.2
    have h3 : ‖v‖ ≤ ‖x - x₀‖ + ‖x - (x₀ + v)‖ := by
      have : v = (x - x₀) - (x - (x₀ + v)) := by abel
      calc ‖v‖ = ‖(x - x₀) - (x - (x₀ + v))‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    rw [hv] at h3
    linarith
  set ψ₀ : L2M m n := ((‖T η‖⁻¹ : ℝ) : ℂ) • T η with hψ₀
  set ψ₁ : L2M m n := ((‖T' η‖⁻¹ : ℝ) : ℂ) • T' η with hψ₁
  have hunit : ∀ x : L2M m n, x ≠ 0 → ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    intro x hx
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have h0s : ψ₀ ∈ states m n := mem_sphere_zero_iff_norm.2 (hunit _ hTη)
  have h1s : ψ₁ ∈ states m n := mem_sphere_zero_iff_norm.2 (hunit _ hTη')
  have hadj0 : ContinuousLinearMap.adjoint T ψ₀ ≠ 0 := by
    rw [hψ₀, map_smul]
    refine smul_ne_zero ?_ ?_
    · exact_mod_cast inv_ne_zero (norm_ne_zero_iff.2 hTη)
    · intro h
      have h1 : ⟪ContinuousLinearMap.adjoint T (T η), η⟫_ℂ = ⟪T η, T η⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
      rw [h, inner_zero_left] at h1
      exact hTη (inner_self_eq_zero.1 h1.symm)
  have hq1 : ContinuousLinearMap.adjoint T ψ₁ = 0 := by
    rw [hψ₁, map_smul, horth, smul_zero]
  set q₀ : ℝ := ‖ContinuousLinearMap.adjoint T ψ₀‖ ^ 2 with hq₀
  have hq₀pos : 0 < q₀ := by
    have := norm_pos_iff.2 hadj0
    positivity
  set δ : ℝ := q₀ / (4 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδC : 2 * C * δ ≤ q₀ / 2 := by
    have h1 : δ * (4 * (C + 1)) = q₀ := by rw [hδ]; field_simp
    nlinarith
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ0) (le_iSup₂_of_le ψ₀ h0s (le_sInf ?_))
  rintro _ ⟨τ, rfl, hcl⟩
  by_contra hτ
  rw [not_le, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at hτ
  have hsub : closure (quantumReach V W τ ψ₀) ⊆
      {φ : L2M m n | q₀ / 2 ≤ ‖ContinuousLinearMap.adjoint T φ‖ ^ 2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    rintro φ ⟨-, s, hs0, hsτ, u, hu, ψ, hψ, h0, rfl⟩
    have hn := norm_const hsa hu hψ (by rw [h0]; exact mem_sphere_zero_iff_norm.1 h0s)
    have h1 := flow_bound hsa A hAs C 1 hC0 hcomm hu hψ hn hs0 le_rfl
    rw [hAq, hAq, h0, ← hq₀, Real.norm_eq_abs] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : 2 * C * 1 ^ 2 * s ≤ 2 * C * δ := by
      have : s ≤ δ := hsτ.trans hτ.le
      nlinarith
    change q₀ / 2 ≤ _
    linarith
  rw [hcl] at hsub
  have h4 : q₀ / 2 ≤ ‖ContinuousLinearMap.adjoint T ψ₁‖ ^ 2 := hsub h1s
  rw [hq1, norm_zero] at h4
  norm_num at h4
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994_c2.main := by
  intro m n hm V W hVs hWs hsa Ω hΩ hne hW c L hc hV
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx₀)
  have hcK : ∀ x ∈ Metric.closedBall x₀ r, c x ≤ |c x₀| + L * r := by
    intro x hx
    have h1 := hc.dist_le_mul x (hball hx) x₀ hx₀
    have h2 : (L : ℝ) * dist x x₀ ≤ L * r :=
      mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hx) L.2
    rw [Real.dist_eq] at h1
    have h3 := le_abs_self (c x - c x₀)
    have h4 := le_abs_self (c x₀)
    linarith
  have hK : 0 ≤ |c x₀| + L * r := by positivity
  exact ⟨Tc_pos hm hΩ hW hV hr hball hK hcK, Tq_pos hm hVs hWs hsa hW hV hr hball hK hcK⟩
