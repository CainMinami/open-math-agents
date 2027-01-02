import OMAStatements.S_arxiv_2507_22381_c2
import Mathlib

/-!
Proof of arxiv-2507.22381-c2. Source of the argument: our own, started from the changes of variables between SWKB
integrals in Y. Nasuda, https://arxiv.org/abs/2507.22381 (Section 3).

Idea. Writing the Schroedinger equation for phi_0 P_k(eta) gives P_k''(eta) eta'^2 + P_k'(eta) (eta'' - 2 W eta') =
- E_k P_k(eta). Levels 1 and 2 force eta'' - 2 W eta' = tau(eta) and eta'^2 = sigma(eta) with deg tau at most 1 and
deg sigma at most 2 (Bochner), so W eta' = l (eta - y0), and comparing leading coefficients E_n = 2 n l - n^2 s2, where
s2 is the leading coefficient of sigma. The boundary conditions give a zero of W, l > 0, l > n s2, and that eta reaches
both roots of E_n sigma - l^2 (y - y0)^2. The SWKB integral becomes the integral of sqrt(E_n sigma - l^2 (y - y0)^2) /
sigma, which an angle substitution turns into an elementary trigonometric integral equal to n pi.
-/

open Real Set Filter Topology
open OMA.S_arxiv_2507_22381_c2 (VanishesAtEnds IsBoundState SWKBExact)

section integrals
open intervalIntegral

lemma den_pos {K l δ : ℝ} (hK : 0 < K) (hl : 0 < l) (h1 : -1 < δ) (h2 : δ < 1) (t : ℝ) :
    0 < K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2 := by
  by_cases hs : sin t = 0
  · have hc := sin_sq_add_cos_sq t
    have : δ - cos t ≠ 0 := by
      intro h
      have : cos t = δ := by linarith
      rw [hs, this] at hc
      nlinarith
    positivity
  · positivity

lemma intT {K l δ : ℝ} (hK : 0 < K) (hl : 0 < l) (h1 : -1 < δ) (h2 : δ < 1) :
    ∫ t in (0:ℝ)..π, (1 - δ * cos t) / (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2) = π / (l * K) := by
  have hd := den_pos hK hl h1 h2
  have key := integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := π)
    (f := fun t => arctan (l * (δ - cos t) / K * (sin t)⁻¹) / (l * K))
    (f' := fun t => (1 - δ * cos t) / (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2))
    (fa := (-(π/2)) / (l * K)) (fb := (π/2) / (l * K)) pi_pos ?_ ?_ ?_ ?_
  · rw [key]; field_simp; ring
  · intro t ht
    have hs : 0 < sin t := sin_pos_of_mem_Ioo ht
    have e1 : HasDerivAt (fun t => l * (δ - cos t) / K) (l * sin t / K) t := by
      have := (((hasDerivAt_cos t).const_sub δ).const_mul l).div_const K
      simpa using this
    have e2 := (hasDerivAt_sin t).inv hs.ne'
    have e3 := ((e1.mul e2).arctan).div_const (l * K)
    refine e3.congr_deriv ?_
    have hdt := hd t
    have hc := sin_sq_add_cos_sq t
    have h3 : 0 < 1 + (l * (δ - cos t) / K * (sin t)⁻¹)^2 := by positivity
    have h4 : 1 + (l * (δ - cos t) / K * (sin t)⁻¹)^2 =
        (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2) / (K^2 * sin t^2) := by
      field_simp
    change 1 / (1 + (l * (δ - cos t) / K * (sin t)⁻¹)^2) * (l * sin t / K * (sin t)⁻¹ +
      l * (δ - cos t) / K * (-cos t / sin t ^ 2)) / (l * K) = _
    rw [h4]
    have h5 : l * sin t / K * (sin t)⁻¹ + l * (δ - cos t) / K * (-cos t / sin t ^ 2) =
        l * (1 - δ * cos t) / (K * sin t^2) := by
      field_simp
      linear_combination hc
    rw [h5]
    field_simp
  · apply Continuous.intervalIntegrable
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (hd t).ne')
  · apply Tendsto.div_const
    refine (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
    refine Tendsto.neg_mul_atTop (C := l * (δ - 1) / K) ?_ ?_ ?_
    · apply div_neg_of_neg_of_pos _ hK
      nlinarith
    · have : Continuous (fun t : ℝ => l * (δ - cos t) / K) := by fun_prop
      have := this.tendsto 0
      simp only [cos_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · apply tendsto_inv_nhdsGT_zero.comp
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have := continuous_sin.tendsto 0
        rw [sin_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
        exact sin_pos_of_mem_Ioo ht
  · apply Tendsto.div_const
    refine (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
    refine Tendsto.pos_mul_atTop (C := l * (δ + 1) / K) ?_ ?_ ?_
    · apply div_pos _ hK
      nlinarith
    · have : Continuous (fun t : ℝ => l * (δ - cos t) / K) := by fun_prop
      have := this.tendsto π
      simp only [cos_pi, sub_neg_eq_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    · apply tendsto_inv_nhdsGT_zero.comp
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have := continuous_sin.tendsto π
        rw [sin_pi] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT pi_pos] with t ht
        exact sin_pos_of_mem_Ioo ht

lemma one_sub_pos {δ : ℝ} (h1 : -1 < δ) (h2 : δ < 1) (t : ℝ) : 0 < 1 - δ * cos t := by
  have a := neg_one_le_cos t
  have b := cos_le_one t
  rcases le_total 0 δ with h | h <;> nlinarith

lemma intZ {K l δ : ℝ} (hK : 0 < K) (hl : 0 < l) (h1 : -1 < δ) (h2 : δ < 1) :
    ∫ t in (0:ℝ)..π, (cos t - δ) / (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2) = 0 := by
  have hd := den_pos hK hl h1 h2
  have hp := one_sub_pos h1 h2
  have idn : ∀ t, K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2 =
      (1 - δ * cos t)^2 * (l^2 + (K^2 - l^2*(1-δ^2)) * (sin t / (1 - δ * cos t))^2) := by
    intro t
    have hc := sin_sq_add_cos_sq t
    have := (hp t).ne'
    field_simp
    linear_combination (l^2*(1-δ^2)) * hc
  have hq : ∀ t, 0 < l^2 + (K^2 - l^2*(1-δ^2)) * (sin t / (1 - δ * cos t))^2 := by
    intro t
    have a := hd t
    rw [idn t] at a
    exact (mul_pos_iff_of_pos_left (pow_pos (hp t) 2)).1 a
  have key := integral_comp_mul_deriv' (a := 0) (b := π)
    (f := fun t => sin t / (1 - δ * cos t)) (f' := fun t => (cos t - δ) / (1 - δ * cos t)^2)
    (g := fun s => 1 / (l^2 + (K^2 - l^2*(1-δ^2)) * s^2)) ?_ ?_ ?_
  · simp only [sin_zero, sin_pi, zero_div, integral_same] at key
    rw [← key]
    congr 1
    ext t
    simp only [Function.comp]
    have a := hq t
    have b := hp t
    rw [idn t, div_mul_div_comm, one_mul, mul_comm ((1 - δ * cos t)^2)]
  · intro t _
    have e1 : HasDerivAt (fun t => 1 - δ * cos t) (δ * sin t) t := by
      have := ((hasDerivAt_cos t).const_mul δ).const_sub 1
      simpa using this
    refine ((hasDerivAt_sin t).div e1 (hp t).ne').congr_deriv ?_
    congr 1
    linear_combination (-δ) * sin_sq_add_cos_sq t
  · apply Continuous.continuousOn
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (pow_pos (hp t) 2).ne')
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    rintro _ ⟨t, _, rfl⟩
    exact (hq t).ne'

lemma split3 {D x y z A B C : ℝ} (hD : D ≠ 0) (h : x = A*D+B*y+C*z) :
    x / D = A + B*(y/D) + C*(z/D) := by
  rw [h]; field_simp

lemma intJ {K l δ : ℝ} (hK : 0 < K) (hl : 0 < l) (h1 : -1 < δ) (h2 : δ < 1) :
    ∫ t in (0:ℝ)..π, sin t ^ 2 / (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2) = π / (K * (K + l)) := by
  have hd := den_pos hK hl h1 h2
  have iT : IntervalIntegrable (fun t => (1 - δ * cos t) /
      (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2)) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (hd t).ne')
  have iZ : IntervalIntegrable (fun t => (cos t - δ) /
      (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2)) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (hd t).ne')
  by_cases hKl : K = l
  · subst hKl
    by_cases h0 : δ = 0
    · subst h0
      have : ∀ t, sin t ^ 2 / (K^2 * sin t ^ 2 + K^2 * (0 - cos t)^2) = sin t ^ 2 / K^2 := by
        intro t
        congr 1
        linear_combination K^2 * sin_sq_add_cos_sq t
      simp only [this]
      rw [integral_div, integral_sin_sq]
      simp
      field_simp
      ring
    · have hδ : 0 < 1 - δ^2 := by nlinarith
      have hcc : ∀ t, sin t ^ 2 / (K^2 * sin t ^ 2 + K^2 * (δ - cos t)^2) =
          ((1+δ^2)/(4*δ^2)/K^2 + (1-δ^2)/(4*δ^2)/K^2) + 1/(2*δ)/K^2 * cos t +
          (-(1-δ^2)/(2*δ^2)) * ((1 - δ * cos t) / (K^2 * sin t ^ 2 + K^2 * (δ - cos t)^2)) := by
        intro t
        have hdt := (hd t).ne'
        have e : K^2 * sin t ^ 2 + K^2 * (δ - cos t)^2 = K^2 * (1 + δ^2 - 2*δ*cos t) := by
          linear_combination K^2 * sin_sq_add_cos_sq t
        rw [div_eq_iff hdt, add_mul _ _ (K^2 * sin t ^ 2 + K^2 * (δ - cos t)^2), mul_assoc (-(1-δ^2)/(2*δ^2)),
          div_mul_cancel₀ _ hdt, e]
        have : sin t ^ 2 = 1 - cos t ^2 := by linear_combination sin_sq_add_cos_sq t
        rw [this]
        field_simp
        ring
      simp only [hcc]
      rw [integral_add _ (iT.const_mul _), integral_const_mul, intT hK hl h1 h2,
        integral_add _ _, integral_const_mul, integral_cos, integral_const]
      · simp
        field_simp
        ring
      · exact intervalIntegrable_const
      · exact (by fun_prop : Continuous fun t => 1/(2*δ)/K^2 * cos t).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun t => ((1+δ^2)/(4*δ^2)/K^2 + (1-δ^2)/(4*δ^2)/K^2) + 1/(2*δ)/K^2 * cos t).intervalIntegrable _ _
  · have hne : l^2 - K^2 ≠ 0 := by
      intro h
      apply hKl
      nlinarith
    have hcc : ∀ t, sin t ^ 2 / (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2) =
        (-1/(l^2-K^2)) + (l^2/(l^2-K^2)) * ((1 - δ * cos t) /
          (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2)) +
        (-δ*l^2/(l^2-K^2)) * ((cos t - δ) / (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2)) := by
      intro t
      have hdt := (hd t).ne'
      apply split3 hdt
      field_simp
      linear_combination (l^2) * sin_sq_add_cos_sq t
    simp only [hcc]
    rw [integral_add ((intervalIntegrable_const).add (iT.const_mul _)) (iZ.const_mul _),
      integral_add intervalIntegrable_const (iT.const_mul _), integral_const_mul,
      integral_const_mul, intT hK hl h1 h2, intZ hK hl h1 h2, integral_const]
    have : K + l ≠ 0 := by positivity
    simp
    field_simp
    ring

lemma master {K l E α β y0 : ℝ} (hK : 0 < K) (hl : 0 < l) (hE : 0 < E) (ha : α < y0) (hb : y0 < β)
    (s : ℝ → ℝ) (hs : Continuous s)
    (h : ∀ y, E * s y = K^2 * ((y - α) * (β - y)) + l^2 * (y - y0)^2) :
    ∫ y in α..β, sqrt (K^2 * ((y - α) * (β - y))) / s y = E * π / (K + l) := by
  have hab : 0 < β - α := by linarith
  set δ := (α + β - 2 * y0) / (β - α) with hδ
  have hδm : δ * (β - α) = α + β - 2*y0 := by rw [hδ]; field_simp
  have h1 : -1 < δ := by rw [hδ, lt_div_iff₀ hab]; linarith
  have h2 : δ < 1 := by rw [hδ, div_lt_iff₀ hab]; linarith
  have hd := den_pos hK hl h1 h2
  let f : ℝ → ℝ := fun t => (α + β)/2 - (β - α)/2 * cos t
  have hsf : ∀ t, s (f t) = (β-α)^2/4 * (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2) / E := by
    intro t
    have e1 : f t - y0 = (β - α)/2 * (δ - cos t) := by
      simp only [f]; linear_combination (-1/2) * hδm
    have e2 : (f t - α) * (β - f t) = ((β - α)/2)^2 * sin t ^ 2 := by
      simp only [f]; linear_combination (-(β-α)^2/4) * sin_sq_add_cos_sq t
    have := h (f t)
    rw [e1, e2] at this
    field_simp
    linear_combination 4 * this
  have key := integral_comp_mul_deriv' (a := 0) (b := π) (f := f)
    (f' := fun t => (β - α)/2 * sin t)
    (g := fun y => sqrt (K^2 * ((y - α) * (β - y))) / s y) ?_ ?_ ?_
  · have f0 : f 0 = α := by simp only [f, cos_zero]; ring
    have f1 : f π = β := by simp only [f, cos_pi]; ring
    rw [f0, f1] at key
    rw [← key]
    have : ∫ t in (0:ℝ)..π, ((fun y => sqrt (K^2 * ((y - α) * (β - y))) / s y) ∘ f) t *
        ((β - α)/2 * sin t) = ∫ t in (0:ℝ)..π, (K * E) *
          (sin t ^ 2 / (K^2 * sin t ^ 2 + l^2 * (δ - cos t)^2)) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le pi_pos.le] at ht
      have hs0 : 0 ≤ sin t := sin_nonneg_of_mem_Icc ht
      have e2 : K^2 * ((f t - α) * (β - f t)) = (K * ((β - α)/2) * sin t) ^ 2 := by
        simp only [f]; linear_combination (-K^2*(β-α)^2/4) * sin_sq_add_cos_sq t
      have hdt := hd t
      simp only [Function.comp]
      rw [e2, sqrt_sq (by positivity), hsf t]
      field_simp
      ring
    rw [this, integral_const_mul, intJ hK hl h1 h2]
    have : K + l ≠ 0 := by positivity
    field_simp
  · intro t _
    have := ((hasDerivAt_cos t).const_mul ((β - α)/2)).const_sub ((α+β)/2)
    simpa [f] using this
  · fun_prop
  · apply ContinuousOn.div (by fun_prop) hs.continuousOn
    rintro _ ⟨t, _, rfl⟩
    rw [hsf t]
    have := hd t
    positivity

end integrals
lemma escape {I : Set ℝ} (hI : IsOpen I) {φ : ℝ → ℝ} (hv : VanishesAtEnds I φ) {x1 : ℝ} (h1 : x1 ∈ I)
    {c : ℝ} (hc : 0 < c) : ∃ x ∈ I, x1 ≤ x ∧ |φ x| < c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hKI, hK, hKc⟩ := hv c hc
  have hsub : ∀ x ∈ I, x1 ≤ x → x ∈ K := by
    intro x hx hx1
    by_contra hxK
    exact absurd (hKc x ⟨hx, hxK⟩) (not_lt.2 (hcon x hx hx1))
  have hc2 : IsCompact (K ∩ Ici x1) := hK.inter_right isClosed_Ici
  obtain ⟨b, hb, hbm⟩ := hc2.exists_isMaxOn ⟨x1, hsub x1 h1 le_rfl, le_refl x1⟩ continuousOn_id
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hI b (hKI hb.1)
  have hbe : b + e/2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos] <;> linarith)
  have hb1 : x1 ≤ b := hb.2
  have h3 : b + e/2 ∈ K ∩ Ici x1 := ⟨hsub _ hbe (by linarith), by simp only [mem_Ici]; linarith⟩
  have := hbm h3
  simp only [id, mem_ofPred_eq] at this
  linarith

lemma mono_aux {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ g' x) : g a ≤ g b :=
  (monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hg x (interior_subset hx)).deriv]; exact h0 x (interior_subset hx)))
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

structure Sys (I : Set ℝ) (W φ η d : ℝ → ℝ) (s2 s1 s0 l y0 x0 : ℝ) : Prop where
  op : IsOpen I
  oc : I.OrdConnected
  mem : x0 ∈ I
  e0 : η x0 = y0
  hη : ∀ x ∈ I, HasDerivAt η (d x) x
  dpos : ∀ x ∈ I, 0 < d x
  dsq : ∀ x ∈ I, d x ^ 2 = s2 * (η x)^2 + s1 * η x + s0
  hd : ∀ x ∈ I, HasDerivAt d (s2 * η x + s1/2) x
  hW : ∀ x ∈ I, W x * d x = l * (η x - y0)
  hφ : ∀ x ∈ I, HasDerivAt φ (-(W x) * φ x) x
  φpos : ∀ x ∈ I, 0 < φ x
  van : VanishesAtEnds I φ

lemma van_reflect {I : Set ℝ} {φ : ℝ → ℝ} (h : VanishesAtEnds I φ) :
    VanishesAtEnds {x | -x ∈ I} (fun x => φ (-x)) := by
  intro e he
  obtain ⟨K, h1, h2, h3⟩ := h e he
  refine ⟨Neg.neg ⁻¹' K, fun x hx => h1 hx, ?_, fun x hx => h3 (-x) ⟨hx.1, hx.2⟩⟩
  have : Neg.neg ⁻¹' K = Neg.neg '' K := by
    ext x; constructor
    · intro hx; exact ⟨-x, hx, neg_neg x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [this]
  exact h2.image continuous_neg

lemma Sys.reflect {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0) :
    Sys {x | -x ∈ I} (fun x => -W (-x)) (fun x => φ (-x)) (fun x => -η (-x)) (fun x => d (-x))
      s2 (-s1) s0 l (-y0) (-x0) where
  op := h.op.preimage continuous_neg
  oc := by
    constructor
    intro x hx y hy z hz
    exact h.oc.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  mem := by simpa using h.mem
  e0 := by simp [h.e0]
  hη := by
    intro x hx
    have := (HasDerivAt.scomp x (h.hη (-x) hx) (hasDerivAt_neg x)).neg
    refine this.congr_deriv ?_
    simp only [smul_eq_mul]; ring
  dpos := fun x hx => h.dpos _ hx
  dsq := by intro x hx; rw [h.dsq _ hx]; ring
  hd := by
    intro x hx
    have := (HasDerivAt.scomp x (h.hd (-x) hx) (hasDerivAt_neg x))
    refine this.congr_deriv ?_
    simp only [smul_eq_mul]; ring
  hW := by intro x hx; have := h.hW _ hx; linear_combination -this
  hφ := by
    intro x hx
    have := (HasDerivAt.scomp x (h.hφ (-x) hx) (hasDerivAt_neg x))
    refine this.congr_deriv ?_
    simp only [smul_eq_mul]; ring
  φpos := fun x hx => h.φpos _ hx
  van := van_reflect h.van

lemma Sys.sub {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : Icc a b ⊆ I := h.oc.out ha hb

lemma Sys.smono {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0) :
    StrictMonoOn η I := by
  apply strictMonoOn_of_deriv_pos h.oc.convex
  · intro x hx; exact (h.hη x hx).continuousAt.continuousWithinAt
  · intro x hx
    have := interior_subset hx
    rw [(h.hη x this).deriv]; exact h.dpos x this

lemma Sys.lpos {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0) : 0 < l := by
  by_contra hl
  push Not at hl
  obtain ⟨x, hx, hx0, hlt⟩ := escape h.op h.van h.mem (h.φpos _ h.mem)
  have hs := h.sub h.mem hx
  have := mono_aux hx0 (fun z hz => h.hφ z (hs hz)) (fun z hz => by
    have h1 := h.hW z (hs hz)
    have h2 := h.dpos z (hs hz)
    have h3 := h.φpos z (hs hz)
    have h4 : y0 ≤ η z := by
      rw [← h.e0]; exact h.smono.monotoneOn h.mem (hs hz) hz.1
    have h5 : W z ≤ 0 := by
      by_contra h6
      push Not at h6
      have := mul_pos h6 h2
      have : l * (η z - y0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl (by linarith)
      linarith
    exact mul_nonneg (by linarith) h3.le)
  rw [abs_of_pos (h.φpos x hx)] at hlt
  linarith

lemma Sys.range_right {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0) {Y : ℝ}
    (hY : y0 ≤ Y) (hs : ∀ y ∈ Icc y0 Y, 0 < s2 * y^2 + s1 * y + s0) :
    ∃ x ∈ I, x0 ≤ x ∧ η x = Y := by
  have hl := h.lpos
  by_contra hcon
  push Not at hcon
  have hlt : ∀ x ∈ I, x0 ≤ x → η x < Y := by
    intro x hx hx0
    by_contra hge
    push Not at hge
    have hsx := h.sub h.mem hx
    have := intermediate_value_Icc hx0 (fun z hz => (h.hη z (hsx hz)).continuousAt.continuousWithinAt)
    obtain ⟨z, hz, hzY⟩ := this (show Y ∈ Icc (η x0) (η x) from ⟨by rw [h.e0]; exact hY, hge⟩)
    exact hcon z (hsx hz) hz.1 hzY
  obtain ⟨ym, hym, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hY)
    (f := fun y => s2 * y^2 + s1 * y + s0) (by fun_prop)
  set m := s2 * ym^2 + s1 * ym + s0 with hm
  have hmpos : 0 < m := hs ym hym
  set C := l * (Y - y0) / m with hC
  have hC0 : 0 ≤ C := by rw [hC]; exact div_nonneg (mul_nonneg hl.le (by linarith)) hmpos.le
  have hCm : C * m = l * (Y - y0) := by rw [hC]; field_simp
  obtain ⟨x, hx, hx0, hxs⟩ := escape h.op h.van h.mem
    (c := φ x0 * exp (C * y0) * exp (-(C * Y))) (by have := h.φpos _ h.mem; positivity)
  have hsx := h.sub h.mem hx
  have hder : ∀ z ∈ Icc x0 x, HasDerivAt (fun z => φ z * exp (C * η z))
      (φ z * exp (C * η z) * (C * d z - W z)) z := by
    intro z hz
    have a1 := h.hφ z (hsx hz)
    have a2 := ((h.hη z (hsx hz)).const_mul C).exp
    exact (a1.mul a2).congr_deriv (by ring)
  have hmono := mono_aux hx0 hder (by
    intro z hz
    have b1 := h.φpos z (hsx hz)
    have b2 := h.dpos z (hsx hz)
    have b3 := h.hW z (hsx hz)
    have b4 : y0 ≤ η z := by
      rw [← h.e0]; exact h.smono.monotoneOn h.mem (hsx hz) hz.1
    have b5 := hlt z (hsx hz) hz.1
    have b6 : m ≤ d z ^ 2 := by
      rw [h.dsq z (hsx hz)]; exact hmin ⟨b4, b5.le⟩
    have b7 : 0 ≤ (C * d z - W z) * d z := by
      have : l * (η z - y0) ≤ l * (Y - y0) := mul_le_mul_of_nonneg_left (by linarith) hl.le
      have : C * m ≤ C * d z ^ 2 := mul_le_mul_of_nonneg_left b6 hC0
      nlinarith
    have b8 : 0 ≤ C * d z - W z := nonneg_of_mul_nonneg_left b7 b2
    positivity)
  rw [abs_of_pos (h.φpos x hx)] at hxs
  rw [h.e0] at hmono
  have c1 : exp (C * η x) ≤ exp (C * Y) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (hlt x hx hx0).le hC0)
  have c2 : exp (-(C * Y)) * exp (C * Y) = 1 := by rw [← exp_add]; simp
  have c3 : φ x * exp (C * Y) < φ x0 * exp (C * y0) := by
    calc φ x * exp (C * Y) < φ x0 * exp (C * y0) * exp (-(C * Y)) * exp (C * Y) :=
          mul_lt_mul_of_pos_right hxs (exp_pos _)
      _ = _ := by rw [mul_assoc, c2, mul_one]
  have c4 : φ x * exp (C * η x) ≤ φ x * exp (C * Y) := mul_le_mul_of_nonneg_left c1 (h.φpos x hx).le
  linarith

lemma Sys.range_left {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0) {Y : ℝ}
    (hY : Y ≤ y0) (hs : ∀ y ∈ Icc Y y0, 0 < s2 * y^2 + s1 * y + s0) :
    ∃ x ∈ I, x ≤ x0 ∧ η x = Y := by
  obtain ⟨x, hx, hx0, hxY⟩ := h.reflect.range_right (Y := -Y) (by linarith) (by
    intro y hy
    have := hs (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith)
  exact ⟨-x, hx, by linarith, by linarith⟩

lemma dominate (s2 s1 s0 : ℝ) (Q : Polynomial ℝ) (n : ℕ) (hQ : Q.degree = (n : WithBot ℕ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y1 : ℝ, ∀ y, Y1 ≤ y → |(s2 * y^2 + s1 * y + s0)^n| ≤ C * |Q.eval y ^ 2| := by
  have hQn : Q.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hQ
  have hdeg : ((Polynomial.C s2 * Polynomial.X^2 + Polynomial.C s1 * Polynomial.X +
      Polynomial.C s0)^n).degree ≤ (Q^2).degree := by
    rw [Polynomial.degree_pow, Polynomial.degree_pow, hQ]
    have : (Polynomial.C s2 * Polynomial.X^2 + Polynomial.C s1 * Polynomial.X +
      Polynomial.C s0).degree ≤ 2 := Polynomial.degree_quadratic_le
    calc _ ≤ n • (2 : WithBot ℕ) := nsmul_le_nsmul_right this n
      _ = 2 • (n : WithBot ℕ) := by
        simp only [nsmul_eq_mul]; norm_cast; rw [mul_comm]
  obtain ⟨C, hC, hb⟩ := (Polynomial.isBigO_atTop_of_degree_le _ _ hdeg).exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hb
  obtain ⟨Y1, hY1⟩ := hb
  refine ⟨C, hC, Y1, fun y hy => ?_⟩
  have := hY1 y hy
  simpa using this

lemma Sys.gap_right {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0)
    (Q : Polynomial ℝ) (n : ℕ) (hQ : Q.degree = (n : WithBot ℕ))
    (hv : VanishesAtEnds I (fun x => φ x * Q.eval (η x))) (hs2 : 0 < s2)
    (hm : 0 ≤ 2 * s2 * y0 + s1) (hle : l ≤ n * s2) : False := by
  obtain ⟨C, hC, Y1, hY1⟩ := dominate s2 s1 s0 Q n hQ
  have hS : 0 < s2 * y0^2 + s1 * y0 + s0 := by
    have := h.dsq x0 h.mem
    rw [h.e0] at this
    rw [← this]; exact pow_pos (h.dpos x0 h.mem) 2
  obtain ⟨x1, hx1, hx10, hx1Y⟩ := h.range_right (Y := max y0 Y1) (le_max_left _ _) (by
    intro y hy
    have h1 := hy.1
    have : s2 * y^2 + s1 * y + s0 = (s2 * y0^2 + s1 * y0 + s0) + (2*s2*y0+s1) * (y - y0) +
      s2 * (y - y0)^2 := by ring
    rw [this]
    have := mul_nonneg hm (sub_nonneg.2 h1)
    positivity)
  set c := φ x0 * d x0 ^ n with hc
  have hcpos : 0 < c := mul_pos (h.φpos _ h.mem) (pow_pos (h.dpos _ h.mem) n)
  have hcs : 0 < c / sqrt C := div_pos hcpos (sqrt_pos.2 hC)
  obtain ⟨x, hx, hxx, hxs⟩ := escape h.op hv hx1 hcs
  have hx0 : x0 ≤ x := hx10.trans hxx
  have hsx := h.sub h.mem hx
  have hder : ∀ z ∈ Icc x0 x, HasDerivAt (fun z => φ z * d z ^ n)
      (φ z * d z ^ n / d z * (n * (s2 * η z + s1/2) - W z * d z)) z := by
    intro z hz
    have a1 := h.hφ z (hsx hz)
    have a2 := (h.hd z (hsx hz)).pow n
    refine (a1.mul a2).congr_deriv ?_
    have a3 := (h.dpos z (hsx hz)).ne'
    rcases n with _ | k
    · simp; field_simp
    · simp only [Nat.add_sub_cancel, pow_succ, Pi.pow_apply]; field_simp; ring
  have hmono := mono_aux hx0 hder (by
    intro z hz
    have b1 := h.φpos z (hsx hz)
    have b2 := h.dpos z (hsx hz)
    have b4 : y0 ≤ η z := by
      rw [← h.e0]; exact h.smono.monotoneOn h.mem (hsx hz) hz.1
    have b5 : 0 ≤ n * (s2 * η z + s1/2) - W z * d z := by
      rw [h.hW z (hsx hz)]
      have e : n * (s2 * η z + s1/2) - l * (η z - y0) =
        (n * s2 - l) * (η z - y0) + n * (2*s2*y0+s1) / 2 := by ring
      rw [e]
      have := mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 b4)
      positivity
    positivity)
  have hy1 : Y1 ≤ η x := by
    have := h.smono.monotoneOn hx1 hx hxx
    rw [hx1Y] at this
    exact (le_max_right _ _).trans this
  have hdom := hY1 _ hy1
  rw [← h.dsq x hx, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hdom
  have e1 : c^2 ≤ (φ x * d x ^ n)^2 := pow_le_pow_left₀ hcpos.le hmono 2
  have e2 : (φ x * d x ^ n)^2 = φ x ^ 2 * (d x ^ 2)^n := by ring
  have e3 : φ x ^ 2 * (d x ^ 2)^n ≤ φ x ^ 2 * (C * Q.eval (η x) ^ 2) :=
    mul_le_mul_of_nonneg_left hdom (by positivity)
  have e4 : (φ x * Q.eval (η x))^2 < (c / sqrt C)^2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hxs (abs_nonneg _) two_ne_zero
  rw [div_pow, sq_sqrt hC.le, lt_div_iff₀ hC] at e4
  nlinarith

lemma Sys.gap {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0)
    (Q : Polynomial ℝ) (n : ℕ) (hQ : Q.degree = (n : WithBot ℕ))
    (hv : VanishesAtEnds I (fun x => φ x * Q.eval (η x))) : n * s2 < l := by
  have hl := h.lpos
  by_contra hle
  push Not at hle
  have hs2 : 0 < s2 := by
    by_contra h0
    push Not at h0
    have : (n:ℝ) * s2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h0
    linarith
  rcases le_total 0 (2 * s2 * y0 + s1) with hm | hm
  · exact h.gap_right Q n hQ hv hs2 hm hle
  · refine h.reflect.gap_right (Q.comp (-Polynomial.X)) n ?_ ?_ hs2 (by linarith) hle
    · have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
      have hne : Q.comp (-Polynomial.X) ≠ 0 := by
        intro h0
        apply hQ0
        have := congrArg (fun p => p.comp (-Polynomial.X)) h0
        simpa [Polynomial.comp_assoc] using this
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_comp, Polynomial.natDegree_neg,
        Polynomial.natDegree_X, mul_one, Polynomial.natDegree_eq_of_degree_eq_some hQ]
    · have := van_reflect hv
      simpa [Polynomial.eval_comp] using this

lemma roots_exist {K E S m : ℝ} (hK : 0 < K) (hE : 0 < E) (hS : 0 < S) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ K^2 * (B - A) = E * m ∧ K^2 * (A * B) = E * S := by
  have hD : 0 ≤ E^2*m^2 + 4*K^2*(E*S) := by positivity
  set R := sqrt (E^2*m^2 + 4*K^2*(E*S)) with hR
  have hR2 : R^2 = E^2*m^2 + 4*K^2*(E*S) := sq_sqrt hD
  have hRa : |E*m| < R := by
    rw [hR]; apply lt_sqrt_of_sq_lt; rw [sq_abs]
    have : 0 < 4*K^2*(E*S) := by positivity
    linarith [mul_pow E m 2]
  have h1 := abs_lt.1 hRa
  refine ⟨(R - E*m)/(2*K^2), (R + E*m)/(2*K^2), div_pos (by linarith) (by positivity),
    div_pos (by linarith) (by positivity), ?_, ?_⟩
  · field_simp; ring
  · field_simp; linear_combination hR2

lemma Sys.final {I W φ η d s2 s1 s0 l y0 x0} (h : Sys I W φ η d s2 s1 s0 l y0 x0)
    (n : ℕ) (hgap : n * s2 < l) : SWKBExact I W (2*n*l - n^2*s2) n := by
  have hl := h.lpos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x0, x0, le_rfl, ?_, by simp⟩
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, or_self]
    constructor
    · rintro ⟨hx, hW⟩
      have h0 : W x = 0 := by simpa using hW
      have := h.hW x hx
      rw [h0, zero_mul] at this
      have h2 : η x - y0 = 0 := (mul_eq_zero.1 this.symm).resolve_left hl.ne'
      exact h.smono.injOn hx h.mem (by rw [h.e0]; linarith)
    · rintro rfl
      refine ⟨h.mem, ?_⟩
      have := h.hW x h.mem
      rw [h.e0, sub_self, mul_zero] at this
      have h3 := (mul_eq_zero.1 this).resolve_right (h.dpos x h.mem).ne'
      simp [h3]
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  set K := l - n * s2 with hKdef
  have hK : 0 < K := by linarith
  set E := 2*n*l - n^2*s2 with hEdef
  have hEK : E = n * (K + l) := by rw [hEdef, hKdef]; ring
  have hE : 0 < E := by rw [hEK]; positivity
  have hS : 0 < s2 * y0^2 + s1 * y0 + s0 := by
    have := h.dsq x0 h.mem
    rw [h.e0] at this
    rw [← this]; exact pow_pos (h.dpos x0 h.mem) 2
  obtain ⟨A, B, hA, hB, hAB1, hAB2⟩ := roots_exist (m := 2*s2*y0+s1) hK hE hS
  set α := y0 - A with hα
  set β := y0 + B with hβ
  have hid : ∀ y, E * (s2 * y^2 + s1 * y + s0) = K^2 * ((y - α) * (β - y)) + l^2 * (y - y0)^2 := by
    intro y
    have e1 : E * s2 = l^2 - K^2 := by rw [hEdef, hKdef]; ring
    rw [hα, hβ]
    linear_combination (y - y0)^2 * e1 - (y - y0) * hAB1 - hAB2
  have hpos : ∀ y ∈ Icc α β, 0 < s2 * y^2 + s1 * y + s0 := by
    intro y hy
    by_cases hy0 : y = y0
    · rw [hy0]; exact hS
    · have h1 : 0 < E * (s2 * y^2 + s1 * y + s0) := by
        rw [hid y]
        have := mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hy.2)
        have h3 : y - y0 ≠ 0 := sub_ne_zero.2 hy0
        positivity
      exact (mul_pos_iff_of_pos_left hE).1 h1
  obtain ⟨b, hb, hb0, hbβ⟩ := h.range_right (Y := β) (by linarith)
    (fun y hy => hpos y ⟨by linarith [hy.1], hy.2⟩)
  obtain ⟨a, ha, ha0, haα⟩ := h.range_left (Y := α) (by linarith)
    (fun y hy => hpos y ⟨hy.1, by linarith [hy.2]⟩)
  have hab : a ≤ b := ha0.trans hb0
  have hsab := h.sub ha hb
  have hWE : ∀ x ∈ I, (E - W x ^ 2) * d x ^ 2 = K^2 * ((η x - α) * (β - η x)) := by
    intro x hx
    have e1 := h.hW x hx
    have e2 := h.dsq x hx
    have e3 := hid (η x)
    rw [← e2] at e3
    have e4 : W x ^ 2 * d x ^ 2 = l^2 * (η x - y0)^2 := by rw [← mul_pow, e1, mul_pow]
    linear_combination e3 - e4
  refine ⟨a, b, hab, ?_, ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hWx⟩
      have e := hWE x hx
      rw [hWx, sub_self, zero_mul] at e
      have e2 := (mul_eq_zero.1 e.symm).resolve_left (by positivity)
      rcases mul_eq_zero.1 e2 with h1 | h1
      · left; exact h.smono.injOn hx ha (by rw [haα]; linarith)
      · right; exact h.smono.injOn hx hb (by rw [hbβ]; linarith)
    · have : ∀ x ∈ I, (η x - α) * (β - η x) = 0 → W x ^ 2 = E := by
        intro x hx h0
        have e := hWE x hx
        rw [h0, mul_zero] at e
        have := (mul_eq_zero.1 e).resolve_right (pow_pos (h.dpos x hx) 2).ne'
        linarith
      rintro (rfl | rfl)
      · exact ⟨ha, this _ ha (by rw [haα]; simp)⟩
      · exact ⟨hb, this _ hb (by rw [hbβ]; simp)⟩
  · have hM := master hK hl hE (α := α) (β := β) (y0 := y0) (by linarith) (by linarith)
      (fun y => s2 * y^2 + s1 * y + s0) (by fun_prop) hid
    have key := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b) (f := η) (f' := d)
      (g := fun y => sqrt (K^2 * ((y - α) * (β - y))) / (s2 * y^2 + s1 * y + s0)) ?_ ?_ ?_
    · rw [haα, hbβ, hM] at key
      have e : E * π / (K + l) = n * π := by
        have : K + l ≠ 0 := by positivity
        rw [hEK]; field_simp
      rw [← e, ← key]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hxI := hsab hx
      have hdx := h.dpos x hxI
      simp only [Function.comp]
      rw [← hWE x hxI, ← h.dsq x hxI, sqrt_mul' _ (sq_nonneg _), sqrt_sq hdx.le]
      field_simp
    · intro x hx
      rw [uIcc_of_le hab] at hx
      exact h.hη x (hsab hx)
    · intro x hx
      rw [uIcc_of_le hab] at hx
      exact (h.hd x (hsab hx)).continuousAt.continuousWithinAt
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      rintro _ ⟨x, hx, rfl⟩
      rw [uIcc_of_le hab] at hx
      rw [← h.dsq x (hsab hx)]
      exact (pow_pos (h.dpos x (hsab hx)) 2).ne'

lemma zero_exists {I : Set ℝ} (hI : IsOpen I) {W φ : ℝ → ℝ}
    (hφ : ∀ x ∈ I, 0 < φ x ∧ HasDerivAt φ (-(W x) * φ x) x) (hv : VanishesAtEnds I φ)
    {x1 : ℝ} (h1 : x1 ∈ I) : ∃ x0 ∈ I, W x0 = 0 := by
  obtain ⟨K, hKI, hK, hKc⟩ := hv (φ x1) (hφ x1 h1).1
  have hx1K : x1 ∈ K := by
    by_contra h
    have := hKc x1 ⟨h1, h⟩
    rw [abs_of_pos (hφ x1 h1).1] at this
    exact lt_irrefl _ this
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn ⟨x1, hx1K⟩ (f := φ)
    (fun x hx => (hφ x (hKI hx)).2.continuousAt.continuousWithinAt)
  have h0 := hKI hx0
  refine ⟨x0, h0, ?_⟩
  have hloc : IsLocalMax φ x0 := by
    filter_upwards [hI.mem_nhds h0] with x hx
    by_cases hxK : x ∈ K
    · exact hmax hxK
    · have := hKc x ⟨hx, hxK⟩
      rw [abs_of_pos (hφ x hx).1] at this
      exact this.le.trans (hmax hx1K)
  have := hloc.hasDerivAt_eq_zero (hφ x0 h0).2
  have h3 := (mul_eq_zero.1 this).resolve_right (hφ x0 h0).1.ne'
  linarith

lemma ode_reduce {I : Set ℝ} (hI : IsOpen I) {W φ η d e w : ℝ → ℝ}
    (hφ : ∀ x ∈ I, 0 < φ x ∧ HasDerivAt φ (-(W x) * φ x) x)
    (hη : ∀ x ∈ I, HasDerivAt η (d x) x) (hd : ∀ x ∈ I, HasDerivAt d (e x) x)
    (hW : ∀ x ∈ I, HasDerivAt W (w x) x) (p : Polynomial ℝ) (E : ℝ) {x : ℝ} (hx : x ∈ I)
    (hode : -deriv (deriv (fun x => φ x * p.eval (η x))) x +
      (W x ^ 2 - deriv W x) * (φ x * p.eval (η x)) = E * (φ x * p.eval (η x))) :
    (Polynomial.derivative (Polynomial.derivative p)).eval (η x) * d x ^ 2 +
      (Polynomial.derivative p).eval (η x) * (e x - 2 * (W x * d x)) + E * p.eval (η x) = 0 := by
  have hp : ∀ q : Polynomial ℝ, ∀ x ∈ I, HasDerivAt (fun x => q.eval (η x))
      ((Polynomial.derivative q).eval (η x) * d x) x := by
    intro q x hx
    exact (q.hasDerivAt (η x)).comp x (hη x hx)
  have h1 : ∀ x ∈ I, HasDerivAt (fun x => φ x * p.eval (η x))
      (φ x * ((Polynomial.derivative p).eval (η x) * d x - W x * p.eval (η x))) x := by
    intro x hx
    exact ((hφ x hx).2.mul (hp p x hx)).congr_deriv (by ring)
  have h2 : deriv (fun x => φ x * p.eval (η x)) =ᶠ[𝓝 x]
      fun x => φ x * ((Polynomial.derivative p).eval (η x) * d x - W x * p.eval (η x)) := by
    filter_upwards [hI.mem_nhds hx] with y hy
    exact (h1 y hy).deriv
  have h3 := (hφ x hx).2.mul (((hp (Polynomial.derivative p) x hx).mul (hd x hx)).sub
    ((hW x hx).mul (hp p x hx)))
  have h4 := h2.deriv_eq.trans h3.deriv
  rw [h4, (hW x hx).deriv] at hode
  have hpos := (hφ x hx).1.ne'
  apply mul_left_cancel₀ hpos
  simp only [Pi.mul_apply, Pi.sub_apply] at hode
  linear_combination (-1) * hode

lemma energy (s2 s1 s0 t1 t0 E : ℝ) (p : Polynomial ℝ) (k : ℕ) (hp : p.degree = (k : WithBot ℕ))
    (h : (Polynomial.C s2 * Polynomial.X^2 + Polynomial.C s1 * Polynomial.X + Polynomial.C s0) *
      Polynomial.derivative (Polynomial.derivative p) +
      (Polynomial.C t1 * Polynomial.X + Polynomial.C t0) * Polynomial.derivative p +
      Polynomial.C E * p = 0) : E = -(k*(k-1)*s2) - k*t1 := by
  have hn : p.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hp
  have hlead : p.coeff k ≠ 0 := by
    rw [← hn]
    have : p ≠ 0 := by rintro rfl; simp at hp
    simpa using this
  have hz : ∀ j, k < j → p.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc := congrArg (fun q => q.coeff k) h
  simp only [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero, Polynomial.coeff_X_pow_mul'] at hc
  apply mul_right_cancel₀ hlead
  rcases k with _ | _ | j
  · simp [Polynomial.coeff_derivative, hz 1 (by omega), hz 2 (by omega)] at hc
    simp [hc]
  · simp [Polynomial.coeff_derivative, Polynomial.coeff_X_mul, hz 2 (by omega), hz 3 (by omega)] at hc
    push_cast
    linear_combination hc
  · simp [Polynomial.coeff_derivative, Polynomial.coeff_X_mul, hz (j+3) (by omega),
      hz (j+4) (by omega)] at hc
    push_cast
    linear_combination hc

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381_c2.main := by
  intro I W φ η N P E hI hconn hW hφ hη hη' hN hP hb
  obtain ⟨x1, hx1, -⟩ := (hb 0 (by omega)).2.1
  set d := deriv η with hddef
  have dη : ∀ x ∈ I, HasDerivAt η (d x) x := fun x hx =>
    ((hη.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hdC : ContDiffOn ℝ 1 d I := by
    have h2 : ContDiffOn ℝ (1 + 1) η I := by rw [one_add_one_eq_two]; exact hη
    have := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hI).1 h2
    exact this.2.2
  have dd : ∀ x ∈ I, HasDerivAt d (deriv d x) x := fun x hx =>
    ((hdC.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have dW : ∀ x ∈ I, HasDerivAt W (deriv W x) x := fun x hx =>
    ((hW.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have red : ∀ k ≤ N, ∀ x ∈ I, _ := fun k hk x hx =>
    ode_reduce hI hφ dη dd dW (P k) (E k) hx ((hb k hk).2.2.1 x hx)
  -- level one
  have hP1 := Polynomial.eq_X_add_C_of_degree_le_one (p := P 1) (by rw [hP 1 (by omega)]; norm_num)
  have ha1 : (P 1).coeff 1 ≠ 0 := by
    have h1 := hP 1 (by omega)
    have h2 : (P 1).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h1
    have h3 : P 1 ≠ 0 := by intro h; rw [h] at h1; simp at h1
    have := Polynomial.leadingCoeff_ne_zero.2 h3
    rwa [Polynomial.leadingCoeff, h2] at this
  have hP2 := Polynomial.eq_quadratic_of_degree_le_two (p := P 2) (by rw [hP 2 (by omega)]; norm_num)
  have ha2 : (P 2).coeff 2 ≠ 0 := by
    have h1 := hP 2 (by omega)
    have h2 : (P 2).natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some h1
    have h3 : P 2 ≠ 0 := by intro h; rw [h] at h1; simp at h1
    have := Polynomial.leadingCoeff_ne_zero.2 h3
    rwa [Polynomial.leadingCoeff, h2] at this
  obtain ⟨a, b, ha, hPab⟩ : ∃ a b, a ≠ 0 ∧ P 1 = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    ⟨_, _, ha1, hP1⟩
  obtain ⟨c2, c1, c0, hc2, hPc⟩ : ∃ c2 c1 c0, c2 ≠ 0 ∧ P 2 = Polynomial.C c2 * Polynomial.X^2 +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := ⟨_, _, _, ha2, hP2⟩
  obtain ⟨t1, t0, ht⟩ : ∃ t1 t0 : ℝ, ∀ x ∈ I, deriv d x - 2 * (W x * d x) = t1 * η x + t0 := by
    refine ⟨-E 1, -E 1 * b / a, fun x hx => ?_⟩
    have := red 1 (by omega) x hx
    rw [hPab] at this
    simp at this
    field_simp
    linear_combination this
  obtain ⟨s2, s1, s0, hs⟩ : ∃ s2 s1 s0 : ℝ, ∀ x ∈ I, d x ^ 2 = s2 * (η x)^2 + s1 * η x + s0 := by
    refine ⟨-(E 2 * c2 + 2*c2*t1)/(2*c2), -(E 2*c1 + 2*c2*t0 + c1*t1)/(2*c2),
      -(E 2*c0+c1*t0)/(2*c2), fun x hx => ?_⟩
    have := red 2 (by omega) x hx
    rw [hPc, ht x hx] at this
    simp at this
    field_simp
    linear_combination this
  have hdd : ∀ x ∈ I, HasDerivAt d (s2 * η x + s1/2) x := by
    intro x hx
    have h1 := (dd x hx).pow 2
    have h2 : HasDerivAt (fun x => s2 * (η x)^2 + s1 * η x + s0)
        (s2 * (2 * η x * d x) + s1 * d x) x := by
      have := ((((dη x hx).pow 2).const_mul s2).add ((dη x hx).const_mul s1)).add_const s0
      refine this.congr_deriv ?_
      simp
    have h3 : (d ^ 2) =ᶠ[𝓝 x] (fun x => s2 * (η x)^2 + s1 * η x + s0) := by
      filter_upwards [hI.mem_nhds hx] with y hy
      exact hs y hy
    have h4 := (h2.congr_of_eventuallyEq h3).unique h1
    have h5 : deriv d x = s2 * η x + s1/2 := by
      apply mul_left_cancel₀ (hη' x hx)
      simp at h4
      linear_combination (-1/2) * h4
    rw [← h5]; exact dd x hx
  have hsign : (∀ x ∈ I, 0 < d x) ∨ (∀ x ∈ I, d x < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩ := hcon
    obtain ⟨z, hz, hz0⟩ := hconn.isPreconnected.intermediate_value hu hv hdC.continuousOn
      (show (0:ℝ) ∈ Icc (d u) (d v) from ⟨hu0, hv0⟩)
    exact hη' z hz hz0
  have hinj : InjOn η I := by
    have hc : ContinuousOn η I := fun x hx => (dη x hx).continuousAt.continuousWithinAt
    rcases hsign with h | h
    · exact (strictMonoOn_of_deriv_pos hconn.convex hc
        (fun x hx => h x (interior_subset hx))).injOn
    · exact (strictAntiOn_of_deriv_neg hconn.convex hc
        (fun x hx => h x (interior_subset hx))).injOn
  have hinf : (η '' I).Infinite := (infinite_of_mem_nhds x1 (hI.mem_nhds hx1)).image hinj
  have hpoly : ∀ k ≤ N, (Polynomial.C s2 * Polynomial.X^2 + Polynomial.C s1 * Polynomial.X +
      Polynomial.C s0) * Polynomial.derivative (Polynomial.derivative (P k)) +
      (Polynomial.C t1 * Polynomial.X + Polynomial.C t0) * Polynomial.derivative (P k) +
      Polynomial.C (E k) * P k = 0 := by
    intro k hk
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hinf.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have := red k hk x hx
    rw [ht x hx, hs x hx] at this
    simp only [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination this
  refine ⟨⟨_, _, Polynomial.natDegree_quadratic_le, Polynomial.natDegree_linear_le, hpoly⟩, ?_⟩
  intro n hn
  have hEn := energy s2 s1 s0 t1 t0 (E n) (P n) n (hP n hn) (hpoly n hn)
  have hv0 : VanishesAtEnds I φ := by
    have h0 := hP 0 (by omega)
    have h1 : P 0 = Polynomial.C ((P 0).coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (by rw [h0]; norm_num)
    have h2 : (P 0).coeff 0 ≠ 0 := by
      intro h; rw [h] at h1; rw [h1] at h0; simp at h0
    intro ε hε
    obtain ⟨K, k1, k2, k3⟩ := (hb 0 (by omega)).2.2.2 (ε * |(P 0).coeff 0|) (by positivity)
    refine ⟨K, k1, k2, fun x hx => ?_⟩
    have := k3 x hx
    simp only at this
    rw [h1, Polynomial.eval_C, abs_mul] at this
    simp only [Polynomial.coeff_C_zero] at this
    exact lt_of_mul_lt_mul_right this (abs_nonneg _)
  obtain ⟨x0, hx0, hW0⟩ := zero_exists hI hφ hv0 hx1
  have hWd : ∀ x ∈ I, W x * d x = (s2 - t1)/2 * (η x - η x0) := by
    have h : ∀ x ∈ I, W x * d x = (s2 - t1)/2 * η x + (s1/2 - t0)/2 := by
      intro x hx
      have h1 := ht x hx
      rw [(hdd x hx).deriv] at h1
      linear_combination (-1/2) * h1
    intro x hx
    have h1 := h x hx
    have h2 := h x0 hx0
    rw [hW0] at h2
    linear_combination h1 - h2
  have hE2 : E n = 2*n*((s2 - t1)/2) - n^2*s2 := by rw [hEn]; ring
  rw [hE2]
  rcases hsign with hpos | hneg
  · have hS : Sys I W φ η d s2 s1 s0 ((s2 - t1)/2) (η x0) x0 :=
      ⟨hI, hconn, hx0, rfl, dη, hpos, hs, hdd, hWd, fun x hx => (hφ x hx).2,
        fun x hx => (hφ x hx).1, hv0⟩
    exact hS.final n (hS.gap (P n) n (hP n hn) (hb n hn).2.2.2)
  · have hS : Sys I W φ (fun x => -η x) (fun x => -d x) s2 (-s1) s0 ((s2 - t1)/2) (-η x0) x0 :=
      ⟨hI, hconn, hx0, rfl, fun x hx => (dη x hx).neg, fun x hx => by linarith [hneg x hx],
        fun x hx => by rw [neg_sq, hs x hx]; ring,
        fun x hx => ((hdd x hx).neg).congr_deriv (by ring),
        fun x hx => by linear_combination (-1) * hWd x hx, fun x hx => (hφ x hx).2,
        fun x hx => (hφ x hx).1, hv0⟩
    refine hS.final n (hS.gap ((P n).comp (-Polynomial.X)) n ?_ ?_)
    · have hQ := hP n hn
      have hQ0 : P n ≠ 0 := by intro h; rw [h] at hQ; simp at hQ
      have hne : (P n).comp (-Polynomial.X) ≠ 0 := by
        intro h0
        apply hQ0
        have := congrArg (fun p => p.comp (-Polynomial.X)) h0
        simpa [Polynomial.comp_assoc] using this
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_comp, Polynomial.natDegree_neg,
        Polynomial.natDegree_X, mul_one, Polynomial.natDegree_eq_of_degree_eq_some hQ]
    · simpa [Polynomial.eval_comp] using (hb n hn).2.2.2
