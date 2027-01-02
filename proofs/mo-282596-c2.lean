import OMAStatements.S_mo_282596_c2

-- Problem: Characterisation of bell-shaped functions
-- Upstream: open-math-agents statements/mo-282596-c2.lean (declaration OMA.S_mo_282596_c2.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: at a stationary point c with g c nonzero, g c * g'' c is half the second derivative of g ^ 2,
-- so the sign test says that abs g has a strict local maximum (or minimum) there. Two such points in one
-- component force an extremum of the other kind between them. Zeros are counted by Rolle's theorem
-- on the line with both ends added, as in the question https://mathoverflow.net/questions/282596.

open Filter Set
open scoped Topology ContDiff

namespace BS

lemma near {h : ℝ → ℝ} {c : ℝ} (hd : DifferentiableAt ℝ h c) (h0 : h c = 0) (hneg : deriv h c < 0) :
    ∀ᶠ x in 𝓝[≠] c, h x * (x - c) < 0 := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  filter_upwards [h1.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with x hx hxc
  have hxc' : x - c ≠ 0 := sub_ne_zero.2 hxc
  have h2 : h x * (x - c) = slope h c x * (x - c) ^ 2 := by
    rw [slope_def_field, h0]; field_simp; ring
  rw [h2]
  exact mul_neg_of_neg_of_pos hx (by positivity)

lemma strict_max {u : ℝ → ℝ} {c : ℝ} (hu : Differentiable ℝ u) (hd : DifferentiableAt ℝ (deriv u) c)
    (h0 : deriv u c = 0) (hneg : deriv (deriv u) c < 0) :
    ∃ δ > 0, ∀ x, x ≠ c → |x - c| < δ → u x < u c := by
  have h1 := near hd h0 hneg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, h⟩ := h1
  refine ⟨δ, hδ, fun x hxc hx => ?_⟩
  rw [abs_lt] at hx
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_slope u hlt hu.continuous.continuousOn hu.differentiableOn
    have h3 := h (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]) hy.2.ne
    have h4 : 0 < deriv u y := by nlinarith [hy.2]
    rw [hy', div_pos_iff_of_pos_right (by linarith)] at h4
    linarith
  · obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_slope u hgt hu.continuous.continuousOn hu.differentiableOn
    have h3 := h (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]) hy.1.ne'
    have h4 : deriv u y < 0 := by nlinarith [hy.1]
    have h5 : (0:ℝ) < x - c := by linarith
    have h6 : u x - u c = deriv u y * (x - c) := by rw [hy']; field_simp
    have h7 := mul_neg_of_neg_of_pos h4 h5
    linarith

lemma cd_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.1 hg).2

lemma cd_diff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Differentiable ℝ g :=
  (contDiff_infty_iff_deriv.1 hg).1

lemma d1 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    deriv (fun x => g x ^ 2) = fun x => 2 * g x * deriv g x := by
  funext x
  have h1 := (((cd_diff hg) x).hasDerivAt.fun_pow 2).deriv
  simpa using h1

lemma d2 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (h0 : deriv g c = 0) :
    deriv (deriv (fun x => g x ^ 2)) c = 2 * (g c * deriv (deriv g) c) := by
  rw [d1 hg]
  have h1 := (((cd_diff hg) c).hasDerivAt.const_mul 2).mul ((cd_diff (cd_deriv hg)) c).hasDerivAt
  have h2 := h1.deriv
  rw [h0] at h2
  have h3 : ((fun x => 2 * g x) * deriv g) = fun x => 2 * g x * deriv g x := rfl
  rw [h3] at h2
  rw [h2]; ring

lemma tmax {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (h0 : deriv g c = 0)
    (hn : g c * deriv (deriv g) c < 0) :
    ∃ δ > 0, ∀ x, x ≠ c → |x - c| < δ → g x ^ 2 < g c ^ 2 := by
  have hu : ContDiff ℝ ∞ (fun x => g x ^ 2) := hg.pow 2
  exact strict_max (cd_diff hu) ((cd_diff (cd_deriv hu)) c) (by rw [d1 hg]; simp [h0])
    (by rw [d2 hg c h0]; linarith)

lemma tmin {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (h0 : deriv g c = 0)
    (hn : 0 < g c * deriv (deriv g) c) :
    ∃ δ > 0, ∀ x, x ≠ c → |x - c| < δ → g c ^ 2 < g x ^ 2 := by
  have hu : ContDiff ℝ ∞ (fun x => g x ^ 2) := hg.pow 2
  have e1 : deriv (fun x => -(g x ^ 2)) = fun x => -(deriv (fun x => g x ^ 2) x) := by
    funext x; exact deriv.fun_neg
  have e2 : deriv (deriv (fun x => -(g x ^ 2))) c = -(deriv (deriv (fun x => g x ^ 2)) c) := by
    rw [e1]; exact deriv.fun_neg
  obtain ⟨δ, hδ, h⟩ := strict_max (u := fun x => -(g x ^ 2)) (c := c) (cd_diff hu.neg)
    ((cd_diff (cd_deriv hu.neg)) c) (by
      rw [e1]; show -(deriv (fun x => g x ^ 2) c) = 0
      rw [d1 hg]; show -(2 * g c * deriv g c) = 0
      rw [h0]; ring)
    (by rw [e2, d2 hg c h0]; linarith)
  refine ⟨δ, hδ, fun x hx hx' => ?_⟩
  have h3 : -(g x ^ 2) < -(g c ^ 2) := h x hx hx'
  linarith

lemma peak {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b p : ℝ} (hp : p ∈ Icc a b)
    (h1 : g a ^ 2 < g p ^ 2) (h2 : g b ^ 2 < g p ^ 2) :
    ∃ c ∈ Ioo a b, deriv g c = 0 ∧ g c * deriv (deriv g) c ≤ 0 ∧ g c ≠ 0 := by
  have hu : ContDiff ℝ ∞ (fun x => g x ^ 2) := hg.pow 2
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p, hp⟩ hu.continuous.continuousOn
  have hpc : g p ^ 2 ≤ g c ^ 2 := hmax hp
  have hca : a ≠ c := by rintro rfl; linarith
  have hcb : c ≠ b := by rintro rfl; linarith
  have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 hca, lt_of_le_of_ne hc.2 hcb⟩
  have hloc : IsLocalMax (fun x => g x ^ 2) c := hmax.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)
  have hgc : g c ≠ 0 := by
    intro h; rw [h] at hpc; nlinarith [sq_nonneg (g a)]
  have hd := hloc.deriv_eq_zero
  rw [d1 hg] at hd
  have hd' : deriv g c = 0 := by simpa [hgc] using hd
  refine ⟨c, hc', hd', ?_, hgc⟩
  by_contra hpos
  obtain ⟨δ, hδ, h⟩ := tmin hg hd' (not_le.1 hpos)
  have := Metric.eventually_nhds_iff.1 hloc
  obtain ⟨ε, hε, h'⟩ := this
  have hm : 0 < min δ ε / 2 := by positivity
  have hm1 : min δ ε / 2 < δ := by linarith [min_le_left δ ε]
  have hm2 : min δ ε / 2 < ε := by linarith [min_le_right δ ε]
  have q1 := h (c + min δ ε / 2) (by linarith) (by rw [add_sub_cancel_left, abs_of_pos hm]; exact hm1)
  have q2 := h' (y := c + min δ ε / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]; exact hm2)
  linarith

lemma valley {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b)
    (hne : ∀ x ∈ Icc a b, g x ≠ 0)
    (h1 : g p ^ 2 < g a ^ 2) (h2 : g q ^ 2 < g b ^ 2) :
    ∃ c ∈ Ioo a b, deriv g c = 0 ∧ 0 ≤ g c * deriv (deriv g) c := by
  have hu : ContDiff ℝ ∞ (fun x => g x ^ 2) := hg.pow 2
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨p, hp⟩ hu.continuous.continuousOn
  have hpc : g c ^ 2 ≤ g p ^ 2 := hmin hp
  have hqc : g c ^ 2 ≤ g q ^ 2 := hmin hq
  have hca : a ≠ c := by rintro rfl; linarith
  have hcb : c ≠ b := by rintro rfl; linarith
  have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 hca, lt_of_le_of_ne hc.2 hcb⟩
  have hloc : IsLocalMin (fun x => g x ^ 2) c := hmin.isLocalMin (Icc_mem_nhds hc'.1 hc'.2)
  have hgc : g c ≠ 0 := hne c hc
  have hd := hloc.deriv_eq_zero
  rw [d1 hg] at hd
  have hd' : deriv g c = 0 := by simpa [hgc] using hd
  refine ⟨c, hc', hd', ?_⟩
  by_contra hpos
  obtain ⟨δ, hδ, h⟩ := tmax hg hd' (not_le.1 hpos)
  obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 hloc
  have hm : 0 < min δ ε / 2 := by positivity
  have hm1 : min δ ε / 2 < δ := by linarith [min_le_left δ ε]
  have hm2 : min δ ε / 2 < ε := by linarith [min_le_right δ ε]
  have q1 := h (c + min δ ε / 2) (by linarith) (by rw [add_sub_cancel_left, abs_of_pos hm]; exact hm1)
  have q2 := h' (y := c + min δ ε / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]; exact hm2)
  linarith

/-- a point close to `c` on the right, inside `(c,b)`. -/
lemma right_pt {c b δ : ℝ} (h : c < b) (hδ : 0 < δ) : ∃ x ∈ Ioo c b, x ≠ c ∧ |x - c| < δ := by
  have hm : 0 < min δ (b - c) / 2 := by have := sub_pos.2 h; positivity
  have hm1 : min δ (b - c) / 2 < δ := by linarith [min_le_left δ (b - c)]
  have hm2 : min δ (b - c) / 2 < b - c := by linarith [min_le_right δ (b - c)]
  refine ⟨c + min δ (b - c) / 2, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  rw [add_sub_cancel_left, abs_of_pos hm]; exact hm1

lemma left_pt {c a δ : ℝ} (h : a < c) (hδ : 0 < δ) : ∃ x ∈ Ioo a c, x ≠ c ∧ |x - c| < δ := by
  have hm : 0 < min δ (c - a) / 2 := by have := sub_pos.2 h; positivity
  have hm1 : min δ (c - a) / 2 < δ := by linarith [min_le_left δ (c - a)]
  have hm2 : min δ (c - a) / 2 < c - a := by linarith [min_le_right δ (c - a)]
  refine ⟨c - min δ (c - a) / 2, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hm]; exact hm1

/-- two critical points in one component: both tests negative is impossible -/
lemma uniq_neg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (H : ∀ x, g x ≠ 0 → deriv g x = 0 → g x * deriv (deriv g) x < 0) {a b : ℝ} (hab : a < b)
    (hne : ∀ x ∈ Icc a b, g x ≠ 0) (ha : deriv g a = 0) : deriv g b ≠ 0 := by
  intro hb
  obtain ⟨δ, hδ, h⟩ := tmax hg ha (H a (hne a ⟨le_rfl, hab.le⟩) ha)
  obtain ⟨ε, hε, h'⟩ := tmax hg hb (H b (hne b ⟨hab.le, le_rfl⟩) hb)
  obtain ⟨p, hp, hp1, hp2⟩ := right_pt hab hδ
  obtain ⟨q, hq, hq1, hq2⟩ := left_pt hab hε
  obtain ⟨c, hc, hc1, hc2⟩ := valley hg (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq) hne
    (h p hp1 hp2) (h' q hq1 hq2)
  have := H c (hne c (Ioo_subset_Icc_self hc)) hc1
  linarith

lemma peak2 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b)
    (h1 : g a ^ 2 < g p ^ 2) (h2 : g b ^ 2 < g q ^ 2) :
    ∃ c ∈ Ioo a b, deriv g c = 0 ∧ g c * deriv (deriv g) c ≤ 0 ∧ g c ≠ 0 := by
  rcases le_total (g p ^ 2) (g q ^ 2) with h | h
  · exact peak hg hq (by linarith) h2
  · exact peak hg hp h1 (by linarith)

lemma uniq_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (H : ∀ x, g x ≠ 0 → deriv g x = 0 → 0 < g x * deriv (deriv g) x) {a b : ℝ} (hab : a < b)
    (hne : ∀ x ∈ Icc a b, g x ≠ 0) (ha : deriv g a = 0) : deriv g b ≠ 0 := by
  intro hb
  obtain ⟨δ, hδ, h⟩ := tmin hg ha (H a (hne a ⟨le_rfl, hab.le⟩) ha)
  obtain ⟨ε, hε, h'⟩ := tmin hg hb (H b (hne b ⟨hab.le, le_rfl⟩) hb)
  obtain ⟨p, hp, hp1, hp2⟩ := right_pt hab hδ
  obtain ⟨q, hq, hq1, hq2⟩ := left_pt hab hε
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := peak2 hg (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq)
    (h p hp1 hp2) (h' q hq1 hq2)
  have := H c hc3 hc1
  linarith

lemma ex_left {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {z c : ℝ} (hz : z < c) (h1 : g z ^ 2 < g c ^ 2)
    (h0 : deriv g c = 0) (hpos : 0 < g c * deriv (deriv g) c) : ∃ d ∈ Ioo z c, deriv g d = 0 := by
  obtain ⟨δ, hδ, h⟩ := tmin hg h0 hpos
  obtain ⟨q, hq, hq1, hq2⟩ := left_pt hz hδ
  have := h q hq1 hq2
  obtain ⟨d, hd, hd1, -⟩ := peak hg (Ioo_subset_Icc_self hq) (by linarith) this
  exact ⟨d, hd, hd1⟩

lemma ex_right {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {z c : ℝ} (hz : c < z) (h1 : g z ^ 2 < g c ^ 2)
    (h0 : deriv g c = 0) (hpos : 0 < g c * deriv (deriv g) c) : ∃ d ∈ Ioo c z, deriv g d = 0 := by
  obtain ⟨δ, hδ, h⟩ := tmin hg h0 hpos
  obtain ⟨q, hq, hq1, hq2⟩ := right_pt hz hδ
  have := h q hq1 hq2
  obtain ⟨d, hd, hd1, -⟩ := peak hg (Ioo_subset_Icc_self hq) this (by linarith)
  exact ⟨d, hd, hd1⟩

lemma last_zero {g : ℝ → ℝ} (hg : Continuous g) {z c : ℝ} (hz : z < c) (h0 : g z = 0) (hc : g c ≠ 0) :
    ∃ y ∈ Ico z c, g y = 0 ∧ ∀ x ∈ Ioc y c, g x ≠ 0 := by
  have hK : IsCompact (Icc z c ∩ g ⁻¹' {0}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hK.exists_isGreatest ⟨z, ⟨le_rfl, hz.le⟩, h0⟩
  have hy2' : g y = 0 := hy2
  have hyc : y ≠ c := by rintro rfl; exact hc hy2'
  refine ⟨y, ⟨hy1.1, lt_of_le_of_ne hy1.2 hyc⟩, hy2', fun x hx hx0 => ?_⟩
  exact absurd (hy3 ⟨⟨hy1.1.trans hx.1.le, hx.2⟩, hx0⟩) (not_le.2 hx.1)

lemma first_zero {g : ℝ → ℝ} (hg : Continuous g) {z c : ℝ} (hz : c < z) (h0 : g z = 0) (hc : g c ≠ 0) :
    ∃ y ∈ Ioc c z, g y = 0 ∧ ∀ x ∈ Ico c y, g x ≠ 0 := by
  have hK : IsCompact (Icc c z ∩ g ⁻¹' {0}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hK.exists_isLeast ⟨z, ⟨hz.le, le_rfl⟩, h0⟩
  have hy2' : g y = 0 := hy2
  have hyc : c ≠ y := by rintro rfl; exact hc hy2'
  refine ⟨y, ⟨lt_of_le_of_ne hy1.1 hyc, hy1.2⟩, hy2', fun x hx hx0 => ?_⟩
  exact absurd (hy3 ⟨⟨hx.1, hx.2.le.trans hy1.2⟩, hx0⟩) (not_le.2 hx.2)

/-- uniqueness on components and a zero force the negative sign -/
lemma neg_of_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (U : ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, g x ≠ 0) → deriv g a = 0 → deriv g b ≠ 0)
    {z c : ℝ} (hz : g z = 0) (hc : g c ≠ 0) (h0 : deriv g c = 0) :
    ¬ 0 < g c * deriv (deriv g) c := by
  intro hpos
  have hzc : z ≠ c := by rintro rfl; exact hc hz
  have hsq : 0 < g c ^ 2 := by positivity
  rcases lt_or_gt_of_ne hzc with h | h
  · obtain ⟨y, hy, hy0, hy1⟩ := last_zero hg.continuous h hz hc
    obtain ⟨d, hd, hd0⟩ := ex_left hg hy.2 (by rw [hy0]; simpa using hsq) h0 hpos
    exact U d c hd.2 (fun x hx => hy1 x ⟨hd.1.trans_le hx.1, hx.2⟩) hd0 h0
  · obtain ⟨y, hy, hy0, hy1⟩ := first_zero hg.continuous h hz hc
    obtain ⟨d, hd, hd0⟩ := ex_right hg hy.1 (by rw [hy0]; simpa using hsq) h0 hpos
    exact U c d hd.1 (fun x hx => hy1 x ⟨hx.1, hx.2.trans_lt hd.2⟩) h0 hd0

lemma it_cd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv n hf

open OMA.S_mo_282596_c2 in
lemma interl_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Interlaces g ↔ SignTest g := by
  constructor
  · rintro ⟨h1, -, U⟩
    by_cases hz : ∃ z, g z = 0
    · obtain ⟨z, hz⟩ := hz
      left
      intro x hx hx0
      exact lt_of_le_of_ne (not_lt.1 (neg_of_zero hg U hz hx hx0)) (mul_ne_zero hx (h1 x hx hx0))
    · push Not at hz
      by_cases hc : ∃ c, deriv g c = 0
      · obtain ⟨c, hc⟩ := hc
        have huni : ∀ x, deriv g x = 0 → x = c := by
          intro x hx
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact U x c h (fun y _ => hz y) hx hc
          · exact U c x h (fun y _ => hz y) hc hx
        rcases lt_or_gt_of_ne (mul_ne_zero (hz c) (h1 c (hz c) hc)) with h | h
        · left; intro x _ hx; rw [huni x hx]; exact h
        · right; intro x _ hx; rw [huni x hx]; exact h
      · push Not at hc
        left; intro x _ hx; exact absurd hx (hc x)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hx0 h2
      rcases h with h | h
      · have := h x hx hx0; rw [h2] at this; simp at this
      · have := h x hx hx0; rw [h2] at this; simp at this
    · intro a b hab ha hb _
      exact exists_deriv_eq_zero hab hg.continuous.continuousOn (ha.trans hb.symm)
    · intro a b hab hne ha
      rcases h with h | h
      · exact uniq_neg hg h hab hne ha
      · exact uniq_pos hg h hab hne ha


lemma low {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hbot : Tendsto g atBot (𝓝 0))
    (htop : Tendsto g atTop (𝓝 0)) (s t : Finset ℝ) (hs : ∀ x, x ∈ s ↔ g x = 0)
    (ht : ∀ c, deriv g c = 0 → g c ≠ 0 → ∃ d ∈ t, ∀ x ∈ uIcc c d, g x ≠ 0) :
    s.card + 1 ≤ t.card := by
  classical
  have hinj : Function.Injective (fun r : ℝ => (r : EReal)) := EReal.coe_injective
  have key := Finset.card_le_of_interleaved
    (s := insert (⊥ : EReal) (insert ⊤ (s.image (fun r : ℝ => (r : EReal)))))
    (t := t.image (fun r : ℝ => (r : EReal))) ?_
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj] at key
    omega
  · intro x hx y hy hxy hno
    obtain ⟨p, hxp, hpy⟩ := EReal.lt_iff_exists_real_btwn.1 hxy
    have hgp : g p ≠ 0 := by
      intro h0
      refine hno p ?_ ⟨hxp, hpy⟩
      simp only [Finset.mem_insert, Finset.mem_image]
      exact Or.inr (Or.inr ⟨p, (hs p).2 h0, rfl⟩)
    have hsq : 0 < g p ^ 2 := by positivity
    have hx' : x = ⊥ ∨ ∃ r ∈ s, (r : EReal) = x := by
      simp only [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with h | h | h
      · exact Or.inl h
      · rw [h] at hxy; exact absurd hxy not_top_lt
      · exact Or.inr h
    have hy' : y = ⊤ ∨ ∃ r ∈ s, (r : EReal) = y := by
      simp only [Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with h | h | h
      · rw [h] at hxy; exact absurd hxy not_lt_bot
      · exact Or.inl h
      · exact Or.inr h
    have ha : ∃ a, a < p ∧ x ≤ (a : EReal) ∧ g a ^ 2 < g p ^ 2 := by
      rcases hx' with h | ⟨r, hr, h⟩
      · have h1 : Tendsto (fun x => g x ^ 2) atBot (𝓝 0) := by simpa using hbot.pow 2
        obtain ⟨a, ha1, ha2⟩ := ((h1.eventually (gt_mem_nhds hsq)).and (eventually_lt_atBot p)).exists
        exact ⟨a, ha2, by rw [h]; exact bot_le, ha1⟩
      · refine ⟨r, ?_, h.ge, ?_⟩
        · rw [← h] at hxp; exact_mod_cast hxp
        · rw [(hs r).1 hr]; simpa using hsq
    have hb : ∃ b, p < b ∧ (b : EReal) ≤ y ∧ g b ^ 2 < g p ^ 2 := by
      rcases hy' with h | ⟨r, hr, h⟩
      · have h1 : Tendsto (fun x => g x ^ 2) atTop (𝓝 0) := by simpa using htop.pow 2
        obtain ⟨a, ha1, ha2⟩ := ((h1.eventually (gt_mem_nhds hsq)).and (eventually_gt_atTop p)).exists
        exact ⟨a, ha2, by rw [h]; exact le_top, ha1⟩
      · refine ⟨r, ?_, h.le, ?_⟩
        · rw [← h] at hpy; exact_mod_cast hpy
        · rw [(hs r).1 hr]; simpa using hsq
    obtain ⟨a, hap, hxa, hga⟩ := ha
    obtain ⟨b, hpb, hby, hgb⟩ := hb
    obtain ⟨c, hc, hc0, -, hgc⟩ := peak hg ⟨hap.le, hpb.le⟩ hga hgb
    obtain ⟨d, hd, hd'⟩ := ht c hc0 hgc
    have hxc : x < (c : EReal) := hxa.trans_lt (by exact_mod_cast hc.1)
    have hcy : (c : EReal) < y := lt_of_lt_of_le (by exact_mod_cast hc.2) hby
    refine ⟨d, Finset.mem_image.2 ⟨d, hd, rfl⟩, ?_, ?_⟩
    · by_contra hcon
      rw [not_lt] at hcon
      rcases hx' with h | ⟨r, hr, h⟩
      · rw [h] at hcon; exact absurd (EReal.bot_lt_coe d) (not_lt.2 hcon)
      · rw [← h] at hcon hxc
        have h1 : d ≤ r := by exact_mod_cast hcon
        have h2 : r < c := by exact_mod_cast hxc
        exact hd' r (by rw [mem_uIcc]; exact Or.inr ⟨h1, h2.le⟩) ((hs r).1 hr)
    · by_contra hcon
      rw [not_lt] at hcon
      rcases hy' with h | ⟨r, hr, h⟩
      · rw [h] at hcon; exact absurd (EReal.coe_lt_top d) (not_lt.2 hcon)
      · rw [← h] at hcon hcy
        have h1 : r ≤ d := by exact_mod_cast hcon
        have h2 : c < r := by exact_mod_cast hcy
        exact hd' r (by rw [mem_uIcc]; exact Or.inl ⟨h2.le, h1⟩) ((hs r).1 hr)

lemma up {g : ℝ → ℝ} (s : Finset ℝ) (hs : ∀ x, x ∈ s ↔ g x = 0)
    (hsimp : ∀ x, g x = 0 → deriv g x ≠ 0)
    (U : ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, g x ≠ 0) → deriv g a = 0 → deriv g b ≠ 0) :
    ∃ t : Finset ℝ, (∀ x, x ∈ t ↔ deriv g x = 0) ∧ t.card ≤ s.card + 1 := by
  have key : ∀ t : Finset ℝ, (∀ x ∈ t, deriv g x = 0) → t.card ≤ s.card + 1 := by
    intro t ht
    apply Finset.card_le_of_interleaved
    intro x hx y hy hxy _
    have h1 : ∃ z ∈ Icc x y, g z = 0 := by
      by_contra hcon
      push Not at hcon
      exact U x y hxy hcon (ht x hx) (ht y hy)
    obtain ⟨z, hz, hz0⟩ := h1
    refine ⟨z, (hs z).2 hz0, lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
    · rintro rfl; exact hsimp _ hz0 (ht _ hx)
    · rintro rfl; exact hsimp _ hz0 (ht _ hy)
  have hfin : {x | deriv g x = 0}.Finite := by
    by_contra hinf
    obtain ⟨t, ht1, ht2⟩ := Set.Infinite.exists_subset_card_eq hinf (s.card + 2)
    have := key t (fun x hx => ht1 hx)
    omega
  have hm : ∀ x, x ∈ hfin.toFinset ↔ deriv g x = 0 := by intro x; simp
  exact ⟨hfin.toFinset, hm, key _ (fun x hx => (hm x).1 hx)⟩

lemma dbound {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ)
    (h : ∀ y ∈ Icc (x - 1) (x + 1), deriv (deriv g) y ≠ 0) :
    ‖deriv g x‖ ≤ |g (x + 1) - g x| + |g x - g (x - 1)| := by
  have hg1 := cd_deriv hg
  obtain ⟨p, hp, hp'⟩ := exists_deriv_eq_slope g (show x < x + 1 by linarith)
    hg.continuous.continuousOn (cd_diff hg).differentiableOn
  obtain ⟨q, hq, hq'⟩ := exists_deriv_eq_slope g (show x - 1 < x by linarith)
    hg.continuous.continuousOn (cd_diff hg).differentiableOn
  have e1 : x + 1 - x = 1 := by ring
  have e2 : x - (x - 1) = 1 := by ring
  rw [e1, div_one] at hp'
  rw [e2, div_one] at hq'
  rw [← hp', ← hq', Real.norm_eq_abs]
  have hxm : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hpm : p ∈ Icc (x - 1) (x + 1) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hqm : q ∈ Icc (x - 1) (x + 1) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (x - 1) (x + 1))
    (fun y _ => ((cd_diff hg1) y).hasDerivAt.hasDerivWithinAt) h with h1 | h1
  · have hm : StrictAntiOn (deriv g) (Icc (x - 1) (x + 1)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hg1.continuous.continuousOn
        (fun y hy => h1 y (interior_subset hy))
    have a1 := hm hxm hpm hp.1
    have a2 := hm hqm hxm hq.2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (deriv g p), le_abs_self (deriv g q), abs_nonneg (deriv g p), abs_nonneg (deriv g q)]
  · have hm : StrictMonoOn (deriv g) (Icc (x - 1) (x + 1)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hg1.continuous.continuousOn
        (fun y hy => h1 y (interior_subset hy))
    have a1 := hm hxm hpm hp.1
    have a2 := hm hqm hxm hq.2
    rw [abs_le]
    constructor <;> linarith [le_abs_self (deriv g p), neg_abs_le (deriv g q), abs_nonneg (deriv g p), abs_nonneg (deriv g q)]

open OMA.S_mo_282596_c2 in
lemma decay_step {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : Decays g) (t : Finset ℝ)
    (ht : ∀ x, x ∈ t ↔ deriv (deriv g) x = 0) : Decays (deriv g) := by
  obtain ⟨B, hB⟩ := t.bddAbove
  obtain ⟨A, hA⟩ := t.bddBelow
  obtain ⟨hbot, htop⟩ := hd
  constructor
  · have h1 : Tendsto (fun x => g (x + 1)) atBot (𝓝 0) :=
      hbot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)
    have h2 : Tendsto (fun x => g (x - 1)) atBot (𝓝 0) :=
      hbot.comp (tendsto_atBot_add_const_right _ (-1) tendsto_id)
    have h3 : Tendsto (fun x => |g (x + 1) - g x| + |g x - g (x - 1)|) atBot (𝓝 0) := by
      simpa using (h1.sub hbot).abs.add (hbot.sub h2).abs
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_lt_atBot (A - 1)] with x hx
    refine dbound hg x (fun y hy h0 => ?_)
    have := hA ((ht y).2 h0)
    linarith [hy.2]
  · have h1 : Tendsto (fun x => g (x + 1)) atTop (𝓝 0) :=
      htop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have h2 : Tendsto (fun x => g (x - 1)) atTop (𝓝 0) :=
      htop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have h3 : Tendsto (fun x => |g (x + 1) - g x| + |g x - g (x - 1)|) atTop (𝓝 0) := by
      simpa using (h1.sub htop).abs.add (htop.sub h2).abs
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop (B + 1)] with x hx
    refine dbound hg x (fun y hy h0 => ?_)
    have := hB ((ht y).2 h0)
    linarith [hy.1]

open OMA.S_mo_282596_c2 in
lemma bell_mpr {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : Decays f) (hne : ∀ x, f x ≠ 0)
    (H : ∀ n : ℕ, ∀ x, deriv (iteratedDeriv n f) x = 0 →
        iteratedDeriv n f x * deriv (deriv (iteratedDeriv n f)) x < 0) : BellShaped f := by
  have hs1 : ∀ n x, iteratedDeriv n f x = 0 → deriv (iteratedDeriv n f) x ≠ 0 := by
    intro n x h0 h1
    have := H n x h1
    rw [h0] at this; simp at this
  have hU : ∀ n, ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, iteratedDeriv n f x ≠ 0) →
      deriv (iteratedDeriv n f) a = 0 → deriv (iteratedDeriv n f) b ≠ 0 := by
    intro n a b hab h1 h2
    exact uniq_neg (it_cd hf n) (fun x _ hx => H n x hx) hab h1 h2
  have claim : ∀ n, ∃ s : Finset ℝ, (∀ x, x ∈ s ↔ iteratedDeriv n f x = 0) ∧ s.card = n ∧
      Decays (iteratedDeriv n f) := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simpa using hne, rfl, by simpa using hd⟩
    | succ n ih =>
      obtain ⟨s, hs, hcard, hdec⟩ := ih
      obtain ⟨t, ht, htc⟩ := up s hs (hs1 n) (hU n)
      have hlow := low (it_cd hf n) hdec.1 hdec.2 s t hs
        (fun c hc hgc => ⟨c, (ht c).2 hc, fun x hx => by
          rw [uIcc_self, mem_singleton_iff] at hx; rw [hx]; exact hgc⟩)
      have ht' : ∀ x, x ∈ t ↔ iteratedDeriv (n + 1) f x = 0 := by
        rw [iteratedDeriv_succ]; exact ht
      obtain ⟨t2, ht2, -⟩ := up t ht' (hs1 (n + 1)) (hU (n + 1))
      rw [iteratedDeriv_succ] at ht2
      refine ⟨t, ht', by omega, ?_⟩
      rw [iteratedDeriv_succ]
      exact decay_step (it_cd hf n) hdec t2 ht2
  refine ⟨hf, hd, fun n => ?_⟩
  obtain ⟨s, hs, hcard, -⟩ := claim n
  refine ⟨s, fun _ => 1, hs, fun x hx => ⟨one_pos, ?_, ?_⟩, by simp [hcard]⟩
  · intro j hj
    have hj' : j < 1 := hj
    obtain rfl : j = 0 := by omega
    rw [iteratedDeriv_zero]; exact (hs x).1 hx
  · rw [iteratedDeriv_one]; exact hs1 n x ((hs x).1 hx)

open OMA.S_mo_282596_c2 in
lemma bell_mp {f : ℝ → ℝ} (h : BellShaped f) : ContDiff ℝ ∞ f ∧ Decays f ∧ (∀ x, f x ≠ 0) ∧
      ∀ n : ℕ, ∀ x, deriv (iteratedDeriv n f) x = 0 →
        iteratedDeriv n f x * deriv (deriv (iteratedDeriv n f)) x < 0 := by
  classical
  obtain ⟨hf, hd, hz⟩ := h
  have hne : ∀ x, f x ≠ 0 := by
    intro x hx
    obtain ⟨s, m, h1, h2, h3⟩ := hz 0
    have hxs : x ∈ s := (h1 x).2 (by simpa using hx)
    have := (Finset.sum_eq_zero_iff.1 h3) x hxs
    have := (h2 x hxs).1
    omega
  have hself : ∀ (g : ℝ → ℝ) (t : Finset ℝ), (∀ x, x ∈ t ↔ deriv g x = 0) →
      ∀ c, deriv g c = 0 → g c ≠ 0 → ∃ d ∈ t, ∀ x ∈ uIcc c d, g x ≠ 0 := by
    intro g t ht c hc hgc
    exact ⟨c, (ht c).2 hc, fun x hx => by
          rw [uIcc_self, mem_singleton_iff] at hx; rw [hx]; exact hgc⟩
  have claim : ∀ n, Decays (iteratedDeriv n f) ∧ ∃ s : Finset ℝ,
      (∀ x, x ∈ s ↔ iteratedDeriv n f x = 0) ∧ s.card = n ∧
      (∀ x, iteratedDeriv n f x = 0 → deriv (iteratedDeriv n f) x ≠ 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa using hd, ∅, by simpa using hne, rfl, fun x hx => absurd hx ?_⟩
      simpa using hne x
    | succ n ih =>
      obtain ⟨hdec, s, hs, hcard, hsimp⟩ := ih
      obtain ⟨t, m, ht, hm, hsum⟩ := hz (n + 1)
      obtain ⟨t2, m2, ht2, -, -⟩ := hz (n + 1 + 1)
      have ht' : ∀ x, x ∈ t ↔ deriv (iteratedDeriv n f) x = 0 := by
        rw [← iteratedDeriv_succ]; exact ht
      rw [iteratedDeriv_succ, iteratedDeriv_succ] at ht2
      have hlow := low (it_cd hf n) hdec.1 hdec.2 s t hs (hself _ t ht')
      have hle : ∀ x ∈ t, 1 ≤ m x := fun x hx => (hm x hx).1
      have hsum1 : ∑ x ∈ t, 1 = t.card := by simp
      have hsum2 : ∑ x ∈ t, 1 ≤ ∑ x ∈ t, m x := Finset.sum_le_sum hle
      have hcardt : t.card = n + 1 := by omega
      have hm1 : ∀ x ∈ t, 1 = m x := (Finset.sum_eq_sum_iff_of_le hle).1 (by omega)
      refine ⟨?_, t, ht, hcardt, fun x hx => ?_⟩
      · rw [iteratedDeriv_succ]; exact decay_step (it_cd hf n) hdec t2 ht2
      · have hxt := (ht x).2 hx
        have := (hm x hxt).2.2
        rwa [← hm1 x hxt, iteratedDeriv_one] at this
  refine ⟨hf, hd, hne, fun n c hc => ?_⟩
  obtain ⟨hdec, s, hs, hcard, hsimp⟩ := claim n
  obtain ⟨-, t, ht, hcardt, hsimp'⟩ := claim (n + 1)
  rw [iteratedDeriv_succ] at ht hsimp'
  have hg := it_cd hf n
  have hgc : iteratedDeriv n f c ≠ 0 := fun h0 => hsimp c h0 hc
  have U : ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, iteratedDeriv n f x ≠ 0) →
      deriv (iteratedDeriv n f) a = 0 → deriv (iteratedDeriv n f) b ≠ 0 := by
    intro a b hab hnz ha hb
    have hlow := low hg hdec.1 hdec.2 s (t.erase a) hs (by
      intro c hc hgc
      by_cases hca : c = a
      · subst hca
        exact ⟨b, Finset.mem_erase.2 ⟨hab.ne', (ht b).2 hb⟩, by rw [uIcc_of_le hab.le]; exact hnz⟩
      · exact ⟨c, Finset.mem_erase.2 ⟨hca, (ht c).2 hc⟩, fun x hx => by
          rw [uIcc_self, mem_singleton_iff] at hx; rw [hx]; exact hgc⟩)
    rw [Finset.card_erase_of_mem ((ht a).2 ha)] at hlow
    omega
  refine lt_of_le_of_ne (not_lt.1 ?_) (mul_ne_zero hgc (hsimp' c hc))
  by_cases hzero : ∃ z, iteratedDeriv n f z = 0
  · obtain ⟨z, hz0⟩ := hzero
    exact neg_of_zero hg U hz0 hgc hc
  · push Not at hzero
    intro hpos
    have hsq : 0 < iteratedDeriv n f c ^ 2 := by positivity
    have h1 : Tendsto (fun x => iteratedDeriv n f x ^ 2) atBot (𝓝 0) := by simpa using hdec.1.pow 2
    obtain ⟨a, ha1, ha2⟩ := ((h1.eventually (gt_mem_nhds hsq)).and (eventually_lt_atBot c)).exists
    obtain ⟨d, hd', hd0⟩ := ex_left hg ha2 ha1 hc hpos
    exact U d c hd'.2 (fun x _ => hzero x) hd0 hc

end BS

theorem OMA.solution : type_of% @OMA.S_mo_282596_c2.main := by
  intro f
  refine ⟨⟨BS.bell_mp, fun h => BS.bell_mpr h.1 h.2.1 h.2.2.1 h.2.2.2⟩, ?_, ?_⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun n => (BS.interl_iff (BS.it_cd hf n)).1 (h n)⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun n => (BS.interl_iff (BS.it_cd hf n)).2 (h n)⟩
