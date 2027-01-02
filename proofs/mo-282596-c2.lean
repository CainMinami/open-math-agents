import OMAStatements.S_mo_282596_c2

-- Problem: Characterisation of bell-shaped functions
-- Upstream: open-math-agents statements/mo-282596-c2.lean (declaration OMA.S_mo_282596_c2.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Set SignType
open scoped Topology ContDiff
open OMA.S_mo_282596_c2

namespace BS

lemma diff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Differentiable ℝ g :=
  (contDiff_infty_iff_deriv.1 hg).1

lemma cd' {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.1 hg).2

lemma d1 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    deriv (fun x => g x ^ 2) = fun x => 2 * g x * deriv g x := by
  funext x; simpa using deriv_fun_pow (diff hg x) 2

lemma d2 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (h0 : deriv g c = 0) :
    deriv (deriv (fun x => g x ^ 2)) c = 2 * (g c * deriv (deriv g) c) := by
  rw [d1 hg, show (fun x => 2 * g x * deriv g x) = (fun x => 2 * g x) * deriv g from rfl]
  have := (((diff hg) c).hasDerivAt.const_mul 2).mul ((diff (cd' hg) c).hasDerivAt)
  rw [this.deriv, h0]; ring

lemma strict_max {u : ℝ → ℝ} {c : ℝ} (hu : Differentiable ℝ u)
    (h0 : deriv u c = 0) (hneg : deriv (deriv u) c < 0) :
    ∃ δ > 0, ∀ x, x ≠ c → |x - c| < δ → u x < u c := by
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_sign_eq_of_deriv_neg hneg h0)
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  rcases hx.lt_or_gt with hlt | hgt
  · obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_slope u hlt hu.continuous.continuousOn hu.differentiableOn
    have hyδ : dist y c < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, abs_lt.1 hxδ]
    have hpos : 0 < deriv u y := sign_eq_one_iff.1 <| by
      have := hs hyδ; rwa [sign_pos (sub_pos.2 hy.2)] at this
    rw [hy', div_pos_iff_of_pos_right (sub_pos.2 hlt)] at hpos
    linarith
  · obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_slope u hgt hu.continuous.continuousOn hu.differentiableOn
    have hyδ : dist y c < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, abs_lt.1 hxδ]
    have hneg' : deriv u y < 0 := sign_eq_neg_one_iff.1 <| by
      have := hs hyδ; rwa [sign_neg (sub_neg.2 hy.1)] at this
    have : u x - u c = deriv u y * (x - c) := by rw [hy']; field_simp
    linarith [mul_neg_of_neg_of_pos hneg' (sub_pos.2 hgt)]

lemma tmax {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (h0 : deriv g c = 0)
    (hn : g c * deriv (deriv g) c < 0) :
    ∃ δ > 0, ∀ x, x ≠ c → |x - c| < δ → g x ^ 2 < g c ^ 2 :=
  strict_max (diff (hg.pow 2)) (by rw [d1 hg]; simp [h0]) (by rw [d2 hg c h0]; linarith)

lemma tmin {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (h0 : deriv g c = 0)
    (hn : 0 < g c * deriv (deriv g) c) :
    ∃ δ > 0, ∀ x, x ≠ c → |x - c| < δ → g c ^ 2 < g x ^ 2 := by
  have hu : ContDiff ℝ ∞ (fun x => g x ^ 2) := hg.pow 2
  have e1 : deriv (fun x => -(g x ^ 2)) = fun x => -(deriv (fun x => g x ^ 2) x) := by
    funext x; exact deriv.fun_neg
  have e2 : deriv (deriv (fun x => -(g x ^ 2))) c = -(deriv (deriv (fun x => g x ^ 2)) c) := by
    rw [e1]; exact deriv.fun_neg
  obtain ⟨δ, hδ, h⟩ := strict_max (u := fun x => -(g x ^ 2)) (diff hu.neg)
    (by
      rw [e1]; show -(deriv (fun x => g x ^ 2) c) = 0
      rw [d1 hg]; show -(2 * g c * deriv g c) = 0
      rw [h0]; ring)
    (by rw [e2, d2 hg c h0]; linarith)
  exact ⟨δ, hδ, fun x hx hx' => by linarith [h x hx hx']⟩

lemma drop {u : ℝ → ℝ} {c : ℝ} (hloc : IsLocalMax u c)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ x, x ≠ c → |x - c| < δ → u c < u x) : False := by
  obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 hloc
  have hm : 0 < min δ ε / 2 := half_pos (lt_min hδ hε)
  have q1 := h (c + min δ ε / 2) (by linarith)
    (by rw [add_sub_cancel_left, abs_of_pos hm]; linarith [min_le_left δ ε])
  have q2 := h' (y := c + min δ ε / 2)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]; linarith [min_le_right δ ε])
  linarith

lemma rise {u : ℝ → ℝ} {c : ℝ} (hloc : IsLocalMin u c)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ x, x ≠ c → |x - c| < δ → u x < u c) : False :=
  drop (u := fun x => -u x) hloc.neg hδ fun x hx hx' => by linarith [h x hx hx']

lemma peak {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b p : ℝ} (hp : p ∈ Icc a b)
    (h1 : g a ^ 2 < g p ^ 2) (h2 : g b ^ 2 < g p ^ 2) :
    ∃ c ∈ Ioo a b, deriv g c = 0 ∧ g c * deriv (deriv g) c ≤ 0 ∧ g c ≠ 0 := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p, hp⟩ (hg.pow 2).continuous.continuousOn
  have hpc : g p ^ 2 ≤ g c ^ 2 := hmax hp
  have hc' : c ∈ Ioo a b :=
    ⟨hc.1.lt_of_ne (by rintro rfl; linarith), hc.2.lt_of_ne (by rintro rfl; linarith)⟩
  have hgc : g c ≠ 0 := by intro h; rw [h] at hpc; nlinarith [sq_nonneg (g a)]
  have hd : deriv g c = 0 := by
    have := (hmax.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)).deriv_eq_zero
    rw [d1 hg] at this; simpa [hgc] using this
  refine ⟨c, hc', hd, ?_, hgc⟩
  by_contra hpos
  obtain ⟨δ, hδ, h⟩ := tmin hg hd (not_le.1 hpos)
  exact drop (hmax.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)) hδ h

lemma valley {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b)
    (hne : ∀ x ∈ Icc a b, g x ≠ 0)
    (h1 : g p ^ 2 < g a ^ 2) (h2 : g q ^ 2 < g b ^ 2) :
    ∃ c ∈ Ioo a b, deriv g c = 0 ∧ 0 ≤ g c * deriv (deriv g) c := by
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨p, hp⟩ (hg.pow 2).continuous.continuousOn
  have hpc : g c ^ 2 ≤ g p ^ 2 := hmin hp
  have hqc : g c ^ 2 ≤ g q ^ 2 := hmin hq
  have hc' : c ∈ Ioo a b :=
    ⟨hc.1.lt_of_ne (by rintro rfl; linarith), hc.2.lt_of_ne (by rintro rfl; linarith)⟩
  have hgc : g c ≠ 0 := hne c hc
  have hd : deriv g c = 0 := by
    have := (hmin.isLocalMin (Icc_mem_nhds hc'.1 hc'.2)).deriv_eq_zero
    rw [d1 hg] at this; simpa [hgc] using this
  refine ⟨c, hc', hd, ?_⟩
  by_contra hpos
  obtain ⟨δ, hδ, h⟩ := tmax hg hd (not_le.1 hpos)
  exact rise (hmin.isLocalMin (Icc_mem_nhds hc'.1 hc'.2)) hδ h

lemma right_pt {c b δ : ℝ} (h : c < b) (hδ : 0 < δ) : ∃ x ∈ Ioo c b, x ≠ c ∧ |x - c| < δ := by
  have hm : 0 < min δ (b - c) / 2 := half_pos (lt_min hδ (sub_pos.2 h))
  refine ⟨c + min δ (b - c) / 2, ⟨by linarith, by linarith [min_le_right δ (b - c)]⟩, by linarith, ?_⟩
  rw [add_sub_cancel_left, abs_of_pos hm]; linarith [min_le_left δ (b - c)]

lemma left_pt {c a δ : ℝ} (h : a < c) (hδ : 0 < δ) : ∃ x ∈ Ioo a c, x ≠ c ∧ |x - c| < δ := by
  have hm : 0 < min δ (c - a) / 2 := half_pos (lt_min hδ (sub_pos.2 h))
  refine ⟨c - min δ (c - a) / 2, ⟨by linarith [min_le_right δ (c - a)], by linarith⟩, by linarith, ?_⟩
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hm]; linarith [min_le_left δ (c - a)]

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
  linarith [H c (hne c (Ioo_subset_Icc_self hc)) hc1]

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
  linarith [H c hc3 hc1]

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
  obtain ⟨y, hy, hy3⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hg)).exists_isGreatest
    ⟨z, ⟨le_rfl, hz.le⟩, h0⟩
  have hyc : y < c := hy.1.2.lt_of_ne (fun e => hc (e ▸ hy.2))
  exact ⟨y, ⟨hy.1.1, hyc⟩, hy.2, fun x hx hx0 => (hy3 ⟨⟨hy.1.1.trans hx.1.le, hx.2⟩, hx0⟩).not_gt hx.1⟩

lemma first_zero {g : ℝ → ℝ} (hg : Continuous g) {z c : ℝ} (hz : c < z) (h0 : g z = 0) (hc : g c ≠ 0) :
    ∃ y ∈ Ioc c z, g y = 0 ∧ ∀ x ∈ Ico c y, g x ≠ 0 := by
  obtain ⟨y, hy, hy3⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hg)).exists_isLeast
    ⟨z, ⟨hz.le, le_rfl⟩, h0⟩
  have hcy : c < y := hy.1.1.lt_of_ne (fun e => hc (e ▸ hy.2))
  exact ⟨y, ⟨hcy, hy.1.2⟩, hy.2, fun x hx hx0 => (hy3 ⟨⟨hx.1, hx.2.le.trans hy.1.2⟩, hx0⟩).not_gt hx.2⟩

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

lemma interl_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Interlaces g ↔ SignTest g := by
  constructor
  · rintro ⟨h1, -, U⟩
    by_cases hz : ∃ z, g z = 0
    · obtain ⟨z, hz⟩ := hz
      exact Or.inl fun x hx hx0 =>
        lt_of_le_of_ne (not_lt.1 (neg_of_zero hg U hz hx hx0)) (mul_ne_zero hx (h1 x hx hx0))
    · push Not at hz
      by_cases hc : ∃ c, deriv g c = 0
      · obtain ⟨c, hc⟩ := hc
        have huni : ∀ x, deriv g x = 0 → x = c := fun x hx => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact U x c h (fun y _ => hz y) hx hc
          · exact U c x h (fun y _ => hz y) hc hx
        rcases lt_or_gt_of_ne (mul_ne_zero (hz c) (h1 c (hz c) hc)) with h | h
        · exact Or.inl fun x _ hx => by rw [huni x hx]; exact h
        · exact Or.inr fun x _ hx => by rw [huni x hx]; exact h
      · push Not at hc; exact Or.inl fun x _ hx => (hc x hx).elim
  · intro h
    refine ⟨?_, fun a b hab ha hb _ => exists_deriv_eq_zero hab hg.continuous.continuousOn (ha.trans hb.symm), ?_⟩
    · intro x hx hx0 h2
      rcases h with h | h <;> (have := h x hx hx0; rw [h2] at this; simp at this)
    · intro a b hab hne ha
      rcases h with h | h
      · exact uniq_neg hg h hab hne ha
      · exact uniq_pos hg h hab hne ha

lemma low {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hbot : Tendsto g atBot (𝓝 0))
    (htop : Tendsto g atTop (𝓝 0)) (s t : Finset ℝ) (hs : ∀ x, x ∈ s ↔ g x = 0)
    (ht : ∀ c, deriv g c = 0 → g c ≠ 0 → ∃ d ∈ t, ∀ x ∈ uIcc c d, g x ≠ 0) :
    s.card + 1 ≤ t.card := by
  classical
  have hinj : Function.Injective ((↑) : ℝ → EReal) := EReal.coe_injective
  have key := Finset.card_le_of_interleaved
    (s := insert (⊥ : EReal) (insert ⊤ (s.image ((↑) : ℝ → EReal))))
    (t := t.image ((↑) : ℝ → EReal)) ?_
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj] at key
    omega
  · intro x hx y hy hxy hno
    obtain ⟨p, hxp, hpy⟩ := EReal.lt_iff_exists_real_btwn.1 hxy
    have hgp : g p ≠ 0 := fun h0 => hno p (by simp [Finset.mem_insert, Finset.mem_image, hs, h0]) ⟨hxp, hpy⟩
    have hsq : 0 < g p ^ 2 := by positivity
    have hx' : x = ⊥ ∨ ∃ r ∈ s, (r : EReal) = x := by
      simp only [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with h | h | h
      · exact Or.inl h
      · rw [h] at hxy; exact (not_top_lt hxy).elim
      · exact Or.inr h
    have hy' : y = ⊤ ∨ ∃ r ∈ s, (r : EReal) = y := by
      simp only [Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with h | h | h
      · rw [h] at hxy; exact (not_lt_bot hxy).elim
      · exact Or.inl h
      · exact Or.inr h
    have ha : ∃ a, a < p ∧ x ≤ (a : EReal) ∧ g a ^ 2 < g p ^ 2 := by
      rcases hx' with h | ⟨r, hr, h⟩
      · obtain ⟨a, ha1, ha2⟩ := (((show Tendsto (fun x => g x ^ 2) atBot (𝓝 0) by simpa using hbot.pow 2).eventually
            (gt_mem_nhds hsq)).and (eventually_lt_atBot p)).exists
        exact ⟨a, ha2, by rw [h]; exact bot_le, ha1⟩
      · refine ⟨r, ?_, h.ge, ?_⟩
        · rw [← h] at hxp; exact_mod_cast hxp
        · rw [(hs r).1 hr]; simpa using hsq
    have hb : ∃ b, p < b ∧ (b : EReal) ≤ y ∧ g b ^ 2 < g p ^ 2 := by
      rcases hy' with h | ⟨r, hr, h⟩
      · obtain ⟨a, ha1, ha2⟩ := (((show Tendsto (fun x => g x ^ 2) atTop (𝓝 0) by simpa using htop.pow 2).eventually
            (gt_mem_nhds hsq)).and (eventually_gt_atTop p)).exists
        exact ⟨a, ha2, by rw [h]; exact le_top, ha1⟩
      · refine ⟨r, ?_, h.le, ?_⟩
        · rw [← h] at hpy; exact_mod_cast hpy
        · rw [(hs r).1 hr]; simpa using hsq
    obtain ⟨a, hap, hxa, hga⟩ := ha
    obtain ⟨b, hpb, hby, hgb⟩ := hb
    obtain ⟨c, hc, hc0, -, hgc⟩ := peak hg ⟨hap.le, hpb.le⟩ hga hgb
    obtain ⟨d, hd, hd'⟩ := ht c hc0 hgc
    have hxc : x < (c : EReal) := hxa.trans_lt (EReal.coe_lt_coe_iff.2 hc.1)
    have hcy : (c : EReal) < y := (EReal.coe_lt_coe_iff.2 hc.2).trans_le hby
    refine ⟨d, Finset.mem_image.2 ⟨d, hd, rfl⟩, ?_, ?_⟩
    · by_contra hcon; rw [not_lt] at hcon
      rcases hx' with h | ⟨r, hr, h⟩
      · rw [h] at hcon; exact (not_lt.2 hcon) (EReal.bot_lt_coe d)
      · rw [← h] at hcon hxc
        have h1 : d ≤ r := EReal.coe_le_coe_iff.1 hcon
        have h2 : r < c := EReal.coe_lt_coe_iff.1 hxc
        exact hd' r (mem_uIcc.2 <| Or.inr ⟨h1, h2.le⟩) ((hs r).1 hr)
    · by_contra hcon; rw [not_lt] at hcon
      rcases hy' with h | ⟨r, hr, h⟩
      · rw [h] at hcon; exact (not_lt.2 hcon) (EReal.coe_lt_top d)
      · rw [← h] at hcon hcy
        have h1 : r ≤ d := EReal.coe_le_coe_iff.1 hcon
        have h2 : c < r := EReal.coe_lt_coe_iff.1 hcy
        exact hd' r (mem_uIcc.2 <| Or.inl ⟨h2.le, h1⟩) ((hs r).1 hr)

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
    have := key t fun x hx => ht1 hx; omega
  exact ⟨hfin.toFinset, by intro x; simp, key _ fun x hx => by simpa using hx⟩

lemma dbound {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ)
    (h : ∀ y ∈ Icc (x - 1) (x + 1), deriv (deriv g) y ≠ 0) :
    ‖deriv g x‖ ≤ |g (x + 1) - g x| + |g x - g (x - 1)| := by
  obtain ⟨p, hp, hp'⟩ := exists_deriv_eq_slope g (show x < x + 1 by linarith)
    hg.continuous.continuousOn (diff hg).differentiableOn
  obtain ⟨q, hq, hq'⟩ := exists_deriv_eq_slope g (show x - 1 < x by linarith)
    hg.continuous.continuousOn (diff hg).differentiableOn
  simp only [add_sub_cancel_left, sub_sub_cancel, div_one] at hp' hq'
  rw [← hp', ← hq', Real.norm_eq_abs]
  have hxm : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hpm : p ∈ Icc (x - 1) (x + 1) := ⟨by linarith [hp.1], hp.2.le.trans (by linarith)⟩
  have hqm : q ∈ Icc (x - 1) (x + 1) := ⟨(by linarith : x - 1 ≤ x - 1).trans hq.1.le, by linarith [hq.2]⟩
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (x - 1) (x + 1))
      (fun y _ => ((diff (cd' hg)) y).hasDerivAt.hasDerivWithinAt) h with h1 | h1
  · have hm := strictAntiOn_of_deriv_neg (convex_Icc (x - 1) (x + 1)) (cd' hg).continuous.continuousOn
      fun y hy => h1 y (interior_subset hy)
    have a1 := hm hxm hpm hp.1
    have a2 := hm hqm hxm hq.2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (deriv g p), le_abs_self (deriv g q), abs_nonneg (deriv g p), abs_nonneg (deriv g q)]
  · have hm := strictMonoOn_of_deriv_pos (convex_Icc (x - 1) (x + 1)) (cd' hg).continuous.continuousOn
      fun y hy => h1 y (interior_subset hy)
    have a1 := hm hxm hpm hp.1
    have a2 := hm hqm hxm hq.2
    rw [abs_le]
    constructor <;> linarith [le_abs_self (deriv g p), neg_abs_le (deriv g q), abs_nonneg (deriv g p), abs_nonneg (deriv g q)]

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

lemma self_mem {g : ℝ → ℝ} {t : Finset ℝ} (ht : ∀ x, x ∈ t ↔ deriv g x = 0)
    {c : ℝ} (hc : deriv g c = 0) (hgc : g c ≠ 0) : ∃ d ∈ t, ∀ x ∈ uIcc c d, g x ≠ 0 :=
  ⟨c, (ht c).2 hc, fun x hx => by
    rw [uIcc_self, mem_singleton_iff] at hx; rw [hx]; exact hgc⟩

lemma bell_mpr {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : Decays f) (hne : ∀ x, f x ≠ 0)
    (H : ∀ n : ℕ, ∀ x, deriv (iteratedDeriv n f) x = 0 →
        iteratedDeriv n f x * deriv (deriv (iteratedDeriv n f)) x < 0) : BellShaped f := by
  have hs1 : ∀ n x, iteratedDeriv n f x = 0 → deriv (iteratedDeriv n f) x ≠ 0 := by
    intro n x h0 h1; have := H n x h1; rw [h0] at this; simp at this
  have hU : ∀ n, ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, iteratedDeriv n f x ≠ 0) →
      deriv (iteratedDeriv n f) a = 0 → deriv (iteratedDeriv n f) b ≠ 0 :=
    fun n a b hab h1 h2 => uniq_neg (it_cd hf n) (fun x _ hx => H n x hx) hab h1 h2
  have claim : ∀ n, ∃ s : Finset ℝ, (∀ x, x ∈ s ↔ iteratedDeriv n f x = 0) ∧ s.card = n ∧
      Decays (iteratedDeriv n f) := by
    intro n; induction n with
    | zero => exact ⟨∅, by simpa using hne, rfl, by simpa using hd⟩
    | succ n ih =>
      obtain ⟨s, hs, hcard, hdec⟩ := ih
      obtain ⟨t, ht, htc⟩ := up s hs (hs1 n) (hU n)
      have hlow := low (it_cd hf n) hdec.1 hdec.2 s t hs fun c hc hgc => self_mem ht hc hgc
      have ht' : ∀ x, x ∈ t ↔ iteratedDeriv (n + 1) f x = 0 := by rwa [iteratedDeriv_succ]
      obtain ⟨t2, ht2, -⟩ := up t ht' (hs1 (n + 1)) (hU (n + 1))
      rw [iteratedDeriv_succ] at ht2
      refine ⟨t, ht', by omega, ?_⟩
      rw [iteratedDeriv_succ]; exact decay_step (it_cd hf n) hdec t2 ht2
  refine ⟨hf, hd, fun n => ?_⟩
  obtain ⟨s, hs, hcard, -⟩ := claim n
  refine ⟨s, fun _ => 1, hs, fun x hx => ⟨one_pos, ?_, ?_⟩, by simp [hcard]⟩
  · intro j hj; obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rw [iteratedDeriv_zero]; exact (hs x).1 hx
  · rw [iteratedDeriv_one]; exact hs1 n x ((hs x).1 hx)

lemma bell_mp {f : ℝ → ℝ} (h : BellShaped f) : ContDiff ℝ ∞ f ∧ Decays f ∧ (∀ x, f x ≠ 0) ∧
      ∀ n : ℕ, ∀ x, deriv (iteratedDeriv n f) x = 0 →
        iteratedDeriv n f x * deriv (deriv (iteratedDeriv n f)) x < 0 := by
  classical
  obtain ⟨hf, hd, hz⟩ := h
  have hne : ∀ x, f x ≠ 0 := by
    intro x hx
    obtain ⟨s, m, h1, h2, h3⟩ := hz 0
    have := (Finset.sum_eq_zero_iff.1 h3) x ((h1 x).2 (by simpa using hx))
    have := (h2 x ((h1 x).2 (by simpa using hx))).1
    omega
  have claim : ∀ n, Decays (iteratedDeriv n f) ∧ ∃ s : Finset ℝ,
      (∀ x, x ∈ s ↔ iteratedDeriv n f x = 0) ∧ s.card = n ∧
      (∀ x, iteratedDeriv n f x = 0 → deriv (iteratedDeriv n f) x ≠ 0) := by
    intro n; induction n with
    | zero =>
      exact ⟨by simpa using hd, ∅, by simpa using hne, rfl, fun x hx => (hne x hx).elim⟩
    | succ n ih =>
      obtain ⟨hdec, s, hs, hcard, hsimp⟩ := ih
      obtain ⟨t, m, ht, hm, hsum⟩ := hz (n + 1)
      obtain ⟨t2, m2, ht2, -, -⟩ := hz (n + 1 + 1)
      have ht' : ∀ x, x ∈ t ↔ deriv (iteratedDeriv n f) x = 0 := by rwa [← iteratedDeriv_succ]
      rw [iteratedDeriv_succ, iteratedDeriv_succ] at ht2
      have hlow := low (it_cd hf n) hdec.1 hdec.2 s t hs fun c hc hgc => self_mem ht' hc hgc
      have hle : ∀ x ∈ t, 1 ≤ m x := fun x hx => (hm x hx).1
      have hcardt : t.card = n + 1 := by
        have : ∑ x ∈ t, 1 ≤ ∑ x ∈ t, m x := Finset.sum_le_sum hle
        simp at this; omega
      have hm1 : ∀ x ∈ t, 1 = m x := (Finset.sum_eq_sum_iff_of_le hle).1 (by simp; omega)
      refine ⟨?_, t, ht, hcardt, fun x hx => ?_⟩
      · rw [iteratedDeriv_succ]; exact decay_step (it_cd hf n) hdec t2 ht2
      · have := (hm x ((ht x).2 hx)).2.2
        rwa [← hm1 x ((ht x).2 hx), iteratedDeriv_one] at this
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
      intro c' hc' hgc'
      by_cases hca : c' = a
      · subst hca
        exact ⟨b, Finset.mem_erase.2 ⟨hab.ne', (ht b).2 hb⟩, by rwa [uIcc_of_le hab.le]⟩
      · exact ⟨c', Finset.mem_erase.2 ⟨hca, (ht c').2 hc'⟩, fun x hx => by
          rw [uIcc_self, mem_singleton_iff] at hx; rw [hx]; exact hgc'⟩)
    rw [Finset.card_erase_of_mem ((ht a).2 ha)] at hlow; omega
  refine lt_of_le_of_ne (not_lt.1 ?_) (mul_ne_zero hgc (hsimp' c hc))
  by_cases hzero : ∃ z, iteratedDeriv n f z = 0
  · obtain ⟨z, hz0⟩ := hzero; exact neg_of_zero hg U hz0 hgc hc
  · push Not at hzero; intro hpos
    have hsq : 0 < iteratedDeriv n f c ^ 2 := by positivity
    obtain ⟨a, ha1, ha2⟩ := (((show Tendsto (fun x => iteratedDeriv n f x ^ 2) atBot (𝓝 0) by
        simpa using hdec.1.pow 2).eventually (gt_mem_nhds hsq)).and (eventually_lt_atBot c)).exists
    obtain ⟨d, hd', hd0⟩ := ex_left hg ha2 ha1 hc hpos
    exact U d c hd'.2 (fun x _ => hzero x) hd0 hc

end BS

theorem OMA.solution : type_of% @OMA.S_mo_282596_c2.main := by
  intro f
  refine ⟨⟨BS.bell_mp, fun h => BS.bell_mpr h.1 h.2.1 h.2.2.1 h.2.2.2⟩, ?_, ?_⟩
  · rintro ⟨hf, h⟩; exact ⟨hf, fun n => (BS.interl_iff (BS.it_cd hf n)).1 (h n)⟩
  · rintro ⟨hf, h⟩; exact ⟨hf, fun n => (BS.interl_iff (BS.it_cd hf n)).2 (h n)⟩
