import OMAStatements.S_mo_180899_c2

open OMA.S_mo_180899_c2 Set

private lemma affineSlopeAt (c m o x : ℝ) :
    HasDerivAt (fun y => c + m * (y - o)) m x := by
  simpa using (((hasDerivAt_id' x).sub_const o).const_mul m).const_add c

private lemma fit {v g : ℝ → ℝ} {a b x c m o : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b)
    (hd : HasDerivWithinAt v (deriv g x) (Icc a b) x)
    (he : v x = g x) (hv : ∀ y ∈ Icc a b, v y = c + m * (y - o)) :
    deriv g x = m ∧ tangent g x o = c ∧ ∀ y ∈ Icc a b, v y = tangent g x y := by
  have hm : HasDerivWithinAt v m (Icc a b) x :=
    (affineSlopeAt c m o x).hasDerivWithinAt.congr hv (hv x hx)
  have h : deriv g x = m := by
    rw [← hd.derivWithin (uniqueDiffOn_Icc hab x hx), hm.derivWithin (uniqueDiffOn_Icc hab x hx)]
  have h₀ := hv x hx
  rw [he] at h₀
  refine ⟨h, ?_, ?_⟩
  · unfold tangent
    rw [h, h₀]
    ring
  · intro y hy
    unfold tangent
    rw [h, h₀, hv y hy]
    ring

private lemma slopes {g : ℝ → ℝ} (hg : ∀ a x, g x ≤ tangent g a x) :
    Antitone (deriv g) := by
  intro x y h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h₁ := hg x y
  have h₂ := hg y x
  unfold tangent at h₁ h₂
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  linarith

private lemma supported {w : ℝ → ℝ}
    (h : ∀ z, ∃ p : ℝ, ∀ x, w x ≤ w z + p * (x - z)) :
    ConcaveOn ℝ univ w := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨p, hp⟩ := h (a * x + b * y)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hp x) ha)
    (mul_le_mul_of_nonneg_left (hp y) hb)).trans ?_
  generalize w (a * x + b * y) = t
  rw [show b = 1 - a by linarith]
  exact le_of_eq (by ring)

private lemma joined {w g : ℝ → ℝ} {a b o c m d : ℝ}
    (hg : ∀ z x, g x ≤ tangent g z x)
    (ha : tangent g a o = c) (hb : tangent g b o = c)
    (pa : deriv g a = m + d) (pb : deriv g b = m - d)
    (left : ∀ x, x ≤ a → w x = g x - d * (x - o))
    (right : ∀ x, b ≤ x → w x = g x + d * (x - o))
    (mid : ∀ x ∈ Icc a b, w x = c + m * (x - o)) :
    ConcaveOn ℝ univ w := by
  unfold tangent at ha hb
  have cap : ∀ x, w x ≤ c + m * (x - o) := by
    intro x
    by_cases hx : x ≤ a
    · rw [left x hx]
      have h := hg a x
      unfold tangent at h
      rw [pa] at h
      linarith [show g a + (m + d) * (o - a) = c by rw [← pa, ha]]
    by_cases hy : b ≤ x
    · rw [right x hy]
      have h := hg b x
      unfold tangent at h
      rw [pb] at h
      linarith [show g b + (m - d) * (o - b) = c by rw [← pb, hb]]
    exact (mid x ⟨le_of_not_ge hx, le_of_not_ge hy⟩).le
  apply supported
  intro z
  by_cases hz : z ≤ a
  · refine ⟨deriv g z - d, ?_⟩
    intro x
    rw [left z hz]
    rcases le_total x a with hx | hx
    · rw [left x hx]
      have h := hg z x
      unfold tangent at h
      linarith
    have h := hg z a
    unfold tangent at h
    rw [pa] at ha
    have hp := mul_le_mul_of_nonneg_right (slopes hg hz) (sub_nonneg.mpr hx)
    rw [pa] at hp
    linarith [cap x]
  by_cases ht : b ≤ z
  · refine ⟨deriv g z + d, ?_⟩
    intro x
    rw [right z ht]
    rcases le_total b x with hx | hx
    · rw [right x hx]
      have h := hg z x
      unfold tangent at h
      linarith
    have h := hg z b
    unfold tangent at h
    rw [pb] at hb
    have hp := mul_le_mul_of_nonpos_right (slopes hg ht) (sub_nonpos.mpr hx)
    rw [pb] at hp
    linarith [cap x]
  refine ⟨m, ?_⟩
  intro x
  rw [mid z ⟨le_of_not_ge hz, le_of_not_ge ht⟩]
  linarith [cap x]

theorem OMA.solution : type_of% @OMA.S_mo_180899_c2.main := by
  intro o F lam _ _ _ G hg L R c u bounds
  constructor
  · intro sol
    dsimp only [Solves] at sol
    have data : ∀ l, 0 < l →
        (tangent (G l) (L l) o = c l ∧ tangent (G l) (R l) o = c l ∧
          HasDerivAt c ((deriv (G l) (L l) - deriv (G l) (R l)) / 2) l) ∧
        ∀ x, u x l = reconstruct o G L R x l := by
      intro l hl
      obtain ⟨ha, hb⟩ := bounds l hl
      obtain ⟨_, dc, _, _, ⟨m, mid⟩, ext, dl, dr⟩ := sol l hl
      have left : ∀ x ∈ Icc (L l) o,
          u x l = c l + (m + deriv c l) * (x - o) := by
        intro x hx
        have h := mid x ⟨hx.1, hx.2.trans hb.le⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at h
        linarith
      have right : ∀ x ∈ Icc o (R l),
          u x l = c l + (m - deriv c l) * (x - o) := by
        intro x hx
        have h := mid x ⟨ha.le.trans hx.1, hx.2⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
        linarith
      obtain ⟨pa, ea, va⟩ := fit ha (left_mem_Icc.mpr ha.le) dl
        (ext _ (.inl le_rfl)) left
      obtain ⟨pb, eb, vb⟩ := fit hb (right_mem_Icc.mpr hb.le) dr
        (ext _ (.inr le_rfl)) right
      refine ⟨⟨ea, eb, ?_⟩, ?_⟩
      · rw [show (deriv (G l) (L l) - deriv (G l) (R l)) / 2 = deriv c l by linarith]
        exact dc.hasDerivAt
      · intro x
        unfold reconstruct
        split_ifs with h ho
        · exact ext x (h.imp LT.lt.le LT.lt.le)
        · exact va x ⟨le_of_not_gt (fun e => h (.inl e)), ho⟩
        · exact vb x ⟨le_of_not_ge ho, le_of_not_gt (fun e => h (.inr e))⟩
    exact ⟨fun l hl => (data l hl).1, fun x l hl => (data l hl).2 x⟩
  · rintro ⟨eqs, recov⟩ l hl
    obtain ⟨ha, hb⟩ := bounds l hl
    dsimp only
    obtain ⟨ea, eb, dc⟩ := eqs l hl
    have left : ∀ x ∈ Icc (L l) o, u x l = tangent (G l) (L l) x := by
      intro x hx
      rw [recov x l hl, reconstruct, if_neg, if_pos hx.2]
      exact not_or.mpr ⟨not_lt.mpr hx.1, not_lt.mpr (hx.2.trans hb.le)⟩
    have right : ∀ x ∈ Icc o (R l), u x l = tangent (G l) (R l) x := by
      intro x hx
      rcases hx.1.eq_or_lt with h | h
      · subst x
        rw [left o (right_mem_Icc.mpr ha.le), ea, eb]
      rw [recov x l hl, reconstruct, if_neg, if_neg (not_le.mpr h)]
      exact not_or.mpr ⟨not_lt.mpr (ha.le.trans hx.1), not_lt.mpr hx.2⟩
    have ext : ∀ x, x ≤ L l ∨ R l ≤ x → u x l = G l x := by
      rintro x (hx | hx)
      · rcases hx.eq_or_lt with e | e
        · subst x
          rw [left _ (left_mem_Icc.mpr ha.le)]
          simp [tangent]
        rw [recov x l hl, reconstruct, if_pos (.inl e)]
      · rcases hx.eq_or_lt with e | e
        · subst x
          rw [right _ (right_mem_Icc.mpr hb.le)]
          simp [tangent]
        rw [recov x l hl, reconstruct, if_pos (.inr e)]
    let m := deriv (G l) (L l) - deriv c l
    have pa : deriv (G l) (L l) = m + deriv c l := by unfold m; ring
    have pb : deriv (G l) (R l) = m - deriv c l := by unfold m; linarith [dc.deriv]
    have mid : ∀ x ∈ Icc (L l) (R l),
        u x l + deriv c l * |x - o| = c l + m * (x - o) := by
      intro x hx
      rcases le_total x o with h | h
      · rw [left x ⟨hx.1, h⟩, abs_of_nonpos (sub_nonpos.mpr h), ← ea]
        unfold tangent
        rw [pa]
        ring
      · rw [right x ⟨h, hx.2⟩, abs_of_nonneg (sub_nonneg.mpr h), ← eb]
        unfold tangent
        rw [pb]
        ring
    refine ⟨(left o (right_mem_Icc.mpr ha.le)).trans ea, dc.differentiableAt,
      ?_, ?_, ⟨m, mid⟩, ext, ?_, ?_⟩
    · intro x
      rw [recov x l hl, reconstruct]
      split_ifs
      · exact le_rfl
      · exact hg l hl _ _
      · exact hg l hl _ _
    · refine joined (hg l hl) ea eb pa pb ?_ ?_ mid
      · intro x hx
        rw [ext x (.inl hx), abs_of_nonpos (sub_nonpos.mpr (hx.trans ha.le))]
        ring
      · intro x hx
        rw [ext x (.inr hx), abs_of_nonneg (sub_nonneg.mpr (hb.le.trans hx))]
    · exact (affineSlopeAt (G l (L l)) (deriv (G l) (L l)) (L l) (L l)).hasDerivWithinAt.congr
        left (left _ (left_mem_Icc.mpr ha.le))
    · exact (affineSlopeAt (G l (R l)) (deriv (G l) (R l)) (R l) (R l)).hasDerivWithinAt.congr
        right (right _ (right_mem_Icc.mpr hb.le))
