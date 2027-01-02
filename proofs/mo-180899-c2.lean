import OMAStatements.S_mo_180899_c2

section
open OMA.S_mo_180899_c2 Set

private lemma affineSlopeAt {c m o x : ℝ} : HasDerivAt (fun y => c + m * (y - o)) m x := by
  simpa using (((hasDerivAt_id' x).sub_const o).const_mul m).const_add c

private lemma fit {v g : ℝ → ℝ} {a b x c m o : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b)
    (hd : HasDerivWithinAt v (deriv g x) (Icc a b) x)
    (he : v x = g x) (hv : ∀ y ∈ Icc a b, v y = c + m * (y - o)) :
    deriv g x = m ∧ tangent g x o = c ∧ ∀ y ∈ Icc a b, v y = tangent g x y := by
  unfold tangent
  rw [(uniqueDiffOn_Icc hab x hx).eq_deriv _ hd
    (affineSlopeAt.hasDerivWithinAt.congr hv (hv x hx)), ← he, hv x hx]
  exact ⟨rfl, by ring, fun y hy => by rw [hv y hy]; ring⟩

private lemma slopes {g : ℝ → ℝ} (hg : ∀ a x, g x ≤ g a + deriv g a * (x - a)) :
    Antitone (deriv g) := fun x y h =>
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hlt =>
    le_of_mul_le_mul_right (by linarith [hg x y, hg y x]) (sub_pos.2 hlt)

private lemma supported {w : ℝ → ℝ}
    (h : ∀ z, ∃ p : ℝ, ∀ x, w x ≤ w z + p * (x - z)) :
    ConcaveOn ℝ univ w := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  obtain ⟨p, hp⟩ := h (a * x + (1 - a) * y)
  dsimp
  linarith [mul_le_mul_of_nonneg_left (hp x) ha, mul_le_mul_of_nonneg_left (hp y) hb]

private lemma joined {w g : ℝ → ℝ} {a b o c m d : ℝ}
    (hg : ∀ z x, g x ≤ tangent g z x)
    (ha : tangent g a o = c) (hb : tangent g b o = c)
    (pa : deriv g a = m + d) (pb : deriv g b = m - d)
    (left : ∀ x ≤ a, w x = g x - d * (x - o))
    (right : ∀ x ≥ b, w x = g x + d * (x - o))
    (mid : ∀ x ∈ Icc a b, w x = c + m * (x - o)) :
    ConcaveOn ℝ univ w := by
  simp only [tangent, pa, pb] at hg ha hb
  have cap : ∀ x, w x ≤ c + m * (x - o) := fun x => by
    rcases le_total x a with hx | hx
    · linarith [left x hx, pa ▸ hg a x]
    rcases le_total b x with hy | hy
    · linarith [right x hy, pb ▸ hg b x]
    exact (mid x ⟨hx, hy⟩).le
  refine supported fun z => ?_
  rcases le_total z a with hz | hz
  · refine ⟨deriv g z - d, fun x => ?_⟩
    rcases le_total x a with hx | hx
    · linarith [left z hz, left x hx, hg z x]
    linarith [left z hz, cap x, hg z a,
      pa ▸ mul_le_mul_of_nonneg_right (slopes hg hz) (sub_nonneg.2 hx)]
  rcases le_total b z with ht | ht
  · refine ⟨deriv g z + d, fun x => ?_⟩
    rcases le_total b x with hx | hx
    · linarith [right z ht, right x hx, hg z x]
    linarith [right z ht, cap x, hg z b,
      pb ▸ mul_le_mul_of_nonpos_right (slopes hg ht) (sub_nonpos.2 hx)]
  exact ⟨m, fun x => by linarith [cap x, mid z ⟨hz, ht⟩]⟩

theorem OMA.solution : type_of% @OMA.S_mo_180899_c2.main := by
  intro o F lam _ _ _ G hg L R c u bounds
  constructor
  · intro sol
    have data (l) (hl : 0 < l) : (tangent (G l) (L l) o = c l ∧ tangent (G l) (R l) o = c l ∧
        HasDerivAt c ((deriv (G l) (L l) - deriv (G l) (R l)) / 2) l) ∧
        ∀ x, u x l = reconstruct o G L R x l := by
      obtain ⟨ha, hb⟩ := bounds l hl
      obtain ⟨_, dc, _, _, ⟨m, mid⟩, ext, dl, dr⟩ := sol l hl
      obtain ⟨pa, ea, va⟩ := fit (c := c l) (m := m + deriv c l) (o := o) ha ⟨le_rfl, ha.le⟩ dl
        (ext _ (.inl le_rfl)) fun x hx => by
          linear_combination mid x ⟨hx.1, hx.2.trans hb.le⟩ -
            deriv c l * abs_of_nonpos (sub_nonpos.2 hx.2)
      obtain ⟨pb, eb, vb⟩ := fit (c := c l) (m := m - deriv c l) (o := o) hb ⟨hb.le, le_rfl⟩ dr
        (ext _ (.inr le_rfl)) fun x hx => by
          linear_combination mid x ⟨ha.le.trans hx.1, hx.2⟩ -
            deriv c l * abs_of_nonneg (sub_nonneg.2 hx.1)
      refine ⟨⟨ea, eb, dc.hasDerivAt.congr_deriv (by linarith)⟩, fun x => ?_⟩
      unfold reconstruct
      split_ifs with h ho
      · exact ext x (h.imp le_of_lt le_of_lt)
      · exact va x ⟨not_lt.1 fun e => h (.inl e), ho⟩
      · exact vb x ⟨le_of_not_ge ho, not_lt.1 fun e => h (.inr e)⟩
    exact ⟨fun l hl => (data l hl).1, fun x l hl => (data l hl).2 x⟩
  · rintro ⟨eqs, recov⟩ l hl
    obtain ⟨ha, hb⟩ := bounds l hl
    obtain ⟨ea, eb, dc⟩ := eqs l hl
    have left : ∀ x ∈ Icc (L l) o, u x l = tangent (G l) (L l) x := fun x hx => by
      rw [recov x l hl, reconstruct,
        if_neg (not_or.2 ⟨hx.1.not_gt, (hx.2.trans_lt hb).asymm⟩), if_pos hx.2]
    have right : ∀ x ∈ Icc o (R l), u x l = tangent (G l) (R l) x := fun x hx => by
      rw [recov x l hl, reconstruct, if_neg (not_or.2 ⟨(ha.trans_le hx.1).asymm, hx.2.not_gt⟩)]
      split_ifs with h
      · rw [h.antisymm hx.1, ea, eb]
      rfl
    have ext : ∀ x, x ≤ L l ∨ R l ≤ x → u x l = G l x := fun x hx => by
      rw [recov x l hl, reconstruct]
      split_ifs with h k
      · rfl
      all_goals
        push Not at h
        rcases hx.imp (·.antisymm h.1) h.2.antisymm with rfl | rfl <;>
          first | linarith | simp [tangent]
    obtain ⟨m, pa⟩ : ∃ m, deriv (G l) (L l) = m + deriv c l := ⟨_, (sub_add_cancel _ _).symm⟩
    have pb : deriv (G l) (R l) = m - deriv c l := by linarith [dc.deriv]
    have mid : ∀ x ∈ Icc (L l) (R l), u x l + deriv c l * |x - o| = c l + m * (x - o) :=
      fun x hx => by
      rcases le_total x o with h | h
      · rw [left x ⟨hx.1, h⟩, abs_of_nonpos (sub_nonpos.2 h), ← ea]
        simp only [tangent, pa]
        ring
      · rw [right x ⟨h, hx.2⟩, abs_of_nonneg (sub_nonneg.2 h), ← eb]
        simp only [tangent, pb]
        ring
    dsimp only
    refine ⟨(left o ⟨ha.le, le_rfl⟩).trans ea, dc.differentiableAt, fun x => ?_,
      joined (hg l hl) ea eb pa pb
        (fun x hx => by rw [ext x (.inl hx), abs_of_nonpos (sub_nonpos.2 (hx.trans ha.le))]; ring)
        (fun x hx => by rw [ext x (.inr hx), abs_of_nonneg (sub_nonneg.2 (hb.le.trans hx))]) mid,
      ⟨m, mid⟩, ext, affineSlopeAt.hasDerivWithinAt.congr left (left _ ⟨le_rfl, ha.le⟩),
      affineSlopeAt.hasDerivWithinAt.congr right (right _ ⟨hb.le, le_rfl⟩)⟩
    rw [recov x l hl, reconstruct]
    split_ifs <;> first | rfl | exact hg l hl _ _

end
