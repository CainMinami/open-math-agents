import OMAStatements.S_mo_279502_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279502_c2.main) := by
  intro h
  obtain ⟨F, hc, hn, he, x, y, hxy⟩ := h 1 one_pos
  have h1 := he 1
  rw [div_self hn, div_one, show (1 + 1 : ℝ) ^ 2 / (4 * 1) = 1 by norm_num] at h1
  have hf : F 1 = 1 := by linarith
  have inv (t : ℝ) : F ((1 + t) ^ 2 / 4) = F t := by
    have e := he t
    rw [hf, div_one, mul_one, div_one] at e
    linarith
  have const (t : ℝ) : F t = F 1 := by
    let b := (1 + t) ^ 2 / 4
    have hb : 0 ≤ b := by unfold b; positivity
    have eb : F b = F t := inv t
    -- Choose a point in the level set closest to 1.
    let S := Set.Icc (0 : ℝ) (b + 1) ∩ {z | F z = F t}
    have cs : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
    have bs : b ∈ S := ⟨⟨hb, by linarith⟩, eb⟩
    obtain ⟨z, ⟨⟨hz, zu⟩, ez⟩, m⟩ := cs.exists_isMinOn ⟨b, bs⟩
      (show ContinuousOn (fun r : ℝ => |r - 1|) S by fun_prop)
    change F z = F t at ez
    rcases lt_trichotomy z 1 with l | e | g
    · let w := (1 + z) ^ 2 / 4
      have zw : z < w := by unfold w; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr l.ne)]
      have wu : w ≤ 1 := by unfold w; nlinarith
      have mw : |z - 1| ≤ |w - 1| :=
        m (show w ∈ S from ⟨⟨by linarith, by linarith⟩, (inv z).trans ez⟩)
      rw [abs_of_nonpos (sub_nonpos.mpr l.le), abs_of_nonpos (sub_nonpos.mpr wu)] at mw
      linarith
    · exact ez.symm.trans (congrArg F e)
    · let w := 2 * Real.sqrt z - 1
      have sq := Real.sq_sqrt hz
      have sr := Real.sqrt_nonneg z
      have sw : 1 < Real.sqrt z := by nlinarith
      have wl : 1 < w := by unfold w; linarith
      have wz : w < z := by
        unfold w
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr sw.ne')]
      have ew := inv w
      rw [show (1 + w) ^ 2 / 4 = z by unfold w; nlinarith] at ew
      have mw : |z - 1| ≤ |w - 1| :=
        m (show w ∈ S from ⟨⟨by linarith, by linarith⟩, ew.symm.trans ez⟩)
      rw [abs_of_pos (sub_pos.mpr g), abs_of_pos (sub_pos.mpr wl)] at mw
      linarith
  exact hxy ((const x).trans (const y).symm)
