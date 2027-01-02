import OMAStatements.S_mo_508977_c2

open OMA.S_mo_508977_c2

noncomputable section

private def hits (c : Point) (r : ℝ) (l : List Point) : ℕ :=
  (l.filter fun x => decide (radiusSq (x - c) = r ^ 2)).length

private lemma joinHits (c : Point) (r : ℝ) (a b : List Point) :
    hits c r (a ++ b) = hits c r a + hits c r b := by
  simp [hits, List.filter_append]

private lemma bound (c : Point) (r : ℝ) (x : Point) :
    hits c r (opposites x) ≤ if radiusSq x = r ^ 2 - radiusSq c then 2 else 1 := by
  have h : radiusSq (x - c) + radiusSq (-x - c) = 2 * (radiusSq x + radiusSq c) := by
    simp [radiusSq]
    ring
  by_cases a : radiusSq (x - c) = r ^ 2
  · by_cases b : radiusSq (-x - c) = r ^ 2
    · have e : radiusSq x = r ^ 2 - radiusSq c := by linarith
      simp [hits, opposites, a, b, e]
    · simp [hits, opposites, a, b]
      split <;> omega
  · by_cases b : radiusSq (-x - c) = r ^ 2 <;> simp [hits, opposites, a, b] <;> split <;> omega

private lemma group2 (c : Point) (r : ℝ) (x y : Point) (hxy : radiusSq x ≠ radiusSq y) :
    hits c r (opposites x ++ opposites y) ≤ 3 := by
  simp only [joinHits]
  have bx := bound c r x
  have byy := bound c r y
  grind

private lemma group3 (c : Point) (r : ℝ) (x y z : Point) (hxy : radiusSq x ≠ radiusSq y) (hxz : radiusSq x ≠ radiusSq z) (hyz : radiusSq y ≠ radiusSq z) :
    hits c r (opposites x ++ opposites y ++ opposites z) ≤ 4 := by
  simp only [joinHits]
  have bx := bound c r x
  have byy := bound c r y
  have bz := bound c r z
  grind


set_option maxHeartbeats 1000000 in

private lemma total (c : Point) (r : ℝ) : hits c r projectedD5 ≤ 29 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have hlo : 2 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < 3 := by nlinarith
  have c0 : col 0 = (1, phi, 0) := rfl
  have c1 : col 1 = (phi, 0, 1) := rfl
  have c2 : col 2 = (0, 1, phi) := rfl
  have c3 : col 3 = (-1, phi, 1) := rfl
  have c4 : col 4 = (phi, -1, 0) := rfl
  have g0 : hits c r (opposites (col 0 + col 1) ++ opposites (col 0 - col 1) ++ opposites (col 0 + col 3)) ≤ 4 := by
    apply group3 <;>
      simp only [radiusSq, c0, c1, c3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, phi] <;>
      intro he <;>
      linarith only [hs, hlo, hhi, he]
  have g1 : hits c r (opposites (col 0 + col 2) ++ opposites (col 0 - col 2) ++ opposites (col 0 - col 3)) ≤ 4 := by
    apply group3 <;>
      simp only [radiusSq, c0, c2, c3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, phi] <;>
      intro he <;>
      linarith only [hs, hlo, hhi, he]
  have g2 : hits c r (opposites (col 0 + col 4) ++ opposites (col 1 + col 2)) ≤ 3 := by
    apply group2
    simp only [radiusSq, c0, c1, c2, c4, Prod.fst_add, Prod.snd_add, phi]
    intro he
    linarith only [hs, hlo, hhi, he]
  have g3 : hits c r (opposites (col 0 - col 4) ++ opposites (col 1 - col 2)) ≤ 3 := by
    apply group2
    simp only [radiusSq, c0, c1, c2, c4, Prod.fst_sub, Prod.snd_sub, phi]
    intro he
    linarith only [hs, hlo, hhi, he]
  have g4 : hits c r (opposites (col 1 + col 3) ++ opposites (col 1 - col 3)) ≤ 3 := by
    apply group2
    simp only [radiusSq, c1, c3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, phi]
    intro he
    linarith only [hs, hlo, hhi, he]
  have g5 : hits c r (opposites (col 1 + col 4) ++ opposites (col 1 - col 4)) ≤ 3 := by
    apply group2
    simp only [radiusSq, c1, c4, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, phi]
    intro he
    linarith only [hs, hlo, hhi, he]
  have g6 : hits c r (opposites (col 2 + col 3) ++ opposites (col 2 - col 3)) ≤ 3 := by
    apply group2
    simp only [radiusSq, c2, c3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, phi]
    intro he
    linarith only [hs, hlo, hhi, he]
  have g7 : hits c r (opposites (col 2 + col 4) ++ opposites (col 2 - col 4)) ≤ 3 := by
    apply group2
    simp only [radiusSq, c2, c4, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, phi]
    intro he
    linarith only [hs, hlo, hhi, he]
  have g8 : hits c r (opposites (col 3 + col 4) ++ opposites (col 3 - col 4)) ≤ 3 := by
    apply group2
    simp only [radiusSq, c3, c4, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, phi]
    intro he
    linarith only [hs, hlo, hhi, he]
  unfold projectedD5
  simp only [joinHits] at *
  omega

theorem OMA.solution : type_of% @OMA.S_mo_508977_c2.main := by
  constructor
  · rintro V hV hmem ⟨c, r, hr⟩
    let L := projectedD5.filter fun x => decide (radiusSq (x - c) = r ^ 2)
    have sub : V ⊆ L.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem x hx, decide_eq_true (hr x hx)⟩)
    have h := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
    have t := total c r
    change V.card ≤ hits c r projectedD5 at h
    omega
  · norm_num [angle]
