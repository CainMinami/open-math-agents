import OMAStatements.S_mo_375339_c2

namespace OMA.S_mo_375339_c2

private def S₀ : Set (ℝ × ℝ) := {p | p.2 = 0} ∪ {(0, 1)}

private lemma S₀_affinelySelfSimilar : IsAffinelySelfSimilar S₀ := by
  intro a b c d e f hdet
  have hac : a ^ 2 + c ^ 2 ≠ 0 := by
    intro h0
    have ha : a = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    apply hdet
    rw [ha, hc]
    ring
  have hac_pos : 0 < a ^ 2 + c ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hac)
  let x₀ : ℝ := (a * b + c * d) / (a ^ 2 + c ^ 2)
  let l : ℝ := (a * d - b * c) / (a ^ 2 + c ^ 2)
  have hl : l ≠ 0 := div_ne_zero hdet hac
  let T : ℝ × ℝ → ℝ × ℝ :=
    fun p => (a * x₀ + e + l * a * p.1 - l * c * p.2, c * x₀ + f + l * c * p.1 + l * a * p.2)
  refine ⟨T, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, |l| * Real.sqrt (a ^ 2 + c ^ 2), by positivity, ?_⟩
    · intro p q hpq
      have h1 : l * a * (p.1 - q.1) - l * c * (p.2 - q.2) = 0 := by
        have := congrArg Prod.fst hpq; dsimp [T] at this; linarith
      have h2 : l * c * (p.1 - q.1) + l * a * (p.2 - q.2) = 0 := by
        have := congrArg Prod.snd hpq; dsimp [T] at this; linarith
      have hsq : l ^ 2 * (a ^ 2 + c ^ 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 0 := by
        have : (l * a * (p.1 - q.1) - l * c * (p.2 - q.2)) ^ 2 +
               (l * c * (p.1 - q.1) + l * a * (p.2 - q.2)) ^ 2 = 0 := by rw [h1, h2]; ring
        linarith
      have hcoeff : l ^ 2 * (a ^ 2 + c ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl) hac
      have hdiff : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hcoeff
      ext
      · nlinarith
      · nlinarith
    · intro q
      let u := q.1 - (a * x₀ + e)
      let v := q.2 - (c * x₀ + f)
      refine ⟨((a * u + c * v) / (l * (a ^ 2 + c ^ 2)), (-c * u + a * v) / (l * (a ^ 2 + c ^ 2))), ?_⟩
      ext <;> dsimp [T, u, v] <;> field_simp [hl, hac] <;> ring
    · intro p q
      dsimp [distSq, T]
      rw [mul_pow, sq_abs, Real.sq_sqrt (le_of_lt hac_pos)]
      ring
  · ext q
    simp only [Set.mem_image, S₀, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp | rfl, rfl⟩
      · refine ⟨(x₀ + l * p.1, 0), Or.inl rfl, ?_⟩
        ext <;> dsimp [T, aff] <;> rw [hp] <;> ring
      · refine ⟨(0, 1), Or.inr rfl, ?_⟩
        ext <;> dsimp [T, aff, x₀, l] <;> field_simp [hac] <;> ring
    · rintro ⟨p, hp | rfl, rfl⟩
      · refine ⟨((p.1 - x₀) / l, 0), Or.inl rfl, ?_⟩
        ext <;> dsimp [T, aff] <;> rw [hp] <;> field_simp [hl] <;> ring
      · refine ⟨(0, 1), Or.inr rfl, ?_⟩
        ext <;> dsimp [T, aff, x₀, l] <;> field_simp [hac] <;> ring

private lemma S₀_not_degenerate : ¬ IsDegenerate S₀ := by
  rintro (⟨α, β, γ, hne, hsub⟩ | ⟨α, β, γ, hne, hsup⟩ | ⟨α, β, γ, hne, hopen, _⟩ | ⟨v, hv, htrans⟩)
  · have h0 : α * 0 + β * 0 = γ := hsub (Or.inl rfl : ((0 : ℝ), (0 : ℝ)) ∈ S₀)
    have h1 : α * 1 + β * 0 = γ := hsub (Or.inl rfl : ((1 : ℝ), (0 : ℝ)) ∈ S₀)
    have h2 : α * 0 + β * 1 = γ := hsub (Or.inr rfl : ((0 : ℝ), (1 : ℝ)) ∈ S₀)
    rcases hne with ha | hb
    · exact ha (by linarith)
    · exact hb (by linarith)
  · have hnot : ∀ p : ℝ × ℝ, p ∉ S₀ → α * p.1 + β * p.2 = γ := by
      intro p hp
      by_contra h
      exact hp (hsup h)
    have h0 : α * 0 + β * 2 = γ := hnot (0, 2) (by simp [S₀])
    have h1 : α * 1 + β * 2 = γ := hnot (1, 2) (by simp [S₀])
    have h2 : α * 0 + β * 3 = γ := hnot (0, 3) (by simp [S₀])
    rcases hne with ha | hb
    · exact ha (by linarith)
    · exact hb (by linarith)
  · rcases hne with ha | hb
    · let x : ℝ := (γ - 2 * β) / α + (if 0 < α then 1 else -1)
      have hx : (x, (2 : ℝ)) ∈ OpenHalfPlane α β γ := by
        dsimp [OpenHalfPlane, x]
        split_ifs with hpos
        · have : α * ((γ - 2 * β) / α + 1) + β * 2 = γ + α := by field_simp [ha]; ring
          linarith
        · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
          have : α * ((γ - 2 * β) / α + -1) + β * 2 = γ - α := by field_simp [ha]; ring
          linarith
      have hmem := hopen hx
      simp [S₀] at hmem
    · let y : ℝ := (γ / β) + (if 0 < β then 2 else -2)
      have hy0 : ((0 : ℝ), y) ∈ OpenHalfPlane α β γ := by
        dsimp [OpenHalfPlane, y]
        rw [mul_zero, zero_add]
        split_ifs with hpos
        · have : β * (γ / β + 2) = γ + 2 * β := by field_simp [hb]
          linarith
        · have hneg : β < 0 := lt_of_le_of_ne (not_lt.mp hpos) hb
          have : β * (γ / β + -2) = γ - 2 * β := by field_simp [hb]; ring
          linarith
      have hmem := hopen hy0
      have hy3 : ((0 : ℝ), y + (if 0 < β then 2 else -2)) ∈ OpenHalfPlane α β γ := by
        dsimp [OpenHalfPlane] at hy0 ⊢
        split_ifs with hpos
        · linarith
        · have hneg : β < 0 := lt_of_le_of_ne (not_lt.mp hpos) hb
          linarith
      have hmem3 := hopen hy3
      simp only [S₀, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hmem hmem3
      rcases hmem with hy0' | hy1'
      · rcases hmem3 with h | h
        · split_ifs at h <;> linarith
        · have := congrArg Prod.snd h; dsimp at this; split_ifs at this <;> linarith
      · have hy1 : y = 1 := congrArg Prod.snd hy1'
        rcases hmem3 with h | h
        · split_ifs at h <;> linarith
        · have := congrArg Prod.snd h; dsimp at this; split_ifs at this <;> linarith
  · have h1 := htrans (0, 1) (Or.inr rfl) 1
    simp only [S₀, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, one_mul, zero_add] at h1
    rcases h1 with hv2 | hv0
    · have h2 := htrans (0, 1) (Or.inr rfl) 2
      simp only [S₀, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h2
      rcases h2 with h | h
      · linarith
      · have := congrArg Prod.snd h; dsimp at this; linarith
    · have hv1 : v.1 = 0 := congrArg Prod.fst hv0
      have hv2 : v.2 = 0 := by have := congrArg Prod.snd hv0; dsimp at this; linarith
      exact hv (Prod.ext hv1 hv2)

private lemma S₀_not_parabola : ¬ IsParabolaExample S₀ := by
  rintro ⟨a, b, c, d, e, f, hdet, hpar | hne | hgt | hlt⟩
  · -- S₀ = aff '' {y = x^2}: impossible since (0,0), (1,0), (2,0) ∈ S₀ are 3 collinear points
    have hmem : ∀ t : ℝ, ∃ x : ℝ, aff a b c d e f (x, x ^ 2) = (t, 0) := by
      intro t
      have ht : (t, (0 : ℝ)) ∈ S₀ := Or.inl rfl
      rw [hpar] at ht
      rcases ht with ⟨⟨x, y⟩, hxy, heq⟩
      dsimp at hxy
      exact ⟨x, by rw [← hxy]; exact heq⟩
    rcases hmem 0 with ⟨x₀, hx₀⟩
    rcases hmem 1 with ⟨x₁, hx₁⟩
    rcases hmem 2 with ⟨x₂, hx₂⟩
    have hy₀ : c * x₀ + d * x₀ ^ 2 + f = 0 := congrArg Prod.snd hx₀
    have hy₁ : c * x₁ + d * x₁ ^ 2 + f = 0 := congrArg Prod.snd hx₁
    have hy₂ : c * x₂ + d * x₂ ^ 2 + f = 0 := congrArg Prod.snd hx₂
    have h01 : x₀ ≠ x₁ := by
      intro h; rw [h] at hx₀; have := congrArg Prod.fst (hx₀.symm.trans hx₁); norm_num at this
    have h02 : x₀ ≠ x₂ := by
      intro h; rw [h] at hx₀; have := congrArg Prod.fst (hx₀.symm.trans hx₂); norm_num at this
    have h12 : x₁ ≠ x₂ := by
      intro h; rw [h] at hx₁; have := congrArg Prod.fst (hx₁.symm.trans hx₂); norm_num at this
    have hd : d = 0 := by
      have e1 : (x₁ - x₀) * (c + d * (x₁ + x₀)) = 0 := by nlinarith
      have e2 : (x₂ - x₀) * (c + d * (x₂ + x₀)) = 0 := by nlinarith
      have f1 : c + d * (x₁ + x₀) = 0 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr h01.symm)
      have f2 : c + d * (x₂ + x₀) = 0 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr h02.symm)
      have e3 : d * (x₂ - x₁) = 0 := by linarith
      exact (mul_eq_zero.mp e3).resolve_right (sub_ne_zero.mpr h12.symm)
    have hc : c = 0 := by
      have e1 : c * (x₁ - x₀) = 0 := by rw [hd] at hy₀ hy₁; linarith
      exact (mul_eq_zero.mp e1).resolve_right (sub_ne_zero.mpr h01.symm)
    apply hdet
    rw [hc, hd]
    ring
  · -- S₀ = aff '' {y ≠ x^2}: impossible since aff(0, 1), aff(0, 2), aff(0, 3) are in S₀
    -- and aff(1, 2), aff(1, 3), aff(1, 4) are in S₀, so at least two of {1,2,3} have y=0, etc.
    have hmem : ∀ x y : ℝ, y ≠ x ^ 2 → aff a b c d e f (x, y) ∈ S₀ := by
      intro x y hxy
      rw [hne]
      exact ⟨(x, y), hxy, rfl⟩
    -- Take three points (0, 1), (0, 2), (0, 3) and (1, 2), (1, 3), (1, 4):
    -- Actually even simpler: for fixed x, {y | y ≠ x^2} maps to a line minus 1 point,
    -- which can't be contained in S₀ unless its y-coordinate is identically 0, i.e. d = 0.
    -- And similarly for x varying with y = -1, c = 0!
    have hd : d = 0 := by
      have h1 := hmem 0 1 (by norm_num)
      have h2 := hmem 0 2 (by norm_num)
      have h3 := hmem 0 3 (by norm_num)
      simp only [S₀, aff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · linarith
      · linarith
      · linarith
      · have := congrArg Prod.snd h2; have := congrArg Prod.snd h3; dsimp at *; linarith
      · linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h3; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
    have hc : c = 0 := by
      have h1 := hmem 0 (-1) (by norm_num)
      have h2 := hmem 1 (-1) (by norm_num)
      have h3 := hmem 2 (-1) (by norm_num)
      simp only [S₀, aff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · linarith
      · linarith
      · linarith
      · have := congrArg Prod.snd h2; have := congrArg Prod.snd h3; dsimp at *; linarith
      · linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h3; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
    apply hdet; rw [hc, hd]; ring
  · -- S₀ = aff '' {y > x^2}
    have hmem : ∀ x y : ℝ, y > x ^ 2 → aff a b c d e f (x, y) ∈ S₀ := by
      intro x y hxy; rw [hgt]; exact ⟨(x, y), hxy, rfl⟩
    have hd : d = 0 := by
      have h1 := hmem 0 1 (by norm_num)
      have h2 := hmem 0 2 (by norm_num)
      have h3 := hmem 0 3 (by norm_num)
      simp only [S₀, aff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · linarith
      · linarith
      · linarith
      · have := congrArg Prod.snd h2; have := congrArg Prod.snd h3; dsimp at *; linarith
      · linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h3; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
    have hc : c = 0 := by
      have h1 := hmem 0 10 (by norm_num)
      have h2 := hmem 1 10 (by norm_num)
      have h3 := hmem 2 10 (by norm_num)
      simp only [S₀, aff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · linarith
      · linarith
      · linarith
      · have := congrArg Prod.snd h2; have := congrArg Prod.snd h3; dsimp at *; linarith
      · linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h3; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
    apply hdet; rw [hc, hd]; ring
  · -- S₀ = aff '' {y < x^2}
    have hmem : ∀ x y : ℝ, y < x ^ 2 → aff a b c d e f (x, y) ∈ S₀ := by
      intro x y hxy; rw [hlt]; exact ⟨(x, y), hxy, rfl⟩
    have hd : d = 0 := by
      have h1 := hmem 0 (-1) (by norm_num)
      have h2 := hmem 0 (-2) (by norm_num)
      have h3 := hmem 0 (-3) (by norm_num)
      simp only [S₀, aff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · linarith
      · linarith
      · linarith
      · have := congrArg Prod.snd h2; have := congrArg Prod.snd h3; dsimp at *; linarith
      · linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h3; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
    have hc : c = 0 := by
      have h1 := hmem 0 (-1) (by norm_num)
      have h2 := hmem 1 (-1) (by norm_num)
      have h3 := hmem 2 (-1) (by norm_num)
      simp only [S₀, aff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · linarith
      · linarith
      · linarith
      · have := congrArg Prod.snd h2; have := congrArg Prod.snd h3; dsimp at *; linarith
      · linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h3; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
      · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; dsimp at *; linarith
    apply hdet; rw [hc, hd]; ring

end OMA.S_mo_375339_c2

theorem OMA.solution : type_of% @OMA.S_mo_375339_c2.main :=
  ⟨OMA.S_mo_375339_c2.S₀,
   OMA.S_mo_375339_c2.S₀_affinelySelfSimilar,
   OMA.S_mo_375339_c2.S₀_not_degenerate,
   OMA.S_mo_375339_c2.S₀_not_parabola⟩
