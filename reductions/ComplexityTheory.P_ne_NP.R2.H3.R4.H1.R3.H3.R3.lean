import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3
-- Length-doubling PRG / 2x-expanding one-way function seed-recovery hardness against 2^t-padded
-- machines to length-preserving erasing-map inversion hardness.

/-!
# Length-doubling expanding OWF (PRG seed recovery) to erasing-map inversion

Given a polynomial-time length-doubling function `G : List Bool → List Bool`
(`∀ s, (G s).length = 2 * s.length`) whose seed recovery is hard for every polynomial-time
machine given `2^t` unary padding (`9 * (|s| + 1) ≤ t^4`), define the erasing map `F` on
strings of length `3 * b` (`b > 0`):
split `v = u ++ w` where `u = v.take (2 * b)` and `w = v.drop (2 * b)`.
If `u` begins with `[true, false]`, `w` begins with `true`, and `G w.tail = u.drop 2`,
erase `w` to `false^b` (output `u ++ false^b`); otherwise output `false^(|v|)`.

Because `F v` always has `false` at position `2 * b`, `F (F v) = false^(|v|)` identically.
For every seed `s`, `v := (true :: false :: G s) ++ (true :: s)` has length `3 * (|s| + 1)`
and maps under `F` to `img := (true :: false :: G s) ++ false^(|s| + 1)`, while any preimage
`v'` with `F v' = img` satisfies `v'.drop (2*(|s|+1)) = true :: s'` with `G s' = G s`,
so any `2^t`-padded inverter of `F` recovers a valid seed for `G`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R3

open ComplexityTheory

/-- Length-doubling expanding OWF / PRG whose seed recovery is hard for `2^t`-padded polytime machines. -/
def H1 : Prop :=
  ∃ G : List Bool → List Bool, IsPolyTime G ∧ (∀ s, (G s).length = 2 * s.length) ∧
    ¬ ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
      ∀ t : ℕ, ∀ s : List Bool, (16 ≤ t ∧ 9 * (s.length + 1) ≤ t ^ 4) →
        G (inv ((List.replicate t false, List.replicate (2 ^ t) false), G s)) = G s

/-- Machine closure for the erasing map `F` and for wrapping an inverter of `F` into a seed inverter of `G`. -/
def H2 : Prop :=
  (∀ G : List Bool → List Bool, IsPolyTime G →
    IsPolyTime (fun v : List Bool =>
      let b := v.length / 3
      let u := v.take (2 * b)
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ u.headD false = true ∧ u.tail.headD true = false ∧
          w.headD false = true ∧ G w.tail = u.drop 2 then
        u ++ List.replicate b false
      else List.replicate v.length false)) ∧
  (∀ g : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime g →
    IsPolyTime (fun q : (List Bool × List Bool) × List Bool =>
      let b := q.2.length / 2 + 1
      let img := true :: false :: q.2 ++ List.replicate b false
      (g (q.1, img)).drop (2 * b + 1)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3.H3 := by
  rintro ⟨G, hG, hlen, hhard⟩ ⟨hF_poly, hWrap_poly⟩
  let F : List Bool → List Bool := fun v =>
    let b := v.length / 3
    let u := v.take (2 * b)
    let w := v.drop (2 * b)
    if v.length = 3 * b ∧ 0 < b ∧ u.headD false = true ∧ u.tail.headD true = false ∧
        w.headD false = true ∧ G w.tail = u.drop 2 then
      u ++ List.replicate b false
    else List.replicate v.length false
  have hFlen : ∀ v, (F v).length = v.length := by
    intro v
    dsimp only [F]
    split_ifs with h
    · simp only [List.length_append, List.length_take, List.length_replicate]; omega
    · simp
  have hF2 : ∀ v, F (F v) = List.replicate v.length false := by
    intro v
    have hlenFv := hFlen v
    have hneg : ∀ y : List Bool,
        y.drop (2 * (y.length / 3)) = List.replicate (y.length - 2 * (y.length / 3)) false →
        F y = List.replicate y.length false := by
      intro y hdrop
      dsimp only [F]
      rw [if_neg]
      rintro ⟨h3, hb, _, _, hw, _⟩
      rw [hdrop, show y.length - 2 * (y.length / 3) = y.length / 3 by omega] at hw
      cases hb_eq : y.length / 3 with
      | zero => omega
      | succ k => rw [hb_eq, List.replicate_succ, List.headD_cons] at hw; exact Bool.false_ne_true hw
    have hdropFv : (F v).drop (2 * ((F v).length / 3)) =
        List.replicate ((F v).length - 2 * ((F v).length / 3)) false := by
      rw [hlenFv]
      dsimp only [F]
      split_ifs with h
      · have htk_len : (v.take (2 * (v.length / 3))).length = 2 * (v.length / 3) := by
          simp [List.length_take]; omega
        rw [List.drop_left' htk_len]
        congr 1; omega
      · rw [List.drop_replicate]
    rw [hneg (F v) hdropFv, hlenFv]
  refine ⟨F, hF_poly G hG, ⟨hFlen, hF2, ?_⟩, ?_⟩
  · intro v
    dsimp only [F]
    split_ifs with h
    · right; exact ⟨v.length / 3, h.2.1, h.1, rfl⟩
    · left; rfl
  · rintro ⟨g, hg, hginv⟩
    apply hhard
    refine ⟨fun q =>
      let b := q.2.length / 2 + 1
      let img := true :: false :: q.2 ++ List.replicate b false
      (g (q.1, img)).drop (2 * b + 1), hWrap_poly g hg, ?_⟩
    intro t s ⟨ht, hs⟩
    dsimp only
    let b := s.length + 1
    have hGs_len : (G s).length = 2 * s.length := hlen s
    have hb_eq : (G s).length / 2 + 1 = b := by dsimp only [b]; omega
    let img := true :: false :: G s ++ List.replicate b false
    let v0 := (true :: false :: G s) ++ (true :: s)
    have hu_len : (true :: false :: G s).length = 2 * b := by
      simp only [List.length_cons, hGs_len, b]; omega
    have hv0_len : v0.length = 3 * b := by
      simp only [v0, List.length_append, hu_len, List.length_cons, b]; omega
    have himg_len : img.length = 3 * b := by
      have himg_eq : img = (true :: false :: G s) ++ List.replicate b false := rfl
      rw [himg_eq, List.length_append, hu_len, List.length_replicate]; omega
    have hFv0 : F v0 = img := by
      dsimp only [F]
      have hdiv : v0.length / 3 = b := by omega
      rw [hdiv]
      have hu : v0.take (2 * b) = true :: false :: G s := by
        simp only [v0]; rw [List.take_left' hu_len]
      have hw : v0.drop (2 * b) = true :: s := by
        simp only [v0]; rw [List.drop_left' hu_len]
      rw [if_pos ⟨hv0_len, by omega, by rw [hu]; rfl, by rw [hu]; rfl, by rw [hw]; rfl, by rw [hw, hu]; rfl⟩, hu]
    have h3img : 3 * img.length ≤ t ^ 4 := by rw [himg_len]; omega
    have hFg := hginv t img ⟨ht, h3img⟩ ⟨v0, hFv0⟩
    set w' := g ((List.replicate t false, List.replicate (2 ^ t) false), img)
    have hw'_len : w'.length = 3 * b := by
      have := hFlen w'; rw [hFg, himg_len] at this; exact this.symm
    have hdiv' : w'.length / 3 = b := by omega
    have himg_ne_zero : img ≠ List.replicate img.length false := by
      intro heq
      have h0 := congrArg (fun l => l.headD false) heq
      have h1 : img.headD false = true := rfl
      have h2 : (List.replicate img.length false).headD false = false := by
        rw [himg_len]
        have : 3 * b = (3 * b - 1) + 1 := by omega
        rw [this, List.replicate_succ, List.headD_cons]
      rw [h1, h2] at h0
      exact Bool.false_ne_true h0.symm
    have hcond : w'.length = 3 * b ∧ 0 < b ∧ (w'.take (2 * b)).headD false = true ∧
        (w'.take (2 * b)).tail.headD true = false ∧ (w'.drop (2 * b)).headD false = true ∧
        G (w'.drop (2 * b)).tail = (w'.take (2 * b)).drop 2 := by
      by_contra hnc
      have hzero : F w' = List.replicate w'.length false := by
        dsimp only [F]; rw [hdiv']; exact if_neg hnc
      rw [hFg, hw'_len, ← himg_len] at hzero
      exact himg_ne_zero hzero
    have htk2' : w'.take (2 * b) = true :: false :: G s := by
      have h1 : F w' = w'.take (2 * b) ++ List.replicate b false := by
        dsimp only [F]; rw [hdiv']; exact if_pos hcond
      rw [hFg] at h1
      have h2 := congrArg (List.take (2 * b)) h1
      have hlenR : (w'.take (2 * b)).length = 2 * b := by simp only [List.length_take, hw'_len]; omega
      have himg_eq : img = (true :: false :: G s) ++ List.replicate b false := rfl
      rw [himg_eq, List.take_left' hu_len, List.take_left' hlenR] at h2
      exact h2.symm
    have htail_eq : (w'.drop (2 * b)).tail = w'.drop (2 * b + 1) := by
      rw [List.tail_drop]
    have hG_eq := hcond.2.2.2.2.2
    rw [htail_eq, htk2'] at hG_eq
    simp only [List.drop_succ_cons, List.drop_zero] at hG_eq
    simpa only [hb_eq] using hG_eq

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R3
