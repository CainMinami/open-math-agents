import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3
-- Length-preserving OWF inversion hardness against 2^t-padded machines to
-- length-preserving erasing-map inversion hardness.

/-!
# Length-preserving OWF inversion to erasing-map inversion

Given a polynomial-time length-preserving function `f : List Bool → List Bool`
(`∀ x, (f x).length = x.length`) that no polynomial-time machine with `2^t` unary padding
inverts on every `f x` satisfying `9 * (|x| + 1) ≤ t^4`, define the erasing map `F` on
strings of length `3 * b` (`b > 0`):
split `v = u₁ ++ u₂ ++ w` into three `b`-bit blocks; if `u₁ = true^b`, `u₂ = false :: y`,
`w = true :: z`, and `f z = y`, erase `w` to `false^b` (output `u₁ ++ u₂ ++ false^b`);
otherwise output `false^(|v|)`.

Because `F v` always has `false` at position `2 * b`, `F (F v) = false^(|v|)` identically.
For every `x`, `v := true^(n+1) ++ (false :: f x) ++ (true :: x)` maps under `F` to
`img := true^(n+1) ++ (false :: f x) ++ false^(n+1)` (`|img| = 3 * (n + 1)`), and any
`v'` with `F v' = img` must satisfy `v'.drop (2*(n+1)) = true :: z` with `f z = f x`,
so any `2^t`-padded inverter for `F` immediately inverts `f`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R2

open ComplexityTheory

/-- Length-preserving OWF hard to invert for `2^t`-padded polynomial-time machines. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ (∀ x, (f x).length = x.length) ∧
    ¬ ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
      ∀ t : ℕ, ∀ x : List Bool, (16 ≤ t ∧ 9 * (x.length + 1) ≤ t ^ 4) →
        f (inv ((List.replicate t false, List.replicate (2 ^ t) false), f x)) = f x

/-- Machine closure for the erasing map `F` and for wrapping an inverter of `F` into an inverter of `f`. -/
def H2 : Prop :=
  (∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun v : List Bool =>
      let b := v.length / 3
      let u1 := v.take b
      let u2 := (v.drop b).take b
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ u1 = List.replicate b true ∧
          u2.headD true = false ∧ w.headD false = true ∧ f w.tail = u2.tail then
        v.take (2 * b) ++ List.replicate b false
      else List.replicate v.length false)) ∧
  (∀ g : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime g →
    IsPolyTime (fun q : (List Bool × List Bool) × List Bool =>
      let b := q.2.length + 1
      let img := List.replicate b true ++ (false :: q.2) ++ List.replicate b false
      (g (q.1, img)).drop (2 * b + 1)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3.H3 := by
  rintro ⟨f, hf, hlen, hhard⟩ ⟨hF_poly, hWrap_poly⟩
  let F : List Bool → List Bool := fun v =>
    let b := v.length / 3
    let u1 := v.take b
    let u2 := (v.drop b).take b
    let w := v.drop (2 * b)
    if v.length = 3 * b ∧ 0 < b ∧ u1 = List.replicate b true ∧
        u2.headD true = false ∧ w.headD false = true ∧ f w.tail = u2.tail then
      v.take (2 * b) ++ List.replicate b false
    else List.replicate v.length false
  have hFlen : ∀ v, (F v).length = v.length := by
    intro v
    dsimp only [F]
    split_ifs with h
    · simp only [List.length_append, List.length_take, List.length_replicate]
      omega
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
  refine ⟨F, hF_poly f hf, ⟨hFlen, hF2, ?_⟩, ?_⟩
  · intro v
    dsimp only [F]
    split_ifs with h
    · right; exact ⟨v.length / 3, h.2.1, h.1, rfl⟩
    · left; rfl
  · rintro ⟨g, hg, hginv⟩
    apply hhard
    refine ⟨fun q =>
      let b := q.2.length + 1
      let img := List.replicate b true ++ (false :: q.2) ++ List.replicate b false
      (g (q.1, img)).drop (2 * b + 1), hWrap_poly g hg, ?_⟩
    intro t x ⟨ht, hx⟩
    dsimp only
    let b := x.length + 1
    have hfx_len : (f x).length = x.length := hlen x
    have hb_eq : (f x).length + 1 = b := by dsimp only [b]; omega
    let img := List.replicate b true ++ (false :: f x) ++ List.replicate b false
    let v0 := List.replicate b true ++ (false :: f x) ++ (true :: x)
    have hv0_len : v0.length = 3 * b := by
      simp only [v0, List.length_append, List.length_replicate, List.length_cons, hfx_len, b]; omega
    have himg_len : img.length = 3 * b := by
      simp only [img, List.length_append, List.length_replicate, List.length_cons, hfx_len, b]; omega
    have hFv0 : F v0 = img := by
      dsimp only [F]
      have hdiv : v0.length / 3 = b := by omega
      rw [hdiv]
      have hu1 : v0.take b = List.replicate b true := by
        simp only [v0, List.append_assoc]
        rw [List.take_left' (List.length_replicate)]
      have hu2 : (v0.drop b).take b = false :: f x := by
        simp only [v0, List.append_assoc]
        rw [List.drop_left' (List.length_replicate),
            List.take_left' (by simp [hfx_len, b])]
      have hw : v0.drop (2 * b) = true :: x := by
        have hlen2 : (List.replicate b true ++ (false :: f x)).length = 2 * b := by
          simp [hfx_len, b]; omega
        simp only [v0]
        rw [List.drop_left' hlen2]
      have htk2 : v0.take (2 * b) = List.replicate b true ++ (false :: f x) := by
        have hlen2 : (List.replicate b true ++ (false :: f x)).length = 2 * b := by
          simp [hfx_len, b]; omega
        simp only [v0]
        rw [List.take_left' hlen2]
      rw [if_pos ⟨hv0_len, by omega, hu1, by rw [hu2]; rfl, by rw [hw]; rfl, by rw [hw, hu2]; rfl⟩, htk2]
    have h3img : 3 * img.length ≤ t ^ 4 := by rw [himg_len]; omega
    have hFg := hginv t img ⟨ht, h3img⟩ ⟨v0, hFv0⟩
    set w' := g ((List.replicate t false, List.replicate (2 ^ t) false), img)
    have hw'_len : w'.length = 3 * b := by
      have := hFlen w'; rw [hFg, himg_len] at this; exact this.symm
    have hdiv' : w'.length / 3 = b := by omega
    have himg_ne_zero : img ≠ List.replicate img.length false := by
      intro heq
      have h0 := congrArg (fun l => l.headD false) heq
      have h1 : img.headD false = true := by
        simp only [img, b, List.replicate_succ, List.cons_append, List.headD_cons]
      have h2 : (List.replicate img.length false).headD false = false := by
        rw [himg_len]
        have : 3 * b = (3 * b - 1) + 1 := by omega
        rw [this, List.replicate_succ, List.headD_cons]
      rw [h1, h2] at h0
      exact Bool.false_ne_true h0.symm
    have hcond : w'.length = 3 * b ∧ 0 < b ∧ w'.take b = List.replicate b true ∧
        ((w'.drop b).take b).headD true = false ∧ (w'.drop (2 * b)).headD false = true ∧
        f (w'.drop (2 * b)).tail = ((w'.drop b).take b).tail := by
      by_contra hnc
      have hzero : F w' = List.replicate w'.length false := by
        dsimp only [F]; rw [hdiv']; exact if_neg hnc
      rw [hFg, hw'_len, ← himg_len] at hzero
      exact himg_ne_zero hzero
    have htk2' : w'.take (2 * b) = List.replicate b true ++ (false :: f x) := by
      have h1 : F w' = w'.take (2 * b) ++ List.replicate b false := by
        dsimp only [F]; rw [hdiv']; exact if_pos hcond
      rw [hFg] at h1
      have h2 := congrArg (List.take (2 * b)) h1
      have hlenL : (List.replicate b true ++ (false :: f x)).length = 2 * b := by
        simp [hfx_len, b]; omega
      have hlenR : (w'.take (2 * b)).length = 2 * b := by simp only [List.length_take, hw'_len]; omega
      simp only [img] at h2
      rw [List.take_left' hlenL, List.take_left' hlenR] at h2
      exact h2.symm
    have hu2' : (w'.drop b).take b = false :: f x := by
      have h1 : (w'.take (2 * b)).drop b = (w'.drop b).take b := by
        rw [List.drop_take]; congr 1; omega
      rw [← h1, htk2', List.drop_left' (List.length_replicate)]
    have htail_eq : (w'.drop (2 * b)).tail = w'.drop (2 * b + 1) := by
      rw [List.tail_drop]
    have hf_eq := hcond.2.2.2.2.2
    rw [htail_eq, hu2', List.tail_cons] at hf_eq
    simpa only [hb_eq] using hf_eq

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R2
