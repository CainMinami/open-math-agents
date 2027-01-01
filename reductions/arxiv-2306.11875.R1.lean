import OMAStatements.S_arxiv_2306_11875
import Mathlib

-- Credit: @TheBeems
-- Split the coefficient problem from a compensated two-scale estimate.
-- H1 only asks for arbitrarily good matches along unbounded cutoffs, which
-- may depend on the twist. H2 contains no conjectural coefficient.
-- The local lets reproduce the statement's private definitions.
namespace OMA.R_arxiv_2306_11875_R1

open Filter
open scoped Asymptotics

lemma triangle (u v w : ℂ) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
  simpa only [dist_eq_norm] using dist_triangle u v w

-- Chaining factors in [2,4] reaches every sufficiently distant cutoff,
-- avoiding the log-periodic ambiguity of a single doubling relation.
lemma propagate (F : ℝ → ℂ) (b : ℂ) (C d : ℝ) (hc : 0 ≤ C)
    (hit : ∀ δ : ℝ, 0 < δ → ∀ T : ℝ, ∃ X : ℝ, T ≤ X ∧ ‖F X - b‖ < δ)
    (step : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 2*X ≤ Y → Y ≤ 4*X →
      ‖F X - F Y‖ ≤ C * (X ^ d - Y ^ d)) :
    ∀ᶠ X : ℝ in atTop, ‖F X - b‖ ≤ C * X ^ d := by
  obtain ⟨T, ht⟩ := eventually_atTop.1 step
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)] with X hx xp
  have chain : ∀ n : ℕ, ∀ Y : ℝ, 2*X ≤ Y → Y ≤ (n : ℝ)*X →
      ‖F X - F Y‖ ≤ C * (X ^ d - Y ^ d) := by
    intro n
    induction n with
    | zero =>
      intro Y h1 h2
      norm_num at h2
      linarith
    | succ n ih =>
      intro Y h1 h2
      rw [Nat.cast_succ, add_mul, one_mul] at h2
      by_cases hy : Y ≤ 4*X
      · exact ht X hx Y h1 hy
      have left := ih (Y/2) (by linarith) (by linarith)
      have right := ht (Y/2) (by linarith) Y (by linarith) (by linarith)
      calc
        _ ≤ ‖F X - F (Y/2)‖ + ‖F (Y/2) - F Y‖ :=
          triangle _ _ _
        _ ≤ _ := by
          rw [mul_sub] at left right ⊢
          linarith only [left, right]
  by_contra! bad
  obtain ⟨Y, hy, near⟩ := hit _ (sub_pos.mpr bad) (2*X)
  obtain ⟨n, hn⟩ := exists_nat_gt (Y / X)
  have far := chain n Y hy ((div_lt_iff₀ xp).mp hn).le
  have pos := mul_nonneg hc (Real.rpow_pos_of_pos (show 0 < Y by linarith) d).le
  rw [mul_sub] at far
  linarith only [far, pos, near, triangle (F X) (F Y) b]

lemma rescale_error (S : ℝ → ℂ) (b : ℂ) (ε C : ℝ)
    (hC : 0 ≤ C)
    (h : ∀ᶠ X : ℝ in atTop,
      ‖S X / ((X ^ (3 / 4 : ℝ) : ℝ) : ℂ) - b‖ ≤
        C * X ^ (min ε (1 / 8) - 1 / 4)) :
    (fun X : ℝ => S X - b * ((X ^ (3 / 4 : ℝ) : ℝ) : ℂ))
      =O[atTop] (fun X : ℝ => X ^ (1 / 2 + ε)) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX h1
  have hpos : 0 < X := lt_of_lt_of_le zero_lt_one h1
  let a : ℝ := X ^ (3 / 4 : ℝ)
  change ‖S X / (a : ℂ) - b‖ ≤ C * X ^ (min ε (1 / 8) - 1 / 4) at hX
  change ‖S X - b * (a : ℂ)‖ ≤ C * ‖X ^ (1 / 2 + ε)‖
  have ha : 0 < a := Real.rpow_pos_of_pos hpos _
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hnorm : ‖(a : ℂ)‖ = a := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have he : min ε (1 / 8) - 1 / 4 + 3 / 4 ≤ 1 / 2 + ε := by
    linarith [min_le_left ε (1 / 8 : ℝ)]
  calc
    ‖S X - b * (a : ℂ)‖ = ‖(S X / (a : ℂ) - b) * (a : ℂ)‖ := by
      rw [sub_mul, div_mul_cancel₀ _ ha0]
    _ = ‖S X / (a : ℂ) - b‖ * a := by rw [norm_mul, hnorm]
    _ ≤ (C * X ^ (min ε (1 / 8) - 1 / 4)) * a :=
      mul_le_mul_of_nonneg_right hX ha.le
    _ = C * X ^ (min ε (1 / 8) - 1 / 4 + 3 / 4) := by
      dsimp [a]
      rw [mul_assoc, ← Real.rpow_add hpos]
    _ ≤ C * X ^ (1 / 2 + ε) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 he) hC
    _ = C * ‖X ^ (1 / 2 + ε)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]

def H1 : Prop :=
  let gaussianI : GaussianInt := ⟨0, 1⟩
  let gaussiansInBox (lo hi : ℤ) : Finset GaussianInt :=
    ((Finset.Icc lo hi) ×ˢ (Finset.Icc lo hi)).image
      (fun p => (⟨p.1, p.2⟩ : GaussianInt))
  let residues (c : GaussianInt) : Finset GaussianInt :=
    (gaussiansInBox 0 (c.norm - 1)).image (fun d => d % c)
  let quarticSymbol (d c : GaussianInt) : ℂ := by
    classical
    exact ∑ u ∈ ({1, -1, gaussianI, -gaussianI} : Finset GaussianInt),
      if c ∣ d ^ ((c.norm.natAbs - 1) / 4) - u then (u : ℂ) else 0
  let normalizedGaussSum (c : GaussianInt) : ℂ :=
    (∑ d ∈ residues c, quarticSymbol d c *
      Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (((d : ℂ) / (c : ℂ)).re : ℂ))) /
      (Real.sqrt (c.norm : ℝ) : ℂ)
  let twistedSum (beta : GaussianInt) (ell : ℤ) (X : ℝ) : ℂ := by
    classical
    exact ∑ c ∈ (gaussiansInBox (-Int.floor X) (Int.floor X)).filter
        (fun c => Prime c ∧ (c.norm : ℝ) ≤ X ∧ (4 : GaussianInt) ∣ c - beta),
      normalizedGaussSum c * (star (c : ℂ) / (‖(c : ℂ)‖ : ℂ)) ^ ell *
        (Real.log (c.norm : ℝ) : ℂ)
  ∀ beta : GaussianInt, (beta = 1 ∨ beta = 1 + (1 + gaussianI) ^ 3) →
    ∃ b : ℂ, b ≠ 0 ∧ ∀ ell : ℤ, ∀ δ : ℝ, 0 < δ → ∀ T : ℝ, ∃ X : ℝ, T ≤ X ∧
      ‖twistedSum beta ell X / ((X ^ (3 / 4 : ℝ) : ℝ) : ℂ) -
        (if ell = 0 then b else if ell = 1 then -star b else 0)‖ < δ

def H2 : Prop :=
  let gaussianI : GaussianInt := ⟨0, 1⟩
  let gaussiansInBox (lo hi : ℤ) : Finset GaussianInt :=
    ((Finset.Icc lo hi) ×ˢ (Finset.Icc lo hi)).image
      (fun p => (⟨p.1, p.2⟩ : GaussianInt))
  let residues (c : GaussianInt) : Finset GaussianInt :=
    (gaussiansInBox 0 (c.norm - 1)).image (fun d => d % c)
  let quarticSymbol (d c : GaussianInt) : ℂ := by
    classical
    exact ∑ u ∈ ({1, -1, gaussianI, -gaussianI} : Finset GaussianInt),
      if c ∣ d ^ ((c.norm.natAbs - 1) / 4) - u then (u : ℂ) else 0
  let normalizedGaussSum (c : GaussianInt) : ℂ :=
    (∑ d ∈ residues c, quarticSymbol d c *
      Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (((d : ℂ) / (c : ℂ)).re : ℂ))) /
      (Real.sqrt (c.norm : ℝ) : ℂ)
  let twistedSum (beta : GaussianInt) (ell : ℤ) (X : ℝ) : ℂ := by
    classical
    exact ∑ c ∈ (gaussiansInBox (-Int.floor X) (Int.floor X)).filter
        (fun c => Prime c ∧ (c.norm : ℝ) ≤ X ∧ (4 : GaussianInt) ∣ c - beta),
      normalizedGaussSum c * (star (c : ℂ) / (‖(c : ℂ)‖ : ℂ)) ^ ell *
        (Real.log (c.norm : ℝ) : ℂ)
  ∀ beta : GaussianInt, (beta = 1 ∨ beta = 1 + (1 + gaussianI) ^ 3) →
    ∀ ε : ℝ, 0 < ε → ∀ ell : ℤ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 2*X ≤ Y → Y ≤ 4*X →
        ‖twistedSum beta ell X / ((X ^ (3 / 4 : ℝ) : ℝ) : ℂ) -
          twistedSum beta ell Y / ((Y ^ (3 / 4 : ℝ) : ℝ) : ℂ)‖ ≤
          C * (X ^ (min ε (1 / 8) - 1 / 4) - Y ^ (min ε (1 / 8) - 1 / 4))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2306_11875.main := by
  intro hits steps beta hb
  obtain ⟨b, bn, hit⟩ := hits beta hb
  refine ⟨b, bn, ?_⟩
  intro ε he ell
  obtain ⟨C, hc, st⟩ := steps beta hb ε he ell
  have estimate := propagate _ _ _ _ hc (hit ell) st
  exact rescale_error _ (if ell = 0 then b else if ell = 1 then -star b else 0) ε C hc estimate

end OMA.R_arxiv_2306_11875_R1
