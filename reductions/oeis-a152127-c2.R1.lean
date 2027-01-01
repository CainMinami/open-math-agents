import OMAStatements.S_oeis_a152127_c2

/-!
# A152127 from the ordinary cousin-pair count

Source: https://oeis.org/A152127 and https://oeis.org/A152052
Credit: @thatoneguy006
Credit: @perturbedmuffin for the partial summation and scaling observation in note 3420190.
Statement: @prbuckley

No twin-prime comparison is needed. The same positive constant occurs
in both unweighted counts and cancels. H4 remains an open prime-pair
asymptotic. The other inputs are finite summation and general limit laws.
-/

namespace OMA.R_oeis_a152127_c2_R1

open OMA.S_oeis_a152127_c2 Filter
open scoped Topology

/-- Each starting prime p below X is counted X-1-p times in the sum of
strict prefix counts. The endpoint X = 10^n is never prime. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let X : ℕ := 10 ^ n
    (pairSum n : ℝ) + 2 * (∑ i ∈ Finset.range X, (pairCount i : ℝ)) =
      (2 * (X : ℝ) + 2) * (pairCount X : ℝ)

/-- The prefix average for growth of order cX/log²X with a limiting constant. -/
def H2 : Prop :=
  ∀ (F : ℕ → ℕ) (c : ℝ), 0 < c →
    Tendsto (fun X : ℕ => (F X : ℝ) * Real.log X ^ 2 / X) atTop (𝓝 c) →
    Tendsto (fun X : ℕ => (∑ i ∈ Finset.range X, (F i : ℝ)) /
      ((X : ℝ) * F X)) atTop (𝓝 (1 / 2 : ℝ))

/-- Change of scale from X to X². -/
def H3 : Prop :=
  ∀ (F : ℕ → ℕ) (c : ℝ), 0 < c →
    Tendsto (fun X : ℕ => (F X : ℝ) * Real.log X ^ 2 / X) atTop (𝓝 c) →
    Tendsto (fun X : ℕ => (X : ℝ) * F X / F (X * X)) atTop (𝓝 (4 : ℝ))

/-- Only the existence of a positive coefficient is needed. -/
def H4 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun X : ℕ => (pairCount X : ℝ) * Real.log X ^ 2 / X) atTop (𝓝 c)

lemma normalize (x a b s w : ℝ) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hs : w + 2 * s = (2 * x + 2) * a) :
    (2 + 2 * x⁻¹ - 2 * (s / (x * a))) / 4 * (x * a / b) = w / 4 / b := by
  rw [show w = (2 * x + 2) * a - 2 * s by linarith]
  field_simp
  <;> ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a152127_c2.main := by
  intro partialSum mean scale h
  obtain ⟨c, hc, asymp⟩ := h
  have grow : Tendsto (fun n : ℕ => (10 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have small : Tendsto (fun n : ℕ => (((10 : ℕ) ^ n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp grow)
  have avg := (mean pairCount c hc asymp).comp grow
  have ratio := (scale pairCount c hc asymp).comp grow
  have lim := ((((small.const_mul 2).const_add 2).sub (avg.const_mul 2)).div_const 4).mul ratio
  rw [show (2 + 2 * (0 : ℝ) - 2 * (1 / 2)) / 4 * 4 = 1 by norm_num] at lim
  have positive (X : ℕ) (hX : 4 ≤ X) : 0 < (pairCount X : ℝ) := by
    have hnat : 0 < pairCount X := by
      refine Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨?_, by decide⟩⟩
      exact Finset.mem_range.mpr (by omega)
    exact_mod_cast hnat
  apply lim.congr'
  filter_upwards [grow.eventually (eventually_ge_atTop 4)] with n hn
  change 4 ≤ (10 : ℕ) ^ n at hn
  rw [two_mul n, pow_add]
  have hsq : 4 ≤ (10 : ℕ)^n * 10^n := by nlinarith
  exact normalize (((10 : ℕ)^n : ℕ) : ℝ) _ _ _ _ (by positivity) (positive _ hn) (positive _ hsq) (partialSum n)

end OMA.R_oeis_a152127_c2_R1
