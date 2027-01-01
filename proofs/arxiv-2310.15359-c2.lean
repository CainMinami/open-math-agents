import OMAStatements.S_arxiv_2310_15359_c2
import Mathlib

namespace KC1Traffic

open OMA.S_arxiv_2310_15359_c2

/-- Monotonicity in the left state, in the variables `a = f' u`, `a' = f' u'`, `c = f' v`. -/
lemma key1 (a a' c : ℝ) (h1 : a' ≤ a) (ha : a ≤ 1) (ha' : -1 ≤ a') (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    0 ≤ (a ^ 2 - a' ^ 2) / 2 + max |a| |c| * (a - c) - max |a'| |c| * (a' - c) := by
  rcases max_cases |a| |c| with ⟨m1, n1⟩ | ⟨m1, n1⟩ <;> rw [m1] <;>
  rcases max_cases |a'| |c| with ⟨m2, n2⟩ | ⟨m2, n2⟩ <;> rw [m2] <;>
  rcases le_total 0 a with p | p <;>
  simp only [abs_of_nonneg, abs_of_nonpos, p] at n1 n2 ⊢ <;>
  rcases le_total 0 a' with q | q <;>
  simp only [abs_of_nonneg, abs_of_nonpos, q] at n1 n2 ⊢ <;>
  rcases le_total 0 c with r | r <;>
  simp only [abs_of_nonneg, abs_of_nonpos, r] at n1 n2 ⊢ <;>
  nlinarith

/-- Monotonicity in the right state, in the variables `a = f' u`, `c = f' v`, `c' = f' v'`. -/
lemma key2 (a c c' : ℝ) (h1 : c' ≤ c) (hc : c ≤ 1) (hc' : -1 ≤ c') (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ -(c ^ 2 - c' ^ 2) / 2 - max |a| |c| * (a - c) + max |a| |c'| * (a - c') := by
  rcases max_cases |a| |c| with ⟨m1, n1⟩ | ⟨m1, n1⟩ <;> rw [m1] <;>
  rcases max_cases |a| |c'| with ⟨m2, n2⟩ | ⟨m2, n2⟩ <;> rw [m2] <;>
  rcases le_total 0 a with p | p <;>
  simp only [abs_of_nonneg, abs_of_nonpos, p] at n1 n2 ⊢ <;>
  rcases le_total 0 c with q | q <;>
  simp only [abs_of_nonneg, abs_of_nonpos, q] at n1 n2 ⊢ <;>
  rcases le_total 0 c' with r | r <;>
  simp only [abs_of_nonneg, abs_of_nonpos, r] at n1 n2 ⊢ <;>
  nlinarith

lemma telescope (g : ℕ → ℝ) : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (g (j - 1) - g j) = g 0 - g n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), telescope g n]
    simp

end KC1Traffic

open OMA.S_arxiv_2310_15359_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    unfold llf
    ring
  · intro u u' v h0 h1 h2 h3 h4
    have k := KC1Traffic.key1 (1 - 2 * u) (1 - 2 * u') (1 - 2 * v) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have e : llf u' v - llf u v = ((((1 - 2 * u) ^ 2 - (1 - 2 * u') ^ 2) / 2
        + max |1 - 2 * u| |1 - 2 * v| * ((1 - 2 * u) - (1 - 2 * v))
        - max |1 - 2 * u'| |1 - 2 * v| * ((1 - 2 * u') - (1 - 2 * v)))) / 4 := by
      unfold llf f; ring
    linarith
  · intro u v v' h0 h1 h2 h3 h4
    have k := KC1Traffic.key2 (1 - 2 * u) (1 - 2 * v) (1 - 2 * v') (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have e : llf u v - llf u v' = ((-((1 - 2 * v) ^ 2 - (1 - 2 * v') ^ 2) / 2
        - max |1 - 2 * u| |1 - 2 * v| * ((1 - 2 * u) - (1 - 2 * v))
        + max |1 - 2 * u| |1 - 2 * v'| * ((1 - 2 * u) - (1 - 2 * v')))) / 4 := by
      unfold llf f; ring
    linarith
  · intro N dx ρ gL gR hN hdx
    have h : ∀ j ∈ Finset.Icc 1 N, dx j * fFV N dx ρ gL gR j =
        iflux N ρ gL gR (j - 1) - iflux N ρ gL gR j := by
      intro j _
      unfold fFV
      have := (hdx j).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl h, KC1Traffic.telescope]
    have hN0 : N ≠ 0 := by omega
    simp [iflux, hN0]
