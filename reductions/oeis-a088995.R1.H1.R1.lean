import OMAReductions.R_oeis_a088995_R1
import Mathlib

/-!
Pass from a separation bound against all rational numbers to the
construction of one reduced approximation for each decimal scale.
Its denominator exceeds every test denominator in the preceding
decade, so the determinant is a nonzero integer even if the test
fraction is unreduced.
-/

namespace OMA.R_oeis_a088995_R1_H1_R1
open Real Filter

/-- Determinant separation for a primitive fraction with larger denominator. -/
def H1 : Prop :=
  ∀ (q b : ℕ) (p a : ℤ), 0 < q → q < b → IsCoprime a (b:ℤ) →
    1 ≤ (b:ℝ)*|(q:ℝ)*log 2 - (p:ℝ)*log 10| +
      (q:ℝ)*|(b:ℝ)*log 2 - (a:ℝ)*log 10|

/-- Place each test denominator strictly below the next power of ten. -/
def H2 : Prop :=
  ∀ n q : ℕ, 0 < q → q ≤ 2*10^(2*n) →
    ∃ j : ℕ, j ≤ 2*n+1 ∧ q < 10^j ∧ 10^j ≤ 10*q

/-- A uniform change of logarithmic scale and absorption of constants. -/
def H3 : Prop :=
  ∀ c C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ 2*n+1 →
    20*C*(log ((j:ℝ)+2))^c ≤ (log ((n:ℝ)+1))^(c+1)

/-- One primitive approximation per decimal scale, with a polylogarithmic
bound on the ratio of its denominator to the scale. -/
def H4 : Prop :=
  ∃ c C : ℕ, ∀ j : ℕ, ∃ b : ℕ, 10^j ≤ b ∧
    (b:ℝ) ≤ C*(log ((j:ℝ)+2))^c * 10^j ∧
    ∃ a : ℤ, IsCoprime a (b:ℤ) ∧
      2 * 10^j * |(b:ℝ)*log 2 - (a:ℝ)*log 10| ≤ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088995_R1.H1 := by
  rintro det scale absorb ⟨c,C,approx⟩
  refine ⟨c+1,?_⟩
  filter_upwards [absorb c C] with n hn
  intro q hq hmax p
  obtain ⟨j,hj,hlo,hhi⟩ := scale n q hq hmax
  obtain ⟨b,hb,hu,a,hc,he⟩ := approx j
  have hd := det q b p a hq (hlo.trans_le hb) hc
  have hl : (q:ℝ) ≤ 10^j := by exact_mod_cast hlo.le
  have hr : (10:ℝ)^j ≤ 10*q := by exact_mod_cast hhi
  have he' : 2*(q:ℝ)*|(b:ℝ)*log 2 - (a:ℝ)*log 10| ≤ 1 := by
    apply le_trans _ he
    gcongr
  have ht : 1 ≤ 2*(b:ℝ)*|(q:ℝ)*log 2 - (p:ℝ)*log 10| := by linarith only [hd,he']
  have hlog : 0 ≤ log ((j:ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hbt : 2*(b:ℝ) ≤ log ((n:ℝ)+1)^(c+1) * q := calc
    _ ≤ 2*((C:ℝ)*(log ((j:ℝ)+2))^c * 10^j) := by gcongr
    _ ≤ 2*((C:ℝ)*(log ((j:ℝ)+2))^c * (10*q)) := by gcongr
    _ = 20*C*(log ((j:ℝ)+2))^c*q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hn j hj) (by positivity)
  exact ht.trans (mul_le_mul_of_nonneg_right hbt (abs_nonneg _))

end OMA.R_oeis_a088995_R1_H1_R1