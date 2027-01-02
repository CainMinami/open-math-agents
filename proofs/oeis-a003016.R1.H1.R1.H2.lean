import OMAReductions.R_oeis_a003016_R1_H1_R1
import Mathlib

open Finset OMA.R_oeis_a003016_R1

private theorem detD : ∀ (u v b d : ℕ) (A B C D E F e : ℝ),
    0 < u → 0 < v → d ≤ v → 1/2 ≤ D → 0 < E → 0 ≤ e →
    u*A < b*D → b*E < u*B → v*B < d*E → d*F < v*C →
    C-A ≤ e → D-F ≤ e → 1 < 4*u*v*e := by
  intro u v b d A B C D E F e hu hv hd hD hE he h1 h2 h3 h4 h5 h6
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hd' : (d:ℝ) ≤ v := by exact_mod_cast hd
  have hx : (b:ℝ)*v < d*u := by
    apply (mul_lt_mul_iff_left₀ hE).mp
    linarith only [mul_lt_mul_of_pos_right h2 hv',mul_lt_mul_of_pos_right h3 hu']
  have hnat : b*v + 1 ≤ d*u := by
    have : b*v < d*u := by exact_mod_cast hx
    omega
  have hsep : (b:ℝ)*v + 1 ≤ d*u := by exact_mod_cast hnat
  have hvb : (d:ℝ)*D < v*A + 2*v*e := by
    linarith only [h4,mul_le_mul_of_nonneg_left h5 hv'.le,
      mul_le_mul_of_nonneg_left h6 (show (0:ℝ) ≤ d by positivity),
      mul_le_mul_of_nonneg_right hd' he]
  have hsep' := mul_le_mul_of_nonneg_right hsep (show 0 ≤ D by linarith)
  linarith only [hsep',hD,mul_lt_mul_of_pos_right hvb hu',mul_lt_mul_of_pos_right h1 hv']

theorem OMA.solution : OMA.R_oeis_a003016_R1_H1_R1.H2 := detD
