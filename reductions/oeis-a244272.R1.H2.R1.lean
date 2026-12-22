import OMAReductions.R_oeis_a244272_R1

namespace OMA.R_oeis_a244272_R1_H2_R1

open OMA.S_oeis_a244272 Asymptotics Filter

/-- Dyadic Tauberian sandwich: if `M (2 ^ k) / (e^γ * k) → 1` along powers of two, then
`M n ~ (e^γ / log 2) * log n` holds along all `n : ℕ`. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => (M (2 ^ k) : ℝ) / (Real.exp Real.eulerMascheroniConstant * (k : ℝ)))
    atTop (nhds 1) →
  (fun n : ℕ => (M n : ℝ)) ~[atTop]
    (fun n : ℕ => Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n)

/-- Dyadic core of Lenstra's Mersenne prime heuristic: `M (2 ^ k) / (e^γ * k) → 1`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (M (2 ^ k) : ℝ) / (Real.exp Real.eulerMascheroniConstant * (k : ℝ)))
    atTop (nhds 1)

theorem main : H1 → H2 → OMA.R_oeis_a244272_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a244272_R1_H2_R1
