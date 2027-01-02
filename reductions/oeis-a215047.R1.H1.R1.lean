import OMAReductions.R_oeis_a215047_R1

/-!
It suffices to count primes b²+1 with b in each decimal decade.
Normalize successive increments by n log(10)/(9·10^n). The logarithmic
integral is squeezed between its endpoint rectangles. The sequence
comparison transfers the normalized block limit to the cumulative ratio.
-/

namespace OMA.R_oeis_a215047_R1_H1_R1

open OMA.S_oeis_a215047 Filter Topology

def H1 : Prop :=
  let w := fun n : ℕ => (n : ℝ) / (10 : ℝ)^n * (Real.log 10 / 9)
  Tendsto w atTop (𝓝 0) ∧ (∀ᶠ n in atTop, 0 < w n) ∧
    Tendsto (fun n : ℕ => (li ((10 : ℝ)^(n+1)) - li ((10 : ℝ)^n)) * w n) atTop (𝓝 1)

def H2 : Prop :=
  ∀ (f g w : ℕ → ℝ) (C : ℝ), Tendsto w atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < w n) →
    Tendsto (fun n => (g (n+1) - g n) * w n) atTop (𝓝 1) →
    Tendsto (fun n => (f (n+1) - f n) * w n) atTop (𝓝 C) →
    Tendsto (fun n => f n / g n) atTop (𝓝 C)

def H3 : Prop :=
  ∃ C : ℝ, |C - 6864067 / 10 ^ 7| ≤ 1 / 10 ^ 7 ∧
    Tendsto (fun n : ℕ => ((a (n+1) : ℝ) - a n) *
      ((n : ℝ) / (10 : ℝ)^n * (Real.log 10 / 9))) atTop (𝓝 C)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a215047_R1.H1 := by
  intro hint hcomp hc
  obtain ⟨C,hC,hlim⟩ := hc
  have hle : C ≤ 1 := by
    have := (abs_le.mp hC).2
    linarith
  obtain ⟨hw0, hw, hg⟩ := hint
  exact ⟨C, hle, hC, hcomp (fun n => (a n : ℝ)) (fun n => li ((10 : ℝ)^n))
    (fun n => (n : ℝ) / (10 : ℝ)^n * (Real.log 10 / 9)) C hw0 hw hg hlim⟩

end OMA.R_oeis_a215047_R1_H1_R1
