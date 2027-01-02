import OMAReductions.R_oeis_a144104_R1_H2_R1

/-!
Transfer a Chebyshev theta bound to the Axler denominator by discrete
summation by parts. The logarithmic derivative comparison holds from
log x = 24. At 2^36 a single sum of logarithmic deficits supplies
the needed initial condition independently of the later theta estimates.
-/
namespace OMA.R_oeis_a144104_R1_H2_R1_H1_R1
open Real Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → 24 ≤ log m →
    let F := fun x : ℝ => x / (log x - 1 - 1/log x - (383/100)/(log x)^2)
    let E := fun x : ℝ => x + x/(10*(log x)^3)
    ((m.primeCounting:ℝ)-F m)*log m < Chebyshev.theta m - E m →
    (∀ n : ℕ, m ≤ n → Chebyshev.theta n ≤ E n) →
    ∀ n : ℕ, m ≤ n → (n.primeCounting:ℝ) < F n

def H2 : Prop :=
  ∀ n : ℕ, 68719476736 ≤ n →
    Chebyshev.theta n ≤ (n:ℝ) + n/(10*(log n)^3)

def H3 : Prop :=
  (∀ p : ℕ, 2521 ≤ p → p < 68719476736 → p.Prime →
    (p.primeCounting:ℝ)*(log p - 1 - 1/log p - (383/100)/(log p)^2) < p) ∧
  (∑ q ∈ (68719476736:ℕ).primesLE, (log (68719476736:ℝ) - log q)) ≤ 3006871000

def H4 : Prop :=
  ∀ m : ℕ, m = 68719476736 →
    (∑ q ∈ m.primesLE, (log m - log q)) ≤ 3006871000 →
    let L := log (m:ℝ)
    24 ≤ L ∧
      ((m.primeCounting:ℝ) - m/(L - 1 - 1/L - (383/100)/L^2))*L <
        Chebyshev.theta m - (m + m/(10*L^3))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a144104_R1_H2_R1.H1 := by
  rintro transfer theta ⟨early,mass⟩ anchor p hp prime
  rcases lt_or_ge p 68719476736 with lt|ge
  · exact early p hp lt prime
  obtain ⟨big,init⟩ := anchor _ rfl mass
  have bound := transfer 68719476736 (by norm_num) big init theta p ge
  have lp : 24 ≤ log p := big.trans (log_le_log (by positivity) (by exact_mod_cast ge))
  have pos : 0 < log p := by linarith
  have h : 1/log p ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have h' : (383/100)/(log p)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  exact (lt_div_iff₀ (by linarith : 0 < log p - 1 - 1/log p - (383/100)/(log p)^2)).mp bound

end OMA.R_oeis_a144104_R1_H2_R1_H1_R1
