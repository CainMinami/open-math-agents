import OMAReductions.R_oeis_a144953_R1_H2_R1

/-!
On the progression 3 modulo 72, the values are neither squares nor
cubes. Encode each remaining higher prime power by its base and
exponent. This gives a uniform error estimate for replacing the
prime sum by the full von Mangoldt correlation.
-/

namespace OMA.R_oeis_a144953_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

def H1 : Prop :=
  ∀ k n : ℕ, n < 2^(4*k) → n%72 = 3 → ¬ (n^3+2).Prime → IsPrimePow (n^3+2) →
    n^3+2 < 2^(12*k) ∧
      ∃ u ∈ range (2^(3*k)) ×ˢ range (12*k), u.1 ^ u.2 = n^3+2

def H2 : Prop :=
  ∀ k : ℕ, 50 ≤ k → ∀ t : Finset ℕ,
    (∀ n ∈ t, IsPrimePow (n^3+2) → n^3+2 < 2^(12*k) ∧
      ∃ u ∈ range (2^(3*k)) ×ˢ range (12*k), u.1 ^ u.2 = n^3+2) →
    (∑ n ∈ t, Λ (n^3+2)) ≤ (1/10000 : ℝ) * 2^(4*k)

def H3 : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
    (536/10000 : ℝ) * 2^(4*k) ≤
      ∑ n ∈ (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3), Λ (n^3+2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a144953_R1_H2_R1.H2 := by
  rintro encode error ⟨B,hB⟩
  refine ⟨max B 50,fun k hk => ?_⟩
  let t := (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3)
  let P (n : ℕ) := (n^3+2).Prime
  have err := error k (by omega) (t.filter (fun n => ¬ P n)) (by
    intro n hn
    obtain ⟨ht,hp⟩ := mem_filter.mp hn
    obtain ⟨hi,he⟩ := mem_filter.mp ht
    exact encode k n (mem_Ico.mp hi).2 he hp)
  have decomp := sum_filter_add_sum_filter_not t P (fun n => Λ (n^3+2))
  have target : (∑ n ∈ t.filter P, Λ (n^3+2)) =
      ∑ n ∈ t.filter P, Real.log (n^3+2 : ℕ) :=
    sum_congr rfl fun _ hn => vonMangoldt_apply_prime (mem_filter.mp hn).2
  rw [target] at decomp
  change (535/10000 : ℝ) * 2^(4*k) ≤ ∑ n ∈ t.filter P, Real.log (n^3+2 : ℕ)
  have low : (536/10000 : ℝ) * 2^(4*k) ≤ ∑ n ∈ t, Λ (n^3+2) := hB k (by omega)
  linarith

end OMA.R_oeis_a144953_R1_H2_R1_H2_R1
