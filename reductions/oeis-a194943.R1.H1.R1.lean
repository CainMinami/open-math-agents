import OMAReductions.R_oeis_a194943_R1
import Mathlib

/-!
# Odd Bonferroni sums for absent primes in residue classes

Count simultaneous prime patterns on subsets of the initial indices.
An odd truncation gives a lower bound on the number of unoccupied classes.
Dirichlet's theorem then guarantees a least prime beyond the cutoff.
-/
namespace OMA.R_oeis_a194943_R1_H1_R1

open OMA.S_oeis_a194943 Filter Real Finset

def H1 : Prop :=
  ∀ n b L : ℕ, 0 < b → b < n → b.Coprime n →
    (∀ k < L, ¬ (k*n+b).Prime) → L ≤ a n

def H2 : Prop :=
  ∀ (U I : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ b k, Decidable (P b k)] (r : ℕ),
    0 < (∑ j ∈ range (2*r+2), (-1 : ℤ)^j *
      ∑ t ∈ powersetCard j I, ((U.filter fun b => ∀ k ∈ t, P b k).card : ℤ)) →
    ∃ b ∈ U, ∀ k ∈ I, ¬ P b k

def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    let L := ⌈c * log n ^ 2 * (n.totient : ℝ) / n⌉₊
    let U := (range n).filter fun b => 0 < b ∧ b.Coprime n
    ∃ r : ℕ, 0 < (∑ j ∈ range (2*r+2), (-1 : ℤ)^j *
      ∑ t ∈ powersetCard j (range L),
        ((U.filter fun b => ∀ k ∈ t, (k*n+b).Prime).card : ℤ))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a194943_R1.H1 := by
  rintro h₁ h₂ ⟨c,hc,he⟩
  refine ⟨min c 1, min_le_right _ _, lt_min hc zero_lt_one, ?_⟩
  filter_upwards [he] with n hn
  let L := ⌈c * log n ^ 2 * (n.totient : ℝ) / n⌉₊
  let U := (range n).filter fun b => 0 < b ∧ b.Coprime n
  obtain ⟨r,hr⟩ := hn
  obtain ⟨b,hb,hp⟩ := h₂ U (range L) (fun b k => (k*n+b).Prime) r hr
  obtain ⟨hbn,hb0,hcop⟩ := mem_filter.mp hb
  have hl := h₁ n b L hb0 (mem_range.mp hbn) hcop (fun k hk => hp k (mem_range.mpr hk))
  calc
    _ ≤ c * log n ^ 2 * (n.totient : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (by positivity)
    _ ≤ (L : ℝ) := Nat.le_ceil _
    _ ≤ (a n : ℝ) := by exact_mod_cast hl

end OMA.R_oeis_a194943_R1_H1_R1
