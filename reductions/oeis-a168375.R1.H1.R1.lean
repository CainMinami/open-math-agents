import OMAReductions.R_oeis_a168375_R1
import Mathlib

/-!
A168375, lower sieve for the concatenation block of #424137 by @MonMothma1ABY.

Take squarefree products up to X^(49/50), just above the square of the
prime cutoff X^(12/25). H1 is a lower-weight problem for the local root
densities alone. H2 concerns unweighted errors in simultaneous residue
counts. The finite argument does not assume the residues in the interval
are independent.

Source https://oeis.org/A168375. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a168375_R1_H1_R1
open Finset

/-- Bounded lower weights with a main term exceeding the error budget. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
  let X := 10 ^ k
  let P := (Nat.primesBelow (Nat.sqrt (18*X^3) + 1)).filter fun p => p^25 ≤ X^12
  let roots := fun p : ℕ => ((range p).filter (fun a => p ∣ 10 + a^3)).image
    (fun a => (a * X) % p)
  let D := P.powerset.filter fun s => (∏ p ∈ s, p)^50 ≤ X^49
  let M := fun s : Finset ℕ => (X : ℚ) * ∏ p ∈ s, (((roots p).card : ℚ) / p)
  ∃ w : Finset ℕ → ℚ, (∀ s ∈ D, |w s| ≤ 1) ∧
    (∀ E : Finset ℕ, E ⊆ P → E.Nonempty →
      (∑ s ∈ D, if s ⊆ E then w s else 0) ≤ 0) ∧
    (X : ℚ) / (k+1 : ℚ)^2 < ∑ s ∈ D, w s * M s

/-- Total discrepancy up to the product cutoff, independent of the weights. -/
def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let X := 10 ^ k
  let P := (Nat.primesBelow (Nat.sqrt (18*X^3) + 1)).filter fun p => p^25 ≤ X^12
  let roots := fun p : ℕ => ((range p).filter (fun a => p ∣ 10 + a^3)).image
    (fun a => (a * X) % p)
  let D := P.powerset.filter fun s => (∏ p ∈ s, p)^50 ≤ X^49
  let M := fun s : Finset ℕ => (X : ℚ) * ∏ p ∈ s, (((roots p).card : ℚ) / p)
  let E := fun n : ℕ => P.filter fun p => n % p ∈ roots p
  let A := fun s : Finset ℕ => ∑ n ∈ Ico X (2*X), if s ⊆ E n then (1 : ℚ) else 0
  (∑ s ∈ D, |M s - A s|) ≤ (X : ℚ) / (k+1 : ℚ)^2

lemma lower_sieve (I P : Finset ℕ) (D : Finset (Finset ℕ)) (E : ℕ → Finset ℕ)
    (w M : Finset ℕ → ℚ) (hE : ∀ n, E n ⊆ P) (hw : ∀ s ∈ D, |w s| ≤ 1)
    (lower : ∀ e : Finset ℕ, e ⊆ P → e.Nonempty →
      (∑ s ∈ D, if s ⊆ e then w s else 0) ≤ 0)
    (gap : (∑ s ∈ D, |M s - ∑ n ∈ I, if s ⊆ E n then (1 : ℚ) else 0|) <
      ∑ s ∈ D, w s * M s) : ∃ n ∈ I, E n = ∅ := by
  let A := fun s : Finset ℕ => ∑ n ∈ I, if s ⊆ E n then (1 : ℚ) else 0
  have loss : (∑ s ∈ D, w s * M s) - (∑ s ∈ D, w s * A s) ≤
      ∑ s ∈ D, |M s - A s| := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro s hs
    rw [← mul_sub]
    calc
      _ ≤ |w s * (M s - A s)| := le_abs_self _
      _ = |w s| * |M s - A s| := abs_mul _ _
      _ ≤ 1 * |M s - A s| := mul_le_mul_of_nonneg_right (hw s hs) (abs_nonneg _)
      _ = _ := one_mul _
  have pos : 0 < ∑ s ∈ D, w s * A s := by
    have h := lt_of_le_of_lt loss gap
    linarith
  by_contra! h
  apply pos.not_ge
  simp only [A, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  exact sum_nonpos fun n hn => lower (E n) (hE n) (h n hn)

theorem main : H1 → H2 → OMA.R_oeis_a168375_R1.H1 := by
  rintro weights ⟨K, err⟩ B
  obtain ⟨k, hk, w, hw, lower, mass⟩ := weights (max K B)
  let X := 10 ^ k
  let P := (Nat.primesBelow (Nat.sqrt (18*X^3) + 1)).filter fun p => p^25 ≤ X^12
  let roots := fun p : ℕ => ((range p).filter (fun a => p ∣ 10 + a^3)).image
    (fun a => (a * X) % p)
  let D := P.powerset.filter fun s => (∏ p ∈ s, p)^50 ≤ X^49
  let M := fun s : Finset ℕ => (X : ℚ) * ∏ p ∈ s, (((roots p).card : ℚ) / p)
  let E := fun n : ℕ => P.filter fun p => n % p ∈ roots p
  obtain ⟨n, hn, hempty⟩ := lower_sieve (Ico X (2*X)) P D E w M
    (fun _ => filter_subset _ _) hw lower
    (lt_of_le_of_lt (err k ((le_max_left K B).trans hk)) mass)
  refine ⟨k, (le_max_right K B).trans hk, n, mem_filter.mpr ⟨hn, ?_⟩⟩
  intro p hp small hit
  have hm : p ∈ E n := mem_filter.mpr ⟨mem_filter.mpr ⟨hp, small⟩, hit⟩
  rw [hempty] at hm
  exact notMem_empty _ hm

end OMA.R_oeis_a168375_R1_H1_R1
