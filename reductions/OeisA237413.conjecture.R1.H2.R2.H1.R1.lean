import OMAReductions.R_OeisA237413_conjecture_R1_H2_R2
import Mathlib

/-!
Use quadratic reciprocity to express the sieve by two forbidden residue
classes for each prime congruent to 1 or 7 modulo 8. The last step is
an additive basis question for two sets of indices independent of n.
-/

namespace OMA.R_OeisA237413_conjecture_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ r : (d : ℕ) → ZMod d, ∀ d : ℕ, d.Prime → (d % 8 = 1 ∨ d % 8 = 7) →
    r d ^ 2 = 2

def H2 : Prop :=
  ∀ r : (d : ℕ) → ZMod d, (∀ d : ℕ, d.Prime → (d % 8 = 1 ∨ d % 8 = 7) →
    r d ^ 2 = 2) →
  ∀ p : ℕ, p.Prime → (∀ d : ℕ, d.Prime → (d % 8 = 1 ∨ d % 8 = 7) → d ^ 11 ≤ (p ^ 2 - 2) ^ 5 →
      (p : ZMod d) ≠ r d ∧ (p : ZMod d) ≠ -r d) →
    (p ^ 2 - 2) ^ 5 < (p ^ 2 - 2).minFac ^ 11

def H3 : Prop :=
  ∀ r : (d : ℕ) → ZMod d, (∀ d : ℕ, d.Prime → (d % 8 = 1 ∨ d % 8 = 7) →
    r d ^ 2 = 2) →
  let S := fun p : ℕ => ∀ d : ℕ, d.Prime → (d % 8 = 1 ∨ d % 8 = 7) → d ^ 11 ≤ (p ^ 2 - 2) ^ 5 →
      (p : ZMod d) ≠ r d ∧ (p : ZMod d) ≠ -r d
  let P := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let A := {i : ℕ | 0 < i ∧ S (P i)}
  let B := {j : ℕ | j ∈ A ∧ S (P (P j))}
  ∀ n : ℕ, 50000 < n → ∃ i ∈ A, ∃ j ∈ B, i+j = n

theorem main : H1 → H2 → H3 → OMA.R_OeisA237413_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 h3 n hn
  obtain ⟨r, hr⟩ := h1
  obtain ⟨i, ⟨hi, si⟩, j, ⟨⟨hj, sj⟩, st⟩, eq⟩ := h3 r hr n hn
  intro p Q R
  have hp (k : ℕ) : (p k).Prime := Nat.prime_nth_prime _
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, by omega⟩, ?_⟩⟩
  rw [show n-i = j by omega]
  exact ⟨h2 r hr _ (hp i) si, h2 r hr _ (hp j) sj, h2 r hr _ (hp (p j)) st⟩

end OMA.R_OeisA237413_conjecture_R1_H2_R2_H1_R1
