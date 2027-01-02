import OMAReductions.R_oeis_a356110_R1
import Mathlib

/-!
A two-stage sieve for the five shifts of A356110.

First remove prime divisors up to m^(3/10) for each shifted square m.
In this smaller sieve every further loss at the cube-root threshold
is witnessed by a prime in the intervening range. Counting incidences
needs no assumption of independence between the five shifts.

Source https://oeis.org/A356110. Parent #423675 by @Rahpaka.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a356110_R1_H1_R1
open Finset

/-- Arbitrarily late nonempty blocks for the smaller sieve. -/
def H1 : Prop :=
  let A : Finset ℕ := {1,3,7,13,31}
  let S := fun X : ℕ => (Ico X (2*X)).filter fun k =>
    ∀ i ∈ A, (k^2+i)^3 < (k^2+i).minFac^10
  ∀ N : ℕ, ∃ X > N, (S X).Nonempty

/-- An upper bound for the total number of medium prime incidences.
The upper endpoint is included since even equality fails the strict sieve. -/
def H2 : Prop :=
  let A : Finset ℕ := {1,3,7,13,31}
  let S := fun X : ℕ => (Ico X (2*X)).filter fun k =>
    ∀ i ∈ A, (k^2+i)^3 < (k^2+i).minFac^10
  let D := fun X : ℕ => A ×ˢ ((Icc 2 ((2*X)^2+31)).filter Nat.Prime)
  let hits := fun (X : ℕ) (z : ℕ × ℕ) => (S X).filter fun k =>
    z.2 ∣ k^2+z.1 ∧ (k^2+z.1)^3 < z.2^10 ∧ z.2^3 ≤ k^2+z.1
  ∃ M : ℕ, ∀ X > M, 4*(∑ z ∈ D X, (hits X z).card) ≤ 3*(S X).card

lemma survives {α : Type} (s : Finset ℕ) (d : Finset α) (f : α → Finset ℕ)
    (hs : s.Nonempty) (hf : 4*(∑ z ∈ d, (f z).card) ≤ 3*s.card) :
    ∃ k ∈ s, ∀ z ∈ d, k ∉ f z := by
  have pos := card_pos.mpr hs
  have cover : (d.biUnion f).card ≤ ∑ z ∈ d, (f z).card := card_biUnion_le
  by_contra! h
  have sub : s ⊆ d.biUnion f := by
    intro k hk
    obtain ⟨z, hz, hzk⟩ := h k hk
    exact mem_biUnion.mpr ⟨z, hz, hzk⟩
  have := card_le_card sub
  omega

theorem main : H1 → H2 → OMA.R_oeis_a356110_R1.H1 := by
  intro small medium
  let A : Finset ℕ := {1,3,7,13,31}
  let S := fun X : ℕ => (Ico X (2*X)).filter fun k =>
    ∀ i ∈ A, (k^2+i)^3 < (k^2+i).minFac^10
  let D := fun X : ℕ => A ×ˢ ((Icc 2 ((2*X)^2+31)).filter Nat.Prime)
  let hits := fun (X : ℕ) (z : ℕ × ℕ) => (S X).filter fun k =>
    z.2 ∣ k^2+z.1 ∧ (k^2+z.1)^3 < z.2^10 ∧ z.2^3 ≤ k^2+z.1
  obtain ⟨M, hM⟩ := medium
  intro _ N
  obtain ⟨X, hX, hx⟩ := small (N+M+2)
  have bd : 4*(∑ z ∈ D X, (hits X z).card) ≤ 3*(S X).card := hM X (by omega)
  obtain ⟨k, hk, clean⟩ := survives (S X) (D X) (hits X) hx bd
  obtain ⟨hI, early⟩ := mem_filter.mp hk
  refine ⟨X, by omega, k, mem_filter.mpr ⟨hI, ?_⟩⟩
  intro i hi
  change i ∈ A at hi
  have bounds : 1 ≤ i ∧ i ≤ 31 := by
    simp only [A, mem_insert, mem_singleton] at hi
    omega
  obtain ⟨lower, upper⟩ := mem_Ico.mp hI
  let m := k^2+i
  have lo : 2 ≤ m := by
    have := Nat.pow_le_pow_left (show 1 ≤ k by omega) 2
    unfold m
    omega
  have up : m ≤ (2*X)^2+31 :=
    Nat.add_le_add (Nat.pow_le_pow_left upper.le 2) bounds.2
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hv := Nat.minFac_dvd m
  have hd : (i, m.minFac) ∈ D X :=
    mem_product.mpr ⟨hi, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp.two_le, (Nat.le_of_dvd (by omega : 0 < m) hv).trans up⟩, hp⟩⟩
  change m < m.minFac^3
  by_contra! late
  exact clean _ hd (mem_filter.mpr ⟨hk, hv, early i hi, late⟩)

end OMA.R_oeis_a356110_R1_H1_R1
