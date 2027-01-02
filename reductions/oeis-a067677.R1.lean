import OMAStatements.S_oeis_a067677

-- Reduction oeis-a067677.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A067677
-- Source: https://www.borve.org/primeness/pcarray.html
-- The finite cutoff is based on @speech115's desk note 539073.
-- The doubling argument adapts @brennanmceachran's note 3422141.

/-!
Count positive diagonals below 2^j that pass the first 2^i tests.
For the initial estimate the depth i is fixed before taking arbitrarily
large row ranges. The second estimate, still open, concerns the new
hits among survivors only. Adding C to the counts absorbs a uniform
additive error and makes their dyadically weighted values monotone.
-/

namespace OMA.R_oeis_a067677_R1

open OMA.S_oeis_a067677 Finset
open scoped Classical

/-- The prime enumeration starts at index zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 * k + 1 ≤ Nat.nth Nat.Prime k

/-- The m even numbers from 4 to 2m+2 are composite. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    4 ≤ nthComposite m ∧ ¬ (nthComposite m).Prime ∧ nthComposite m ≤ 2 * m + 2

/-- Fixed-depth survivors have arbitrarily large normalized upper densities. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, ∀ L : ℕ, ∃ j : ℕ, L ≤ j ∧
    B * 2 ^ j < 2 ^ i * ((Ico 1 (2 ^ j)).filter (fun m : ℕ =>
      ∀ k : ℕ, k < 2 ^ i → ¬ Nat.nth Nat.Prime k ∣ nthComposite (m + k))).card

/-- Conditional survival at each doubling, allowing a bounded deficit. -/
def H4 : Prop :=
  ∃ C : ℕ, ∀ j i : ℕ, i < j →
    ((Ico 1 (2 ^ j)).filter (fun m : ℕ =>
      ∀ k : ℕ, k < 2 ^ i → ¬ Nat.nth Nat.Prime k ∣ nthComposite (m + k))).card ≤
    2 * ((Ico 1 (2 ^ j)).filter (fun m : ℕ =>
      ∀ k : ℕ, k < 2 ^ (i + 1) → ¬ Nat.nth Nat.Prime k ∣ nthComposite (m + k))).card + C

private theorem propagate (s : ℕ → ℕ) (C i j : ℕ) (hij : i ≤ j)
    (step : ∀ k < j, s k ≤ 2 * s (k + 1) + C) :
    2 ^ i * (s i + C) ≤ 2 ^ j * (s j + C) := by
  have h (b : ℕ) (hib : i ≤ b) (hb : b ≤ j) :
      2 ^ i * (s i + C) ≤ 2 ^ b * (s b + C) := by
    induction b, hib using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      apply le_trans (ih (by omega))
      rw [pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by have := step k hb; omega)
  exact h j hij le_rfl

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a067677.main := by
  intro primes composites seed loss
  obtain ⟨C, hC⟩ := loss
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨i, hi⟩ := seed (B + C)
  obtain ⟨j, hij, size⟩ := hi i
  let S (b : ℕ) := (Ico 1 (2 ^ j)).filter (fun m : ℕ =>
    ∀ k : ℕ, k < 2 ^ b → ¬ Nat.nth Nat.Prime k ∣ nthComposite (m + k))
  have large : B < (S j).card := by
    have bound := propagate (fun b => (S b).card) C i j hij (hC j)
    have more : (B + C) * 2 ^ j < 2 ^ j * ((S j).card + C) :=
      lt_of_lt_of_le size ((Nat.mul_le_mul_left _ (Nat.le_add_right _ C)).trans bound)
    rw [Nat.mul_comm (B + C)] at more
    have := Nat.lt_of_mul_lt_mul_left more
    omega
  have large' : (Icc 1 B).card < (S j).card := by simpa using large
  obtain ⟨m, hm, out⟩ := exists_mem_notMem_of_card_lt_card large'
  obtain ⟨hr, pass⟩ := mem_filter.mp hm
  obtain ⟨hpos, htop⟩ := mem_Ico.mp hr
  rw [mem_Icc] at out
  refine ⟨m, ?_, by omega⟩
  intro k
  by_cases hk : k < 2 ^ j
  · exact pass k hk
  obtain ⟨hc, hn, hu⟩ := composites (m + k) (by omega)
  have hp := primes k
  rintro ⟨z, hz⟩
  have hz2 : 2 ≤ z := by
    by_contra! h
    interval_cases z
    · simp at hz; omega
    · rw [mul_one] at hz
      exact hn (hz.symm ▸ Nat.prime_nth_prime k)
  have := Nat.mul_le_mul_left (Nat.nth Nat.Prime k) hz2
  omega

end OMA.R_oeis_a067677_R1
