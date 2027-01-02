import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R2
import Mathlib

/-! # Counting semiprimes by prime-divisor incidences -/

namespace OMA.R_OeisA238585_conjecture_2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

/-- A square norm occurs in at most one column and can be detected
by a single equation in its prime leg. -/
def H1 : Prop :=
  ∀ (a : ℕ), 0 < a → ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p) →
    (S.filter fun p => IsSquare (Nat.nth Nat.Prime (p-1)^2+a^2)).card =
      if ∃ p ∈ S, Nat.nth Nat.Prime (p-1)^2 = 2*a+1 then 1 else 0

/-- Count the small prime divisors of one rough integer. -/
def H2 : Prop :=
  ∀ m a : ℕ, 1 < m → a^2 < m → m ≤ 2*a^2 → m < m.minFac^3 →
    let Q := (Icc 2 (a^2)).filter Nat.Prime
    ((Q.filter fun q => q ∣ m).card + (if IsSquare m then 1 else 0)) =
      2 * (if ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = r*s then 1 else 0)

/-- The remaining estimate counts divisibility by each individual prime
across the surviving columns, with one possible diagonal correction. -/
def H3 : Prop :=
  ∀ n : ℕ, 44 < n →
    let a := Nat.nth Nat.Prime (n-1) - 1
    let N := fun p : ℕ => Nat.nth Nat.Prime (p-1)^2 + a^2
    let S := (Ico 1 n).filter fun p => p.Prime ∧ N p < (N p).minFac^3
    let Q := (Icc 2 (a^2)).filter Nat.Prime
    let E := if ∃ p ∈ S, Nat.nth Nat.Prime (p-1)^2 = 2*a+1 then 1 else 0
    9 * ((∑ q ∈ Q, (S.filter fun p => q ∣ N p).card) + E) ≤ 16 * (S.card-1)

/-- Switch the two summations and count a repeated prime twice. -/
theorem main : H1 → H2 → H3 → OMA.R_OeisA238585_conjecture_2_R1_H2_R2.H2 := by
  intro sq count estimate n hn N S
  let a := Nat.nth Nat.Prime (n-1) - 1
  let Q := (Icc 2 (a^2)).filter Nat.Prime
  let E := if ∃ p ∈ S, Nat.nth Nat.Prime (p-1)^2 = 2*a+1 then 1 else 0
  let semi := fun m : ℕ => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = r*s
  have ha : 0 < a := Nat.sub_pos_of_lt (Nat.prime_nth_prime (n-1)).one_lt
  have hsq : (S.filter fun p => IsSquare (N p)).card = E :=
    sq a ha S (fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1)
  have hsingle (p : ℕ) (hp : p ∈ S) :
      (Q.filter fun q => q ∣ N p).card + (if IsSquare (N p) then 1 else 0) =
         2 * (if semi (N p) then 1 else 0) := by
    obtain ⟨hi,hp,hr⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show p-1 < n-1 by omega)
    have hx : Nat.nth Nat.Prime (p-1) ≤ a := Nat.le_sub_one_of_lt hlt
    have hxl := (Nat.prime_nth_prime (p-1)).two_le
    apply count (N p) a _ _ _ hr
    · change 1 < Nat.nth Nat.Prime (p-1)^2 + a^2
      nlinarith
    · change a^2 < Nat.nth Nat.Prime (p-1)^2 + a^2
      nlinarith
    · change Nat.nth Nat.Prime (p-1)^2 + a^2 ≤ 2*a^2
      nlinarith [Nat.pow_le_pow_left hx 2]
  have hs := Finset.sum_congr (show S = S from rfl) hsingle
  rw [sum_add_distrib, ← mul_sum] at hs
  simp only [sum_boole, Nat.cast_id, hsq] at hs
  have swap : (∑ q ∈ Q, (S.filter fun p => q ∣ N p).card) =
      ∑ p ∈ S, (Q.filter fun q => q ∣ N p).card := by
    calc
      _ = ∑ q ∈ Q, ∑ p ∈ S, if q ∣ N p then (1:ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ = ∑ p ∈ S, ∑ q ∈ Q, if q ∣ N p then (1:ℕ) else 0 := sum_comm
      _ = _ := by simp only [sum_boole, Nat.cast_id]
  have h : 9 * ((∑ q ∈ Q, (S.filter fun p => q ∣ N p).card) + E) ≤ 16*(S.card-1) :=
    estimate n hn
  rw [swap, hs] at h
  change 9 * (S.filter fun p => semi (N p)).card ≤ 8*(S.card-1)
  omega

end OMA.R_OeisA238585_conjecture_2_R1_H2_R2_H2_R1
