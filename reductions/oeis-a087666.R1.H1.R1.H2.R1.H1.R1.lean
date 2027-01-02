import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1
import Mathlib

/-!
# A criterion using the number of distinct residues

On a trajectory avoiding multiples of three, agreement of the next states
to d digits and of the current last digits recovers d+1 current digits.
If one refinement level never increases prefix cardinalities, the lower
residue determines its successor. Two equal residues thus force identical
tails modulo three, which recover equal initial states despite strict growth.
-/
namespace OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ x y d : ℕ, x % 3 ≠ 0 → x % 3 = y % 3 →
    x * (x / 3) ≡ y * (y / 3) [MOD 3^d] → x ≡ y [MOD 3^(d+1)]

def H2 : Prop :=
  ∀ (u : ℕ → ℕ) (d : ℕ), (∀ k, u (k+1) = u k * (u k / 3)) →
    (∀ K : ℕ, ((range K).image fun k => u k % 3^(d+1)).card =
      ((range K).image fun k => u k % 3^d).card) →
    ∃ i j : ℕ, i ≠ j ∧ ∀ t : ℕ, u (i+t) ≡ u (j+t) [MOD 3^d]

def H3 : Prop :=
  ∀ n : ℕ, n % 243 = 34 →
    let u := fun k : ℕ => (fun x : ℕ => x * (x / 3))^[k] n
    (∀ k < 13, u k % 3 ≠ 0) →
    ∃ d : ℕ, 1 ≤ d ∧ ∀ K : ℕ, ((range K).image fun k => u k % 3^(d+1)).card =
      ((range K).image fun k => u k % 3^d).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087666_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n hn h27 h9 _
  let u := fun k : ℕ => (fun x : ℕ => x * (x / 3))^[k] n
  have hs (k : ℕ) : u (k+1) = u k * (u k / 3) := Function.iterate_succ_apply' _ k n
  by_contra h
  have hu (k : ℕ) : u k % 3 ≠ 0 := by
    intro hk
    apply h
    exact ⟨k, by rw [OMA.R_oeis_a087666_R1.b_eq]; exact OMA.R_oeis_a087666_R1.den_third _ hk⟩
  have hge (k : ℕ) : 6 ≤ u k := by
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [hs]
      exact le_trans (by decide : 6 ≤ 6*2) (Nat.mul_le_mul ih (by omega))
  have hstrict : StrictMono u := strictMono_nat_of_lt_succ fun k => by
    rw [hs]
    have hk := hge k
    exact lt_of_lt_of_le (show u k < u k * 2 by omega)
      (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨d,hd,hplateau⟩ := h₃ n (by omega) (fun k _ => hu k)
  obtain ⟨i,j,hne,he⟩ := h₂ u d hs hplateau
  have hall (m t : ℕ) : u (i+t) ≡ u (j+t) [MOD 3^m] := by
    induction m generalizing t with
    | zero => simp only [Nat.ModEq, pow_zero, Nat.mod_one]
    | succ m ih =>
      apply h₁ _ _ m (hu _)
      · exact Nat.ModEq.of_dvd (show 3 ∣ 3^d from dvd_pow_self 3 (by omega)) (he t)
      · rw [← hs, ← hs, Nat.add_assoc, Nat.add_assoc]
        exact ih (t+1)
  have hl : max (u i) (u j) < 3^(max (u i) (u j)) := Nat.lt_pow_self (by decide)
  apply hne
  apply hstrict.injective
  exact (hall (max (u i) (u j)) 0).eq_of_lt_of_lt
    (lt_of_le_of_lt (le_max_left _ _) hl) (lt_of_le_of_lt (le_max_right _ _) hl)

end OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H1_R1
