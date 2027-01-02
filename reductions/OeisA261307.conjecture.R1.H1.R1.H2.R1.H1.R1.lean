import OMAReductions.R_OeisA261307_conjecture_R1_H1_R1_H2_R1

/-!
The unit steps preserve 7*(j+a j)+6. Its least prime factor q gives a
countdown a j % q that drops by one on every unit step. Charge each
countdown once, at the start of the block or just after a nonunit step.
This eliminates the length of the block from the estimate.
-/

open Finset OeisA261307

namespace OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1

/-- The countdown cannot wrap around on a unit step. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → 0 < a j → Nat.gcd (a j) (7*j+6) = 1 →
    a (j+1) % (7*(j+1+a (j+1))+6).minFac + 1 = a j % (7*(j+a j)+6).minFac

/-- Amortized summation with a countdown reset at the exceptional indices. -/
def H2 : Prop :=
  ∀ (g d q : ℕ → ℕ) (C l n : ℕ), 1 ≤ C → l ≤ n →
    (∀ j, d j < q j) →
    (∀ j ∈ Ico l n, g j = 1 → d (j+1) + 1 = d j) →
    7 + (∑ j ∈ Ico l n, (7 + if C < (g j)^2 then 0 else g j)) + 8*d n <
      8*q l + ∑ j ∈ (Ico l n).filter (fun i => g i ≠ 1),
        (8*q (j+1) + if C < (g j)^2 then 0 else g j)

/-- Only the initial least factor and the factors at nonunit restarts
are needed. There is no summand for the intervening unit steps. -/
def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → a m = 0 → m+1 ≤ n →
    (∀ j : ℕ, m < j → j ≤ n → 0 < a j) →
    1 < Nat.gcd (a n) (7*n+6) →
    (∃ i : ℕ, m < i ∧ i < n ∧ 1 < Nat.gcd (a i) (7*i+6)) →
    let P := 7*m+6
    let g := fun j : ℕ => Nat.gcd (a j) (7*j+6)
    let W := 8*(8*P+7).minFac + ∑ j ∈ (Ico (m+1) n).filter (fun i => g i ≠ 1),
      (8*(7*(j+1+a (j+1))+6).minFac + if 8*P+7 < (g j)^2 then 0 else g j)
    W^4 ≤ 81*P^3

theorem main : H1 → H2 → H3 → OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro step bound sparse m n hm hz hn hp hg hi
  let g := fun j : ℕ => Nat.gcd (a j) (7*j+6)
  let q := fun j : ℕ => (7*(j+a j)+6).minFac
  let d := fun j : ℕ => a j % q j
  have hd (j : ℕ) : d j < q j := Nat.mod_lt _ (Nat.minFac_pos _)
  have hs : ∀ j ∈ Ico (m+1) n, g j = 1 → d (j+1) + 1 = d j := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    exact step j (by omega) (hp j (by omega) h₂.le)
  have h := bound g d q (8*(7*m+6)+7) (m+1) n (by omega) hn hd hs
  have hf : q (m+1) = (8*(7*m+6)+7).minFac := by
    dsimp only [q]
    rw [OMA.R_OeisA261307_conjecture_R1.restart_value m hm hz]
    congr 1
    omega
  rw [hf] at h
  have hw := sparse m n hm hz hn hp hg hi
  dsimp only at hw ⊢
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.le_add_right _ _) h) (by decide : (4:ℕ) ≠ 0)) hw

end OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1
