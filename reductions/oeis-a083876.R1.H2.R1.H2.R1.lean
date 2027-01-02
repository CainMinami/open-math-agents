import OMAReductions.R_oeis_a083876_R1_H2_R1

/-!
# The four possible hit counts

Relative to the baseline of -27, the contributions with exactly one
and three hits are positive. Only two hits can lower the sum.
The two statistical estimates concern the positive mass and the
upper bounds for the three pair counts separately.
-/

open Finset
namespace OMA.R_oeis_a083876_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (S : Finset ℕ) (k : ℕ),
  let cnt := fun j : ℕ => ((S.filter fun t =>
    (if (6*t+1).Prime then 1 else 0) + (if (12*t+1).Prime then 1 else 0) +
      (if (18*t+1).Prime then 1 else 0) = j).card : ℤ)
  (∑ t ∈ S,
    let x : ℤ := if (6*t+1).Prime then k else 0
    let y : ℤ := if (12*t+1).Prime then k else 0
    let z : ℤ := if (18*t+1).Prime then k else 0
    (x-3)*(y-3)*(z-3)) =
    9*(k:ℤ)*cnt 1 + (((k:ℤ)-3)^3+27)*cnt 3 +
    (18*(k:ℤ)-3*(k:ℤ)^2)*cnt 2 - 27*(S.card:ℤ)

def H2 : Prop := ∀ S : Finset ℕ,
  let cnt := fun j : ℕ => ((S.filter fun t =>
    (if (6*t+1).Prime then 1 else 0) + (if (12*t+1).Prime then 1 else 0) +
      (if (18*t+1).Prime then 1 else 0) = j).card : ℤ)
  let pair := fun d e : ℕ =>
    ((S.filter fun t => (d*t+1).Prime ∧ (e*t+1).Prime).card : ℤ)
  cnt 2 ≤ pair 6 12 + pair 12 18 + pair 18 6

def H3 : Prop := ∀ k : ℕ, 1238 ≤ k → ∀ d e : ℕ,
  (d = 6 ∧ e = 12) ∨ (d = 12 ∧ e = 18) ∨ (d = 18 ∧ e = 6) →
  let S := Ico (2^k) (2^(k+1) : ℕ)
  let pair := fun d e : ℕ =>
    ((S.filter fun t => (d*t+1).Prime ∧ (e*t+1).Prime).card : ℤ)
  (k:ℤ)^2 * pair d e ≤ 17 * (2:ℤ)^k

def H4 : Prop := ∀ k : ℕ, 1238 ≤ k →
  let S := Ico (2^k) (2^(k+1) : ℕ)
  let cnt := fun j : ℕ => ((S.filter fun t =>
    (if (6*t+1).Prime then 1 else 0) + (if (12*t+1).Prime then 1 else 0) +
      (if (18*t+1).Prime then 1 else 0) = j).card : ℤ)
  160*(2:ℤ)^k ≤ 9*(k:ℤ)*cnt 1 + (((k:ℤ)-3)^3+27)*cnt 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a083876_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ k hk
  let S := Ico (2^k) (2^(k+1) : ℕ)
  let cnt := fun j : ℕ => ((S.filter fun t =>
    (if (6*t+1).Prime then 1 else 0) + (if (12*t+1).Prime then 1 else 0) +
      (if (18*t+1).Prime then 1 else 0) = j).card : ℤ)
  let pair := fun d e : ℕ =>
    ((S.filter fun t => (d*t+1).Prime ∧ (e*t+1).Prime).card : ℤ)
  have hs : S.card = 2^k := by simp [S,Nat.card_Ico,pow_succ]; omega
  have hmax : cnt 2 ≤ pair 6 12 + pair 12 18 + pair 18 6 := h₂ S
  have ha : (k:ℤ)^2 * pair 6 12 ≤ 17 * (2:ℤ)^k := h₃ k hk 6 12 (by decide)
  have hb : (k:ℤ)^2 * pair 12 18 ≤ 17 * (2:ℤ)^k := h₃ k hk 12 18 (by decide)
  have hc : (k:ℤ)^2 * pair 18 6 ≤ 17 * (2:ℤ)^k := h₃ k hk 18 6 (by decide)
  have hpos : 160*(2:ℤ)^k ≤ 9*(k:ℤ)*cnt 1 + (((k:ℤ)-3)^3+27)*cnt 3 := h₄ k hk
  have hcost := mul_le_mul_of_nonneg_left hmax (sq_nonneg (k:ℤ))
  have hextra : 0 ≤ (k:ℤ)*cnt 2 := by unfold cnt; positivity
  refine le_trans ?_ (h₁ S k).symm.le
  change -20*(2:ℤ)^k ≤ 9*(k:ℤ)*cnt 1 + (((k:ℤ)-3)^3+27)*cnt 3 +
    (18*(k:ℤ)-3*(k:ℤ)^2)*cnt 2 - 27*(S.card:ℤ)
  rw [hs,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [ha,hb,hc,hpos,hcost,hextra]

end OMA.R_oeis_a083876_R1_H2_R1_H2_R1
