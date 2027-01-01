import OMAReductions.R_oeis_a376055_R1_H2_R1
import Mathlib

open Finset

namespace OMA.R_oeis_a376055_R1_H2_R1_H2_R1

/-- After factoring out equal powers, count the full extra valuation
of the sum of the remaining parts. -/
def H1 : Prop :=
  ∀ p a b : ℕ, p.Prime → 0 < a → 0 < b →
    let x := padicValNat p a
    let y := padicValNat p b
    x + (if x = y then padicValNat p (a/p^x + b/p^y) else 0) ≤
      padicValNat p (a+b) + (x-y)

/-- A cumulative lower bound on the valuation of a growing sum.
This applies independently to the base prime and to two. -/
def H2 : Prop :=
  (∀ p a b : ℕ, p.Prime → 0 < a → 0 < b →
    let x := padicValNat p a
    let y := padicValNat p b
    x + (if x = y then padicValNat p (a/p^x + b/p^y) else 0) ≤
      padicValNat p (a+b) + (x-y)) →
  ∀ (D B : ℕ → ℕ), (∀ i, 0 < D i) → (∀ i, 0 < B i) →
    (∀ i, D (i+1) = D i + B i) → ∀ p : ℕ, p.Prime →
    let v (j : ℕ) := padicValNat p (D j)
    let w (j : ℕ) := padicValNat p (B j)
    let gain (j : ℕ) := if v j = w j then
      padicValNat p (D j/p^(v j) + B j/p^(w j)) else 0
    let loss (j : ℕ) := v j - w j
    ∀ n, v 0 + (∑ j ∈ range n, gain j) - (∑ j ∈ range n, loss j) ≤ v n

/-- Removing the covered part of the odd prime power shows that
only the remaining exponent matters to the power-of-two test. -/
def H3 : Prop :=
  ∀ p e d a b : ℕ, p.Prime → Odd p → p^a ∣ d → 2^b ∣ d →
    Nat.log 2 (p^(e-a)) ≤ 2*b →
    ∀ k : ℕ, 2^k ∣ p^e - d % p^e → 2^k ∣ d^2

/-- A comparison of the two cumulative sums of valuation changes.
Only summands strictly before the target index occur in these sums. -/
def H4 : Prop :=
  let D : ℕ → ℕ := Nat.rec 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775 fun j d =>
    d + d^2 / ((2*j+33) - d % (2*j+33))
  let B (j : ℕ) := (D j)^2 / ((2*j+33) - D j % (2*j+33))
  let balance (p n : ℕ) :=
    let v (j : ℕ) := padicValNat p (D j)
    let w (j : ℕ) := padicValNat p (B j)
    let gain (j : ℕ) := if v j = w j then
      padicValNat p (D j/p^(v j) + B j/p^(w j)) else 0
    let loss (j : ℕ) := v j - w j
    v 0 + (∑ j ∈ range n, gain j) - (∑ j ∈ range n, loss j)
  ∀ n p e : ℕ, 400 ≤ n → p.Prime → 2 ≤ e → Odd e → 2*n+33=p^e →
    Nat.log 2 (p^(e-balance p n)) ≤ 2 * balance 2 n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376055_R1_H2_R1.H2 := by
  intro add accumulate test est n p e hn hp he ho eq
  let D : ℕ → ℕ := Nat.rec 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775 fun j d =>
    d + d^2 / ((2*j+33) - d % (2*j+33))
  let B (j : ℕ) := (D j)^2 / ((2*j+33) - D j % (2*j+33))
  let balance (p n : ℕ) :=
    let v (j : ℕ) := padicValNat p (D j)
    let w (j : ℕ) := padicValNat p (B j)
    let gain (j : ℕ) := if v j = w j then
      padicValNat p (D j/p^(v j) + B j/p^(w j)) else 0
    let loss (j : ℕ) := v j - w j
    v 0 + (∑ j ∈ range n, gain j) - (∑ j ∈ range n, loss j)
  have hD (i : ℕ) : D (i+1) = D i + B i := rfl
  have lower (i : ℕ) (hi : 2*i+33 ≤ D i) : D i ≤ B i := by
    let u := (2*i+33) - D i % (2*i+33)
    have hu : 0 < u := Nat.sub_pos_of_lt (Nat.mod_lt _ (by omega))
    apply (Nat.le_div_iff_mul_le hu).mpr
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (by unfold u; omega)
  have castD (i : ℕ) : 2*i+33 ≤ D i := by
    induction i with
    | zero => norm_num [D]
    | succ i ih =>
      rw [hD]
      have := lower i ih
      omega
  have dpos (i : ℕ) : 0 < D i := by have := castD i; omega
  have bpos (i : ℕ) : 0 < B i := (dpos i).trans_le (lower i (castD i))
  have dv (r : ℕ) (pr : r.Prime) : r^(balance r n) ∣ D n := by
    let _ : Fact r.Prime := ⟨pr⟩
    exact (padicValNat_dvd_iff_le (dpos n).ne').mpr
      (accumulate add D B dpos bpos hD r pr n)
  have op : Odd p := by
    rcases hp.eq_two_or_odd with h|h
    · have heven : 2 ∣ 2*n+33 := by rw [eq,h]; exact dvd_pow_self 2 (by omega)
      omega
    · exact Nat.odd_iff.mpr h
  change ∀ k : ℕ, 2^k ∣ (2*n+33) - D n % (2*n+33) → 2^k ∣ (D n)^2
  rw [eq]
  exact test p e (D n) (balance p n) (balance 2 n)
    hp op (dv p hp) (dv 2 Nat.prime_two) (est n p e hn hp he ho eq)

end OMA.R_oeis_a376055_R1_H2_R1_H2_R1

