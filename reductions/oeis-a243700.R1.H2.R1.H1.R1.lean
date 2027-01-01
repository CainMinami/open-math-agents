import OMAReductions.R_oeis_a243700_R1_H2_R1

/-!
Use the finite image of a prefix, splitting at its right endpoint n.
Write t for the number of values above n, and E for their total excess over n.
Among the values at most n there must be t holes. The largest possible
contribution from these low values occurs when the holes are 1 through t.
Consequently the prefix sum is at most n(n+1)/2 + nt - t(t+1)/2 + E.

Only upper bounds on the two tail statistics are needed. In particular,
nothing here prescribes a limiting slope or the limit of the rescaled sum.
The greedy criterion in H2 comes from the stock argument of oeis-a243700.R2.
-/

namespace OMA.R_oeis_a243700_R1_H2_R1_H1_R1
open OMA.S_oeis_a243700 Filter Finset

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), Set.InjOn a (Icc 1 n : Finset ℕ) →
    let t := ((Icc 1 n).filter fun k => n < a k).card
    2 * (∑ k ∈ Icc 1 n, a k) + t*(t+1) ≤
      n*(n+1) + 2*n*t + 2 * ∑ k ∈ Icc 1 n, (a k - n)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a →
    (∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 1 n, a k) < (n+1)*n) →
    ∀ᶠ n : ℕ in atTop,
      (n-1 ∣ ∑ k ∈ Icc 1 (n-1), a k) ∨
      (n-2 ∣ ∑ k ∈ Icc 1 (n-2), a k)

def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ n : ℕ in atTop,
    5 * ((Icc 1 n).filter fun k => n < a k).card ≤ 2*n

def H4 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ n : ℕ in atTop,
    6 * (∑ k ∈ Icc 1 n, (a k - n)) ≤ n*n

lemma estimate {n s t e : ℕ} (hn : 1 ≤ n)
    (hs : 2*s + t*(t+1) ≤ n*(n+1) + 2*n*t + 2*e)
    (ht : 5*t ≤ 2*n) (he : 6*e ≤ n*n) : s < (n+1)*n := by
  have hcross : 50*n*t ≤ 16*n*n + 25*t*t := by
    have heq : 2*n = 5*t+(2*n-5*t) := by omega
    have h₁ := congrArg (· * n) heq
    have h₂ := congrArg (· * t) heq
    have h₃ := congrArg (· * (2*n-5*t)) heq
    nlinarith [Nat.mul_le_mul_left n ht, Nat.zero_le ((2*n-5*t)^2)]
  nlinarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a243700_R1_H2_R1.H1 := by
  intro h d c e a _ ha
  apply d a ha
  filter_upwards [eventually_ge_atTop (1 : ℕ), c a ha, e a ha] with n hn hc he
  have hi : Set.InjOn a (Icc 1 n : Finset ℕ) := by
    intro i hi j hj eq
    exact ha.1.2.2.2.1 i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 eq
  exact estimate hn (h a n hi) hc he

end OMA.R_oeis_a243700_R1_H2_R1_H1_R1
