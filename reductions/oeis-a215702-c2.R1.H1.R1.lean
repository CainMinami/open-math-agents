import OMAReductions.R_oeis_a215702_c2_R1

/-!
The sieve need only test odd primes in the progression 1 mod 8192.
For an odd prime the local multiplicity is the number of units of
order 8192. At 2 the single root contributes the factor 1.

This separates evaluating the numerical Euler product (taken in
increasing prime order) from the distribution of the sifted bases.
The factor 1/4096 accounts for the degree.
-/

namespace OMA.R_oeis_a215702_c2_R1_H1_R1
open OMA.S_oeis_a215702_c2 Finset Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ b : ℕ, 1 < b → (Nat.Prime (1+b^4096) ↔
    Even b ∧ ∀ q ∈ (b^2048).primesLE, 8192 ∣ q-1 → ¬ q ∣ 1+b^4096)

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 →
    Nat.card {u : (ZMod p)ˣ // (u : ZMod p)^4096 = -1} =
      if 8192 ∣ p-1 then 4096 else 0

def H3 : Prop :=
  ∃ c : ℝ, |c - 0.00205697| ≤ 1 / 10 ^ 8 ∧
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesLE,
        (if p = 2 then (1:ℝ) else
          ((p:ℝ) - (if 8192 ∣ p-1 then 4096 else 0)) / ((p:ℝ)-1))) / 4096)
      atTop (𝓝 c)

def H4 : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesLE,
        (if p = 2 then (1:ℝ) else
          ((p:ℝ) - (Nat.card {u : (ZMod p)ˣ // (u : ZMod p)^4096 = -1} : ℝ)) / ((p:ℝ)-1))) / 4096)
      atTop (𝓝 c) →
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (((Ioo 1 (10^n)).filter (fun b : ℕ =>
        Even b ∧ ∀ q ∈ (b^2048).primesLE, 8192 ∣ q-1 → ¬ q ∣ 1+b^4096)).card : ℝ))
      (fun n : ℕ => c * Li ((10 : ℝ) ^ n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a215702_c2_R1.H1 := by
  intro sieve localCount eval dist
  obtain ⟨c,hc,hlim⟩ := eval
  have bounds := abs_le.mp hc
  refine ⟨c,by linarith,hc,?_⟩
  have eq : (fun n : ℕ => (a n : ℝ)) =
      (fun n : ℕ => (((Ioo 1 (10^n)).filter (fun b : ℕ =>
        Even b ∧ ∀ q ∈ (b^2048).primesLE, 8192 ∣ q-1 → ¬ q ∣ 1+b^4096)).card : ℝ)) := by
    funext n
    unfold a
    exact congrArg (fun s : Finset ℕ => (s.card : ℝ))
      (filter_congr (fun b hb => sieve b (mem_Ioo.mp hb).1))
  rw [eq]
  apply dist c (by linarith)
  apply hlim.congr'
  filter_upwards with N
  congr 1
  refine prod_congr rfl (fun p hp => ?_)
  by_cases h : p = 2
  · simp [h]
  rw [localCount p (Nat.mem_primesLE.mp hp).2 h]
  split_ifs <;> norm_num

end OMA.R_oeis_a215702_c2_R1_H1_R1
