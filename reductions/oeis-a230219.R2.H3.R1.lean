import OMAReductions.R_oeis_a230219_R2

/-!
Eliminate the sum over the complementary frequencies. Character
orthogonality gives the exact full sum, including its multiplicity.
Since the modulus exceeds 2T, congruence of a triple to T is equality.
For each ordered pair the third entry is forced, so the remaining
estimate only involves the major arcs and a double counting sum.
-/

namespace OMA.R_oeis_a230219_R2_H3_R1

def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (T : ℕ) (A B : Finset ℕ),
  let F := fun k : ZMod M =>
    ZMod.stdAddChar ((T : ZMod M) * k) *
      (∑ p ∈ A, ZMod.stdAddChar (-((p : ZMod M) * k))) ^ 2 *
      (∑ r ∈ B, ZMod.stdAddChar (-((r : ZMod M) * k)))
  ∑ k, F k = ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
    if ((p + q + r : ℕ) : ZMod M) = (T : ZMod M) then (M : ℂ) else 0

def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (T : ℕ) (A B : Finset ℕ), 2 * T < M →
    (∀ p ∈ A, p ≤ T) → (∀ r ∈ B, r ≤ T) →
    (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
      if ((p + q + r : ℕ) : ZMod M) = (T : ZMod M) then (M : ℂ) else 0) =
    (M : ℂ) * ((∑ p ∈ A, (A.filter fun q => p + q ≤ T ∧ T - (p + q) ∈ B).card : ℕ) : ℂ)

def H3 : Prop :=
  ∀ n : ℕ, 4194304 < n →
  let T := 2 * n + 1
  let M := 2 ^ (Nat.log 2 (2 * T) + 1)
  let Q := (Nat.log 2 T) ^ 2
  let A := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ (p + 6).Prime ∧ (3 * p + 8).Prime)
  let B := A.filter (fun r => (T + 9 - r).Prime)
  let C := (Finset.univ : Finset (ZMod M)).filter (fun (k : ZMod M) =>
    0 < ((Finset.Icc 1 Q).filter fun (q : ℕ) =>
      0 < ((Finset.range (q + 1)).filter fun (b : ℕ) =>
        Int.natAbs ((q : ℤ) * k.val - (b : ℤ) * M) ≤ 4 * Q).card).card)
  let F := fun k : ZMod M =>
    ZMod.stdAddChar ((T : ZMod M) * k) *
      (∑ p ∈ A, ZMod.stdAddChar (-((p : ZMod M) * k))) ^ 2 *
      (∑ r ∈ B, ZMod.stdAddChar (-((r : ZMod M) * k)))
  (∑ k ∈ C, F k).re ≤ 2 * (M : ℝ) * ((∑ p ∈ A, (A.filter fun q => p + q ≤ T ∧ T - (p + q) ∈ B).card : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230219_R2.H3 := by
  intro h₁ h₂ h₃ n hn
  let T := 2 * n + 1
  let M := 2 ^ (Nat.log 2 (2 * T) + 1)
  let Q := (Nat.log 2 T) ^ 2
  let A := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ (p + 6).Prime ∧ (3 * p + 8).Prime)
  let B := A.filter (fun r => (T + 9 - r).Prime)
  let C := (Finset.univ : Finset (ZMod M)).filter (fun (k : ZMod M) =>
    0 < ((Finset.Icc 1 Q).filter fun (q : ℕ) =>
      0 < ((Finset.range (q + 1)).filter fun (b : ℕ) =>
        Int.natAbs ((q : ℤ) * k.val - (b : ℤ) * M) ≤ 4 * Q).card).card)
  let F := fun k : ZMod M =>
    ZMod.stdAddChar ((T : ZMod M) * k) *
      (∑ p ∈ A, ZMod.stdAddChar (-((p : ZMod M) * k))) ^ 2 *
      (∑ r ∈ B, ZMod.stdAddChar (-((r : ZMod M) * k)))
  let N := ∑ p ∈ A, (A.filter fun q => p + q ≤ T ∧ T - (p + q) ∈ B).card
  have ha (p) (hp : p ∈ A) : p ≤ T :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hb (r) (hr : r ∈ B) : r ≤ T := ha r (Finset.mem_filter.mp hr).1
  have hm : 2 * T < M := Nat.lt_pow_succ_log_self (by decide) (2 * T)
  have htotal : ∑ k, F k = (M : ℂ) * (N : ℂ) :=
    (h₁ M T A B).trans (h₂ M T A B hm ha hb)
  have hreal : (∑ k ∈ (Finset.univ \ C), F k).re + (∑ k ∈ C, F k).re = (M : ℝ) * N := by
    rw [← Complex.add_re, Finset.sum_sdiff (Finset.subset_univ C), htotal]
    simp
  have hmain : (∑ k ∈ C, F k).re ≤ 2 * (M : ℝ) * N := h₃ n hn
  change 0 ≤ (∑ k ∈ C, F k).re / 2 + (∑ k ∈ (Finset.univ \ C), F k).re
  linarith only [hreal, hmain]

end OMA.R_oeis_a230219_R2_H3_R1
