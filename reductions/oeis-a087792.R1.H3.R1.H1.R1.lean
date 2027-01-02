import OMAReductions.R_oeis_a087792_R1_H3_R1

/-!
# A finite word criterion for the discrepancy

After translating the ceiling by two, the remainders are ternary digits.
Telescoping eliminates the orbit and leaves a single congruence for each
length. Each digit contributes one minus the signed residue indicator.
-/
namespace OMA.R_oeis_a087792_R1_H3_R1_H1_R1

open OMA.S_oeis_a087792 Finset

def H1 : Prop :=
  ∀ k : ℕ, 4 * ((⌈S^[k] 1⌉ : ℤ) + 2) =
    3 * ((⌈S^[k+1] 1⌉ : ℤ) + 2) + ((⌈S^[k] 1⌉ : ℤ) + 2) % 3

def H2 : Prop :=
  ∀ y d : ℕ → ℤ, (∀ k, 4 * y k = 3 * y (k+1) + d k) → ∀ N : ℕ,
    4^N * y 0 = 3^N * y N + ∑ k ∈ range N, 3^k * 4^(N-1-k) * d k

def H3 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, ∀ d : ℕ → ℤ, (∀ k < N, 0 ≤ d k ∧ d k ≤ 2) →
    (3:ℤ)^N ∣ 4^N * 3 - (∑ k ∈ range N, 3^k * 4^(N-1-k) * d k) →
    7 * (N : ℤ) ≤ 8 * (∑ k ∈ range N, d k) + C

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087792_R1_H3_R1.H1 := by
  rintro h₁ h₂ ⟨C,hC⟩
  let y := fun k : ℕ => (⌈S^[k] 1⌉ : ℤ) + 2
  let d := fun k => y k % 3
  have hy : y 0 = 3 := by norm_num [y]
  refine ⟨C, fun N => ?_⟩
  have hw := h₂ y d h₁ N
  rw [hy] at hw
  have hb := hC N d (fun k _ => by dsimp [d]; omega)
    ⟨y N, by rw [hw]; ring⟩
  have hs : (∑ k ∈ range N, d k) +
      (Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 1) N : ℤ) =
      N + (Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 0) N : ℤ) := by
    clear hw hb
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.count_succ, Nat.count_succ]
      change (∑ k ∈ range n, d k) + ((⌈S^[n] 1⌉ : ℤ) + 2) % 3 + _ = _
      split_ifs <;> omega
  omega

end OMA.R_oeis_a087792_R1_H3_R1_H1_R1
