import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1
-- Single-game random-coordinate shift indistinguishability (comparing a uniformly random
-- half-modulus coordinate shift against the unshifted noisy scalar-product distribution,
-- with no zero-false-positive restriction on the distinguisher).

/-!
# Random-coordinate shift indistinguishability to one-sided probe hardness

In `R4.H1.R4.H2.R1.H1`, a polytime detector `D` with zero false positives on unshifted
noisy scalar products (`obs z θ r = false`) must rarely trigger when a single coordinate
`j < r` is shifted by `q / 2`.
We reduce this to a standard symmetric two-distribution indistinguishability assumption
(`H1`) with no clean-detector restriction: no polytime `D` can distinguish a uniformly
random coordinate shift `j ∈ Fin r` from the unshifted distribution `j = r` with
advantage `≥ 1 / n^k`.
When `obs z θ r = false` everywhere, the unshifted expectation is identically `0`, so
`H2` converts the normalized rational expectation bound directly into the unnormalized
integer count inequality for all `n ≥ max N 4`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2

open Turing Finset
open scoped BigOperators

/-- Unconditional two-distribution indistinguishability between a random coordinate shift
`j ∈ Fin r` and the unshifted noisy scalar-product distribution (`j = r`). -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
    p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  let pack := fun (d : ℕ) (y : ℕ → ℕ) =>
    (List.range (2 * d)).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
  let col := fun (d : ℕ) (x : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, ((x.drop (2 * d))[i * d + j]?.getD false).toNat * 2 ^ j
  ∀ (D : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n.sqrt / 2 →
      let d := n.sqrt / 2
      let r := 2 * d
      let q : ℕ := 2 ^ d
      let Seeds := Fin q × (Fin r → Fin (q / (8 * r) + 1))
      let obs := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (θ : Seeds) (j : ℕ) =>
        let x := List.ofFn z.1
        let e := fun i => if hi : i < r then (θ.2 ⟨i, hi⟩).val else 0
        D (n, x, List.ofFn z.2, pack d (fun i =>
          θ.1.val * col d x i + e i + if i = j then q / 2 else 0))
      (𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
          𝔼 j : Fin r, ((obs z θ j.val).toNat : ℚ)) -
      (𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
          ((obs z θ r).toNat : ℚ)) < 1 / (n : ℚ) ^ k

/-- Normalization bridge: for `n ≥ 4`, the rational expectation bound over `(Seeds, z, Fin r)`
implies the unnormalized natural-number sum inequality. -/
def H2 : Prop :=
  ∀ (n c k : ℕ) (S : Type) [Fintype S] [Nonempty S]
    (f : S → (Fin n → Bool) × (Fin c → Bool) → ℕ → Bool),
    4 ≤ n →
    let r := 2 * (n.sqrt / 2)
    (𝔼 θ : S, 𝔼 z : (Fin n → Bool) × (Fin c → Bool),
        𝔼 j : Fin r, ((f θ z j.val).toNat : ℚ)) < 1 / (n : ℚ) ^ k →
    (∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool), ∑ j ∈ range r, (f θ z j).toNat) * n ^ k <
      2 ^ (n + c) * Fintype.card S * r

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1.H1 := by
  intro hInd hBridge D coins hD k
  obtain ⟨N, hN⟩ := hInd D coins hD k
  refine ⟨max N 4, ?_⟩
  intro n hn
  dsimp only
  intro hclean
  have hnN : N ≤ n := le_trans (le_max_left N 4) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right N 4) hn
  have hd_pos : 1 ≤ n.sqrt / 2 := by
    have hsqrt : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  have hbound := hN n hnN hd_pos
  set d := n.sqrt / 2
  set r := 2 * d
  set q : ℕ := 2 ^ d
  let pack := fun (y : ℕ → ℕ) =>
    (List.range r).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
  let col := fun (x : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, ((x.drop r)[i * d + j]?.getD false).toNat * 2 ^ j
  let Seeds := Fin q × (Fin r → Fin (q / (8 * r) + 1))
  let obs := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (θ : Seeds) (j : ℕ) =>
    let x := List.ofFn z.1
    let e := fun i => if hi : i < r then (θ.2 ⟨i, hi⟩).val else 0
    D (n, x, List.ofFn z.2, pack (fun i =>
      θ.1.val * col x i + e i + if i = j then q / 2 else 0))
  have hzero : (𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
      ((obs z θ r).toNat : ℚ)) = 0 := by
    have hpt : ∀ θ z, ((obs z θ r).toNat : ℚ) = 0 := by
      intro θ z
      have hz := hclean z θ
      dsimp only [obs, pack, col, r, d, q] at hz ⊢
      rw [hz]
      rfl
    simp_rw [hpt]
    simp
  change (𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
      𝔼 j : Fin r, ((obs z θ j.val).toNat : ℚ)) -
    (𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
      ((obs z θ r).toNat : ℚ)) < 1 / (n : ℚ) ^ k at hbound
  rw [hzero, sub_zero] at hbound
  exact hBridge n (coins.eval n) k Seeds (fun θ z j => obs z θ j) hn4 hbound

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2
