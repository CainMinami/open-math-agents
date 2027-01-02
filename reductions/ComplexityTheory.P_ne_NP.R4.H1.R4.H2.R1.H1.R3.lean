import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1
-- Symmetric two-sided decisional LWE against uniform `ZMod (2^d)` labels (with no
-- clean-detector hypothesis and no complement-machine assumption) via `ZMod (2^d)`
-- additive translation invariance.

/-!
# Symmetric two-sided decisional LWE to one-sided probe hardness

Suppose every polytime distinguisher `D` has two-sided distinguishing advantage strictly
below `1 / (2 * n^k)` between the noisy scalar-product distribution `obs z θ j` (for every
shift `j ≤ r`, including the unshifted case `j = r`) and the corresponding uniform
`ZMod (2^d)` distribution `base z j`, with NO clean-detector restriction on `D`.
If `D` happens to reject all unshifted noisy samples (`obs z θ r = false`), then the
two-sided bound at `j = r` forces `𝔼_z [base z r] < 1 / (2 * n^k)` directly (without
needing Boolean-complement closure of `TM2ComputableInPolyTime`). By `H2` (translation
invariance of the uniform distribution on `Fin r → ZMod (2^d)` under adding `(q/2)·e_j`
plus rational-to-integer normalization), every shift `j < r` satisfies
`𝔼_{θ, z} [obs z θ j] < 1 / (2 * n^k) + 1 / (2 * n^k) = 1 / n^k`, yielding the exact
unnormalized probe bound of `R4.H1.R4.H2.R1.H1`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3

open Turing Finset
open scoped BigOperators

/-- Unconditional two-sided decisional LWE bound against uniform `ZMod (2^d)` labels
across all shifts `j ≤ r` (including `j = r`), with no zero-false-positive condition. -/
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
      let packZ := fun b : Fin r → ZMod q =>
        (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
      let base := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (j : ℕ) =>
        𝔼 b : (Fin r → ZMod q),
          ((D (n, List.ofFn z.1, List.ofFn z.2,
            packZ (b + fun i : Fin r => if i.val = j then ((q / 2 : ℕ) : ZMod q) else 0))).toNat : ℚ)
      ∀ j ≤ r,
        |(𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), ((obs z θ j).toNat : ℚ)) -
          (𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), base z j)| <
          1 / (2 * (n : ℚ) ^ k)

/-- Translation invariance of uniform `Fin r → ZMod (2^d)` expectations under coordinate shifts
plus rational-to-natural-number normalization for `n ≥ 4`. -/
def H2 : Prop :=
  (∀ (d : ℕ) (f : (Fin (2 * d) → ZMod (2 ^ d)) → ℚ) (s : Fin (2 * d) → ZMod (2 ^ d)),
    (𝔼 b : Fin (2 * d) → ZMod (2 ^ d), f (b + s)) =
      𝔼 b : Fin (2 * d) → ZMod (2 ^ d), f b) ∧
  (∀ (n c k : ℕ) (S : Type) [Fintype S] [Nonempty S]
    (f : S → (Fin n → Bool) × (Fin c → Bool) → ℕ → Bool),
    4 ≤ n →
    let r := 2 * (n.sqrt / 2)
    (∀ j < r, (𝔼 θ : S, 𝔼 z : (Fin n → Bool) × (Fin c → Bool), ((f θ z j).toNat : ℚ)) <
      1 / (n : ℚ) ^ k) →
    (∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool), ∑ j ∈ range r, (f θ z j).toNat) * n ^ k <
      2 ^ (n + c) * Fintype.card S * r)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1.H1 := by
  rintro hLWE ⟨hTrans, hNorm⟩ D coins hD k
  obtain ⟨N, hN⟩ := hLWE D coins hD k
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
  let packZ := fun b : Fin r → ZMod q =>
    (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
  let base := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (j : ℕ) =>
    𝔼 b : (Fin r → ZMod q),
      ((D (n, List.ofFn z.1, List.ofFn z.2,
        packZ (b + fun i : Fin r => if i.val = j then ((q / 2 : ℕ) : ZMod q) else 0))).toNat : ℚ)
  have hbase_eq : ∀ z j, base z j = base z r := by
    intro z j
    dsimp only [base]
    rw [hTrans d (fun b => ((D (n, List.ofFn z.1, List.ofFn z.2, packZ b)).toNat : ℚ))]
    rw [hTrans d (fun b => ((D (n, List.ofFn z.1, List.ofFn z.2, packZ b)).toNat : ℚ))]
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
  have hbr := hbound r le_rfl
  change |(𝔼 θ : Seeds, 𝔼 z, ((obs z θ r).toNat : ℚ)) - (𝔼 z, base z r)| < 1 / (2 * (n : ℚ) ^ k) at hbr
  rw [hzero, zero_sub, abs_neg] at hbr
  have hbase_lt : (𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), base z r) <
      1 / (2 * (n : ℚ) ^ k) :=
    (abs_lt.mp hbr).2
  have hper_j : ∀ j < r,
      (𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
        ((obs z θ j).toNat : ℚ)) < 1 / (n : ℚ) ^ k := by
    intro j hj
    have hbj := hbound j hj.le
    change |(𝔼 θ : Seeds, 𝔼 z, ((obs z θ j).toNat : ℚ)) - (𝔼 z, base z j)| <
      1 / (2 * (n : ℚ) ^ k) at hbj
    have hdiff := (abs_lt.mp hbj).2
    have hbeq : (𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), base z j) =
        𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), base z r := by
      simp_rw [hbase_eq]
    rw [hbeq] at hdiff
    have hhalf : 1 / (2 * (n : ℚ) ^ k) + 1 / (2 * (n : ℚ) ^ k) = 1 / (n : ℚ) ^ k := by
      have hpos : (n : ℚ) ^ k ≠ 0 := by
        have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      field_simp
      ring
    linarith
  exact hNorm n (coins.eval n) k Seeds (fun θ z j => obs z θ j) hn4 hper_j

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3
