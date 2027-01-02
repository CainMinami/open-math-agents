import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Sub-Exponential `2^(-d/2)` Decisional LWE to Negligible Decisional LWE

Reduces two-sided negligible (`< 1 / (2 * n^k)`) decisional LWE against uniform `ZMod (2^d)`
(`R4.H1.R4.H2.R1.H1.R3.H1`) to sub-exponential (`< 1 / 2^(d/2)`, where `d = n.sqrt / 2`)
decisional LWE (`H1`), using the asymptotic dominance `2 * n^k ≤ 2^(n.sqrt / 4)` (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R1

open Turing Finset
open scoped BigOperators

/-- Sub-exponential two-sided decisional LWE against uniform `ZMod (2^d)` labels with advantage
strictly below `1 / 2^(d/2)` across all shifts `j ≤ r`. -/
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
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n.sqrt / 2 →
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
          1 / (2 : ℚ) ^ (d / 2)

/-- Asymptotic dominance `2 * n^k ≤ 2^((n.sqrt / 2) / 2)` for every polynomial degree `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, 2 * (n : ℚ) ^ k ≤ (2 : ℚ) ^ ((n.sqrt / 2) / 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3.H1 := by
  intro hSub hDom D coins hD k
  obtain ⟨N₁, hN₁⟩ := hSub D coins hD
  obtain ⟨N₂, hN₂⟩ := hDom k
  refine ⟨max (max N₁ N₂) 1, fun n hn hd j hj => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnpos : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hbound := hN₁ n hn1 hd j hj
  have hle := hN₂ n hn2
  have hmono : 1 / (2 : ℚ) ^ ((n.sqrt / 2) / 2) ≤ 1 / (2 * (n : ℚ) ^ k) := by
    have hq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
    exact one_div_le_one_div_of_le (by positivity) hle
  exact lt_of_lt_of_le hbound hmono

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R1
