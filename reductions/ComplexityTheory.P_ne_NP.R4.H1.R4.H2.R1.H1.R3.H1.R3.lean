import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Total-Shift `L₁` Decisional LWE to Per-Shift Decisional LWE

Reduces per-shift two-sided decisional LWE (`R4.H1.R4.H2.R1.H1.R3.H1`) to the `L₁`-summed
decisional LWE bound over all `r + 1` shifts `j ∈ range (r + 1)` (`H1`), using non-negativity
of finite sums (`H2`) to extract every individual shift bound `j ≤ r`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R3

open Turing Finset
open scoped BigOperators

/-- `L₁`-summed two-sided decisional LWE over all `r + 1` shifts `j ∈ range (r + 1)` against
uniform `ZMod (2^d)` labels. -/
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
      (∑ j ∈ range (r + 1),
        |(𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), ((obs z θ j).toNat : ℚ)) -
          (𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), base z j)|) <
        1 / (2 * (n : ℚ) ^ k)

/-- Non-negative finite sum extraction: if a sum of non-negative rationals over `range m` is
strictly less than `B`, then every term `j < m` is strictly less than `B`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (f : ℕ → ℚ) (B : ℚ),
    (∀ i < m, 0 ≤ f i) →
    (∑ i ∈ range m, f i) < B →
    ∀ j < m, f j < B

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3.H1 := by
  intro hSum hExt D coins hD k
  obtain ⟨N, hN⟩ := hSum D coins hD k
  refine ⟨N, fun n hn hd j hj => ?_⟩
  have hbound := hN n hn hd
  exact hExt (2 * (n.sqrt / 2) + 1) _ (1 / (2 * (n : ℚ) ^ k))
    (fun _ _ => abs_nonneg _) hbound j (Nat.lt_succ_of_le hj)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R3
