import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Bit-Complemented Decisional LWE (`1 / (2 * (n + 1)^k)`) to Decisional LWE

Reduces two-sided decisional LWE against uniform `ZMod (2^d)` (`R4.H1.R4.H2.R1.H1.R3.H1`) to
bit-complemented (`!D`) two-sided decisional LWE with margin `1 / (2 * (n + 1)^k)` (`H1`),
using Boolean-complement closure (`H2`) of `TM2ComputableInPolyTime`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R2

open Turing Finset
open scoped BigOperators

/-- Bit-complemented (`!D`) two-sided decisional LWE against uniform `ZMod (2^d)` with margin
`< 1 / (2 * (n + 1)^k)` across all shifts `j ≤ r`. -/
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
        !D (n, x, List.ofFn z.2, pack d (fun i =>
          θ.1.val * col d x i + e i + if i = j then q / 2 else 0))
      let packZ := fun b : Fin r → ZMod q =>
        (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
      let base := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (j : ℕ) =>
        𝔼 b : (Fin r → ZMod q),
          ((!D (n, List.ofFn z.1, List.ofFn z.2,
            packZ (b + fun i : Fin r => if i.val = j then ((q / 2 : ℕ) : ZMod q) else 0))).toNat : ℚ)
      ∀ j ≤ r,
        |(𝔼 θ : Seeds, 𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), ((obs z θ j).toNat : ℚ)) -
          (𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool), base z j)| <
          1 / (2 * ((n : ℚ) + 1) ^ k)

/-- Output bit-complement closure for `TM2ComputableInPolyTime` Boolean distinguishers. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
    p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ D : ℕ × List Bool × List Bool × List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) →
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) (fun p => !D p))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3.H1 := by
  intro hNot hNeg D coins hD k
  obtain ⟨N, hN⟩ := hNot (fun p => !D p) coins (hNeg D hD) k
  refine ⟨max N 1, fun n hn hd j hj => ?_⟩
  have hbound := hN n (le_trans (le_max_left _ _) hn) hd j hj
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hmono : 1 / (2 * ((n : ℚ) + 1) ^ k) ≤ 1 / (2 * (n : ℚ) ^ k) := by
    have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hnpos) (by linarith) k) (by norm_num))
  simpa only [Bool.not_not] using lt_of_lt_of_le hbound hmono

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3_H1_R2
