import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1
-- Credit: @Zauberio

/-!
# Sub-Exponential `2^(-d/2)` High-Support Ternary SIS Kernel Hardness

Reduces `R4.H1.R4.H2.R3.H3.R4.H1` to sub-exponential (`< 1 / 2^(d/2)`) high-support ternary SIS
kernel hardness (`H1`), via asymptotic dominance `n^k ≤ 2^((n.sqrt / 2) / 2)` (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R2

open Turing Finset
open scoped BigOperators

/-- Sub-exponential (`< 1 / 2^(d/2)`) high-support ternary SIS kernel hardness mod `2^d`. -/
def H1 : Prop :=
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fv) →
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun x : Fin n → Bool => fv (n, List.ofFn x, List.ofFn r)
      ((@Finset.filter (Fin n → Bool) (fun x =>
        let a := (List.ofFn x).drop (2*d)
        let m := (out x).take (2*d)
        let p := ((out x).drop n).take (2*d)
        (out x).length = 2*n ∧
        (∀ i : Fin (2*d), p[i.val]?.getD false = true → m[i.val]?.getD false = true) ∧
        (∃ i : Fin (2*d), m[i.val]?.getD false = true) ∧
        (∑ i ∈ range (2*d),
          (if m[i]?.getD false then
            if p[i]?.getD false then (colVal d a i : ZMod (2^d)) else -(colVal d a i : ZMod (2^d))
           else 0)) = 0 ∧
        d < 6 * (univ.filter fun i : Fin (2*d) => m[i.val]?.getD false = true).card)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / (2 : ℚ)^(d / 2)

/-- Asymptotic dominance `n^k ≤ 2^((n.sqrt / 2) / 2)` for every polynomial degree `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, (n : ℚ) ^ k ≤ (2 : ℚ) ^ ((n.sqrt / 2) / 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H1 := by
  intro hSub hDom fv coins hfv k
  obtain ⟨N₁, hN₁⟩ := hSub fv coins hfv
  obtain ⟨N₂, hN₂⟩ := hDom k
  refine ⟨max (max N₁ N₂) 1, fun n hn r => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnpos : 1 ≤ n := le_trans (le_max_right _ _) hn
  set d := n.sqrt / 2
  have hmono : 1 / (2 : ℚ) ^ ((n.sqrt / 2) / 2) ≤ 1 / (n : ℚ) ^ k := by
    have hq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
    exact one_div_le_one_div_of_le (pow_pos hq k) (hN₂ n hn2)
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    (lt_of_lt_of_le (hN₁ n hn1 r) hmono)
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R2
