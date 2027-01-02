import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1
-- Credit: @Zauberio

/-!
# Plain Ternary SIS (`{-1, 0, +1}` Kernel Vector) Hardness to High-Support Non-Stable SIS

Reduces `R4.H1.R4.H2.R3.H3.R4.H1` to plain ternary `{-1, 0, +1}` SIS kernel vector hardness
(`H1`: dropping the support-size and stability side conditions), via subset-filter probability
monotonicity (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1

open Turing Finset
open scoped BigOperators

/-- Plain ternary `{-1, 0, +1}` SIS short kernel vector hardness mod `2^d`. -/
def H1 : Prop :=
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fv) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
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
           else 0)) = 0)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / (n : ℚ)^k

/-- Subset-filter probability monotonicity for finite uniform distributions. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (D B : ℚ),
    0 < D → (∀ x, P x → Q x) →
    ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D < B →
    ((@Finset.filter α P _ Finset.univ).card : ℚ) / D < B

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H1 := by
  intro hSIS hMono fv coins hfv k
  obtain ⟨N, hN⟩ := hSIS fv coins hfv k
  refine ⟨N, fun n hn r => ?_⟩
  exact @hMono (Fin n → Bool) _ _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ((2 : ℚ)^n) (1 / (n : ℚ)^k) (by positivity)
    (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩) (hN n hn r)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1
