import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1
-- Credit: @Zauberio

/-!
# Plain Dense Matrix Ajtai/SIS Collision Resistance to High-Weight Non-Stable Collisions

Reduces `R4.H1.R4.H2.R3.H3.R3.H1` to plain dense-matrix Ajtai/SIS collision resistance (`H1`:
dropping the Hamming-weight and stability side conditions), via subset-filter probability
monotonicity (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R1

open Turing Finset
open scoped BigOperators

/-- Plain dense-matrix modular subset-sum (Ajtai/SIS) collision resistance mod `2^d`. -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fp : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun A : Fin (2*d*d) → Bool => fp (n, List.ofFn A, List.ofFn r)
      ((@Finset.filter (Fin (2*d*d) → Bool) (fun A =>
        let u := (out A).take (2*d)
        let v := ((out A).drop (2*d)).take (2*d)
        (out A).length = 4*d ∧ u ≠ v ∧ score d (List.ofFn A) u % 2^d = score d (List.ofFn A) v % 2^d)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^(2*d*d) < 1 / (n : ℚ)^k

/-- Subset-filter probability monotonicity for finite uniform distributions. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (D B : ℚ),
    0 < D → (∀ x, P x → Q x) →
    ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D < B →
    ((@Finset.filter α P _ Finset.univ).card : ℚ) / D < B

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3.H1 := by
  intro hSIS hMono fp advice hfp k
  obtain ⟨N, hN⟩ := hSIS fp advice hfp k
  refine ⟨N, fun n hn r => ?_⟩
  exact @hMono (Fin (2*(n.sqrt/2)*(n.sqrt/2)) → Bool) _ _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ((2 : ℚ)^(2*(n.sqrt/2)*(n.sqrt/2)))
    (1 / (n : ℚ)^k) (by positivity)
    (fun A hA => ⟨hA.1, hA.2.1, hA.2.2.1⟩) (hN n hn r)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R1
