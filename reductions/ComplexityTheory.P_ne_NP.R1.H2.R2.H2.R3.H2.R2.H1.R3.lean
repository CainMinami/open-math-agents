import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R2.H1
-- Credit: @Zauberio

/-!
# Even-Length Reversed-Prefix Cook-Reckhow Proof Systems (`R1.H2.R2.H2.R3.H2.R2.H1.R3`)

Reduces Cook-Reckhow super-polynomial proof lower bounds for 3-DNF-TAUT to even-length
doubled-proof systems (`|π| ≤ 2 * q(|y|) ∧ |π| % 2 = 0`) via `P' π := P (π.take (π.length / 2)).reverse`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2_H1_R3

open ComplexityTheory

/-- No polytime Cook-Reckhow proof system for 3-DNF-TAUT admits even-length proofs of length `≤ 2 * q(|y|)`. -/
def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length+1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  ¬ ∃ (q : Polynomial ℕ) (P : List Bool → List Bool),
    IsPolyTime P ∧
    (∀ π, D (P π) = true) ∧
    (∀ y, D y = true → ∃ π, π.length % 2 = 0 ∧ π.length ≤ 2 * q.eval y.length ∧ P π = y)

/-- Polynomial-time closure of taking the reversed first half of a proof before `P`. -/
def H2 : Prop :=
  ∀ P : List Bool → List Bool, IsPolyTime P →
    IsPolyTime (fun π : List Bool => P (π.take (π.length / 2)).reverse)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2.H1 := by
  intro hNoEven hWrap ⟨q, P, hP, hSound, hComp⟩
  apply hNoEven
  refine ⟨q, fun π => P (π.take (π.length / 2)).reverse, hWrap P hP, fun π => hSound _, fun y hy => ?_⟩
  obtain ⟨π, hlen, hPy⟩ := hComp y hy
  refine ⟨π.reverse ++ π.reverse, by simp; omega, by simp; omega, ?_⟩
  dsimp only
  have hhalf : (π.reverse ++ π.reverse).length / 2 = π.reverse.length := by simp; omega
  rw [hhalf, List.take_left, List.reverse_reverse, hPy]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2_H1_R3
