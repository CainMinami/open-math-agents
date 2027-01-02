import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R2.H1
-- Credit: @Zauberio

/-!
# Nonempty Bit-Complemented Cook-Reckhow Proof Systems (`R1.H2.R2.H2.R3.H2.R2.H1.R2`)

Reduces general Cook-Reckhow super-polynomial proof lower bounds for 3-DNF-TAUT to nonempty
bit-complemented proof systems (`1 ≤ |π| ≤ q(|y|) + 1`) via `P' π := P (π.tail.map (!·))`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2_H1_R2

open ComplexityTheory

/-- No polytime Cook-Reckhow proof system for 3-DNF-TAUT admits nonempty proofs of length `1 ≤ |π| ≤ q(|y|) + 1`. -/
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
    (∀ y, D y = true → ∃ π, 1 ≤ π.length ∧ π.length ≤ q.eval y.length + 1 ∧ P π = y)

/-- Polynomial-time closure of dropping a tag bit and complementing proof bits before `P`. -/
def H2 : Prop :=
  ∀ P : List Bool → List Bool, IsPolyTime P →
    IsPolyTime (fun π : List Bool => P (π.tail.map (!·)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2.H1 := by
  intro hNoNE hWrap ⟨q, P, hP, hSound, hComp⟩
  have hinv : ∀ l : List Bool, (l.map (!·)).map (!·) = l := by
    intro l; induction l with | nil => rfl | cons b t ih => cases b <;> simp [ih]
  apply hNoNE
  refine ⟨q, fun π => P (π.tail.map (!·)), hWrap P hP, fun π => hSound _, fun y hy => ?_⟩
  obtain ⟨π, hlen, hPy⟩ := hComp y hy
  refine ⟨true :: π.map (!·), by simp, by simp [hlen], ?_⟩
  simp only [List.tail_cons, hinv, hPy]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2_H1_R2
