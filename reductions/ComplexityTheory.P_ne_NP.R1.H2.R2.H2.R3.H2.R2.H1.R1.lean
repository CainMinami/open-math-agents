import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R2.H1
-- Credit: @Zauberio

/-!
# Exact-Length Cook-Reckhow Proof Systems for 3-DNF-TAUT (`R1.H2.R2.H2.R3.H2.R2.H1.R1`)

Reduces bounded-length Cook-Reckhow super-polynomial proof lower bounds (`|π| ≤ q(|y|)`) to
exact-length Cook-Reckhow lower bounds (`|π| = q(|y|)`) via unary-delimiter proof padding
`π' := 0^(q(|y|) - |π|) ++ 1 :: π` and decoder `strip π' := (π'.dropWhile (!·)).tail`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2_H1_R1

open ComplexityTheory

/-- No polynomial-time Cook-Reckhow proof system for 3-DNF-TAUT admits exact-length `q(|y|)` proofs. -/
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
    (∀ y, D y = true → ∃ π, π.length = q.eval y.length ∧ P π = y)

/-- Polynomial-time closure of stripping leading `false` padding and one delimiter bit before `P`. -/
def H2 : Prop :=
  ∀ P : List Bool → List Bool, IsPolyTime P →
    IsPolyTime (fun π : List Bool => P (π.dropWhile (!·)).tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2.H1 := by
  intro hNoExact hStrip ⟨q, P, hP, hSound, hComp⟩
  apply hNoExact
  refine ⟨q + Polynomial.C 1, fun π => P (π.dropWhile (!·)).tail, hStrip P hP,
    fun π => hSound _, fun y hy => ?_⟩
  obtain ⟨π, hlen, hPy⟩ := hComp y hy
  refine ⟨List.replicate (q.eval y.length - π.length) false ++ true :: π, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_cons,
      Polynomial.eval_add, Polynomial.eval_C]
    omega
  · dsimp only
    have hdw : (List.replicate (q.eval y.length - π.length) false ++ true :: π).dropWhile (!·) =
        true :: π := by
      induction (q.eval y.length - π.length) with
      | zero => simp [List.dropWhile_cons]
      | succ k ih => simpa [List.replicate_succ, List.dropWhile_cons] using ih
    rw [hdw, List.tail_cons, hPy]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2_H1_R1
