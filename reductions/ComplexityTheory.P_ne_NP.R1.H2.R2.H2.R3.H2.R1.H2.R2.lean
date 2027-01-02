import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2
-- Cook-Reckhow (1979) super-polynomial proof complexity lower bound for exact-length 3-DNF-TAUT.

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R2

open ComplexityTheory

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit

private def unary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def lit : List Bool → Option (Lit × List Bool)
  | [] => none
  | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))

private def clause (bits : List Bool) : Option (Clause × List Bool) := do
  let (a, rest) ← lit bits
  let (b, rest) ← lit rest
  let (c, rest) ← lit rest
  some ((a, b, c), rest)

private def formula : ℕ → List Bool → Option (List Clause) :=
  Nat.rec (fun bits => if bits.isEmpty then some [] else none)
    (fun _ prev bits => if bits.isEmpty then some [] else do
      let (c, rest) ← clause bits
      let cs ← prev rest
      some (c :: cs))

private def taut0 : List Bool :=
  [true, false, true, false, true, false, false, false, false, false, false, false]

private lemma taut0_is_taut :
    ∀ w : List Bool, w.length = taut0.length + 1 →
      (match formula taut0.length taut0 with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true := by
  intro w _
  have hf : formula taut0.length taut0 =
      some [((true, 0), (true, 0), (true, 0)), ((false, 0), (false, 0), (false, 0))] := by decide
  rw [hf]
  cases h0 : w[0]?.getD false <;> simp [h0]

/-- Cook-Reckhow (1979) super-polynomial proof complexity lower bound for signed-unary 3-DNF-TAUT. -/
def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a, rest) ← lit bits; let (b, rest) ← lit rest; let (c, rest) ← lit rest; some ((a, b, c), rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c, rest) ← clause bits; let cs ← prev rest; some (c :: cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length + 1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  ¬ ∃ (P : List Bool → List Bool) (q : Polynomial ℕ),
    IsPolyTime P ∧
    (∀ u, D (P u) = true) ∧
    (∀ y, D y = true → ∃ u, u.length ≤ q.eval y.length ∧ P u = y)

/-- Compiling an exact-length verifier `(p, V)` with a fixed base tautology `y₀` into a
polynomially bounded proof system `P` whose outputs either equal `y₀` or have exact-length witnesses. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (y₀ : List Bool),
    IsPolyTime V →
    ∃ (q : Polynomial ℕ) (P : List Bool → List Bool),
      IsPolyTime P ∧
      (∀ π, P π = y₀ ∨ ∃ w, w.length = p.eval (P π).length + 1 ∧ V (P π, w) = true) ∧
      (∀ y w, w.length = p.eval y.length + 1 → V (y, w) = true →
        ∃ π, π.length ≤ q.eval y.length ∧ P π = y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1.H2 := by
  intro hCR hCompile ⟨p, V, hV, hSpec⟩
  obtain ⟨q, P, hP, hSound, hComp⟩ := hCompile p V taut0 hV
  apply hCR
  refine ⟨P, q, hP, ?_, ?_⟩
  · intro u
    rcases hSound u with h0 | ⟨w, hw, hVw⟩
    · rw [h0]; exact @decide_eq_true _ (Classical.propDecidable _) taut0_is_taut
    · exact (hSpec (P u)).mpr ⟨w, hw, hVw⟩
  · intro y hy
    obtain ⟨w, hw, hVw⟩ := (hSpec y).mp hy
    exact hComp y w hw hVw

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R2
