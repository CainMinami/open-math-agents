import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2
-- Cook-Reckhow (1979): absence of a polynomially bounded propositional proof system
-- for explicit signed-unary 3-DNF-TAUT implies 3-DNF-TAUT ∉ NP.

/-!
# Cook-Reckhow proof complexity lower bound to 3-DNF-TAUT ∉ NP

A Cook-Reckhow propositional proof system for a tautology language `D` is a
polynomial-time function `P : List Bool → List Bool` whose image is `{y | D y = true}`,
and it is polynomially bounded if every tautology `y` has a proof `π` of length at most
`q(|y|)` with `P π = y`.
Given any NP verifier `(p, V)` for `D` and a concrete tautology `y₀`
(`(x₀ ∧ x₀ ∧ x₀) ∨ (¬x₀ ∧ ¬x₀ ∧ ¬x₀)`), `H2` compiles `(p, V, y₀)` into a
polynomially bounded proof system `P` whose outputs are always either `y₀` or
verified tautologies, contradicting `H1`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2

open ComplexityTheory

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit

private def unary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def lit : List Bool → Option (Lit × List Bool)
  | [] => none
  | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))

private def clause : List Bool → Option (Clause × List Bool) := fun bits => do
  let (a, rest) ← lit bits; let (b, rest) ← lit rest; let (c, rest) ← lit rest; some ((a, b, c), rest)

private def formula : ℕ → List Bool → Option (List Clause) :=
  Nat.rec (fun bits => if bits.isEmpty then some [] else none)
    (fun _ prev bits => if bits.isEmpty then some [] else do
      let (c, rest) ← clause bits; let cs ← prev rest; some (c :: cs))

private def taut12 : List Bool :=
  [true, false, true, false, true, false, false, false, false, false, false, false]

private lemma taut12_is_taut :
    @decide (∀ w : List Bool, w.length = taut12.length + 1 →
      (match formula taut12.length taut12 with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _) = true := by
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  intro w _
  have hparse : formula taut12.length taut12 =
      some [((true, 0), (true, 0), (true, 0)), ((false, 0), (false, 0), (false, 0))] := rfl
  rw [hparse]
  dsimp only
  cases h0 : w[0]?.getD false <;> simp [h0]

/-- No polynomially bounded Cook-Reckhow proof system exists for explicit signed-unary 3-DNF-TAUT. -/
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
    (∀ y, D y = true → ∃ π, π.length ≤ q.eval y.length ∧ P π = y)

/-- Cook-Reckhow compilation: any NP verifier plus one valid instance compiles to a proof system. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (y₀ : List Bool),
    IsPolyTime V →
    ∃ (q : Polynomial ℕ) (P : List Bool → List Bool),
      IsPolyTime P ∧
      (∀ π, P π = y₀ ∨ ∃ w, w.length ≤ p.eval (P π).length ∧ V (P π, w) = true) ∧
      (∀ y w, w.length ≤ p.eval y.length → V (y, w) = true →
        ∃ π, π.length ≤ q.eval y.length ∧ P π = y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3.H2 := by
  intro hNoPS hCompile hDNP
  obtain ⟨p, V, hV_poly, hV_spec⟩ := hDNP
  obtain ⟨q, P, hP_poly, hP_sound, hP_complete⟩ := hCompile p V taut12 hV_poly
  apply hNoPS
  refine ⟨q, P, hP_poly, ?_, ?_⟩
  · intro π
    rcases hP_sound π with h0 | ⟨w, hw, hV⟩
    · rw [h0]
      exact taut12_is_taut
    · exact (hV_spec (P π)).mpr ⟨w, hw, hV⟩
  · intro y hy
    obtain ⟨w, hw, hV⟩ := (hV_spec y).mp hy
    exact hP_complete y w hw hV

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R2
