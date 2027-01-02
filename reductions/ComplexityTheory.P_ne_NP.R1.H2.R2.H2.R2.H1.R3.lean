import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1
-- Credit: @Zauberio

/-!
Schaefer's reduction from Search Positive 1-in-3-SAT (Exact 1-in-3 Satisfiability) to Search 3-SAT
(`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1`):
given a positive 3-CNF formula `F : List (List Bool × List Bool × List Bool)` where each clause
`(u, v, w)` specifies three variables by unary indices `u.length, v.length, w.length : ℕ`, map
every 1-in-3 clause `(x_u, x_v, x_w)` to the four 3-SAT clauses
`(x_u ∨ x_v ∨ x_w) ∧ (¬x_u ∨ ¬x_v ∨ ¬x_v) ∧ (¬x_u ∨ ¬x_w ∨ ¬x_w) ∧ (¬x_v ∨ ¬x_w ∨ ¬x_w)`
serialized into the signed-unary 3-SAT format of `R1.H2.R2.H2.R2.H1`. An assignment satisfies all
four clauses iff exactly one of `x_u, x_v, x_w` is `true`.
* `H1`: Search Positive 1-in-3-SAT (with unary-indexed variables) is not in `P`.
* `H2`: Polynomial-time computability of the Positive 1-in-3-SAT → signed-unary 3-SAT compiler `enc`.
* `H3`: Polynomial-time closure of composing any poly-time Search-3SAT solver `W` with `enc`.
* `H4`: Completeness and soundness of the Schaefer Positive 1-in-3-SAT → signed-unary 3-SAT encoding.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3

open ComplexityTheory

/-- Search Positive 1-in-3-SAT (with unary-indexed variables) is not in P: no polynomial-time
algorithm produces a valid 1-in-3 assignment for every 1-in-3-satisfiable positive 3-CNF formula. -/
def H1 : Prop :=
  let ok := fun (F : List (List Bool × List Bool × List Bool)) (a : List Bool) =>
    ∀ c ∈ F,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true)
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ a : List Bool, ok F a) → ok F (A F)

/-- Polynomial-time computability of the Positive 1-in-3-SAT → signed-unary 3-SAT compiler. -/
def H2 : Prop :=
  let lb := fun (p : Bool) (u : List Bool) => p :: u.map (fun _ => true) ++ [false]
  IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
    F.flatMap fun c =>
      (lb true c.1 ++ lb true c.2.1 ++ lb true c.2.2) ++
      (lb false c.1 ++ lb false c.2.1 ++ lb false c.2.1) ++
      (lb false c.1 ++ lb false c.2.2 ++ lb false c.2.2) ++
      (lb false c.2.1 ++ lb false c.2.2 ++ lb false c.2.2))

/-- Polynomial-time closure of composing any poly-time Search-3SAT solver with a poly-time
Positive 1-in-3-SAT → signed-unary 3-SAT encoder. -/
def H3 : Prop :=
  ∀ (W : List Bool → List Bool)
    (enc : List (List Bool × List Bool × List Bool) → List Bool),
    IsPolyTime W → IsPolyTime enc → IsPolyTime (fun F => W (enc F))

/-- Completeness and soundness of the Positive 1-in-3-SAT → signed-unary 3-SAT encoding. -/
def H4 : Prop :=
  let L := Bool × ℕ; let C := L × L × L
  let un : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1+1,p.2)) else some (0,r))
  let lt : List Bool → Option (L × List Bool) | [] => none | p::r => (un r).map (fun a => ((p,a.1),a.2))
  let clP (bs : List Bool) : Option (C × List Bool) := do
    let (a,r1) ← lt bs; let (b,r2) ← lt r1; let (c,r3) ← lt r2; some ((a,b,c),r3)
  let fm : ℕ → List Bool → Option (List C) :=
    Nat.rec (fun bs => if bs.isEmpty then some [] else none)
      (fun _ p bs => if bs.isEmpty then some [] else do let (c,r) ← clP bs; let cs ← p r; some (c::cs))
  let R (x w : List Bool) :=
    decide (w.length = x.length+1) && match fm x.length x with
      | none => false
      | some cs =>
        let vl (l : L) := w[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < x.length+1) && decide (c.2.1.2 < x.length+1) &&
          decide (c.2.2.2 < x.length+1)) && cs.all (fun c => vl c.1 || vl c.2.1 || vl c.2.2)
  let lb (p : Bool) (u : List Bool) := p :: u.map (fun _ => true) ++ [false]
  ∀ F : List (List Bool × List Bool × List Bool),
    let x := F.flatMap fun c =>
      (lb true c.1 ++ lb true c.2.1 ++ lb true c.2.2) ++
      (lb false c.1 ++ lb false c.2.1 ++ lb false c.2.1) ++
      (lb false c.1 ++ lb false c.2.2 ++ lb false c.2.2) ++
      (lb false c.2.1 ++ lb false c.2.2 ++ lb false c.2.2)
    let ok (a : List Bool) := ∀ c ∈ F,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true)
    ((∃ a, ok a) → ∃ w, w.length = x.length+1 ∧ R x w = true) ∧
    (∀ w, w.length = x.length+1 → R x w = true → ok w)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 h4
  rintro ⟨W, hW, hW_spec⟩
  let lb := fun (p : Bool) (u : List Bool) => p :: u.map (fun _ => true) ++ [false]
  let enc : List (List Bool × List Bool × List Bool) → List Bool := fun F =>
    F.flatMap fun c =>
      (lb true c.1 ++ lb true c.2.1 ++ lb true c.2.2) ++
      (lb false c.1 ++ lb false c.2.1 ++ lb false c.2.1) ++
      (lb false c.1 ++ lb false c.2.2 ++ lb false c.2.2) ++
      (lb false c.2.1 ++ lb false c.2.2 ++ lb false c.2.2)
  apply h1
  refine ⟨fun F => W (enc F), h3 W enc hW h2, fun F hF => ?_⟩
  obtain ⟨hcomp, hsound⟩ := h4 F
  have hsat := hcomp hF
  have hL : @decide (∃ w : List Bool, w.length = (enc F).length + 1 ∧ _)
      (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hsat
  obtain ⟨hwlen, hwR⟩ := hW_spec (enc F) hL
  exact hsound (W (enc F)) hwlen hwR

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3
