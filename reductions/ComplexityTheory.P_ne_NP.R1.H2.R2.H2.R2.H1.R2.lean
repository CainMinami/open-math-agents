import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1
-- Credit: @Zauberio

/-!
Schaefer's reduction from Search NAE-3-SAT (Not-All-Equal 3-SAT) to Search 3-SAT
(`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1`):
given a 3-CNF formula `F : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool))`
where each literal `(p, u)` carries polarity `p : Bool` and unary variable index `u.length : ℕ`,
map every NAE clause `(l₁, l₂, l₃)` to the pair of 3-SAT clauses
`(l₁ ∨ l₂ ∨ l₃) ∧ (¬l₁ ∨ ¬l₂ ∨ ¬l₃)` serialized into the signed-unary 3-SAT format of
`R1.H2.R2.H2.R2.H1`. An assignment satisfies both clauses iff at least one literal evaluates to
`true` and at least one evaluates to `false` (i.e., the three literals are not all equal).
* `H1`: Search NAE-3-SAT (with unary-indexed signed literals) is not in `P`.
* `H2`: Polynomial-time computability of the NAE-3-SAT → signed-unary 3-SAT compiler `enc`.
* `H3`: Polynomial-time closure of composing any poly-time Search-3SAT solver `W` with `enc`.
* `H4`: Completeness and soundness of the Schaefer NAE-3-SAT → signed-unary 3-SAT encoding.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2

open ComplexityTheory

/-- Search NAE-3-SAT (with unary-indexed signed literals) is not in P: no polynomial-time
algorithm produces a valid Not-All-Equal assignment for every NAE-satisfiable 3-CNF formula. -/
def H1 : Prop :=
  let ok := fun (F : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)))
      (w : List Bool) =>
    ∀ c ∈ F,
      c.1.2.length < w.length ∧ c.2.1.2.length < w.length ∧ c.2.2.2.length < w.length ∧
      let v1 := w[c.1.2.length]?.getD false == c.1.1
      let v2 := w[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true
  ¬ ∃ A : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ w : List Bool, ok F w) → ok F (A F)

/-- Polynomial-time computability of the Schaefer NAE-3-SAT → signed-unary 3-SAT compiler. -/
def H2 : Prop :=
  let lb := fun (p : Bool) (u : List Bool) => p :: u.map (fun _ => true) ++ [false]
  IsPolyTime (fun F : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) =>
    F.flatMap fun c =>
      lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2 ++
      lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2)

/-- Polynomial-time closure of composing any poly-time Search-3SAT solver with a poly-time
NAE-3-SAT → signed-unary 3-SAT encoder. -/
def H3 : Prop :=
  ∀ (W : List Bool → List Bool)
    (enc : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool),
    IsPolyTime W → IsPolyTime enc → IsPolyTime (fun F => W (enc F))

/-- Completeness and soundness of the Schaefer NAE-3-SAT → signed-unary 3-SAT encoding. -/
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
  ∀ F : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)),
    let x := F.flatMap fun c =>
      lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2 ++
      lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2
    let ok (w : List Bool) := ∀ c ∈ F,
      c.1.2.length < w.length ∧ c.2.1.2.length < w.length ∧ c.2.2.2.length < w.length ∧
      let v1 := w[c.1.2.length]?.getD false == c.1.1
      let v2 := w[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true
    ((∃ w, ok w) → ∃ w, w.length = x.length+1 ∧ R x w = true) ∧
    (∀ w, w.length = x.length+1 → R x w = true → ok w)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 h4
  rintro ⟨W, hW, hW_spec⟩
  let lb := fun (p : Bool) (u : List Bool) => p :: u.map (fun _ => true) ++ [false]
  let enc : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool :=
    fun F => F.flatMap fun c =>
      lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2 ++
      lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2
  apply h1
  refine ⟨fun F => W (enc F), h3 W enc hW h2, fun F hF => ?_⟩
  obtain ⟨hcomp, hsound⟩ := h4 F
  have hsat := hcomp hF
  have hL : @decide (∃ w : List Bool, w.length = (enc F).length + 1 ∧ _)
      (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hsat
  obtain ⟨hwlen, hwR⟩ := hW_spec (enc F) hL
  exact hsound (W (enc F)) hwlen hwR

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2
