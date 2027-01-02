import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1
-- Credit: @Zauberio

/-!
Karp's reduction from Search Graph 3-Colorability to Search 3-SAT
(`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1`):
given an undirected graph `G : List (List Bool)` on `n = G.length` vertices, assign each
vertex `v < n` three boolean variables `4*v`, `4*v+1`, `4*v+2` (colors 0, 1, 2).
Vertex clauses enforce that each vertex receives exactly one color, and edge clauses
enforce that adjacent vertices `(u, v)` (`u < v`) receive distinct colors, serialized into
the exact signed-unary 3-SAT format of `R1.H2.R2.H2.R2.H1`.
* `H1`: Search Graph 3-Colorability is not in `P`.
* `H2`: Polynomial-time computability of the 3-COL → signed-unary 3-SAT compiler `enc`.
* `H3`: Polynomial-time computability of composing any poly-time Search-3SAT solver `W`
  with `enc` and extracting the 3-coloring `decCol`.
* `H4`: Completeness and soundness of the Karp 3-COL → signed-unary 3-SAT encoding.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1

open ComplexityTheory

/-- Search Graph 3-Colorability is not in P: no polynomial-time algorithm produces a valid
3-coloring on every 3-colorable graph `G : List (List Bool)`. -/
def H1 : Prop :=
  let valid := fun (G : List (List Bool)) (col : List ℕ) =>
    col.length = G.length ∧
    (∀ u < G.length, col[u]?.getD 3 < 3) ∧
    (∀ u v, u < v → v < G.length →
      ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
      col[u]?.getD 3 ≠ col[v]?.getD 3)
  ¬ ∃ C : List (List Bool) → List ℕ, IsPolyTime C ∧
    ∀ G : List (List Bool), (∃ col : List ℕ, valid G col) → valid G (C G)

/-- Polynomial-time computability of the Karp 3-COL → signed-unary 3-SAT compiler. -/
def H2 : Prop :=
  let lb := fun (p : Bool) (k : ℕ) => p :: List.replicate k true ++ [false]
  let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
  IsPolyTime (fun G : List (List Bool) =>
    let n := G.length
    ((List.range n).flatMap fun v => cl (true, 4*v) (true, 4*v+1) (true, 4*v+2)) ++
    ((List.range n).flatMap fun u => (List.range n).flatMap fun v =>
      if u < v && ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) then
        cl (false, 4*u) (false, 4*v) (false, 4*v) ++
        cl (false, 4*u+1) (false, 4*v+1) (false, 4*v+1) ++
        cl (false, 4*u+2) (false, 4*v+2) (false, 4*v+2)
      else []))

/-- Polynomial-time closure of composing any poly-time Search-3SAT solver with a poly-time
graph-to-3SAT encoder and extracting the vertex 3-coloring. -/
def H3 : Prop :=
  ∀ (W : List Bool → List Bool) (enc : List (List Bool) → List Bool),
    IsPolyTime W → IsPolyTime enc →
    IsPolyTime (fun G : List (List Bool) =>
      let w := W (enc G)
      (List.range G.length).map fun v =>
        if w[4*v]?.getD false then 0
        else if w[4*v+1]?.getD false then 1
        else 2)

/-- Completeness and soundness of the Karp 3-COL → signed-unary 3-SAT encoding. -/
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
  let lb (p : Bool) (k : ℕ) := p :: List.replicate k true ++ [false]
  let cl (a b c : L) := lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
  ∀ G : List (List Bool),
    let rg := List.range G.length
    let adj (u v : ℕ) := (G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false
    let x := (rg.flatMap fun v => cl (true,4*v) (true,4*v+1) (true,4*v+2)) ++
      (rg.flatMap fun u => rg.flatMap fun v => if u < v && adj u v then
        cl (false,4*u) (false,4*v) (false,4*v) ++ cl (false,4*u+1) (false,4*v+1) (false,4*v+1) ++
        cl (false,4*u+2) (false,4*v+2) (false,4*v+2) else [])
    let ok (col : List ℕ) := col.length = G.length ∧ (∀ u < G.length, col[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < G.length → adj u v = true → col[u]?.getD 3 ≠ col[v]?.getD 3)
    ((∃ col, ok col) → ∃ w, w.length = x.length+1 ∧ R x w = true) ∧
    (∀ w, w.length = x.length+1 → R x w = true →
      ok (rg.map fun v => if w[4*v]?.getD false then 0 else if w[4*v+1]?.getD false then 1 else 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 h4
  rintro ⟨W, hW, hW_spec⟩
  let lb := fun (p : Bool) (k : ℕ) => p :: List.replicate k true ++ [false]
  let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
  let enc : List (List Bool) → List Bool := fun G =>
    let n := G.length
    ((List.range n).flatMap fun v => cl (true, 4*v) (true, 4*v+1) (true, 4*v+2)) ++
    ((List.range n).flatMap fun u => (List.range n).flatMap fun v =>
      if u < v && ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) then
        cl (false, 4*u) (false, 4*v) (false, 4*v) ++
        cl (false, 4*u+1) (false, 4*v+1) (false, 4*v+1) ++
        cl (false, 4*u+2) (false, 4*v+2) (false, 4*v+2)
      else [])
  apply h1
  refine ⟨fun G =>
    let w := W (enc G)
    (List.range G.length).map fun v =>
      if w[4*v]?.getD false then 0 else if w[4*v+1]?.getD false then 1 else 2,
    h3 W enc hW h2, fun G hG => ?_⟩
  obtain ⟨hcomp, hsound⟩ := h4 G
  have hsat := hcomp hG
  have hL : @decide (∃ w : List Bool, w.length = (enc G).length + 1 ∧ _)
      (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hsat
  obtain ⟨hwlen, hwR⟩ := hW_spec (enc G) hL
  exact hsound (W (enc G)) hwlen hwR

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1
