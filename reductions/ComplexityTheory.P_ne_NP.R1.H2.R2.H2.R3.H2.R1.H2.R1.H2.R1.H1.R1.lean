import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H1

/-!
# Holyer (1981) Line-Graph Reduction `co-3-Edge-Coloring (Vizing Class 2) <=_p Non3Col`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1.H1` (Graph Non-3-Colorability
is not in `NP`) to Graph Non-3-Edge-Colorability (`Non3EdgeCol`, i.e., Vizing Class 2 recognition
is not in `NP`, Holyer 1981) via the classical line-graph construction:

Given an undirected edge list `E : List (ℕ × ℕ)` of `m = E.length` edges, build its `m × m` line-graph
adjacency matrix `lineGraph E : List (List Bool)` where entry `(u, v)` is `true` iff edges `E[u]` and
`E[v]` share an endpoint (`e1.1 = e2.1 ∨ e1.1 = e2.2 ∨ e1.2 = e2.1 ∨ e1.2 = e2.2`).

Because `(lineGraph E).length = E.length` identically, proper 3-edge-colorings of `E` correspond
bijectively (in fact, identically as color lists `col : List ℕ`) to proper 3-vertex-colorings of
`lineGraph E`, with ZERO witness-length blowup! Cleanly isolates:
* `H1`: Graph Non-3-Edge-Colorability (`Non3EdgeCol` / Vizing Class 2) is not in `NP`.
* `H2`: Polynomial-time computability of the line-graph adjacency-matrix builder `lineGraph`.
* `H3`: Polynomial-time verifier composition closure combining any poly-time verifier `R'` with
  any poly-time compiler `lg : List (ℕ × ℕ) → List (List Bool)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open ComplexityTheory BitstringEncoding

private lemma lineGraph_valid_iff (E : List (ℕ × ℕ)) (col : List ℕ) :
    let shares := fun (e1 e2 : ℕ × ℕ) =>
      decide (e1.1 = e2.1) || decide (e1.1 = e2.2) ||
      decide (e1.2 = e2.1) || decide (e1.2 = e2.2)
    let lg : List (List Bool) := E.map (fun e1 => E.map (fun e2 => shares e1 e2))
    (col.length = lg.length ∧
      (∀ u < lg.length, col[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < lg.length →
        ((lg[u]?.getD [])[v]?.getD false || (lg[v]?.getD [])[u]?.getD false) = true →
        col[u]?.getD 3 ≠ col[v]?.getD 3)) ↔
    (col.length = E.length ∧
      (∀ u < E.length, col[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < E.length →
        shares (E[u]?.getD (0, 0)) (E[v]?.getD (0, 0)) = true →
        col[u]?.getD 3 ≠ col[v]?.getD 3)) := by
  intro shares lg
  have hlen : lg.length = E.length := by simp [lg]
  have hsymm : ∀ a b : ℕ × ℕ, shares a b = shares b a := by
    intro a b
    dsimp only [shares]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    tauto
  have hget : ∀ u v, u < E.length → v < E.length →
      ((lg[u]?.getD [])[v]?.getD false || (lg[v]?.getD [])[u]?.getD false) =
        shares (E[u]?.getD (0, 0)) (E[v]?.getD (0, 0)) := by
    intro u v hu hv
    have hgu : lg[u]?.getD [] = E.map (fun e2 => shares (E[u]'hu) e2) := by
      rw [List.getElem?_eq_getElem (by simp [lg, hu])]
      simp [lg]
    have hgv : lg[v]?.getD [] = E.map (fun e2 => shares (E[v]'hv) e2) := by
      rw [List.getElem?_eq_getElem (by simp [lg, hv])]
      simp [lg]
    have huv : (lg[u]?.getD [])[v]?.getD false = shares (E[u]'hu) (E[v]'hv) := by
      rw [hgu, List.getElem?_eq_getElem (by simp [hv])]
      simp
    have hvu : (lg[v]?.getD [])[u]?.getD false = shares (E[v]'hv) (E[u]'hu) := by
      rw [hgv, List.getElem?_eq_getElem (by simp [hu])]
      simp
    rw [huv, hvu, hsymm (E[v]'hv) (E[u]'hu), Bool.or_self,
      List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv]
    rfl
  rw [hlen]
  constructor
  · rintro ⟨hcl, hlt, hprop⟩
    refine ⟨hcl, hlt, fun u v huv hv hsh => hprop u v huv hv ?_⟩
    rwa [hget u v (lt_trans huv hv) hv]
  · rintro ⟨hcl, hlt, hprop⟩
    refine ⟨hcl, hlt, fun u v huv hv hadj => hprop u v huv hv ?_⟩
    rwa [← hget u v (lt_trans huv hv) hv]

/-- Graph Non-3-Edge-Colorability (`Non3EdgeCol`, Vizing Class 2) is not in `NP`: no polynomial `q`
and polynomial-time verifier `R''` accept non-3-edge-colorable edge lists `E : List (ℕ × ℕ)` with
witnesses of length at most `q.eval E.length`. -/
def H1 : Prop :=
  let shares := fun (e1 e2 : ℕ × ℕ) =>
    decide (e1.1 = e2.1) || decide (e1.1 = e2.2) ||
    decide (e1.2 = e2.1) || decide (e1.2 = e2.2)
  let validEdge := fun (E : List (ℕ × ℕ)) (col : List ℕ) =>
    col.length = E.length ∧
    (∀ u < E.length, col[u]?.getD 3 < 3) ∧
    (∀ u v, u < v → v < E.length →
      shares (E[u]?.getD (0, 0)) (E[v]?.getD (0, 0)) = true →
      col[u]?.getD 3 ≠ col[v]?.getD 3)
  ¬ ∃ (q : Polynomial ℕ) (R'' : (List (ℕ × ℕ) × List Bool) → Bool),
    IsPolyTime R'' ∧
    ∀ E : List (ℕ × ℕ),
      (¬ ∃ col : List ℕ, validEdge E col) ↔
      ∃ w : List Bool, w.length ≤ q.eval E.length ∧ R'' (E, w) = true

/-- Polynomial-time computability of the line-graph adjacency-matrix builder. -/
def H2 : Prop :=
  let shares := fun (e1 e2 : ℕ × ℕ) =>
    decide (e1.1 = e2.1) || decide (e1.1 = e2.2) ||
    decide (e1.2 = e2.1) || decide (e1.2 = e2.2)
  IsPolyTime (fun E : List (ℕ × ℕ) => E.map (fun e1 => E.map (fun e2 => shares e1 e2)))

/-- Polynomial-time verifier composition closure for line-graph inputs. -/
def H3 : Prop :=
  ∀ (R' : (List (List Bool) × List Bool) → Bool) (lg : List (ℕ × ℕ) → List (List Bool)),
    IsPolyTime R' → IsPolyTime lg →
    IsPolyTime (fun x : List (ℕ × ℕ) × List Bool => R' (lg x.1, x.2))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨q, R', hR', hspec⟩
  let shares := fun (e1 e2 : ℕ × ℕ) =>
    decide (e1.1 = e2.1) || decide (e1.1 = e2.2) ||
    decide (e1.2 = e2.1) || decide (e1.2 = e2.2)
  let lg : List (ℕ × ℕ) → List (List Bool) :=
    fun E => E.map (fun e1 => E.map (fun e2 => shares e1 e2))
  apply h1
  refine ⟨q, fun x => R' (lg x.1, x.2), h3 R' lg hR' h2, fun E => ?_⟩
  have hiff : (¬ ∃ col : List ℕ,
      col.length = E.length ∧
      (∀ u < E.length, col[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < E.length →
        shares (E[u]?.getD (0, 0)) (E[v]?.getD (0, 0)) = true →
        col[u]?.getD 3 ≠ col[v]?.getD 3)) ↔
    (¬ ∃ col : List ℕ,
      col.length = (lg E).length ∧
      (∀ u < (lg E).length, col[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < (lg E).length →
        (((lg E)[u]?.getD [])[v]?.getD false || ((lg E)[v]?.getD [])[u]?.getD false) = true →
        col[u]?.getD 3 ≠ col[v]?.getD 3)) :=
    not_congr (exists_congr (fun col => (lineGraph_valid_iff E col).symm))
  have hlen : (lg E).length = E.length := by simp [lg]
  have hsp := hspec (lg E)
  rw [hlen] at hsp
  exact hiff.trans hsp

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
