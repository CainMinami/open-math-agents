import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Mixed 2-Edge & 3-Edge Hypergraph 2-Colorability

Reduces Search 3-Uniform Hypergraph 2-Colorability (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1`) to Search Mixed 2-Edge & 3-Edge
Hypergraph 2-Colorability (`H1`: inputs `(vs, E2, E3)` where every 2-edge `(u, v) ∈ E2` requires
`a[u] ≠ a[v]` and every 3-edge in `E3` must be bichromatic), by encoding each 2-edge `(u, v)` as the
degenerate 3-edge `(u, u, v)` (`¬(a[u] = a[u] ∧ a[u] = a[v]) ↔ a[u] ≠ a[v]`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3

open ComplexityTheory

/-- Search Mixed 2-Edge & 3-Edge Hypergraph 2-Colorability is not solvable in polynomial time. -/
def H1 : Prop :=
  let validMix := fun (n : ℕ) (E2 : List (ℕ × ℕ)) (E3 : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.length = n ∧
    (∀ e ∈ E2, e.1 < n → e.2 < n → a[e.1]?.getD false ≠ a[e.2]?.getD false) ∧
    (∀ e ∈ E3, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧
         a[e.2.1]?.getD false = a[e.2.2]?.getD false))
  ¬ ∃ A : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A ∧
    ∀ p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, validMix p.1.length p.2.1 p.2.2 a) →
      validMix p.1.length p.2.1 p.2.2 (A p)

/-- Polynomial-time closure of embedding 2-edges `(u, v)` as degenerate 3-edges `(u, u, v)`. -/
def H2 : Prop :=
  ∀ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
      A (p.1, p.2.2 ++ p.2.1.map fun e => (e.1, e.1, e.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro hMix hComp ⟨A, hA, hSol⟩
  apply hMix
  let enc : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) →
      List Bool × List (ℕ × ℕ × ℕ) :=
    fun p => (p.1, p.2.2 ++ p.2.1.map fun e => (e.1, e.1, e.2))
  refine ⟨fun p => A (enc p), hComp A hA, fun p ⟨a, hlen, h2, h3⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, a'.length = p.1.length ∧
      ∀ e ∈ (enc p).2, e.1 < p.1.length → e.2.1 < p.1.length → e.2.2 < p.1.length →
        ¬ (a'[e.1]?.getD false = a'[e.2.1]?.getD false ∧
           a'[e.2.1]?.getD false = a'[e.2.2]?.getD false) := by
    refine ⟨a, hlen, fun e he hlt1 hlt2 hlt3 => ?_⟩
    rcases List.mem_append.mp he with he3 | he2
    · exact h3 e he3 hlt1 hlt2 hlt3
    · rcases List.mem_map.mp he2 with ⟨e0, he0, rfl⟩
      intro ⟨_, heq⟩
      exact h2 e0 he0 hlt1 hlt3 heq
  obtain ⟨hlen', hedge'⟩ := hSol (enc p) hEx
  refine ⟨hlen', ?_, ?_⟩
  · intro e he hlt1 hlt2 heq
    exact hedge' (e.1, e.1, e.2)
      (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)) hlt1 hlt1 hlt2 ⟨rfl, heq⟩
  · intro e he hlt1 hlt2 hlt3
    exact hedge' e (List.mem_append_left _ he) hlt1 hlt2 hlt3

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3
