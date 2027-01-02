import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Bit-Pair-Encoded Graph 3-Colorability to Search Graph 3-Colorability

Reduces Search Graph 3-Colorability (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1`) to Search 2-Bit-Encoded Graph 3-Colorability (`H1`:
colors are pairs `Bool × Bool` avoiding `(true, true)`), via the bijection `0 ↦ (F, F), 1 ↦ (F, T),
2 ↦ (T, F)` and polynomial-time output-mapping closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R3

open ComplexityTheory

private lemma dec_inj (p q : Bool × Bool) (hp : p ≠ (true, true)) (hq : q ≠ (true, true)) (hne : p ≠ q) :
    (if p.1 then 2 else if p.2 then 1 else 0) ≠ (if q.1 then 2 else if q.2 then 1 else 0) := by
  rcases p with ⟨a1, a2⟩; rcases q with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | exact absurd rfl hp | exact absurd rfl hq | exact absurd rfl hne | decide

/-- Search Bit-Pair-Encoded Graph 3-Colorability (`Bool × Bool` avoiding `(true, true)`) is not in P. -/
def H1 : Prop :=
  let validBits := fun (G : List (List Bool)) (col : List (Bool × Bool)) =>
    col.length = G.length ∧
    (∀ u < G.length, col[u]?.getD (true, true) ≠ (true, true)) ∧
    (∀ u v, u < v → v < G.length →
      ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
      col[u]?.getD (true, true) ≠ col[v]?.getD (true, true))
  ¬ ∃ C : List (List Bool) → List (Bool × Bool), IsPolyTime C ∧
    ∀ G : List (List Bool), (∃ col : List (Bool × Bool), validBits G col) → validBits G (C G)

/-- Polynomial-time closure of encoding natural colors `0, 1, 2` as bit pairs `(c == 2, c == 1)`. -/
def H2 : Prop :=
  ∀ C : List (List Bool) → List ℕ, IsPolyTime C →
    IsPolyTime (fun G => (C G).map fun c => (decide (c = 2), decide (c = 1)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1.H1 := by
  intro hBits hComp ⟨C, hC, hSol⟩
  apply hBits
  let enc : ℕ → Bool × Bool := fun c => (decide (c = 2), decide (c = 1))
  let dec : Bool × Bool → ℕ := fun p => if p.1 then 2 else if p.2 then 1 else 0
  refine ⟨fun G => (C G).map enc, hComp C hC, fun G ⟨col, hlen, hneTT, hadj⟩ => ?_⟩
  have hEx : ∃ col' : List ℕ, col'.length = G.length ∧
      (∀ u < G.length, col'[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < G.length →
        ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
        col'[u]?.getD 3 ≠ col'[v]?.getD 3) := by
    refine ⟨col.map dec, by simpa using hlen, ?_, ?_⟩
    · intro u hu
      have hu' : u < col.length := by omega
      have hum : u < (col.map dec).length := by simpa using hu'
      simp only [List.getElem?_eq_getElem hum, List.getElem_map, Option.getD_some, dec]
      split_ifs <;> omega
    · intro u v huv hv hedge
      have hu' : u < col.length := by omega
      have hv' : v < col.length := by omega
      have hum : u < (col.map dec).length := by simpa using hu'
      have hvm : v < (col.map dec).length := by simpa using hv'
      have hne := hadj u v huv hv hedge
      have huTT := hneTT u (by omega)
      have hvTT := hneTT v (by omega)
      simp only [List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv', Option.getD_some] at hne huTT hvTT
      simp only [List.getElem?_eq_getElem hum, List.getElem?_eq_getElem hvm,
        List.getElem_map, Option.getD_some, dec]
      exact dec_inj col[u] col[v] huTT hvTT hne
  obtain ⟨hlen', hlt3', hadj'⟩ := hSol G hEx
  refine ⟨by simpa using hlen', ?_, ?_⟩
  · intro u hu
    have hu' : u < (C G).length := by omega
    have hum : u < ((C G).map enc).length := by simpa using hu'
    have hlt := hlt3' u hu
    simp only [List.getElem?_eq_getElem hu', Option.getD_some] at hlt
    simp only [List.getElem?_eq_getElem hum, List.getElem_map, Option.getD_some, enc]
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [decide_eq_true_eq] at h1 h2
    omega
  · intro u v huv hv hedge
    have hu' : u < (C G).length := by omega
    have hv' : v < (C G).length := by omega
    have hum : u < ((C G).map enc).length := by simpa using hu'
    have hvm : v < ((C G).map enc).length := by simpa using hv'
    have hlu := hlt3' u (by omega)
    have hlv := hlt3' v hv
    have hne := hadj' u v huv hv hedge
    simp only [List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv', Option.getD_some] at hlu hlv hne
    simp only [List.getElem?_eq_getElem hum, List.getElem?_eq_getElem hvm,
      List.getElem_map, Option.getD_some, enc]
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [decide_eq_decide] at h1 h2
    omega

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R3
