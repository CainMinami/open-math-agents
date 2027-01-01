import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1

/-!
Lovász (1973) reduction from Search 3-Uniform Hypergraph 2-Colorability (Property B / Monotone
NAE-3SAT) to Search Graph 3-Colorability (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1`):
given a 3-uniform hypergraph `(vs, E)` on `n = vs.length` vertices (vertex count represented in
unary via `vs : List Bool` so graph size is polynomial in bit-length) and hyperedge list
`E : List (ℕ × ℕ × ℕ)`, construct an undirected graph `G : List (List Bool)` on
`m = 1 + n + 3 * E.length` vertices:
* Vertex `0` is a global base vertex `B`, adjacent to every vertex `v + 1` (`v < n`), restricting
  all hypergraph vertices to the two colors `{0, 1, 2} \ {col(B)}`.
* Each hyperedge `E[j] = (u0, u1, u2)` (with `u0, u1, u2 < n`) receives a gadget triangle
  `{1 + n + 3*j, 1 + n + 3*j + 1, 1 + n + 3*j + 2}` linked to `u0 + 1`, `u1 + 1`, `u2 + 1`.
  If all three vertices receive the same color `c`, the gadget triangle must be 2-colored using
  `{0, 1, 2} \ {c}`, which is impossible; conversely, every bichromatic hyperedge allows a proper
  3-coloring of its gadget triangle.

Both completeness and soundness of this combinatorial reduction are proved inline below, leaving:
* `H1`: Search 3-Uniform Hypergraph 2-Colorability is not in `P`.
* `H2`: Polynomial-time computability of the Lovász hypergraph-to-graph compiler `enc`.
* `H3`: Polynomial-time closure of composing any poly-time Search Graph 3-Colorability solver `C`
  with `enc` and extracting the 2-coloring relative to the base vertex color.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1

open ComplexityTheory

private lemma tri_color_valid (b0 b1 b2 : Bool) (hnae : ¬ (b0 = b1 ∧ b1 = b2)) :
    let f : ℕ → ℕ := fun r =>
      if b0 = b1 then
        if r = 0 then 2 else if r = 1 then (if b0 then 0 else 1) else (if b0 then 1 else 0)
      else if b0 = b2 then
        if r = 0 then 2 else if r = 1 then (if b0 then 1 else 0) else (if b0 then 0 else 1)
      else
        if r = 0 then (if b1 then 1 else 0) else if r = 1 then 2 else (if b1 then 0 else 1)
    (∀ r < 3, f r < 3) ∧
    (∀ r1 r2, r1 < 3 → r2 < 3 → r1 ≠ r2 → f r1 ≠ f r2) ∧
    f 0 ≠ (if b0 then 1 else 0) ∧
    f 1 ≠ (if b1 then 1 else 0) ∧
    f 2 ≠ (if b2 then 1 else 0) := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases b0 <;> cases b1 <;> cases b2 <;> interval_cases r <;> simp [f]
  · intro r1 r2 hr1 hr2 hne
    cases b0 <;> cases b1 <;> cases b2 <;> interval_cases r1 <;> interval_cases r2 <;>
      simp_all [f]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp_all [f]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp_all [f]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp_all [f]

private lemma lovasz_hyp2col_to_3col_spec (p : List Bool × List (ℕ × ℕ × ℕ)) :
    let n := p.1.length
    let E := p.2
    let m := 1 + n + 3 * E.length
    let dir (i k : ℕ) : Bool :=
      (decide (i = 0) && decide (1 ≤ k) && decide (k < 1 + n)) ||
      (decide (1 + n ≤ i) && decide (1 + n ≤ k) &&
        decide ((i - (1 + n)) / 3 = (k - (1 + n)) / 3) && decide (i ≠ k)) ||
      (decide (1 + n ≤ i) && decide (1 ≤ k) && decide (k < 1 + n) &&
        match E[(i - (1 + n)) / 3]? with
        | none => false
        | some (u0, u1, u2) =>
          decide (u0 < n) && decide (u1 < n) && decide (u2 < n) &&
          decide (k = (if (i - (1 + n)) % 3 = 0 then u0
            else if (i - (1 + n)) % 3 = 1 then u1 else u2) + 1))
    let G : List (List Bool) :=
      (List.range m).map fun i => (List.range m).map fun k => dir i k || dir k i
    let validHyp := fun a : List Bool =>
      a.length = n ∧
      ∀ e ∈ E, e.1 < n → e.2.1 < n → e.2.2 < n →
        ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧
           a[e.2.1]?.getD false = a[e.2.2]?.getD false)
    let validCol := fun col : List ℕ =>
      col.length = G.length ∧
      (∀ u < G.length, col[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < G.length →
        ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
        col[u]?.getD 3 ≠ col[v]?.getD 3)
    ((∃ a, validHyp a) → ∃ col, validCol col) ∧
    (∀ col, validCol col →
      validHyp ((List.range n).map fun v =>
        decide (col[v + 1]?.getD 3 = (col[0]?.getD 3 + 1) % 3))) := by
  intro n E m dir G validHyp validCol
  have hGlen : G.length = m := by simp [G]
  have hG_get : ∀ i k, i < m → k < m →
      (G[i]?.getD [])[k]?.getD false = (dir i k || dir k i) := by
    intro i k hi hk
    simp [G, List.getElem?_range hi, List.getElem?_range hk]
  have hadjG : ∀ i k, i < m → k < m →
      ((G[i]?.getD [])[k]?.getD false || (G[k]?.getD [])[i]?.getD false) =
        (dir i k || dir k i) := by
    intro i k hi hk
    rw [hG_get i k hi hk, hG_get k i hk hi, Bool.or_comm (dir k i) (dir i k), Bool.or_self]
  constructor
  · rintro ⟨a, halen, hanae⟩
    let tri : Bool → Bool → Bool → ℕ → ℕ := fun b0 b1 b2 r =>
      if b0 = b1 then
        if r = 0 then 2 else if r = 1 then (if b0 then 0 else 1) else (if b0 then 1 else 0)
      else if b0 = b2 then
        if r = 0 then 2 else if r = 1 then (if b0 then 1 else 0) else (if b0 then 0 else 1)
      else
        if r = 0 then (if b1 then 1 else 0) else if r = 1 then 2 else (if b1 then 0 else 1)
    let colorOf : ℕ → ℕ := fun i =>
      if i = 0 then 2
      else if i < 1 + n then (if a[i - 1]?.getD false then 1 else 0)
      else
        let j := (i - (1 + n)) / 3
        let r := (i - (1 + n)) % 3
        match E[j]? with
        | none => r
        | some (u0, u1, u2) =>
          if u0 < n ∧ u1 < n ∧ u2 < n then
            tri (a[u0]?.getD false) (a[u1]?.getD false) (a[u2]?.getD false) r
          else r
    let col : List ℕ := (List.range m).map colorOf
    have hcol_get : ∀ i < m, col[i]?.getD 3 = colorOf i := by
      intro i hi
      simp [col, List.getElem?_range hi]
    have hdir_ne : ∀ i k, i < m → k < m → dir i k = true → colorOf i ≠ colorOf k := by
      intro i k hi hk hdir
      simp only [dir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdir
      rcases hdir with (⟨⟨hi0, hk1⟩, hkn⟩ | ⟨⟨⟨hin, hkn⟩, hdiv⟩, hne⟩) | ⟨⟨⟨hin, hk1⟩, hkn⟩, hmatch⟩
      · subst hi0
        have hk0 : k ≠ 0 := by omega
        simp only [colorOf, ↓reduceIte, hk0, hkn]
        split_ifs <;> omega
      · have hi0 : i ≠ 0 := by omega
        have hk0 : k ≠ 0 := by omega
        have hin' : ¬ i < 1 + n := by omega
        have hkn' : ¬ k < 1 + n := by omega
        have hrm_ne : (i - (1 + n)) % 3 ≠ (k - (1 + n)) % 3 := by omega
        have hri : (i - (1 + n)) % 3 < 3 := by omega
        have hrk : (k - (1 + n)) % 3 < 3 := by omega
        simp only [colorOf, hi0, hk0, hin', hkn', ↓reduceIte, hdiv]
        cases hEj : E[(k - (1 + n)) / 3]? with
        | none => exact hrm_ne
        | some e =>
          rcases e with ⟨u0, u1, u2⟩
          dsimp only
          split_ifs with hb
          · have hmem : (u0, u1, u2) ∈ E := List.mem_of_getElem? hEj
            have hnae := hanae (u0, u1, u2) hmem hb.1 hb.2.1 hb.2.2
            exact (tri_color_valid _ _ _ hnae).2.1 _ _ hri hrk hrm_ne
          · exact hrm_ne
      · have hi0 : i ≠ 0 := by omega
        have hk0 : k ≠ 0 := by omega
        have hin' : ¬ i < 1 + n := by omega
        simp only [colorOf, hi0, hk0, hin', hkn, ↓reduceIte]
        cases hEj : E[(i - (1 + n)) / 3]? with
        | none => simp [hEj] at hmatch
        | some e =>
          rcases e with ⟨u0, u1, u2⟩
          simp only [hEj, Bool.and_eq_true, decide_eq_true_eq] at hmatch
          rcases hmatch with ⟨⟨⟨hu0, hu1⟩, hu2⟩, hkval⟩
          have hb : u0 < n ∧ u1 < n ∧ u2 < n := ⟨hu0, hu1, hu2⟩
          dsimp only
          rw [if_pos hb]
          have hmem : (u0, u1, u2) ∈ E := List.mem_of_getElem? hEj
          have hnae := hanae (u0, u1, u2) hmem hu0 hu1 hu2
          have htv := tri_color_valid _ _ _ hnae
          have hr_lt : (i - (1 + n)) % 3 < 3 := by omega
          generalize (i - (1 + n)) % 3 = r at hr_lt hkval ⊢
          interval_cases r
          · simp at hkval
            have hksub : k - 1 = u0 := by omega
            rw [hksub]
            exact htv.2.2.1
          · simp at hkval
            have hksub : k - 1 = u1 := by omega
            rw [hksub]
            exact htv.2.2.2.1
          · simp at hkval
            have hksub : k - 1 = u2 := by omega
            rw [hksub]
            exact htv.2.2.2.2
    refine ⟨col, by simp [col, G], ?_, ?_⟩
    · intro i hi
      rw [hGlen] at hi
      rw [hcol_get i hi]
      by_cases h0 : i = 0
      · simp [colorOf, h0]
      · by_cases hn : i < 1 + n
        · simp only [colorOf, h0, hn, ↓reduceIte]
          split_ifs <;> omega
        · simp only [colorOf, h0, hn, ↓reduceIte]
          cases hEj : E[(i - (1 + n)) / 3]? with
          | none => dsimp only; omega
          | some e =>
            rcases e with ⟨u0, u1, u2⟩
            dsimp only
            split_ifs with hb
            · have hmem : (u0, u1, u2) ∈ E := List.mem_of_getElem? hEj
              have hnae := hanae (u0, u1, u2) hmem hb.1 hb.2.1 hb.2.2
              exact (tri_color_valid _ _ _ hnae).1 _ (by omega)
            · omega
    · intro u v huv hv hedge
      rw [hGlen] at hv
      have hu : u < m := by omega
      rw [hadjG u v hu hv, Bool.or_eq_true] at hedge
      rw [hcol_get u hu, hcol_get v hv]
      rcases hedge with hduv | hdvu
      · exact hdir_ne u v hu hv hduv
      · exact (hdir_ne v u hv hu hdvu).symm
  · intro col ⟨hclen, hclt, hcprop⟩
    rw [hGlen] at hclen hclt hcprop
    have h0m : 0 < m := by omega
    set b := col[0]?.getD 3 with hb_def
    have hblt : b < 3 := hclt 0 h0m
    have hcol_ne_b : ∀ v < n, col[v + 1]?.getD 3 ≠ b := by
      intro v hv
      have hv1m : v + 1 < m := by omega
      have hedge : ((G[0]?.getD [])[v + 1]?.getD false ||
          (G[v + 1]?.getD [])[0]?.getD false) = true := by
        rw [hadjG 0 (v + 1) h0m hv1m]
        have h1 : dir 0 (v + 1) = true := by
          simp only [dir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          left; left
          exact ⟨⟨trivial, by omega⟩, by omega⟩
        simp [h1]
      exact (hcprop 0 (v + 1) (by omega) hv1m hedge).symm
    refine ⟨by simp, ?_⟩
    intro e he hu0 hu1 hu2 hsame
    rcases e with ⟨u0, u1, u2⟩
    dsimp only at hu0 hu1 hu2 hsame
    obtain ⟨j, hj, hEj⟩ := List.getElem_of_mem he
    have hEj' : E[j]? = some (u0, u1, u2) := List.getElem?_eq_getElem hj ▸ congrArg some hEj
    have ha_get : ∀ v < n, ((List.range n).map fun w =>
        decide (col[w + 1]?.getD 3 = (b + 1) % 3))[v]?.getD false =
        decide (col[v + 1]?.getD 3 = (b + 1) % 3) := by
      intro v hv
      simp [List.getElem?_range hv]
    rw [ha_get u0 hu0, ha_get u1 hu1, ha_get u2 hu2] at hsame
    have hc0_lt : col[u0 + 1]?.getD 3 < 3 := hclt (u0 + 1) (by omega)
    have hc1_lt : col[u1 + 1]?.getD 3 < 3 := hclt (u1 + 1) (by omega)
    have hc2_lt : col[u2 + 1]?.getD 3 < 3 := hclt (u2 + 1) (by omega)
    have hc0_nb : col[u0 + 1]?.getD 3 ≠ b := hcol_ne_b u0 hu0
    have hc1_nb : col[u1 + 1]?.getD 3 ≠ b := hcol_ne_b u1 hu1
    have hc2_nb : col[u2 + 1]?.getD 3 ≠ b := hcol_ne_b u2 hu2
    have hcol_eq01 : col[u0 + 1]?.getD 3 = col[u1 + 1]?.getD 3 := by
      rcases hsame with ⟨h01, _⟩
      by_cases hd0 : col[u0 + 1]?.getD 3 = (b + 1) % 3
      · simp [hd0] at h01
        omega
      · simp [hd0] at h01
        omega
    have hcol_eq12 : col[u1 + 1]?.getD 3 = col[u2 + 1]?.getD 3 := by
      rcases hsame with ⟨_, h12⟩
      by_cases hd1 : col[u1 + 1]?.getD 3 = (b + 1) % 3
      · simp [hd1] at h12
        omega
      · simp [hd1] at h12
        omega
    set w0 := 1 + n + 3 * j
    set w1 := 1 + n + 3 * j + 1
    set w2 := 1 + n + 3 * j + 2
    have hw0m : w0 < m := by omega
    have hw1m : w1 < m := by omega
    have hw2m : w2 < m := by omega
    have htri_edge : ∀ r1 r2, r1 < r2 → r2 < 3 →
        col[1 + n + 3 * j + r1]?.getD 3 ≠ col[1 + n + 3 * j + r2]?.getD 3 := by
      intro r1 r2 hr12 hr2
      have hlt12 : 1 + n + 3 * j + r1 < 1 + n + 3 * j + r2 := by omega
      have hlt2m : 1 + n + 3 * j + r2 < m := by omega
      have hlt1m : 1 + n + 3 * j + r1 < m := by omega
      have hedge : ((G[1 + n + 3 * j + r1]?.getD [])[1 + n + 3 * j + r2]?.getD false ||
          (G[1 + n + 3 * j + r2]?.getD [])[1 + n + 3 * j + r1]?.getD false) = true := by
        rw [hadjG _ _ hlt1m hlt2m]
        have hd : dir (1 + n + 3 * j + r1) (1 + n + 3 * j + r2) = true := by
          simp only [dir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          left; right
          refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        simp [hd]
      exact hcprop _ _ hlt12 hlt2m hedge
    have hlink_edge : ∀ (r u : ℕ), r < 3 → u < n →
        (if r = 0 then u0 else if r = 1 then u1 else u2) = u →
        col[u + 1]?.getD 3 ≠ col[1 + n + 3 * j + r]?.getD 3 := by
      intro r u hr hu hru
      have hlt : u + 1 < 1 + n + 3 * j + r := by omega
      have hrm : 1 + n + 3 * j + r < m := by omega
      have hum : u + 1 < m := by omega
      have hedge : ((G[u + 1]?.getD [])[1 + n + 3 * j + r]?.getD false ||
          (G[1 + n + 3 * j + r]?.getD [])[u + 1]?.getD false) = true := by
        rw [hadjG _ _ hum hrm]
        have hd : dir (1 + n + 3 * j + r) (u + 1) = true := by
          simp only [dir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          right
          have hdiv : (1 + n + 3 * j + r - (1 + n)) / 3 = j := by omega
          have hmod : (1 + n + 3 * j + r - (1 + n)) % 3 = r := by omega
          refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
          rw [hdiv, hmod, hEj']
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hu0, hu1⟩, hu2⟩, by omega⟩
        simp [hd]
      exact hcprop _ _ hlt hrm hedge
    have hne01 : col[w0]?.getD 3 ≠ col[w1]?.getD 3 := htri_edge 0 1 (by omega) (by omega)
    have hne02 : col[w0]?.getD 3 ≠ col[w2]?.getD 3 := htri_edge 0 2 (by omega) (by omega)
    have hne12 : col[w1]?.getD 3 ≠ col[w2]?.getD 3 := htri_edge 1 2 (by omega) (by omega)
    have hl0 : col[u0 + 1]?.getD 3 ≠ col[w0]?.getD 3 := hlink_edge 0 u0 (by omega) hu0 rfl
    have hl1 : col[u1 + 1]?.getD 3 ≠ col[w1]?.getD 3 := hlink_edge 1 u1 (by omega) hu1 rfl
    have hl2 : col[u2 + 1]?.getD 3 ≠ col[w2]?.getD 3 := hlink_edge 2 u2 (by omega) hu2 rfl
    have hw0_lt : col[w0]?.getD 3 < 3 := hclt w0 hw0m
    have hw1_lt : col[w1]?.getD 3 < 3 := hclt w1 hw1m
    have hw2_lt : col[w2]?.getD 3 < 3 := hclt w2 hw2m
    omega

/-- Search 3-Uniform Hypergraph 2-Colorability (Property B / Monotone NAE-3SAT) is not in `P`:
no polynomial-time algorithm produces a proper 2-coloring of every 2-colorable 3-uniform
hypergraph `(vs, E)` on `n = vs.length` vertices with hyperedge list `E : List (ℕ × ℕ × ℕ)`. -/
def H1 : Prop :=
  let validHyp := fun (n : ℕ) (E : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.length = n ∧
    ∀ e ∈ E, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧
         a[e.2.1]?.getD false = a[e.2.2]?.getD false)
  ¬ ∃ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, validHyp p.1.length p.2 a) → validHyp p.1.length p.2 (A p)

/-- Polynomial-time computability of the Lovász (1973) 3-Uniform Hypergraph 2-Colorability →
Graph 3-Colorability compiler sending `(vs, E)` on `n = vs.length` vertices to a graph on
`1 + n + 3 * E.length` vertices. -/
def H2 : Prop :=
  IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
    let n := p.1.length
    let E := p.2
    let m := 1 + n + 3 * E.length
    let dir (i k : ℕ) : Bool :=
      (decide (i = 0) && decide (1 ≤ k) && decide (k < 1 + n)) ||
      (decide (1 + n ≤ i) && decide (1 + n ≤ k) &&
        decide ((i - (1 + n)) / 3 = (k - (1 + n)) / 3) && decide (i ≠ k)) ||
      (decide (1 + n ≤ i) && decide (1 ≤ k) && decide (k < 1 + n) &&
        match E[(i - (1 + n)) / 3]? with
        | none => false
        | some (u0, u1, u2) =>
          decide (u0 < n) && decide (u1 < n) && decide (u2 < n) &&
          decide (k = (if (i - (1 + n)) % 3 = 0 then u0
            else if (i - (1 + n)) % 3 = 1 then u1 else u2) + 1))
    (List.range m).map fun i => (List.range m).map fun k => dir i k || dir k i)

/-- Polynomial-time closure of composing any poly-time Search Graph 3-Colorability solver with
a poly-time hypergraph-to-graph compiler and extracting the vertex 2-coloring relative to the
base vertex color. -/
def H3 : Prop :=
  ∀ (C : List (List Bool) → List ℕ) (enc : List Bool × List (ℕ × ℕ × ℕ) → List (List Bool)),
    IsPolyTime C → IsPolyTime enc →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
      let col := C (enc p)
      let b := col[0]?.getD 3
      (List.range p.1.length).map fun v => decide (col[v + 1]?.getD 3 = (b + 1) % 3))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨C, hC, hC_spec⟩
  let enc : List Bool × List (ℕ × ℕ × ℕ) → List (List Bool) := fun p =>
    let n := p.1.length
    let E := p.2
    let m := 1 + n + 3 * E.length
    let dir (i k : ℕ) : Bool :=
      (decide (i = 0) && decide (1 ≤ k) && decide (k < 1 + n)) ||
      (decide (1 + n ≤ i) && decide (1 + n ≤ k) &&
        decide ((i - (1 + n)) / 3 = (k - (1 + n)) / 3) && decide (i ≠ k)) ||
      (decide (1 + n ≤ i) && decide (1 ≤ k) && decide (k < 1 + n) &&
        match E[(i - (1 + n)) / 3]? with
        | none => false
        | some (u0, u1, u2) =>
          decide (u0 < n) && decide (u1 < n) && decide (u2 < n) &&
          decide (k = (if (i - (1 + n)) % 3 = 0 then u0
            else if (i - (1 + n)) % 3 = 1 then u1 else u2) + 1))
    (List.range m).map fun i => (List.range m).map fun k => dir i k || dir k i
  apply h1
  refine ⟨fun p =>
    let col := C (enc p)
    let b := col[0]?.getD 3
    (List.range p.1.length).map fun v => decide (col[v + 1]?.getD 3 = (b + 1) % 3),
    h3 C enc hC h2, fun p hp => ?_⟩
  obtain ⟨hcomp, hsound⟩ := lovasz_hyp2col_to_3col_spec p
  exact hsound (C (enc p)) (hC_spec (enc p) (hcomp hp))

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1
