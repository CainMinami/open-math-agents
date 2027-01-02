import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1

/-!
# 2-Copy + `K_{3,3}` / `K_4` 3-Regularization Reduction `Search Subcubic 3-Edge-Coloring <=_p Search Cubic 3-Edge-Coloring`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1`
(Search Cubic 3-Edge-Coloring is not in `P`) to Search Subcubic (`Δ ≤ 3`) 3-Edge-Coloring (`∉ P`)
via a fixed `6 * n`-vertex zero-multiedge 3-regularization compiler `reg3`:

Given `(verts, edges) : List Bool × List (ℕ × ℕ)` with `n = verts.length`:
1. Copy 0 (`0 .. n - 1`): keep `edges` verbatim at the very prefix so extraction is literally `.take edges.length`.
2. Copy 1 (`n .. 2 * n - 1`): shifted duplicate `(sh e.1, sh e.2)` (`sh u = u + n` for `u < n`).
3. For each vertex `v < n`, attach 4 dedicated gadget vertices `g0..g3 = 2*n + 4*v .. 2*n + 4*v + 3`:
   - `deg v = 3`: `K_4` on `{g0, g1, g2, g3}` (6 edges)
   - `deg v = 2`: `(v, n + v)` plus `K_4` on `{g0, g1, g2, g3}` (7 edges)
   - `deg v = 1`: `K_{3,3} - (v, n + v)` on `{v, g0, g1} × {n + v, g2, g3}` (8 edges)
   - `deg v = 0`: full `K_{3,3}` on `{v, g0, g1} × {n + v, g2, g3}` (9 edges)

Both completeness (extending any proper subcubic 3-edge-coloring on `(verts, edges)` to a full
3-regular 3-edge-coloring on `reg3 (verts, edges)`) and soundness (prefix truncation `.take edges.length`
recovers a proper subcubic 3-edge-coloring) are proved inline (`reg3_spec`), cleanly isolating:
* `H1`: Search Subcubic 3-Edge-Coloring is not in `P`.
* `H2`: Polynomial-time computability of the 3-regularization compiler `reg3`.
* `H3`: Polynomial-time closure of composing any cubic 3-edge-coloring solver with `reg3` and
  prefix extraction `.take p.2.length`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory BitstringEncoding

private lemma range_filter_eq_zip_filter (edges : List (ℕ × ℕ)) (col : List ℕ)
    (hlen : col.length = edges.length) (v c : ℕ) :
    ((List.range edges.length).filter fun i =>
      decide (col[i]?.getD 3 = c) &&
        match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length =
    ((edges.zip col).filter fun ec =>
      decide (ec.2 = c) && (decide (v = ec.1.1) || decide (v = ec.1.2))).length := by
  have hmap :
      ((List.range edges.length).map fun i => (edges[i]?.getD (0, 0), col[i]?.getD 3)) =
        edges.zip col := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have hi1 : i < edges.length := by simp at h1; exact h1
      have hi2 : i < col.length := by omega
      simp [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
  rw [← hmap, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_apply, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma zip_filter_append {α β : Type*} (l1 l2 : List α) (c1 c2 : List β)
    (h1 : l1.length = c1.length) (p : α × β → Bool) :
    (((l1 ++ l2).zip (c1 ++ c2)).filter p).length =
      ((l1.zip c1).filter p).length + ((l2.zip c2).filter p).length := by
  rw [List.zip_append h1, List.filter_append, List.length_append]

private lemma zip_flatMap_filter_length {α β γ : Type*} (xs : List α)
    (f : α → List β) (g : α → List γ) (hfg : ∀ x ∈ xs, (f x).length = (g x).length)
    (p : β × γ → Bool) :
    (((xs.flatMap f).zip (xs.flatMap g)).filter p).length =
      (xs.map fun x => ((f x).zip (g x)).filter p |>.length).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_cons, List.sum_cons]
    have ha : (f a).length = (g a).length := hfg a (List.mem_cons_self ..)
    rw [zip_filter_append (f a) (t.flatMap f) (g a) (t.flatMap g) ha p]
    rw [ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]

private lemma list_sum_single_nonzero {α : Type*} (l : List α) (f : α → ℕ)
    (x : α) (hx : x ∈ l) (hnd : l.Nodup) (hzero : ∀ y ∈ l, y ≠ x → f y = 0) :
    (l.map f).sum = f x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hrest : (t.map f).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact hzero y (List.mem_cons_of_mem x hy) (fun h => hnd.1 (h ▸ hy))
      omega
    · have ha0 : f a = 0 := hzero a (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hxt))
      rw [ha0, zero_add]
      exact ih hxt hnd.2 (fun y hy hne => hzero y (List.mem_cons_of_mem a hy) hne)

private lemma deg_eq_sum_colors (edges : List (ℕ × ℕ)) (col : List ℕ)
    (hlen : col.length = edges.length) (hcol : ∀ i < edges.length, col[i]?.getD 3 < 3) (v : ℕ) :
    (edges.filter fun e => decide (v = e.1) || decide (v = e.2)).length =
      ((edges.zip col).filter fun ec => decide (ec.2 = 0) && (decide (v = ec.1.1) || decide (v = ec.1.2))).length +
      ((edges.zip col).filter fun ec => decide (ec.2 = 1) && (decide (v = ec.1.1) || decide (v = ec.1.2))).length +
      ((edges.zip col).filter fun ec => decide (ec.2 = 2) && (decide (v = ec.1.1) || decide (v = ec.1.2))).length := by
  have h1 : (edges.filter fun e => decide (v = e.1) || decide (v = e.2)).length =
      ((edges.zip col).filter fun ec => decide (v = ec.1.1) || decide (v = ec.1.2)).length := by
    have hmap : (edges.zip col).map Prod.fst = edges := List.map_fst_zip (by omega)
    conv_lhs => rw [← hmap, List.filter_map, List.length_map]
    rfl
  rw [h1]
  have hmem_lt : ∀ ec ∈ edges.zip col, ec.2 < 3 := by
    intro ec hec
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hec
    have hi1 : i < edges.length := by simp [hlen] at hi; exact hi
    have hi2 : i < col.length := by omega
    have h := hcol i hi1
    simp only [List.getElem_zip, List.getElem?_eq_getElem hi2, Option.getD_some] at h ⊢
    exact h
  generalize hL : edges.zip col = L at hmem_lt ⊢
  clear hL hlen hcol h1 edges col
  induction L with
  | nil => simp
  | cons ec rest ih =>
    have hec : ec.2 < 3 := hmem_lt ec (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hmem_lt x (List.mem_cons_of_mem ec hx))
    simp only [List.filter_cons]
    have hinc : (decide (v = ec.1.1) || decide (v = ec.1.2)) = true ∨
        (decide (v = ec.1.1) || decide (v = ec.1.2)) = false := by cases (decide (v = ec.1.1) || decide (v = ec.1.2)) <;> simp
    rcases hinc with ht | hf
    · interval_cases hc : ec.2 <;> simp [ht, hrest] <;> omega
    · simp [hf, hrest]

private lemma gadget_coloring_spec (v0 v1 g0 g1 g2 g3 : ℕ)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ g0) (h03 : v0 ≠ g1) (h04 : v0 ≠ g2) (h05 : v0 ≠ g3)
    (h12 : v1 ≠ g0) (h13 : v1 ≠ g1) (h14 : v1 ≠ g2) (h15 : v1 ≠ g3)
    (h23 : g0 ≠ g1) (h24 : g0 ≠ g2) (h25 : g0 ≠ g3)
    (h34 : g1 ≠ g2) (h35 : g1 ≠ g3) (h45 : g2 ≠ g3)
    (b0 b1 b2 : Bool) :
    let d := b0.toNat + b1.toNat + b2.toNat
    let k4 : List (ℕ × ℕ) :=
      [(g0, g1), (g2, g3), (g0, g2), (g1, g3), (g0, g3), (g1, g2)]
    let k33m : List (ℕ × ℕ) :=
      [(v0, g0), (v0, g1), (v1, g2), (v1, g3),
       (g0, g2), (g1, g3), (g0, g3), (g1, g2)]
    let gEdges : List (ℕ × ℕ) :=
      if d = 0 then (v0, v1) :: k33m
      else if d = 1 then k33m
      else if d = 2 then (v0, v1) :: k4
      else k4
    let cUsed := if b0 then 0 else if b1 then 1 else 2
    let cMiss := if !b0 then 0 else if !b1 then 1 else 2
    let gCols : List ℕ :=
      if d = 0 then [0, 1, 2, 2, 1, 0, 0, 2, 1]
      else if d = 1 then [(cUsed + 1) % 3, (cUsed + 2) % 3, (cUsed + 2) % 3, (cUsed + 1) % 3,
        cUsed, cUsed, (cUsed + 2) % 3, (cUsed + 1) % 3]
      else if d = 2 then [cMiss, 0, 0, 1, 1, 2, 2]
      else [0, 0, 1, 1, 2, 2]
    let cnt := fun u c =>
      ((gEdges.zip gCols).filter fun ec =>
        decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length
    gCols.length = gEdges.length ∧
    (∀ x ∈ gCols, x < 3) ∧
    (∀ e ∈ gEdges, e.1 ∈ ([v0, v1, g0, g1, g2, g3] : List ℕ) ∧
                   e.2 ∈ ([v0, v1, g0, g1, g2, g3] : List ℕ)) ∧
    (∀ c < 3, (if c = 0 then b0.toNat else if c = 1 then b1.toNat else b2.toNat) + cnt v0 c = 1) ∧
    (∀ c < 3, (if c = 0 then b0.toNat else if c = 1 then b1.toNat else b2.toNat) + cnt v1 c = 1) ∧
    (∀ c < 3, cnt g0 c = 1) ∧
    (∀ c < 3, cnt g1 c = 1) ∧
    (∀ c < 3, cnt g2 c = 1) ∧
    (∀ c < 3, cnt g3 c = 1) := by
  intro d k4 k33m gEdges cUsed cMiss gCols cnt
  let f : ℕ → ℕ := fun i =>
    if i = 0 then v0 else if i = 1 then v1 else if i = 2 then g0
    else if i = 3 then g1 else if i = 4 then g2 else g3
  have hf_inj : ∀ i < 6, ∀ j < 6, f i = f j ↔ i = j := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;>
      simp [f, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm,
        h23.symm, h24.symm, h25.symm, h34.symm, h35.symm, h45.symm]
  let k4' : List (ℕ × ℕ) := [(2, 3), (4, 5), (2, 4), (3, 5), (2, 5), (3, 4)]
  let k33m' : List (ℕ × ℕ) := [(0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 5), (2, 5), (3, 4)]
  let gEdges' : List (ℕ × ℕ) :=
    if d = 0 then (0, 1) :: k33m'
    else if d = 1 then k33m'
    else if d = 2 then (0, 1) :: k4'
    else k4'
  have hdec : ∀ (a0 a1 a2 : Bool),
      let d0 := a0.toNat + a1.toNat + a2.toNat
      let ge : List (ℕ × ℕ) :=
        if d0 = 0 then (0, 1) :: k33m'
        else if d0 = 1 then k33m'
        else if d0 = 2 then (0, 1) :: k4'
        else k4'
      let cu := if a0 then 0 else if a1 then 1 else 2
      let cm := if !a0 then 0 else if !a1 then 1 else 2
      let gc : List ℕ :=
        if d0 = 0 then [0, 1, 2, 2, 1, 0, 0, 2, 1]
        else if d0 = 1 then [(cu + 1) % 3, (cu + 2) % 3, (cu + 2) % 3, (cu + 1) % 3,
          cu, cu, (cu + 2) % 3, (cu + 1) % 3]
        else if d0 = 2 then [cm, 0, 0, 1, 1, 2, 2]
        else [0, 0, 1, 1, 2, 2]
      let cnt0 := fun i c =>
        ((ge.zip gc).filter fun ec =>
          decide (ec.2 = c) && (decide (i = ec.1.1) || decide (i = ec.1.2))).length
      gc.length = ge.length ∧
      (∀ x ∈ gc, x < 3) ∧
      (∀ e ∈ ge, e.1 < 6 ∧ e.2 < 6) ∧
      (∀ c ∈ [0, 1, 2], (if c = 0 then a0.toNat else if c = 1 then a1.toNat else a2.toNat) + cnt0 0 c = 1) ∧
      (∀ c ∈ [0, 1, 2], (if c = 0 then a0.toNat else if c = 1 then a1.toNat else a2.toNat) + cnt0 1 c = 1) ∧
      (∀ c ∈ [0, 1, 2], cnt0 2 c = 1) ∧
      (∀ c ∈ [0, 1, 2], cnt0 3 c = 1) ∧
      (∀ c ∈ [0, 1, 2], cnt0 4 c = 1) ∧
      (∀ c ∈ [0, 1, 2], cnt0 5 c = 1) := by decide
  obtain ⟨hL, hC, hB, hc0, hc1, hc2, hc3, hc4, hc5⟩ := hdec b0 b1 b2
  have hmap : gEdges = gEdges'.map (fun e => (f e.1, f e.2)) := by
    dsimp only [gEdges, gEdges', k4, k4', k33m, k33m']
    split_ifs <;> rfl
  have hcnt_eq : ∀ i < 6, ∀ c,
      cnt (f i) c = ((gEdges'.zip gCols).filter fun ec =>
        decide (ec.2 = c) && (decide (i = ec.1.1) || decide (i = ec.1.2))).length := by
    intro i hi c
    dsimp only [cnt]
    have hzip : gEdges.zip gCols = (gEdges'.zip gCols).map (fun ec => ((f ec.1.1, f ec.1.2), ec.2)) := by
      rw [hmap]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp
    rw [hzip, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro ec hec
    have he : ec.1 ∈ gEdges' := (List.of_mem_zip hec).1
    obtain ⟨hb1, hb2⟩ := hB ec.1 he
    simp only [Function.comp_apply]
    rw [decide_eq_decide.mpr (hf_inj i hi ec.1.1 hb1), decide_eq_decide.mpr (hf_inj i hi ec.1.2 hb2)]
  have hmem6 : ∀ i < 6, f i ∈ ([v0, v1, g0, g1, g2, g3] : List ℕ) := by
    intro i hi; interval_cases i <;> simp [f]
  have hcmem : ∀ c < 3, c ∈ ([0, 1, 2] : List ℕ) := by
    intro c hc; interval_cases c <;> simp
  refine ⟨by rw [hmap, List.length_map]; exact hL, hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hmap, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨hb1, hb2⟩ := hB e' he'
    exact ⟨hmem6 e'.1 hb1, hmem6 e'.2 hb2⟩
  · intro c hc
    change (if c = 0 then b0.toNat else if c = 1 then b1.toNat else b2.toNat) + cnt (f 0) c = 1
    rw [hcnt_eq 0 (by decide) c]
    exact hc0 c (hcmem c hc)
  · intro c hc
    change (if c = 0 then b0.toNat else if c = 1 then b1.toNat else b2.toNat) + cnt (f 1) c = 1
    rw [hcnt_eq 1 (by decide) c]
    exact hc1 c (hcmem c hc)
  · intro c hc
    change cnt (f 2) c = 1
    rw [hcnt_eq 2 (by decide) c]
    exact hc2 c (hcmem c hc)
  · intro c hc
    change cnt (f 3) c = 1
    rw [hcnt_eq 3 (by decide) c]
    exact hc3 c (hcmem c hc)
  · intro c hc
    change cnt (f 4) c = 1
    rw [hcnt_eq 4 (by decide) c]
    exact hc4 c (hcmem c hc)
  · intro c hc
    change cnt (f 5) c = 1
    rw [hcnt_eq 5 (by decide) c]
    exact hc5 c (hcmem c hc)

private lemma reg3_spec (p : List Bool × List (ℕ × ℕ)) :
    let n := p.1.length
    let sh := fun u : ℕ => if u < n then u + n else 6 * n
    let deg := fun v : ℕ =>
      (p.2.filter fun e => decide (v = e.1) || decide (v = e.2)).length
    let gad := fun v : ℕ =>
      let g0 := 2 * n + 4 * v
      let k4 := [(g0, g0 + 1), (g0 + 2, g0 + 3), (g0, g0 + 2),
                 (g0 + 1, g0 + 3), (g0, g0 + 3), (g0 + 1, g0 + 2)]
      let k33m := [(v, g0), (v, g0 + 1), (n + v, g0 + 2), (n + v, g0 + 3),
                   (g0, g0 + 2), (g0 + 1, g0 + 3), (g0, g0 + 3), (g0 + 1, g0 + 2)]
      let d := deg v
      if d = 0 then (v, n + v) :: k33m
      else if d = 1 then k33m
      else if d = 2 then (v, n + v) :: k4
      else k4
    let reg := (List.replicate (6 * n) false,
      p.2 ++ p.2.map (fun e => (sh e.1, sh e.2)) ++ (List.range n).flatMap gad)
    let validSub3EC := fun (k : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ) =>
      (∀ e ∈ edges, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2) ∧
      col.length = edges.length ∧
      (∀ i < edges.length, col[i]?.getD 3 < 3) ∧
      ∀ v < k, ∀ c < 3,
        ((List.range edges.length).filter fun i =>
          decide (col[i]?.getD 3 = c) &&
            match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤ 1
    let valid3EC := fun (k : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ) =>
      col.length = edges.length ∧
      (∀ i < edges.length, col[i]?.getD 3 < 3) ∧
      ∀ v < k, ∀ c < 3,
        ((List.range edges.length).filter fun i =>
          decide (col[i]?.getD 3 = c) &&
            match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length = 1
    ((∃ col : List ℕ, validSub3EC n p.2 col) →
      ∃ col' : List ℕ, valid3EC reg.1.length reg.2 col') ∧
    ((∃ col : List ℕ, validSub3EC n p.2 col) →
      ∀ col' : List ℕ, valid3EC reg.1.length reg.2 col' →
        validSub3EC n p.2 (col'.take p.2.length)) := by
  intro n sh deg gad reg validSub3EC valid3EC
  constructor
  · rintro ⟨col, hvalid_e, hcol_len, hcol_lt, hcol_cnt⟩
    let cCnt := fun v c =>
      ((p.2.zip col).filter fun ec =>
        decide (ec.2 = c) && (decide (v = ec.1.1) || decide (v = ec.1.2))).length
    have hcCnt_le : ∀ v < n, ∀ c < 3, cCnt v c ≤ 1 := by
      intro v hv c hc
      have h := hcol_cnt v hv c hc
      rwa [range_filter_eq_zip_filter p.2 col hcol_len v c] at h
    let bFn : ℕ → ℕ → Bool := fun v c => decide (cCnt v c = 1)
    have hdeg_eq : ∀ v < n, deg v = (bFn v 0).toNat + (bFn v 1).toNat + (bFn v 2).toNat := by
      intro v hv
      have hd := deg_eq_sum_colors p.2 col hcol_len hcol_lt v
      have h0 := hcCnt_le v hv 0 (by decide)
      have h1 := hcCnt_le v hv 1 (by decide)
      have h2 := hcCnt_le v hv 2 (by decide)
      have heq0 : (bFn v 0).toNat = cCnt v 0 := by
        rcases (show cCnt v 0 = 0 ∨ cCnt v 0 = 1 by omega) with h | h <;> simp [bFn, h]
      have heq1 : (bFn v 1).toNat = cCnt v 1 := by
        rcases (show cCnt v 1 = 0 ∨ cCnt v 1 = 1 by omega) with h | h <;> simp [bFn, h]
      have heq2 : (bFn v 2).toNat = cCnt v 2 := by
        rcases (show cCnt v 2 = 0 ∨ cCnt v 2 = 1 by omega) with h | h <;> simp [bFn, h]
      rw [heq0, heq1, heq2]
      exact hd
    let gadCol : ℕ → List ℕ := fun v =>
      let b0 := bFn v 0
      let b1 := bFn v 1
      let b2 := bFn v 2
      let d := b0.toNat + b1.toNat + b2.toNat
      let cUsed := if b0 then 0 else if b1 then 1 else 2
      let cMiss := if !b0 then 0 else if !b1 then 1 else 2
      if d = 0 then [0, 1, 2, 2, 1, 0, 0, 2, 1]
      else if d = 1 then [(cUsed + 1) % 3, (cUsed + 2) % 3, (cUsed + 2) % 3, (cUsed + 1) % 3,
        cUsed, cUsed, (cUsed + 2) % 3, (cUsed + 1) % 3]
      else if d = 2 then [cMiss, 0, 0, 1, 1, 2, 2]
      else [0, 0, 1, 1, 2, 2]
    let col' : List ℕ := col ++ col ++ (List.range n).flatMap gadCol
    have hgad_spec : ∀ v < n,
        (gadCol v).length = (gad v).length ∧
        (∀ x ∈ gadCol v, x < 3) ∧
        (∀ e ∈ gad v, e.1 ∈ ([v, n + v, 2 * n + 4 * v, 2 * n + 4 * v + 1, 2 * n + 4 * v + 2, 2 * n + 4 * v + 3] : List ℕ) ∧
                      e.2 ∈ ([v, n + v, 2 * n + 4 * v, 2 * n + 4 * v + 1, 2 * n + 4 * v + 2, 2 * n + 4 * v + 3] : List ℕ)) ∧
        (∀ c < 3, cCnt v c + (((gad v).zip (gadCol v)).filter fun ec => decide (ec.2 = c) && (decide (v = ec.1.1) || decide (v = ec.1.2))).length = 1) ∧
        (∀ c < 3, cCnt v c + (((gad v).zip (gadCol v)).filter fun ec => decide (ec.2 = c) && (decide (n + v = ec.1.1) || decide (n + v = ec.1.2))).length = 1) ∧
        (∀ c < 3, (((gad v).zip (gadCol v)).filter fun ec => decide (ec.2 = c) && (decide (2 * n + 4 * v = ec.1.1) || decide (2 * n + 4 * v = ec.1.2))).length = 1) ∧
        (∀ c < 3, (((gad v).zip (gadCol v)).filter fun ec => decide (ec.2 = c) && (decide (2 * n + 4 * v + 1 = ec.1.1) || decide (2 * n + 4 * v + 1 = ec.1.2))).length = 1) ∧
        (∀ c < 3, (((gad v).zip (gadCol v)).filter fun ec => decide (ec.2 = c) && (decide (2 * n + 4 * v + 2 = ec.1.1) || decide (2 * n + 4 * v + 2 = ec.1.2))).length = 1) ∧
        (∀ c < 3, (((gad v).zip (gadCol v)).filter fun ec => decide (ec.2 = c) && (decide (2 * n + 4 * v + 3 = ec.1.1) || decide (2 * n + 4 * v + 3 = ec.1.2))).length = 1) := by
      intro v hv
      have hgs := gadget_coloring_spec v (n + v) (2 * n + 4 * v) (2 * n + 4 * v + 1)
        (2 * n + 4 * v + 2) (2 * n + 4 * v + 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (bFn v 0) (bFn v 1) (bFn v 2)
      dsimp only at hgs
      have hdeq : deg v = (bFn v 0).toNat + (bFn v 1).toNat + (bFn v 2).toNat := hdeg_eq v hv
      have hgad_eq : gad v =
          (if (bFn v 0).toNat + (bFn v 1).toNat + (bFn v 2).toNat = 0 then
            (v, n + v) :: [(v, 2 * n + 4 * v), (v, 2 * n + 4 * v + 1),
              (n + v, 2 * n + 4 * v + 2), (n + v, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 2), (2 * n + 4 * v + 1, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 3), (2 * n + 4 * v + 1, 2 * n + 4 * v + 2)]
          else if (bFn v 0).toNat + (bFn v 1).toNat + (bFn v 2).toNat = 1 then
            [(v, 2 * n + 4 * v), (v, 2 * n + 4 * v + 1),
              (n + v, 2 * n + 4 * v + 2), (n + v, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 2), (2 * n + 4 * v + 1, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 3), (2 * n + 4 * v + 1, 2 * n + 4 * v + 2)]
          else if (bFn v 0).toNat + (bFn v 1).toNat + (bFn v 2).toNat = 2 then
            (v, n + v) :: [(2 * n + 4 * v, 2 * n + 4 * v + 1), (2 * n + 4 * v + 2, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 2), (2 * n + 4 * v + 1, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 3), (2 * n + 4 * v + 1, 2 * n + 4 * v + 2)]
          else
            [(2 * n + 4 * v, 2 * n + 4 * v + 1), (2 * n + 4 * v + 2, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 2), (2 * n + 4 * v + 1, 2 * n + 4 * v + 3),
              (2 * n + 4 * v, 2 * n + 4 * v + 3), (2 * n + 4 * v + 1, 2 * n + 4 * v + 2)]) := by
        dsimp only [gad]
        rw [hdeq]
      rw [hgad_eq]
      rcases hgs with ⟨hL, hC, hV, hv0, hv1, hg0, hg1, hg2, hg3⟩
      have hbc : ∀ c < 3, (if c = 0 then (bFn v 0).toNat else if c = 1 then (bFn v 1).toNat else (bFn v 2).toNat) = cCnt v c := by
        intro c hc
        have hle := hcCnt_le v hv c hc
        interval_cases c
        · rcases (show cCnt v 0 = 0 ∨ cCnt v 0 = 1 by omega) with h | h <;> simp [bFn, h]
        · rcases (show cCnt v 1 = 0 ∨ cCnt v 1 = 1 by omega) with h | h <;> simp [bFn, h]
        · rcases (show cCnt v 2 = 0 ∨ cCnt v 2 = 1 by omega) with h | h <;> simp [bFn, h]
      refine ⟨hL, hC, hV, ?_, ?_, hg0, hg1, hg2, hg3⟩
      · intro c hc; rw [← hbc c hc]; exact hv0 c hc
      · intro c hc; rw [← hbc c hc]; exact hv1 c hc
    have hfm_len : ((List.range n).flatMap gadCol).length = ((List.range n).flatMap gad).length := by
      simp only [List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro v hv
      exact (hgad_spec v (List.mem_range.mp hv)).1
    have hcol'_len : col'.length = reg.2.length := by
      simp only [col', reg, List.length_append, List.length_map, hcol_len, hfm_len]
    have hcol'_mem_lt : ∀ x ∈ col', x < 3 := by
      intro x hx
      have hcol_mem : ∀ y ∈ col, y < 3 := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        have hi' : i < p.2.length := by omega
        have := hcol_lt i hi'
        simpa [List.getElem?_eq_getElem hi] using this
      simp only [col', List.mem_append, List.mem_flatMap, List.mem_range] at hx
      rcases hx with (hx | hx) | ⟨v, hv, hxv⟩
      · exact hcol_mem x hx
      · exact hcol_mem x hx
      · exact (hgad_spec v hv).2.1 x hxv
    refine ⟨col', hcol'_len, ?_, ?_⟩
    · intro i hi
      have hi' : i < col'.length := by omega
      rw [List.getElem?_eq_getElem hi', Option.getD_some]
      exact hcol'_mem_lt _ (List.getElem_mem hi')
    · intro u hu c hc
      have hu6 : u < 6 * n := by simpa [reg] using hu
      rw [range_filter_eq_zip_filter reg.2 col' hcol'_len u c]
      have hlen12 : (p.2 ++ p.2.map (fun e => (sh e.1, sh e.2))).length = (col ++ col).length := by
        simp [hcol_len]
      have hsplit :
          ((reg.2.zip col').filter fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length =
          ((p.2.zip col).filter fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length +
          (((p.2.map (fun e => (sh e.1, sh e.2))).zip col).filter fun ec =>
            decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length +
          ((List.range n).map fun w =>
            (((gad w).zip (gadCol w)).filter fun ec =>
              decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length).sum := by
        dsimp only [reg, col']
        rw [zip_filter_append _ _ _ _ hlen12, zip_filter_append _ _ _ _ hcol_len.symm]
        rw [zip_flatMap_filter_length (List.range n) gad gadCol
          (fun w hw => (hgad_spec w (List.mem_range.mp hw)).1.symm)]
      rw [hsplit]
      have hcopy0_zero : ∀ u' ≥ n,
          ((p.2.zip col).filter fun ec => decide (ec.2 = c) && (decide (u' = ec.1.1) || decide (u' = ec.1.2))).length = 0 := by
        intro u' hu'
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro ec hec
        have he : ec.1 ∈ p.2 := (List.of_mem_zip hec).1
        obtain ⟨h1, h2, _⟩ := hvalid_e ec.1 he
        simp [show u' ≠ ec.1.1 by omega, show u' ≠ ec.1.2 by omega]
      have hcopy1_shift : ∀ u',
          (((p.2.map (fun e => (sh e.1, sh e.2))).zip col).filter fun ec =>
            decide (ec.2 = c) && (decide (u' = ec.1.1) || decide (u' = ec.1.2))).length =
          if n ≤ u' ∧ u' < 2 * n then cCnt (u' - n) c else 0 := by
        intro u'
        have hzip_map : (p.2.map (fun e => (sh e.1, sh e.2))).zip col =
            (p.2.zip col).map (fun ec => ((sh ec.1.1, sh ec.1.2), ec.2)) := by
          apply List.ext_getElem
          · simp [hcol_len]
          · intro i h1 h2
            simp
        rw [hzip_map, List.filter_map, List.length_map]
        by_cases hmid : n ≤ u' ∧ u' < 2 * n
        · rw [if_pos hmid]
          congr 1
          apply List.filter_congr
          intro ec hec
          have he : ec.1 ∈ p.2 := (List.of_mem_zip hec).1
          obtain ⟨h1, h2, _⟩ := hvalid_e ec.1 he
          simp only [Function.comp_apply, sh, h1, h2, ↓reduceIte]
          congr 1
          have e1 : (u' = ec.1.1 + n) ↔ (u' - n = ec.1.1) := by omega
          have e2 : (u' = ec.1.2 + n) ↔ (u' - n = ec.1.2) := by omega
          simp [e1, e2]
        · rw [if_neg hmid, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro ec hec
          have he : ec.1 ∈ p.2 := (List.of_mem_zip hec).1
          obtain ⟨h1, h2, _⟩ := hvalid_e ec.1 he
          simp only [Function.comp_apply, sh, h1, h2, ↓reduceIte]
          simp [show u' ≠ ec.1.1 + n by omega, show u' ≠ ec.1.2 + n by omega]
      have hgad_zero : ∀ w < n,
          u ≠ w → u ≠ n + w → u ≠ 2 * n + 4 * w → u ≠ 2 * n + 4 * w + 1 →
          u ≠ 2 * n + 4 * w + 2 → u ≠ 2 * n + 4 * w + 3 →
          (((gad w).zip (gadCol w)).filter fun ec =>
            decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length = 0 := by
        intro w hw h1 h2 h3 h4 h5 h6
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro ec hec
        have he : ec.1 ∈ gad w := (List.of_mem_zip hec).1
        obtain ⟨hm1, hm2⟩ := (hgad_spec w hw).2.2.1 ec.1 he
        have hne1 : u ≠ ec.1.1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
          rcases hm1 with h | h | h | h | h | h <;> rw [h] <;> assumption
        have hne2 : u ≠ ec.1.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with h | h | h | h | h | h <;> rw [h] <;> assumption
        simp [hne1, hne2]
      by_cases hu_lo : u < n
      · rw [hcopy1_shift u, if_neg (by omega)]
        rw [list_sum_single_nonzero (List.range n) _ u (List.mem_range.mpr hu_lo) List.nodup_range
          (fun w hw hne => hgad_zero w (List.mem_range.mp hw) hne.symm (by omega) (by omega) (by omega) (by omega) (by omega))]
        have h := (hgad_spec u hu_lo).2.2.2.1 c hc
        dsimp only [cCnt] at h
        omega
      · by_cases hu_mid : u < 2 * n
        · rw [hcopy0_zero u (by omega), hcopy1_shift u, if_pos ⟨by omega, hu_mid⟩]
          set v := u - n
          have hv : v < n := by omega
          have huv : u = n + v := by omega
          rw [list_sum_single_nonzero (List.range n) _ v (List.mem_range.mpr hv) List.nodup_range
            (fun w hw hne => by
              have hw' : w < n := List.mem_range.mp hw
              exact hgad_zero w hw' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
          have h := (hgad_spec v hv).2.2.2.2.1 c hc
          rw [huv]
          omega
        · rw [hcopy0_zero u (by omega), hcopy1_shift u, if_neg (by omega)]
          set v := (u - 2 * n) / 4
          set j := (u - 2 * n) % 4
          have hv : v < n := by omega
          have hj : j < 4 := by omega
          have huv : u = 2 * n + 4 * v + j := by omega
          rw [list_sum_single_nonzero (List.range n) _ v (List.mem_range.mpr hv) List.nodup_range
            (fun w hw hne => by
              have hw' : w < n := List.mem_range.mp hw
              exact hgad_zero w hw' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
          have hs := hgad_spec v hv
          interval_cases j
          · rw [show u = 2 * n + 4 * v by omega]; have h := hs.2.2.2.2.2.1 c hc; omega
          · rw [show u = 2 * n + 4 * v + 1 by omega]; have h := hs.2.2.2.2.2.2.1 c hc; omega
          · rw [show u = 2 * n + 4 * v + 2 by omega]; have h := hs.2.2.2.2.2.2.2.1 c hc; omega
          · rw [show u = 2 * n + 4 * v + 3 by omega]; have h := hs.2.2.2.2.2.2.2.2 c hc; omega
  · rintro ⟨_, hvalid_e, _, _, _⟩ col' ⟨hcol'_len, hcol'_lt, hcol'_cnt⟩
    have hm_le : p.2.length ≤ reg.2.length := by
      simp only [reg, List.length_append]
      omega
    refine ⟨hvalid_e, ?_, ?_, ?_⟩
    · rw [List.length_take, hcol'_len]; exact Nat.min_eq_left hm_le
    · intro i hi
      have hget : (col'.take p.2.length)[i]? = col'[i]? := by
        rw [List.getElem?_take, if_pos hi]
      rw [hget]
      exact hcol'_lt i (lt_of_lt_of_le hi hm_le)
    · intro v hv c hc
      have hv6 : v < reg.1.length := by simp only [reg, List.length_replicate]; omega
      have h1 := hcol'_cnt v hv6 c hc
      have hsub : ((List.range p.2.length).filter fun i =>
          decide ((col'.take p.2.length)[i]?.getD 3 = c) &&
            match p.2[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤
        ((List.range reg.2.length).filter fun i =>
          decide (col'[i]?.getD 3 = c) &&
            match reg.2[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length := by
        have hrange_split : List.range reg.2.length =
            List.range p.2.length ++ (List.range (reg.2.length - p.2.length)).map (p.2.length + ·) := by
          conv_lhs => rw [show reg.2.length = p.2.length + (reg.2.length - p.2.length) by omega, List.range_add]
        rw [hrange_split, List.filter_append, List.length_append]
        have heq_pref :
            ((List.range p.2.length).filter fun i =>
              decide ((col'.take p.2.length)[i]?.getD 3 = c) &&
                match p.2[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)) =
            ((List.range p.2.length).filter fun i =>
              decide (col'[i]?.getD 3 = c) &&
                match reg.2[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)) := by
          apply List.filter_congr
          intro i hi
          rw [List.mem_range] at hi
          have htake : (col'.take p.2.length)[i]? = col'[i]? := by
            rw [List.getElem?_take, if_pos hi]
          have hedge : reg.2[i]? = p.2[i]? := by
            dsimp only [reg]
            rw [List.append_assoc, List.getElem?_append_left hi]
          rw [htake, hedge]
        rw [heq_pref]
        omega
      omega

/-- Worst-case hardness of Search Subcubic (`Δ ≤ 3`) 3-Edge-Coloring: no polynomial-time algorithm
finds a proper 3-edge-coloring for every 3-edge-colorable simple subcubic graph
`(verts, edges) : List Bool × List (ℕ × ℕ)`. -/
def H1 : Prop :=
  let validSub3EC := fun (n : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ) =>
    (∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
    col.length = edges.length ∧
    (∀ i < edges.length, col[i]?.getD 3 < 3) ∧
    ∀ v < n, ∀ c < 3,
      ((List.range edges.length).filter fun i =>
        decide (col[i]?.getD 3 = c) &&
          match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤ 1
  ¬ ∃ F : List Bool × List (ℕ × ℕ) → List ℕ, IsPolyTime F ∧
    ∀ p : List Bool × List (ℕ × ℕ),
      (∃ col : List ℕ, validSub3EC p.1.length p.2 col) → validSub3EC p.1.length p.2 (F p)

/-- Polynomial-time computability of the 2-Copy + `K_{3,3}` / `K_4` 3-regularization compiler
mapping `(verts, edges)` on `n` vertices to a `6 * n`-vertex cubic graph with `edges` verbatim at
the prefix. -/
def H2 : Prop :=
  IsPolyTime (fun p : List Bool × List (ℕ × ℕ) =>
    let n := p.1.length
    let sh := fun u : ℕ => if u < n then u + n else 6 * n
    let deg := fun v : ℕ =>
      (p.2.filter fun e => decide (v = e.1) || decide (v = e.2)).length
    let gad := fun v : ℕ =>
      let g0 := 2 * n + 4 * v
      let k4 := [(g0, g0 + 1), (g0 + 2, g0 + 3), (g0, g0 + 2),
                 (g0 + 1, g0 + 3), (g0, g0 + 3), (g0 + 1, g0 + 2)]
      let k33m := [(v, g0), (v, g0 + 1), (n + v, g0 + 2), (n + v, g0 + 3),
                   (g0, g0 + 2), (g0 + 1, g0 + 3), (g0, g0 + 3), (g0 + 1, g0 + 2)]
      let d := deg v
      if d = 0 then (v, n + v) :: k33m
      else if d = 1 then k33m
      else if d = 2 then (v, n + v) :: k4
      else k4
    (List.replicate (6 * n) false,
     p.2 ++ p.2.map (fun e => (sh e.1, sh e.2)) ++ (List.range n).flatMap gad))

/-- Polynomial-time closure of composing any cubic 3-edge-coloring solver with a compiler and
prefix truncation `.take p.2.length`. -/
def H3 : Prop :=
  ∀ (F : List Bool × List (ℕ × ℕ) → List ℕ)
    (reg : List Bool × List (ℕ × ℕ) → List Bool × List (ℕ × ℕ)),
    IsPolyTime F → IsPolyTime reg →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) => (F (reg p)).take p.2.length)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨F, hF, hF_spec⟩
  let reg : List Bool × List (ℕ × ℕ) → List Bool × List (ℕ × ℕ) := fun p =>
    let n := p.1.length
    let sh := fun u : ℕ => if u < n then u + n else 6 * n
    let deg := fun v : ℕ =>
      (p.2.filter fun e => decide (v = e.1) || decide (v = e.2)).length
    let gad := fun v : ℕ =>
      let g0 := 2 * n + 4 * v
      let k4 := [(g0, g0 + 1), (g0 + 2, g0 + 3), (g0, g0 + 2),
                 (g0 + 1, g0 + 3), (g0, g0 + 3), (g0 + 1, g0 + 2)]
      let k33m := [(v, g0), (v, g0 + 1), (n + v, g0 + 2), (n + v, g0 + 3),
                   (g0, g0 + 2), (g0 + 1, g0 + 3), (g0, g0 + 3), (g0 + 1, g0 + 2)]
      let d := deg v
      if d = 0 then (v, n + v) :: k33m
      else if d = 1 then k33m
      else if d = 2 then (v, n + v) :: k4
      else k4
    (List.replicate (6 * n) false,
     p.2 ++ p.2.map (fun e => (sh e.1, sh e.2)) ++ (List.range n).flatMap gad)
  apply h1
  refine ⟨fun p => (F (reg p)).take p.2.length, h3 F reg hF h2, fun p hp => ?_⟩
  obtain ⟨hcomp, hsound⟩ := reg3_spec p
  exact hsound hp (F (reg p)) (hF_spec (reg p) (hcomp hp))

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
