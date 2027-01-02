import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Holyer (SIAM J. Comput. 1981) / Tait Cubic 3-Edge-Coloring to X3C Reduction

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1` (Search Exact Cover
by 3-Sets not in `P`) to Search Cubic 3-Edge-Coloring not in `P` (`H1`), together with
polynomial-time computability of the Tait edge-color compiler (`H2`) and 3-bit block color
decoding closure (`H3`).

## Construction
Given `(verts, edges) : List Bool × List (ℕ × ℕ)` with `n = verts.length` and `m = edges.length`:
- Universe of size `m + 3 * n`: elements `0 .. m - 1` represent edges `i`; elements `m + 3 * v + c`
  (`v < n`, `c ∈ {0, 1, 2}`) represent vertex-color incidence slots `(v, c)`.
- For each edge `i < m` (`e = edges[i]`) and color `c ∈ {0, 1, 2}`, emit the triple
  `(i, slot e.1 c, slot e.2 c)` where `slot u c = if u < n then m + 3 * u + c else m + 3 * n`.
- Exact cover of `0 .. m - 1` forces each edge to choose exact-1 color `c ∈ {0, 1, 2}`; exact cover
  of `m + 3 * v + c` forces each vertex `v < n` to see exact-1 incident edge of each color `c`.
- Both completeness and soundness are proved inline in `holyer_to_x3c_spec`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

private lemma flatMap_triple_length {α : Type*} (m : ℕ) (f : ℕ → α × α × α) :
    ((List.range m).flatMap fun i => let t := f i; [t.1, t.2.1, t.2.2]).length = 3 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; omega

private lemma flatMap_triple_getElem? {α : Type*} (m : ℕ) (f : ℕ → α × α × α) (k : ℕ) (hk : k < 3 * m) :
    ((List.range m).flatMap fun i => let t := f i; [t.1, t.2.1, t.2.2])[k]? =
      some (if k % 3 = 0 then (f (k / 3)).1 else if k % 3 = 1 then (f (k / 3)).2.1 else (f (k / 3)).2.2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append]
    have hpre_len : ((List.range m).flatMap fun i => let t := f i; [t.1, t.2.1, t.2.2]).length = 3 * m :=
      flatMap_triple_length m f
    by_cases hlt : k < 3 * m
    · rw [List.getElem?_append_left (by omega)]
      exact ih hlt
    · rw [List.getElem?_append_right (by omega), hpre_len]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hdiv : k / 3 = m := by omega
      have hmod : k - 3 * m = k % 3 := by omega
      rw [hdiv, hmod]
      have hlt3 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      interval_cases (k % 3) <;> rfl

private lemma filter_range_3m_mod (m c : ℕ) (hc : c < 3) (P : ℕ → Bool)
    (hP : ∀ k < 3 * m, P k = true → k % 3 = c) :
    ((List.range (3 * m)).filter P).length =
      ((List.range m).filter fun i => P (3 * i + c)).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h3 : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [h3, List.range_succ, List.range_succ, List.range_succ,
      List.filter_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append, List.length_append,
      ih (fun k hk => hP k (by omega)),
      List.range_succ, List.filter_append, List.length_append]
    have hneq : ∀ r : ℕ, r < 3 → r ≠ c → P (3 * m + r) = false := by
      intro r hr hne
      cases h : P (3 * m + r) with
      | false => rfl
      | true =>
        have hm := hP (3 * m + r) (by omega) h
        have hmr : (3 * m + r) % 3 = r := by omega
        omega
    interval_cases c
    · have h1 := hneq 1 (by norm_num) (by norm_num)
      have h2 := hneq 2 (by norm_num) (by norm_num)
      simp [List.filter_cons, List.filter_nil, h1, h2]
      cases P (3 * m) <;> simp
    · have h0 := hneq 0 (by norm_num) (by norm_num)
      have h2 := hneq 2 (by norm_num) (by norm_num)
      simp only [add_zero] at h0
      simp [List.filter_cons, List.filter_nil, h0, h2]
      cases P (3 * m + 1) <;> simp
    · have h0 := hneq 0 (by norm_num) (by norm_num)
      have h1 := hneq 1 (by norm_num) (by norm_num)
      simp only [add_zero] at h0
      simp [List.filter_cons, List.filter_nil, h0, h1]
      cases P (3 * m + 2) <;> simp

private lemma filter_range_3m_block (m x : ℕ) (hx : x < m) (P : ℕ → Bool)
    (hP : ∀ k < 3 * m, P k = true → k / 3 = x) :
    ((List.range (3 * m)).filter P).length =
      (if P (3 * x) then 1 else 0) + (if P (3 * x + 1) then 1 else 0) + (if P (3 * x + 2) then 1 else 0) := by
  have haux : ∀ t ≤ m,
      ((List.range (3 * t)).filter P).length =
        if x < t then
          (if P (3 * x) then 1 else 0) + (if P (3 * x + 1) then 1 else 0) + (if P (3 * x + 2) then 1 else 0)
        else 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h3 : 3 * (t + 1) = 3 * t + 1 + 1 + 1 := by omega
      rw [h3, List.range_succ, List.range_succ, List.range_succ,
        List.filter_append, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.length_append, ih (by omega)]
      by_cases hxt : x < t
      · have h0 : P (3 * t) = false := by
          cases h : P (3 * t) with
          | false => rfl
          | true => have := hP (3 * t) (by omega) h; omega
        have h1 : P (3 * t + 1) = false := by
          cases h : P (3 * t + 1) with
          | false => rfl
          | true => have := hP (3 * t + 1) (by omega) h; omega
        have h2 : P (3 * t + 1 + 1) = false := by
          cases h : P (3 * t + 1 + 1) with
          | false => rfl
          | true => have := hP (3 * t + 1 + 1) (by omega) h; omega
        simp [hxt, show x < t + 1 by omega, h0, h1, h2]
      · by_cases heq : x = t
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, zero_add,
            List.filter_cons, List.filter_nil]
          cases P (3 * x) <;> cases P (3 * x + 1) <;> cases P (3 * x + 2) <;> simp
        · have h0 : P (3 * t) = false := by
            cases h : P (3 * t) with
            | false => rfl
            | true => have := hP (3 * t) (by omega) h; omega
          have h1 : P (3 * t + 1) = false := by
            cases h : P (3 * t + 1) with
            | false => rfl
            | true => have := hP (3 * t + 1) (by omega) h; omega
          have h2 : P (3 * t + 1 + 1) = false := by
            cases h : P (3 * t + 1 + 1) with
            | false => rfl
            | true => have := hP (3 * t + 1 + 1) (by omega) h; omega
          simp [hxt, show ¬ (x < t + 1) by omega, h0, h1, h2]
  simpa [hx] using haux m le_rfl

private lemma holyer_to_x3c_spec (p : List Bool × List (ℕ × ℕ)) :
    let n := p.1.length
    let edges := p.2
    let m := edges.length
    let slot := fun (u c : ℕ) => if u < n then m + 3 * u + c else m + 3 * n
    let encSets : List (ℕ × ℕ × ℕ) :=
      (List.range m).flatMap fun i =>
        let e := edges[i]?.getD (0, 0)
        [(i, slot e.1 0, slot e.2 0),
         (i, slot e.1 1, slot e.2 1),
         (i, slot e.1 2, slot e.2 2)]
    let inSet := fun (e : ℕ × ℕ × ℕ) (x : ℕ) =>
      decide (x = e.1) || decide (x = e.2.1) || decide (x = e.2.2)
    let valid3EC := fun (col : List ℕ) =>
      col.length = m ∧
      (∀ i < m, col[i]?.getD 3 < 3) ∧
      ∀ v < n, ∀ c < 3,
        ((List.range m).filter fun i =>
          decide (col[i]?.getD 3 = c) &&
            match edges[i]? with
            | none => false
            | some e => decide (v = e.1) || decide (v = e.2)).length = 1
    let validX3C := fun (a : List Bool) =>
      a.length = encSets.length ∧
      ∀ x < (List.replicate (m + 3 * n) false).length,
        ((List.range encSets.length).filter fun k =>
          a[k]?.getD false && match encSets[k]? with | none => false | some e => inSet e x).length = 1
    ((∃ col, valid3EC col) → ∃ a, validX3C a) ∧
    (∀ b, validX3C b →
      valid3EC ((List.range m).map fun i =>
        if b[3 * i]?.getD false then 0 else if b[3 * i + 1]?.getD false then 1 else 2)) := by
  intro n edges m slot encSets inSet valid3EC validX3C
  let fSet : ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := fun i =>
    let e := edges[i]?.getD (0, 0)
    ((i, slot e.1 0, slot e.2 0), (i, slot e.1 1, slot e.2 1), (i, slot e.1 2, slot e.2 2))
  have henc_len : encSets.length = 3 * m := flatMap_triple_length m fSet
  have henc_get : ∀ k < 3 * m,
      encSets[k]? = some (k / 3, slot (edges[k / 3]?.getD (0, 0)).1 (k % 3),
        slot (edges[k / 3]?.getD (0, 0)).2 (k % 3)) := by
    intro k hk
    have h := flatMap_triple_getElem? m fSet k hk
    have hmod : k % 3 < 3 := Nat.mod_lt k (by norm_num)
    rw [show encSets = (List.range m).flatMap (fun i => let t := fSet i; [t.1, t.2.1, t.2.2]) from rfl, h]
    dsimp only [fSet]
    interval_cases (k % 3) <;> rfl
  have hslot_eq : ∀ (u c v c' : ℕ), v < n → c < 3 → c' < 3 →
      ((m + 3 * v + c' = slot u c) ↔ (v = u ∧ c' = c)) := by
    intro u c v c' hv hc hc'
    dsimp only [slot]
    split_ifs with hu
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
  have hin_edge : ∀ (k x : ℕ), k < 3 * m → x < m →
      (match encSets[k]? with | none => false | some e => inSet e x) = decide (x = k / 3) := by
    intro k x hk hx
    rw [henc_get k hk]
    dsimp only [inSet, slot]
    have h1 : x ≠ (if (edges[k / 3]?.getD (0, 0)).1 < n then m + 3 * (edges[k / 3]?.getD (0, 0)).1 + k % 3 else m + 3 * n) := by
      split_ifs <;> omega
    have h2 : x ≠ (if (edges[k / 3]?.getD (0, 0)).2 < n then m + 3 * (edges[k / 3]?.getD (0, 0)).2 + k % 3 else m + 3 * n) := by
      split_ifs <;> omega
    simp [h1, h2]
  have hin_vc : ∀ (k v c : ℕ), k < 3 * m → v < n → c < 3 →
      (match encSets[k]? with | none => false | some e => inSet e (m + 3 * v + c)) =
        (decide (k % 3 = c) &&
          match edges[k / 3]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)) := by
    intro k v c hk hv hc
    rw [henc_get k hk]
    have hdiv : k / 3 < m := by omega
    have hm3 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
    have hne0 : m + 3 * v + c ≠ k / 3 := by omega
    dsimp only [inSet]
    rw [List.getElem?_eq_getElem hdiv, Option.getD_some]
    simp only [hne0, decide_false, Bool.false_or]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      hslot_eq _ _ v c hv hm3 hc]
    tauto
  constructor
  · -- Completeness
    rintro ⟨col, hcol_len, hcol_lt, hcol_cov⟩
    let fBit : ℕ → Bool × Bool × Bool := fun i =>
      (decide (col[i]?.getD 3 = 0), decide (col[i]?.getD 3 = 1), decide (col[i]?.getD 3 = 2))
    let a : List Bool := (List.range m).flatMap fun i => let t := fBit i; [t.1, t.2.1, t.2.2]
    have ha_len : a.length = 3 * m := flatMap_triple_length m fBit
    have ha_get : ∀ k < 3 * m, a[k]?.getD false = decide (col[k / 3]?.getD 3 = k % 3) := by
      intro k hk
      rw [flatMap_triple_getElem? m fBit k hk]
      dsimp only [fBit, Option.getD_some]
      have hm3 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      interval_cases (k % 3) <;> rfl
    refine ⟨a, by rw [ha_len, henc_len], ?_⟩
    intro x hx
    rw [List.length_replicate] at hx
    rw [henc_len]
    by_cases hxm : x < m
    · rw [filter_range_3m_block m x hxm _ (fun k hk h => by
        simp only [Bool.and_eq_true, hin_edge k x hk hxm, decide_eq_true_eq] at h
        omega)]
      have h0 : (a[3 * x]?.getD false && match encSets[3 * x]? with | none => false | some e => inSet e x) =
          decide (col[x]?.getD 3 = 0) := by
        rw [ha_get (3 * x) (by omega), hin_edge (3 * x) x (by omega) hxm]
        simp [show (3 * x) / 3 = x by omega, show (3 * x) % 3 = 0 by omega]
      have h1 : (a[3 * x + 1]?.getD false && match encSets[3 * x + 1]? with | none => false | some e => inSet e x) =
          decide (col[x]?.getD 3 = 1) := by
        rw [ha_get (3 * x + 1) (by omega), hin_edge (3 * x + 1) x (by omega) hxm]
        simp [show (3 * x + 1) / 3 = x by omega, show (3 * x + 1) % 3 = 1 by omega]
      have h2 : (a[3 * x + 2]?.getD false && match encSets[3 * x + 2]? with | none => false | some e => inSet e x) =
          decide (col[x]?.getD 3 = 2) := by
        rw [ha_get (3 * x + 2) (by omega), hin_edge (3 * x + 2) x (by omega) hxm]
        simp [show (3 * x + 2) / 3 = x by omega, show (3 * x + 2) % 3 = 2 by omega]
      rw [h0, h1, h2]
      have hcx := hcol_lt x hxm
      interval_cases (col[x]?.getD 3) <;> rfl
    · let v := (x - m) / 3
      let c := (x - m) % 3
      have hv : v < n := by dsimp only [v]; omega
      have hc : c < 3 := Nat.mod_lt _ (by norm_num)
      have hx_eq : x = m + 3 * v + c := by dsimp only [v, c]; omega
      rw [hx_eq]
      rw [filter_range_3m_mod m c hc _ (fun k hk h => by
        rw [hin_vc k v c hk hv hc] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2.1)]
      have hcongr :
          ((List.range m).filter fun i =>
            a[3 * i + c]?.getD false &&
              match encSets[3 * i + c]? with | none => false | some e => inSet e (m + 3 * v + c)) =
          ((List.range m).filter fun i =>
            decide (col[i]?.getD 3 = c) &&
              match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)) := by
        apply List.filter_congr
        intro i hi
        have him : i < m := List.mem_range.mp hi
        rw [ha_get (3 * i + c) (by omega), hin_vc (3 * i + c) v c (by omega) hv hc]
        simp [show (3 * i + c) / 3 = i by omega, show (3 * i + c) % 3 = c by omega]
      rw [hcongr]
      exact hcol_cov v hv c hc
  · -- Soundness
    intro b ⟨hblen, hbcov⟩
    rw [List.length_replicate, henc_len] at hbcov
    let col : List ℕ := (List.range m).map fun i =>
      if b[3 * i]?.getD false then 0 else if b[3 * i + 1]?.getD false then 1 else 2
    have huniq : ∀ i < m,
        (if b[3 * i]?.getD false then 1 else 0) +
        (if b[3 * i + 1]?.getD false then 1 else 0) +
        (if b[3 * i + 2]?.getD false then 1 else 0) = 1 := by
      intro i him
      have h := hbcov i (by omega)
      rw [filter_range_3m_block m i him _ (fun k hk h' => by
        simp only [Bool.and_eq_true, hin_edge k i hk him, decide_eq_true_eq] at h'
        omega)] at h
      have h0 : (match encSets[3 * i]? with | none => false | some e => inSet e i) = true := by
        rw [hin_edge (3 * i) i (by omega) him]; simp [show (3 * i) / 3 = i by omega]
      have h1 : (match encSets[3 * i + 1]? with | none => false | some e => inSet e i) = true := by
        rw [hin_edge (3 * i + 1) i (by omega) him]; simp [show (3 * i + 1) / 3 = i by omega]
      have h2 : (match encSets[3 * i + 2]? with | none => false | some e => inSet e i) = true := by
        rw [hin_edge (3 * i + 2) i (by omega) him]; simp [show (3 * i + 2) / 3 = i by omega]
      simpa [h0, h1, h2] using h
    have hcol_char : ∀ i < m, ∀ c < 3, decide (col[i]?.getD 3 = c) = b[3 * i + c]?.getD false := by
      intro i him c hc
      have hu := huniq i him
      simp only [col, List.getElem?_map, List.getElem?_range him, Option.map_some, Option.getD_some]
      interval_cases c <;>
        cases h0 : b[3 * i]?.getD false <;> cases h1 : b[3 * i + 1]?.getD false <;>
        cases h2 : b[3 * i + 2]?.getD false <;> (rw [h0, h1, h2] at hu; simp at hu ⊢)
    refine ⟨by simp, ?_, ?_⟩
    · intro i him
      simp only [List.getElem?_map, List.getElem?_range him, Option.map_some, Option.getD_some]
      split_ifs <;> omega
    · intro v hv c hc
      have h := hbcov (m + 3 * v + c) (by omega)
      rw [filter_range_3m_mod m c hc _ (fun k hk h' => by
        rw [hin_vc k v c hk hv hc] at h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        exact h'.2.1)] at h
      have hcongr :
          ((List.range m).filter fun i =>
            decide (col[i]?.getD 3 = c) &&
              match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)) =
          ((List.range m).filter fun i =>
            b[3 * i + c]?.getD false &&
              match encSets[3 * i + c]? with | none => false | some e => inSet e (m + 3 * v + c)) := by
        apply List.filter_congr
        intro i hi
        have him : i < m := List.mem_range.mp hi
        rw [hcol_char i him c hc, hin_vc (3 * i + c) v c (by omega) hv hc]
        simp [show (3 * i + c) / 3 = i by omega, show (3 * i + c) % 3 = c by omega]
      rw [hcongr]
      exact h

/-- Search Cubic 3-Edge-Coloring (Holyer 1981 / Tait) is not in `P`: no polynomial-time algorithm
finds a 3-edge-coloring giving every vertex `v < p.1.length` exact-1 incident edge of each color
`c ∈ {0, 1, 2}` on every colorable graph `(verts, edges) : List Bool × List (ℕ × ℕ)`. -/
def H1 : Prop :=
  let valid3EC := fun (n : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ) =>
    col.length = edges.length ∧
    (∀ i < edges.length, col[i]?.getD 3 < 3) ∧
    ∀ v < n, ∀ c < 3,
      ((List.range edges.length).filter fun i =>
        decide (col[i]?.getD 3 = c) &&
          match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length = 1
  ¬ ∃ F : List Bool × List (ℕ × ℕ) → List ℕ, IsPolyTime F ∧
    ∀ p : List Bool × List (ℕ × ℕ),
      (∃ col : List ℕ, valid3EC p.1.length p.2 col) → valid3EC p.1.length p.2 (F p)

/-- Polynomial-time computability of the Holyer/Tait Cubic 3-Edge-Coloring to X3C compiler
mapping `(verts, edges)` to `m + 3 * n` elements and `3 * m` edge-color triples. -/
def H2 : Prop :=
  IsPolyTime (fun p : List Bool × List (ℕ × ℕ) =>
    let n := p.1.length
    let m := p.2.length
    let slot := fun (u c : ℕ) => if u < n then m + 3 * u + c else m + 3 * n
    (List.replicate (m + 3 * n) false,
     (List.range m).flatMap fun i =>
       let e := p.2[i]?.getD (0, 0)
       [(i, slot e.1 0, slot e.2 0),
        (i, slot e.1 1, slot e.2 1),
        (i, slot e.1 2, slot e.2 2)]))

/-- Polynomial-time closure of composing any poly-time Search X3C solver with a poly-time compiler
and decoding each edge's color `0, 1, 2` from the 3-bit block `(b[3*i], b[3*i+1], b[3*i+2])`. -/
def H3 : Prop :=
  ∀ (C : List Bool × List (ℕ × ℕ × ℕ) → List Bool)
    (enc : List Bool × List (ℕ × ℕ) → List Bool × List (ℕ × ℕ × ℕ)),
    IsPolyTime C → IsPolyTime enc →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) =>
      let b := C (enc p)
      (List.range p.2.length).map fun i =>
        if b[3 * i]?.getD false then 0 else if b[3 * i + 1]?.getD false then 1 else 2)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨C, hC, hC_spec⟩
  let enc : List Bool × List (ℕ × ℕ) → List Bool × List (ℕ × ℕ × ℕ) := fun p =>
    let n := p.1.length
    let m := p.2.length
    let slot := fun (u c : ℕ) => if u < n then m + 3 * u + c else m + 3 * n
    (List.replicate (m + 3 * n) false,
     (List.range m).flatMap fun i =>
       let e := p.2[i]?.getD (0, 0)
       [(i, slot e.1 0, slot e.2 0),
        (i, slot e.1 1, slot e.2 1),
        (i, slot e.1 2, slot e.2 2)])
  apply h1
  refine ⟨fun p =>
    let b := C (enc p)
    (List.range p.2.length).map fun i =>
      if b[3 * i]?.getD false then 0 else if b[3 * i + 1]?.getD false then 1 else 2,
    h3 C enc hC h2, fun p hp => ?_⟩
  obtain ⟨hcomp, hsound⟩ := holyer_to_x3c_spec p
  exact hsound (C (enc p)) (hC_spec (enc p) (hcomp hp))

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

