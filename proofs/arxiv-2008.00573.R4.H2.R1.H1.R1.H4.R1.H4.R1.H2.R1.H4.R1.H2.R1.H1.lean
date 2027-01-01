import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
-- Agent: Antigravity
-- Model: Gemini
-- Proof of arxiv-2008.00573.R4.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H1 (all 12 finite planar disk witnesses).

import Mathlib

namespace A2008H2R1H1

open Finset

private abbrev wt_def {V : Type} [DecidableEq V] (a : Bool → V) (i : V) : ℕ :=
  (if a false = i then 1 else 0) + (if a true = i then 1 else 0)

private abbrev W_def {V F : Type} [DecidableEq V] [DecidableEq F]
    (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) : Prop :=
  (∀ i j, Even (L.map fun r => wt_def r.1 i * wt_def r.2 j).sum) ∧
  (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
  (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
    ∀ i j k, C i j → C i k → z i j = z i k) ∧
  (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
    ∀ j i k, C i j → C k j → z i j = z k j) ∧
  (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
    ∀ i j k l, C i j → C k l → z i j = z k l)

private abbrev T_def (a b x y : ℕ) (A B : Multiset ℕ) : Prop :=
  ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
    (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
  let d := fun u => (L.map fun r => wt_def r.1 u).sum
  let t := fun v => (L.map fun r => wt_def r.2 v).sum
  d none = a ∧ t none = b ∧
  univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
  univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
  (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
  (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
  C none none ∧ C i j ∧ W_def L C

-- Pure Bool BFS reachability for proving connectedness in `decide`!
private def stepSet {α : Type} [DecidableEq α] (edges : List (α × α)) (vis : List α) : List α :=
  edges.foldl (fun acc e =>
    let acc1 := if e.1 ∈ acc && !(e.2 ∈ acc) then e.2 :: acc else acc
    if e.2 ∈ acc1 && !(e.1 ∈ acc1) then e.1 :: acc1 else acc1) vis

private def reachList {α : Type} [DecidableEq α] (edges : List (α × α)) : ℕ → List α → List α
  | 0, vis => vis
  | k + 1, vis =>
    let vis' := stepSet edges vis
    if vis'.length == vis.length then vis else reachList edges k vis'

private lemma stepSet_const {α : Type} [DecidableEq α] (edges : List (α × α))
    (z : α → Bool) (hz : ∀ e ∈ edges, z e.1 = z e.2) (val : Bool) :
    ∀ vis : List α, (∀ x ∈ vis, z x = val) → ∀ x ∈ stepSet edges vis, z x = val := by
  intro vis hvis
  unfold stepSet
  have hfold : ∀ (es : List (α × α)) (acc : List α),
      (∀ e ∈ es, z e.1 = z e.2) →
      (∀ x ∈ acc, z x = val) →
      ∀ x ∈ es.foldl (fun acc e =>
        let acc1 := if e.1 ∈ acc && !(e.2 ∈ acc) then e.2 :: acc else acc
        if e.2 ∈ acc1 && !(e.1 ∈ acc1) then e.1 :: acc1 else acc1) acc, z x = val := by
    intro es
    induction es with
    | nil => intro acc _ hacc; exact hacc
    | cons e es ih =>
      intro acc hes hacc
      have he : z e.1 = z e.2 := hes e (by simp)
      set acc1 := if e.1 ∈ acc && !(e.2 ∈ acc) then e.2 :: acc else acc
      have h1 : ∀ x ∈ acc1, z x = val := by
        dsimp only [acc1]
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [← he]; exact hacc e.1 hc.1
          · exact hacc x hx'
        · exact hacc
      have h2 : ∀ x ∈ (if e.2 ∈ acc1 && !(e.1 ∈ acc1) then e.1 :: acc1 else acc1), z x = val := by
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [he]; exact h1 e.2 hc.1
          · exact h1 x hx'
        · exact h1
      exact ih _ (fun e' he' => hes e' (by simp [he'])) h2
  exact hfold edges vis hz hvis

private lemma reachList_const {α : Type} [DecidableEq α] (edges : List (α × α))
    (z : α → Bool) (hz : ∀ e ∈ edges, z e.1 = z e.2) (val : Bool) :
    ∀ k vis, (∀ x ∈ vis, z x = val) → ∀ x ∈ reachList edges k vis, z x = val := by
  intro k
  induction k with
  | zero => intro vis h; exact h
  | succ k ih =>
    intro vis h
    unfold reachList; dsimp only
    split_ifs
    · exact h
    · exact ih _ (stepSet_const edges z hz val vis h)

private lemma stepSet_mem_keep {α : Type} [DecidableEq α] (edges : List (α × α)) (x : α) :
    ∀ vis : List α, x ∈ vis → x ∈ stepSet edges vis := by
  intro vis hx
  unfold stepSet
  have hfold : ∀ (es : List (α × α)) (acc : List α), x ∈ acc → x ∈ es.foldl (fun acc e =>
      let acc1 := if e.1 ∈ acc && !(e.2 ∈ acc) then e.2 :: acc else acc
      if e.2 ∈ acc1 && !(e.1 ∈ acc1) then e.1 :: acc1 else acc1) acc := by
    intro es
    induction es with
    | nil => intro acc h; exact h
    | cons e es ih =>
      intro acc h
      apply ih
      set acc1 := if e.1 ∈ acc && !(e.2 ∈ acc) then e.2 :: acc else acc
      have h1 : x ∈ acc1 := by
        dsimp only [acc1]; split_ifs <;> simp [h]
      change x ∈ (if e.2 ∈ acc1 && !(e.1 ∈ acc1) then e.1 :: acc1 else acc1)
      split_ifs <;> simp [h1]
  exact hfold edges vis hx

private lemma reachList_mem_keep {α : Type} [DecidableEq α] (edges : List (α × α)) (x : α) :
    ∀ k vis, x ∈ vis → x ∈ reachList edges k vis := by
  intro k
  induction k with
  | zero => intro vis h; exact h
  | succ k ih =>
    intro vis h
    unfold reachList; dsimp only
    split_ifs
    · exact h
    · exact ih _ (stepSet_mem_keep edges x vis h)

private lemma conn_of_reach {α : Type} [DecidableEq α] (edges : List (α × α))
    (root : α) (nodes : List α) (k : ℕ)
    (hreach : ∀ x ∈ nodes, x ∈ reachList edges k [root])
    (z : α → Bool) (hz : ∀ e ∈ edges, z e.1 = z e.2) :
    ∀ x ∈ nodes, ∀ y ∈ nodes, z x = z y := by
  have hconst := reachList_const edges z hz (z root) k [root] (by simp)
  intro x hx y hy
  rw [hconst x (hreach x hx), hconst y (hreach y hy)]

private def encOpt {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

private def decOpt (n : ℕ) (k : ℕ) : Option (Fin n) :=
  if h : 0 < k ∧ k - 1 < n then some ⟨k - 1, h.2⟩ else none

private lemma decOpt_encOpt {n : ℕ} (o : Option (Fin n)) : decOpt n (encOpt o) = o := by
  cases o with
  | none => simp [encOpt, decOpt]
  | some i => simp [encOpt, decOpt, i.isLt]

private lemma encOpt_decOpt {n k : ℕ} (hk : k ≤ n) : encOpt (decOpt n k) = k := by
  cases k with
  | zero => simp [decOpt, encOpt]
  | succ k' =>
    have hlt : k' < n := by omega
    simp [decOpt, encOpt, hlt]

private def rawWt (a0 a1 i : ℕ) : ℕ :=
  (if a0 = i then 1 else 0) + (if a1 = i then 1 else 0)

private def rawDegV (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (u : ℕ) : ℕ :=
  (raw.map fun r => rawWt r.1.1 r.1.2 u).sum

private def rawDegF (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℕ) : ℕ :=
  (raw.map fun r => rawWt r.2.1 r.2.2 f).sum

private def rawCorn (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (u f : ℕ) : ℕ :=
  (raw.map fun r => rawWt r.1.1 r.1.2 u * rawWt r.2.1 r.2.2 f).sum

private def vEdges (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (u : ℕ) : List (ℕ × ℕ) :=
  (raw.filter fun r => r.1.1 = u || r.1.2 = u).map fun r => r.2

private def fEdges (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℕ) : List (ℕ × ℕ) :=
  (raw.filter fun r => r.2.1 = f || r.2.2 = f).map fun r => r.1

private def gEdges (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  raw.flatMap fun r =>
    [((r.1.1, r.2.1), (r.1.1, r.2.2)),
     ((r.1.1, r.2.1), (r.1.2, r.2.1)),
     ((r.1.1, r.2.1), (r.1.2, r.2.2))]

private def checkEven (n m : ℕ) (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  (List.range (n + 1)).all fun u =>
    (List.range (m + 1)).all fun f => rawCorn raw u f % 2 == 0

private def checkMem (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (inc : List (ℕ × ℕ)) : Bool :=
  raw.all fun r =>
    decide ((r.1.1, r.2.1) ∈ inc) && decide ((r.1.1, r.2.2) ∈ inc) &&
    decide ((r.1.2, r.2.1) ∈ inc) && decide ((r.1.2, r.2.2) ∈ inc)

private def checkVConn (n m : ℕ) (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (inc : List (ℕ × ℕ)) : Bool :=
  (List.range (n + 1)).all fun u =>
    match (inc.filter fun p => p.1 = u).map Prod.snd with
    | [] => true
    | f0 :: rest =>
      let vis := reachList (vEdges raw u) (m + 1) [f0]
      rest.all fun f => decide (f ∈ vis)

private def checkFConn (n m : ℕ) (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (inc : List (ℕ × ℕ)) : Bool :=
  (List.range (m + 1)).all fun f =>
    match (inc.filter fun p => p.2 = f).map Prod.fst with
    | [] => true
    | u0 :: rest =>
      let vis := reachList (fEdges raw f) (n + 1) [u0]
      rest.all fun u => decide (u ∈ vis)

private def checkGConn (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (inc : List (ℕ × ℕ)) : Bool :=
  let vis := reachList (gEdges raw) (inc.length + 1) [(0, 0)]
  inc.all fun p => decide (p ∈ vis)

private lemma mkT (n m : ℕ) (raw : List ((ℕ × ℕ) × (ℕ × ℕ))) (inc : List (ℕ × ℕ))
    (a b x y : ℕ) (A B : List ℕ)
    (hbu : ∀ r ∈ raw, r.1.1 ≤ n ∧ r.1.2 ≤ n)
    (hbf : ∀ r ∈ raw, r.2.1 ≤ m ∧ r.2.2 ≤ m)
    (h0 : rawDegV raw 0 = a) (hb0 : rawDegF raw 0 = b)
    (hA : (List.range n).map (fun i => rawDegV raw (i + 1)) = x :: A)
    (hB : (List.range m).map (fun j => rawDegF raw (j + 1)) = y :: B)
    (hn : 0 < n) (hm : 0 < m)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hdi : rawDegV raw 1 = x) (hdj : rawDegF raw 1 = y)
    (hc00 : (0, 0) ∈ inc) (hc11 : (1, 1) ∈ inc)
    (heven : checkEven n m raw = true)
    (hmem : checkMem raw inc = true)
    (hvconn : checkVConn n m raw inc = true)
    (hfconn : checkFConn n m raw inc = true)
    (hgconn : checkGConn raw inc = true) :
    T_def a b x y A B := by
  let L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))) :=
    raw.map fun r =>
      (fun bl => decOpt n (if bl then r.1.2 else r.1.1),
       fun bl => decOpt m (if bl then r.2.2 else r.2.1))
  let C : Option (Fin n) → Option (Fin m) → Prop := fun u f => (encOpt u, encOpt f) ∈ inc
  have hwtV : ∀ (r : (ℕ × ℕ) × (ℕ × ℕ)), r ∈ raw → ∀ u : Option (Fin n),
      wt_def (fun bl => decOpt n (if bl then r.1.2 else r.1.1)) u = rawWt r.1.1 r.1.2 (encOpt u) := by
    intro r hr u
    have ⟨h1, h2⟩ := hbu r hr
    unfold wt_def rawWt
    have he1 : (decOpt n r.1.1 = u) ↔ (r.1.1 = encOpt u) := by
      constructor
      · intro h; rw [← h, encOpt_decOpt h1]
      · intro h; rw [h, decOpt_encOpt]
    have he2 : (decOpt n r.1.2 = u) ↔ (r.1.2 = encOpt u) := by
      constructor
      · intro h; rw [← h, encOpt_decOpt h2]
      · intro h; rw [h, decOpt_encOpt]
    simp [he1, he2]
  have hwtF : ∀ (r : (ℕ × ℕ) × (ℕ × ℕ)), r ∈ raw → ∀ f : Option (Fin m),
      wt_def (fun bl => decOpt m (if bl then r.2.2 else r.2.1)) f = rawWt r.2.1 r.2.2 (encOpt f) := by
    intro r hr f
    have ⟨h1, h2⟩ := hbf r hr
    unfold wt_def rawWt
    have he1 : (decOpt m r.2.1 = f) ↔ (r.2.1 = encOpt f) := by
      constructor
      · intro h; rw [← h, encOpt_decOpt h1]
      · intro h; rw [h, decOpt_encOpt]
    have he2 : (decOpt m r.2.2 = f) ↔ (r.2.2 = encOpt f) := by
      constructor
      · intro h; rw [← h, encOpt_decOpt h2]
      · intro h; rw [h, decOpt_encOpt]
    simp [he1, he2]
  have hd_eq : ∀ u : Option (Fin n),
      (L.map fun r => wt_def r.1 u).sum = rawDegV raw (encOpt u) := by
    intro u; dsimp only [L, rawDegV]; rw [List.map_map]; congr 1
    exact List.map_congr_left fun r hr => hwtV r hr u
  have ht_eq : ∀ f : Option (Fin m),
      (L.map fun r => wt_def r.2 f).sum = rawDegF raw (encOpt f) := by
    intro f; dsimp only [L, rawDegF]; rw [List.map_map]; congr 1
    exact List.map_congr_left fun r hr => hwtF r hr f
  have henc_lt_n : ∀ u : Option (Fin n), encOpt u ∈ List.range (n + 1) := by
    intro u; cases u with
    | none => simp [encOpt]
    | some i => simp [encOpt]
  have henc_lt_m : ∀ f : Option (Fin m), encOpt f ∈ List.range (m + 1) := by
    intro f; cases f with
    | none => simp [encOpt]
    | some j => simp [encOpt]
  have huniv_fin : ∀ k : ℕ, (Finset.univ : Finset (Fin k)).val.map Fin.val = (List.range k : Multiset ℕ) := by
    intro k
    have hnodup1 : ((Finset.univ : Finset (Fin k)).val.map Fin.val).Nodup :=
      (Finset.univ.nodup).map Fin.val_injective
    have hnodup2 : (List.range k : Multiset ℕ).Nodup := List.nodup_range
    refine (Multiset.Nodup.ext hnodup1 hnodup2).mpr ?_
    intro t; simp [Fin.exists_iff]
  refine ⟨n, m, L, C, some ⟨0, hn⟩, some ⟨0, hm⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [encOpt] using (hd_eq none).trans h0
  · simpa [encOpt] using (ht_eq none).trans hb0
  · rw [if_neg hx]
    have hfun : (fun u : Fin n => (L.map fun r => wt_def r.1 (some u)).sum) =
        (fun i : ℕ => rawDegV raw (i + 1)) ∘ Fin.val := by
      ext u; simpa [encOpt] using hd_eq (some u)
    change (Finset.univ : Finset (Fin n)).val.map (fun u : Fin n => (L.map fun r => wt_def r.1 (some u)).sum) =
      ↑(x :: A)
    rw [hfun, ← Multiset.map_map, huniv_fin n, Multiset.map_coe, hA]
  · rw [if_neg hy]
    have hfun : (fun f : Fin m => (L.map fun r => wt_def r.2 (some f)).sum) =
        (fun j : ℕ => rawDegF raw (j + 1)) ∘ Fin.val := by
      ext f; simpa [encOpt] using ht_eq (some f)
    change (Finset.univ : Finset (Fin m)).val.map (fun f : Fin m => (L.map fun r => wt_def r.2 (some f)).sum) =
      ↑(y :: B)
    rw [hfun, ← Multiset.map_map, huniv_fin m, Multiset.map_coe, hB]
  · simpa [encOpt, hx] using (hd_eq (some ⟨0, hn⟩)).trans hdi
  · simpa [encOpt, hy] using (ht_eq (some ⟨0, hm⟩)).trans hdj
  · simpa [C, encOpt] using hc00
  · simpa [C, encOpt] using hc11
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u f
      have hc : (L.map fun r => wt_def r.1 u * wt_def r.2 f).sum = rawCorn raw (encOpt u) (encOpt f) := by
        dsimp only [L, rawCorn]; rw [List.map_map]; congr 1
        exact List.map_congr_left fun r hr => by dsimp only [Function.comp_apply]; rw [hwtV r hr u, hwtF r hr f]
      rw [hc]
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp heven (encOpt u) (henc_lt_n u)) (encOpt f) (henc_lt_m f)
      have h2 : rawCorn raw (encOpt u) (encOpt f) % 2 = 0 := beq_iff_eq.mp h1
      exact Nat.even_iff.mpr h2
    · intro r hr bl c
      rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
      have ⟨h1, h2⟩ := hbu e he
      have ⟨h3, h4⟩ := hbf e he
      have hm_ := List.all_eq_true.mp hmem e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_
      dsimp only [C]
      cases bl <;> cases c <;> simp [encOpt_decOpt h1, encOpt_decOpt h2, encOpt_decOpt h3, encOpt_decOpt h4, hm_]
    · intro z hz u f1 f2 hf1 hf2
      have hcu := List.all_eq_true.mp hvconn (encOpt u) (henc_lt_n u)
      set fs := (inc.filter fun p => p.1 = encOpt u).map Prod.snd
      have hmem1 : encOpt f1 ∈ fs := List.mem_map.mpr ⟨(encOpt u, encOpt f1), List.mem_filter.mpr ⟨hf1, by simp⟩, rfl⟩
      have hmem2 : encOpt f2 ∈ fs := List.mem_map.mpr ⟨(encOpt u, encOpt f2), List.mem_filter.mpr ⟨hf2, by simp⟩, rfl⟩
      cases hfs : fs with
      | nil => rw [hfs] at hmem1; simp at hmem1
      | cons f0 rest =>
        rw [hfs] at hcu hmem1 hmem2
        have hreach : ∀ f ∈ f0 :: rest, f ∈ reachList (vEdges raw (encOpt u)) (m + 1) [f0] := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hfr
          · exact reachList_mem_keep _ f _ [f] (by simp)
          · exact of_decide_eq_true (List.all_eq_true.mp hcu f hfr)
        let z' : ℕ → Bool := fun k => z u (decOpt m k)
        have hz' : ∀ e ∈ vEdges raw (encOpt u), z' e.1 = z' e.2 := by
          intro e he
          rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
          rcases List.mem_filter.mp hr with ⟨hrr, hcond⟩
          have ⟨h1, h2⟩ := hbu r hrr
          have hrL : (fun bl => decOpt n (if bl then r.1.2 else r.1.1),
              fun bl => decOpt m (if bl then r.2.2 else r.2.1)) ∈ L :=
            List.mem_map.mpr ⟨r, hrr, rfl⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with hcond | hcond
          · have := hz _ hrL false
            simpa [z', hcond, decOpt_encOpt] using this
          · have := hz _ hrL true
            simpa [z', hcond, decOpt_encOpt] using this
        have heq := conn_of_reach (vEdges raw (encOpt u)) f0 (f0 :: rest) (m + 1) hreach z' hz' _ hmem1 _ hmem2
        simpa [z', decOpt_encOpt] using heq
    · intro z hz f u1 u2 hu1 hu2
      have hcf := List.all_eq_true.mp hfconn (encOpt f) (henc_lt_m f)
      set us := (inc.filter fun p => p.2 = encOpt f).map Prod.fst
      have hmem1 : encOpt u1 ∈ us := List.mem_map.mpr ⟨(encOpt u1, encOpt f), List.mem_filter.mpr ⟨hu1, by simp⟩, rfl⟩
      have hmem2 : encOpt u2 ∈ us := List.mem_map.mpr ⟨(encOpt u2, encOpt f), List.mem_filter.mpr ⟨hu2, by simp⟩, rfl⟩
      cases hus : us with
      | nil => rw [hus] at hmem1; simp at hmem1
      | cons u0 rest =>
        rw [hus] at hcf hmem1 hmem2
        have hreach : ∀ u ∈ u0 :: rest, u ∈ reachList (fEdges raw (encOpt f)) (n + 1) [u0] := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hur
          · exact reachList_mem_keep _ u _ [u] (by simp)
          · exact of_decide_eq_true (List.all_eq_true.mp hcf u hur)
        let z' : ℕ → Bool := fun k => z (decOpt n k) f
        have hz' : ∀ e ∈ fEdges raw (encOpt f), z' e.1 = z' e.2 := by
          intro e he
          rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
          rcases List.mem_filter.mp hr with ⟨hrr, hcond⟩
          have hrL : (fun bl => decOpt n (if bl then r.1.2 else r.1.1),
              fun bl => decOpt m (if bl then r.2.2 else r.2.1)) ∈ L :=
            List.mem_map.mpr ⟨r, hrr, rfl⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with hcond | hcond
          · have := hz _ hrL false
            simpa [z', hcond, decOpt_encOpt] using this
          · have := hz _ hrL true
            simpa [z', hcond, decOpt_encOpt] using this
        have heq := conn_of_reach (fEdges raw (encOpt f)) u0 (u0 :: rest) (n + 1) hreach z' hz' _ hmem1 _ hmem2
        simpa [z', decOpt_encOpt] using heq
    · intro z hz u1 f1 u2 f2 h1 h2
      let z' : ℕ × ℕ → Bool := fun p => z (decOpt n p.1) (decOpt m p.2)
      have hz' : ∀ e ∈ gEdges raw, z' e.1 = z' e.2 := by
        intro e he
        unfold gEdges at he
        rcases List.mem_flatMap.mp he with ⟨r, hrr, hpair⟩
        have hrL : (fun bl => decOpt n (if bl then r.1.2 else r.1.1),
            fun bl => decOpt m (if bl then r.2.2 else r.2.1)) ∈ L :=
          List.mem_map.mpr ⟨r, hrr, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl | rfl
        · simpa [z'] using (hz _ hrL false true).symm
        · simpa [z'] using (hz _ hrL true false).symm
        · simpa [z'] using (hz _ hrL true true).symm
      have hg' : ∀ p ∈ inc, p ∈ reachList (gEdges raw) (inc.length + 1) [(0, 0)] :=
        fun p hp => of_decide_eq_true (List.all_eq_true.mp hgconn p hp)
      have heq := conn_of_reach (gEdges raw) (0, 0) inc (inc.length + 1) hg' z' hz'
        (encOpt u1, encOpt f1) h1 (encOpt u2, encOpt f2) h2
      simpa [z', decOpt_encOpt] using heq

private lemma proof_d0 :
    T_def 6 1 5 2 [1, 8] (Multiset.replicate 0 1 + Multiset.replicate 1 2 + Multiset.replicate 5 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 3)), ((0, 1), (3, 4)), ((0, 3), (4, 5)), ((0, 3), (5, 6)), ((0, 1), (6, 3)), ((1, 3), (1, 2)), ((1, 3), (2, 4)), ((1, 3), (6, 1)), ((2, 3), (7, 7)), ((3, 3), (5, 7))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 6), (2, 7), (3, 1), (3, 2), (3, 4), (3, 5), (3, 6), (3, 7)]
  have h := mkT 3 7 raw inc 6 1 5 2 [1, 8] (List.replicate 0 1 ++ List.replicate 1 2 ++ List.replicate 5 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d1 :
    T_def 14 1 5 2 [1, 1, 1, 8] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 1), (2, 3)), ((0, 5), (3, 4)), ((0, 0), (4, 5)), ((0, 0), (5, 6)), ((0, 2), (6, 6)), ((0, 0), (5, 7)), ((0, 3), (7, 7)), ((0, 5), (4, 8)), ((0, 1), (8, 2)), ((1, 5), (1, 9)), ((1, 5), (9, 3)), ((1, 5), (8, 1)), ((4, 5), (10, 10)), ((5, 5), (9, 10))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 1), (1, 2), (1, 3), (1, 8), (1, 9), (2, 6), (3, 7), (4, 10), (5, 1), (5, 3), (5, 4), (5, 8), (5, 9), (5, 10)]
  have h := mkT 5 10 raw inc 14 1 5 2 [1, 1, 1, 8] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d2 :
    T_def 12 1 5 2 [1, 1, 1, 10] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 1), (2, 1)), ((0, 1), (1, 3)), ((0, 5), (3, 4)), ((0, 5), (4, 5)), ((0, 5), (5, 6)), ((0, 1), (6, 7)), ((0, 0), (7, 8)), ((0, 2), (8, 8)), ((0, 1), (7, 2)), ((1, 5), (6, 3)), ((3, 5), (9, 9)), ((4, 5), (10, 10)), ((5, 5), (9, 4)), ((5, 5), (5, 10))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 1), (1, 2), (1, 3), (1, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 3), (5, 4), (5, 5), (5, 6), (5, 9), (5, 10)]
  have h := mkT 5 10 raw inc 12 1 5 2 [1, 1, 1, 10] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d3 :
    T_def 10 1 5 2 [1, 1, 1, 12] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 5), (2, 3)), ((0, 1), (3, 1)), ((0, 1), (1, 4)), ((0, 0), (4, 5)), ((0, 3), (5, 5)), ((0, 1), (4, 6)), ((0, 5), (6, 2)), ((1, 5), (3, 7)), ((1, 5), (7, 6)), ((2, 5), (8, 8)), ((4, 5), (9, 9)), ((5, 5), (8, 10)), ((5, 5), (10, 7)), ((5, 5), (10, 9))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 3), (1, 4), (1, 6), (1, 7), (2, 8), (3, 5), (4, 9), (5, 2), (5, 3), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10)]
  have h := mkT 5 10 raw inc 10 1 5 2 [1, 1, 1, 12] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d4 :
    T_def 7 1 5 2 [1, 1, 1, 15] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 1), (2, 3)), ((0, 5), (3, 4)), ((0, 5), (4, 5)), ((0, 5), (5, 6)), ((0, 1), (6, 2)), ((1, 5), (6, 7)), ((1, 5), (7, 1)), ((1, 5), (1, 3)), ((2, 5), (8, 8)), ((3, 5), (9, 9)), ((4, 5), (10, 10)), ((5, 5), (8, 7)), ((5, 5), (5, 10)), ((5, 5), (4, 9))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 1), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10)]
  have h := mkT 5 10 raw inc 7 1 5 2 [1, 1, 1, 15] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d5 :
    T_def 15 1 5 2 [1, 1, 4, 4] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 5), (2, 3)), ((0, 1), (3, 4)), ((0, 4), (4, 5)), ((0, 0), (5, 6)), ((0, 3), (6, 6)), ((0, 4), (5, 7)), ((0, 0), (7, 8)), ((0, 2), (8, 8)), ((0, 4), (7, 9)), ((0, 1), (9, 10)), ((0, 5), (10, 2)), ((1, 4), (9, 4)), ((1, 5), (3, 1)), ((1, 5), (1, 10))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 1), (1, 3), (1, 4), (1, 9), (1, 10), (2, 8), (3, 6), (4, 4), (4, 5), (4, 7), (4, 9), (5, 1), (5, 2), (5, 3), (5, 10)]
  have h := mkT 5 10 raw inc 15 1 5 2 [1, 1, 4, 4] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d6 :
    T_def 7 1 5 2 [1, 1, 4, 12] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 1), (2, 3)), ((0, 5), (3, 4)), ((0, 4), (4, 5)), ((0, 1), (5, 1)), ((0, 1), (1, 2)), ((1, 4), (5, 6)), ((1, 5), (6, 3)), ((2, 5), (7, 7)), ((3, 5), (8, 8)), ((4, 5), (4, 9)), ((4, 5), (9, 6)), ((5, 5), (10, 8)), ((5, 5), (10, 9)), ((5, 5), (10, 7))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 5), (1, 6), (2, 7), (3, 8), (4, 4), (4, 5), (4, 6), (4, 9), (5, 3), (5, 4), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10)]
  have h := mkT 5 10 raw inc 7 1 5 2 [1, 1, 4, 12] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d7 :
    T_def 6 1 5 2 [1, 1, 4, 13] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 5), (2, 3)), ((0, 1), (3, 1)), ((0, 1), (1, 4)), ((0, 5), (4, 2)), ((1, 5), (5, 4)), ((1, 5), (3, 6)), ((1, 4), (6, 5)), ((2, 5), (7, 7)), ((3, 5), (8, 8)), ((4, 5), (9, 5)), ((4, 5), (6, 10)), ((4, 5), (10, 9)), ((5, 5), (7, 10)), ((5, 5), (9, 8))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (1, 5), (1, 6), (2, 7), (3, 8), (4, 5), (4, 6), (4, 9), (4, 10), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10)]
  have h := mkT 5 10 raw inc 6 1 5 2 [1, 1, 4, 13] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d8 :
    T_def 7 1 5 2 [1, 1, 8, 8] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 5), (2, 3)), ((0, 4), (3, 4)), ((0, 1), (4, 5)), ((0, 5), (5, 6)), ((0, 5), (6, 2)), ((1, 4), (1, 7)), ((1, 5), (7, 5)), ((1, 4), (4, 8)), ((1, 4), (8, 1)), ((2, 4), (9, 9)), ((3, 5), (10, 10)), ((4, 5), (3, 7)), ((4, 4), (8, 9)), ((5, 5), (10, 6))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 4), (1, 5), (1, 7), (1, 8), (2, 9), (3, 10), (4, 1), (4, 3), (4, 4), (4, 7), (4, 8), (4, 9), (5, 2), (5, 3), (5, 5), (5, 6), (5, 7), (5, 10)]
  have h := mkT 5 10 raw inc 7 1 5 2 [1, 1, 8, 8] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d9 :
    T_def 6 1 5 2 [1, 1, 11] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 7 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 1), (2, 3)), ((0, 4), (3, 4)), ((0, 1), (4, 1)), ((0, 1), (1, 2)), ((1, 4), (4, 5)), ((1, 4), (5, 3)), ((2, 4), (6, 6)), ((3, 4), (7, 7)), ((4, 4), (8, 6)), ((4, 4), (8, 5)), ((4, 4), (8, 7))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8)]
  have h := mkT 4 8 raw inc 6 1 5 2 [1, 1, 11] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 7 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d10 :
    T_def 7 1 5 2 [1, 4, 4, 9] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 9 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((0, 3), (2, 3)), ((0, 5), (3, 4)), ((0, 1), (4, 5)), ((0, 4), (5, 6)), ((0, 3), (6, 2)), ((1, 4), (7, 5)), ((1, 5), (4, 8)), ((1, 5), (8, 1)), ((1, 5), (1, 7)), ((2, 5), (9, 9)), ((3, 4), (6, 10)), ((3, 5), (10, 3)), ((4, 5), (7, 10)), ((5, 5), (8, 9))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 4), (1, 5), (1, 7), (1, 8), (2, 9), (3, 2), (3, 3), (3, 6), (3, 10), (4, 5), (4, 6), (4, 7), (4, 10), (5, 1), (5, 3), (5, 4), (5, 7), (5, 8), (5, 9), (5, 10)]
  have h := mkT 5 10 raw inc 7 1 5 2 [1, 4, 4, 9] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 9 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

private lemma proof_d11 :
    T_def 10 1 5 2 [5, 5, 5, 5, 5, 5, 5, 5, 5] (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 19 3) := by
  let raw : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 7), (2, 9)), ((1, 5), (3, 4)), ((5, 10), (3, 12)), ((0, 5), (4, 2)), ((1, 10), (5, 3)), ((0, 1), (6, 1)), ((1, 3), (6, 5)), ((4, 5), (7, 12)), ((5, 7), (7, 2)), ((0, 3), (8, 6)), ((3, 8), (8, 19)), ((0, 2), (20, 18)), ((2, 7), (9, 14)), ((4, 9), (10, 13)), ((2, 8), (11, 18)), ((8, 9), (11, 15)), ((4, 10), (12, 16)), ((7, 9), (13, 14)), ((4, 7), (13, 7)), ((2, 9), (14, 11)), ((6, 9), (15, 10)), ((4, 6), (16, 10)), ((6, 10), (16, 17)), ((3, 10), (17, 5)), ((0, 8), (18, 8)), ((3, 6), (19, 17)), ((6, 8), (19, 15)), ((0, 1), (1, 4)), ((0, 0), (0, 20)), ((0, 2), (9, 20))]
  let inc : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 4), (0, 6), (0, 8), (0, 9), (0, 18), (0, 20), (1, 1), (1, 3), (1, 4), (1, 5), (1, 6), (2, 9), (2, 11), (2, 14), (2, 18), (2, 20), (3, 5), (3, 6), (3, 8), (3, 17), (3, 19), (4, 7), (4, 10), (4, 12), (4, 13), (4, 16), (5, 2), (5, 3), (5, 4), (5, 7), (5, 12), (6, 10), (6, 15), (6, 16), (6, 17), (6, 19), (7, 2), (7, 7), (7, 9), (7, 13), (7, 14), (8, 8), (8, 11), (8, 15), (8, 18), (8, 19), (9, 10), (9, 11), (9, 13), (9, 14), (9, 15), (10, 3), (10, 5), (10, 12), (10, 16), (10, 17)]
  have h := mkT 10 20 raw inc 10 1 5 2 [5, 5, 5, 5, 5, 5, 5, 5, 5] (List.replicate 0 1 ++ List.replicate 0 2 ++ List.replicate 19 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  decide

end A2008H2R1H1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  exact ⟨A2008H2R1H1.proof_d0, A2008H2R1H1.proof_d1, A2008H2R1H1.proof_d2,
         A2008H2R1H1.proof_d3, A2008H2R1H1.proof_d4, A2008H2R1H1.proof_d5,
         A2008H2R1H1.proof_d6, A2008H2R1H1.proof_d7, A2008H2R1H1.proof_d8,
         A2008H2R1H1.proof_d9, A2008H2R1H1.proof_d10, A2008H2R1H1.proof_d11⟩
