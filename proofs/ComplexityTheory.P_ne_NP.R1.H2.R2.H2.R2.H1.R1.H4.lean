import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1
-- Credit: @Zauberio

/-!
# Completeness and Soundness of Karp's 3-COL → Signed-Unary 3-SAT Encoding (`R1.H2.R2.H2.R2.H1.R1.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1.H4`:
1. Exact parser round-trip: `formula fuel (encodeClauses cs) = some cs` whenever `cs.length ≤ fuel`,
   and `cs.length ≤ (encodeClauses cs).length` so `fuel = (encodeClauses cs).length` always suffices.
2. Variable-index bound: every variable index `4*v + c` (`v < n`, `c < 3`) is strictly less than
   `(enc G).length + 1`.
3. Completeness: a valid 3-coloring `col` induces a satisfying assignment `w` of length `(enc G).length + 1`.
4. Soundness: any satisfying assignment `w` decodes via `(w[4*v], w[4*v+1])` to a valid 3-coloring of `G`.
-/

namespace OMA.Proof_R1_H2_R2_H2_R2_H1_R1_H4

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit

private def unaryP : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more =>
    bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def encLit (l : Lit) : List Bool := l.1 :: List.replicate l.2 true ++ [false]
private def encClause (c : Clause) : List Bool := encLit c.1 ++ encLit c.2.1 ++ encLit c.2.2
private def encClauses (cs : List Clause) : List Bool := cs.flatMap encClause

private lemma unaryP_enc (k : ℕ) (rest : List Bool) :
    unaryP (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (unaryP (List.replicate k true ++ false :: rest)).map (fun p => (p.1 + 1, p.2)) = _
    rw [ih]
    rfl

private lemma encClause_nonempty (c : Clause) : (encClause c).isEmpty = false := by
  rcases c with ⟨⟨p, k⟩, _, _⟩
  simp [encClause, encLit]

private lemma encClause_length_ge (c : Clause) : 6 ≤ (encClause c).length := by
  rcases c with ⟨⟨p1, k1⟩, ⟨p2, k2⟩, ⟨p3, k3⟩⟩
  simp [encClause, encLit]
  omega

private lemma encClauses_length_ge (cs : List Clause) : cs.length ≤ (encClauses cs).length := by
  induction cs with
  | nil => simp [encClauses]
  | cons c cs ih =>
    simp only [encClauses, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hc := encClause_length_ge c
    omega

private lemma opt_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private lemma fm_encClauses
    (lt' : List Bool → Option (Lit × List Bool))
    (hlt' : ∀ (p : Bool) (r : List Bool), lt' (p :: r) = (unaryP r).map (fun a => ((p, a.1), a.2)))
    (cs : List Clause) :
    ∀ fuel : ℕ, cs.length ≤ fuel →
      Nat.rec (motive := fun _ => List Bool → Option (List Clause))
        (fun bs => if bs.isEmpty then some [] else none)
        (fun _ prev bs => if bs.isEmpty then some [] else do
          let (c, r) ← (do
            let (a, r1) ← lt' bs
            let (b, r2) ← lt' r1
            let (c, r3) ← lt' r2
            some ((a, b, c), r3))
          let cs ← prev r
          some (c :: cs))
        fuel (encClauses cs) = some cs := by
  have hlt_enc : ∀ (l : Lit) (rest : List Bool), lt' (encLit l ++ rest) = some (l, rest) := by
    rintro ⟨p, k⟩ rest
    simp only [encLit, List.cons_append, List.append_assoc]
    rw [hlt', unaryP_enc]
    rfl
  induction cs with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | cons c cs ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hne : (encClause c ++ encClauses cs).isEmpty = false := by
        cases h : encClause c with
        | nil =>
          have := encClause_nonempty c
          rw [h] at this
          simp at this
        | cons b bs => rfl
      change (if (encClause c ++ encClauses cs).isEmpty then some [] else do
        let (c', r) ← (do
          let (a, r1) ← lt' (encClause c ++ encClauses cs)
          let (b, r2) ← lt' r1
          let (c3, r3) ← lt' r2
          some ((a, b, c3), r3))
        let cs' ← Nat.rec (motive := fun _ => List Bool → Option (List Clause))
          (fun bs => if bs.isEmpty then some [] else none)
          (fun _ prev bs => if bs.isEmpty then some [] else do
            let (c, r) ← (do
              let (a, r1) ← lt' bs
              let (b, r2) ← lt' r1
              let (c, r3) ← lt' r2
              some ((a, b, c), r3))
            let cs ← prev r
            some (c :: cs))
          fuel r
        some (c' :: cs')) = some (c :: cs)
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases c with ⟨a, b, c3⟩
      change ((do
        let (a', r1) ← lt' ((encLit a ++ encLit b ++ encLit c3) ++ encClauses cs)
        let (b', r2) ← lt' r1
        let (c3', r3) ← lt' r2
        some ((a', b', c3'), r3)) >>= fun p => _) = some (((a, b, c3)) :: cs)
      rw [List.append_assoc, List.append_assoc, hlt_enc, opt_bind_some]; dsimp only
      rw [hlt_enc, opt_bind_some]; dsimp only
      rw [hlt_enc, opt_bind_some]; dsimp only
      rw [opt_bind_some]; dsimp only
      rw [ih fuel (by simpa using hfuel), opt_bind_some]

private def vClausesOf (v : ℕ) : List Clause :=
  [ ((true, 4*v), (true, 4*v+1), (true, 4*v+2)) ]

private def eClausesOf (G : List (List Bool)) (u v : ℕ) : List Clause :=
  if u < v && ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) then
    [ ((false, 4*u), (false, 4*v), (false, 4*v)),
      ((false, 4*u+1), (false, 4*v+1), (false, 4*v+1)),
      ((false, 4*u+2), (false, 4*v+2), (false, 4*v+2)) ]
  else []

private def graphClauses (G : List (List Bool)) : List Clause :=
  (List.range G.length).flatMap vClausesOf ++
  (List.range G.length).flatMap fun u => (List.range G.length).flatMap (eClausesOf G u)

private lemma flatMap_flatMap_eq {α β γ : Type} (f : α → List β) (g : β → List γ) (l : List α) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma encClauses_graphClauses (G : List (List Bool)) :
    encClauses (graphClauses G) =
      let lb := fun (p : Bool) (k : ℕ) => p :: List.replicate k true ++ [false]
      let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
      let n := G.length
      ((List.range n).flatMap fun v => cl (true, 4*v) (true, 4*v+1) (true, 4*v+2)) ++
      ((List.range n).flatMap fun u => (List.range n).flatMap fun v =>
        if u < v && ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) then
          cl (false, 4*u) (false, 4*v) (false, 4*v) ++
          cl (false, 4*u+1) (false, 4*v+1) (false, 4*v+1) ++
          cl (false, 4*u+2) (false, 4*v+2) (false, 4*v+2)
        else []) := by
  dsimp only [encClauses, graphClauses]
  rw [List.flatMap_append, flatMap_flatMap_eq, flatMap_flatMap_eq]
  congr 1
  · apply List.flatMap_congr
    intro v _
    simp [vClausesOf, encClause, encLit, List.append_assoc]
  · apply List.flatMap_congr
    intro u _
    rw [flatMap_flatMap_eq]
    apply List.flatMap_congr
    intro v _
    dsimp only [eClausesOf]
    split_ifs <;> simp [encClause, encLit, List.append_assoc]

private lemma length_encClauses_ge_of_mem {cs : List Clause} {c : Clause} (hc : c ∈ cs) :
    (encClause c).length ≤ (encClauses cs).length := by
  induction cs with
  | nil => cases hc
  | cons a t ih =>
    simp only [encClauses, List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hc with rfl | ht
    · omega
    · have := ih ht
      change (encClause c).length ≤ (encClause a).length + (encClauses t).length
      omega

private lemma graphClauses_var_lt (G : List (List Bool)) {c : Clause} (hc : c ∈ graphClauses G) :
    c.1.2 < (encClauses (graphClauses G)).length + 1 ∧
    c.2.1.2 < (encClauses (graphClauses G)).length + 1 ∧
    c.2.2.2 < (encClauses (graphClauses G)).length + 1 := by
  have hlen_c := length_encClauses_ge_of_mem hc
  rcases c with ⟨⟨p1, k1⟩, ⟨p2, k2⟩, ⟨p3, k3⟩⟩
  have hcl : (encClause ((p1, k1), (p2, k2), (p3, k3))).length = k1 + k2 + k3 + 6 := by
    simp [encClause, encLit]
    omega
  dsimp only
  omega

private lemma mem_vClauses_of_lt (G : List (List Bool)) {v : ℕ} (hv : v < G.length) :
    ∀ c ∈ vClausesOf v, c ∈ graphClauses G := by
  intro c hc
  simp only [graphClauses, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl ⟨v, hv, hc⟩

private lemma mem_eClauses_of_adj (G : List (List Bool)) {u v : ℕ} (huv : u < v) (hv : v < G.length)
    (hadj : ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true) :
    ∀ c ∈ [ ((false, 4*u), (false, 4*v), (false, 4*v)),
            ((false, 4*u+1), (false, 4*v+1), (false, 4*v+1)),
            ((false, 4*u+2), (false, 4*v+2), (false, 4*v+2)) ],
      c ∈ graphClauses G := by
  intro c hc
  simp only [graphClauses, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inr ⟨u, by omega, v, hv, ?_⟩
  simp only [eClausesOf]
  rw [if_pos (by simp [huv, hadj])]
  exact hc

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1.H4 := by
  intro G
  let cs := graphClauses G
  let x := encClauses cs
  have hx_eq := encClauses_graphClauses G
  constructor
  · -- Completeness
    rintro ⟨col, hcol_len, hcol_lt, hcol_edge⟩
    let w : List Bool := List.ofFn fun i : Fin (x.length + 1) =>
      let v := i.val / 4
      let c := i.val % 4
      decide (v < G.length ∧ c < 3 ∧ col[v]?.getD 3 = c)
    have hw_len : w.length = x.length + 1 := List.length_ofFn
    refine ⟨w, ?_, ?_⟩
    · dsimp only
      rw [← hx_eq]
      exact hw_len
    · dsimp only
      rw [← hx_eq]
      clear hx_eq
      rw [fm_encClauses _ (fun _ _ => rfl) cs x.length (encClauses_length_ge cs)]
      have hw_len' : w.length = (encClauses (graphClauses G)).length + 1 := hw_len
      simp only [hw_len', decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      have hw_get : ∀ v c : ℕ, 4 * v + c < x.length + 1 → v < G.length → c < 3 →
          w[4 * v + c]?.getD false = decide (col[v]?.getD 3 = c) := by
        intro v c hlt hv hc
        have hlt' : 4 * v + c < w.length := by omega
        rw [List.getElem?_eq_getElem hlt']
        simp only [Option.getD_some, w, List.getElem_ofFn]
        have hdiv : (4 * v + c) / 4 = v := by omega
        have hmod : (4 * v + c) % 4 = c := by omega
        rw [hdiv, hmod]
        simp [hv, hc]
      have hw_get0 : ∀ v : ℕ, 4 * v < x.length + 1 → v < G.length →
          w[4 * v]?.getD false = decide (col[v]?.getD 3 = 0) :=
        fun v h1 h2 => hw_get v 0 h1 h2 (by omega)
      constructor
      · intro c hc
        obtain ⟨h1, h2, h3⟩ := graphClauses_var_lt G hc
        simp [h1, h2, h3]
      · intro c hc
        obtain ⟨h1, h2, h3⟩ := graphClauses_var_lt G hc
        simp only [cs, graphClauses, List.mem_append, List.mem_flatMap, List.mem_range] at hc
        rcases hc with ⟨v, hv, hcv⟩ | ⟨u, hu, v, hv, hce⟩
        · have hcv_lt := hcol_lt v hv
          simp only [vClausesOf, List.mem_cons, List.not_mem_nil, or_false] at hcv
          rcases hcv with rfl
          dsimp only at h1 h2 h3 ⊢
          rw [hw_get0 v h1 hv, hw_get v 1 h2 hv (by omega), hw_get v 2 h3 hv (by omega)]
          have : col[v]?.getD 3 = 0 ∨ col[v]?.getD 3 = 1 ∨ col[v]?.getD 3 = 2 := by omega
          rcases this with hc | hc | hc <;> simp [hc]
        · dsimp only [eClausesOf] at hce
          split_ifs at hce with hedge
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge
            have hne_col := hcol_edge u v hedge.1 hv hedge.2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
            rcases hce with rfl | rfl | rfl
            · dsimp only at h1 h2 ⊢
              rw [hw_get0 u h1 hu, hw_get0 v h2 hv]
              have : col[u]?.getD 3 ≠ 0 ∨ col[v]?.getD 3 ≠ 0 := by omega
              rcases this with hne | hne <;> simp [hne]
            · dsimp only at h1 h2 ⊢
              rw [hw_get u 1 h1 hu (by omega), hw_get v 1 h2 hv (by omega)]
              have : col[u]?.getD 3 ≠ 1 ∨ col[v]?.getD 3 ≠ 1 := by omega
              rcases this with hne | hne <;> simp [hne]
            · dsimp only at h1 h2 ⊢
              rw [hw_get u 2 h1 hu (by omega), hw_get v 2 h2 hv (by omega)]
              have : col[u]?.getD 3 ≠ 2 ∨ col[v]?.getD 3 ≠ 2 := by omega
              rcases this with hne | hne <;> simp [hne]
          · cases hce
  · -- Soundness
    intro w hw_len hwR
    dsimp only at hw_len hwR ⊢
    rw [← hx_eq] at hw_len hwR
    clear hx_eq
    rw [fm_encClauses _ (fun _ _ => rfl) cs x.length (encClauses_length_ge cs)] at hwR
    simp only [hw_len, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true] at hwR
    have hsat : ∀ c ∈ cs,
        ((w[c.1.2]?.getD false == c.1.1) || (w[c.2.1.2]?.getD false == c.2.1.1) ||
          (w[c.2.2.2]?.getD false == c.2.2.1)) = true := hwR.2
    let col := (List.range G.length).map fun v =>
      if w[4*v]?.getD false then 0 else if w[4*v+1]?.getD false then 1 else 2
    have hcol_at : ∀ u < G.length,
        col[u]?.getD 3 = (if w[4*u]?.getD false then 0 else if w[4*u+1]?.getD false then 1 else 2) := by
      intro u hu
      have hlt : u < col.length := by simp [col, hu]
      rw [List.getElem?_eq_getElem hlt]
      simp [col]
    have htrue_at : ∀ u < G.length,
        w[4 * u + col[u]?.getD 3]?.getD false = true := by
      intro u hu
      rw [hcol_at u hu]
      have h0 := hsat ((true, 4*u), (true, 4*u+1), (true, 4*u+2))
        (mem_vClauses_of_lt G hu _ (by simp [vClausesOf]))
      dsimp only at h0
      cases hb0 : w[4*u]?.getD false <;> cases hb1 : w[4*u+1]?.getD false <;>
        cases hb2 : w[4*u+2]?.getD false <;> simp [hb0, hb1, hb2] at h0 ⊢
    refine ⟨by simp, ?_, ?_⟩
    · intro u hu
      rw [hcol_at u hu]
      split_ifs <;> omega
    · intro u v huv hv hadj heq_col
      have hu : u < G.length := by omega
      have htu := htrue_at u hu
      have htv := htrue_at v hv
      have hlt_c : col[u]?.getD 3 < 3 := by rw [hcol_at u hu]; split_ifs <;> omega
      rw [← heq_col] at htv
      have hcases : col[u]?.getD 3 = 0 ∨ col[u]?.getD 3 = 1 ∨ col[u]?.getD 3 = 2 := by omega
      rcases hcases with hc0 | hc1 | hc2
      · rw [hc0] at htu htv
        simp only [Nat.add_zero] at htu htv
        have he := hsat ((false, 4*u), (false, 4*v), (false, 4*v))
          (mem_eClauses_of_adj G huv hv hadj _ (by simp))
        simp [htu, htv] at he
      · rw [hc1] at htu htv
        have he := hsat ((false, 4*u+1), (false, 4*v+1), (false, 4*v+1))
          (mem_eClauses_of_adj G huv hv hadj _ (by simp))
        simp [htu, htv] at he
      · rw [hc2] at htu htv
        have he := hsat ((false, 4*u+2), (false, 4*v+2), (false, 4*v+2))
          (mem_eClauses_of_adj G huv hv hadj _ (by simp))
        simp [htu, htv] at he

end OMA.Proof_R1_H2_R2_H2_R2_H1_R1_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1.H4 :=
  OMA.Proof_R1_H2_R2_H2_R2_H1_R1_H4.h4_main
