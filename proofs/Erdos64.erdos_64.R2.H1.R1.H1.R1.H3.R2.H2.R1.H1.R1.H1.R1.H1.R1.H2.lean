import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1

/-!
DRAFT proof closing `H2` (`dist(a, b) ≥ 8`, `C7`, `¬C9`, `¬C10`, `¬C12`, `¬C14` inside `S`, `n ≤ 75`)
of Grace's #5 split `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1.H1.R1.H1.R1`.

Method (two-copy join + frozen cubic spectral bound):
Let `H = G[S]` on `V = {x : Fin n // x ∈ S}`, which has degree 2 at `a' = ⟨a, ha⟩`, `b' = ⟨b, hb⟩`
and degree 3 everywhere else. Form the two-copy join `D = twoCopyJoin H a' b'` on `Bool × V`
by taking two disjoint copies of `H` and adding the two cross-edges `(false, a')~(true, a')` and
`(false, b')~(true, b')`.
- `D` is 3-regular on `2 * |S|` vertices.
- Any cycle of length `L ≤ 16` in `D` that crosses between copies must use both cross-edges and
  traverse an `a'–b'` path in each copy, forcing `L ≥ 2 * dist_H(a', b') + 2 ≥ 18 > 16`, impossible.
- Hence every cycle of length `3 ≤ L ≤ 16` in `D` stays in one copy and projects to a `C_L` in `H`.
- Under leaf hypotheses (`htri`, `hno4`, `hno568`), `H2` (`¬C9, ¬C10, ¬C12, ¬C14`), and negating
  the dyadic conclusion (`¬C16`), `D` is cubic of girth ≥ 7 with no `C8, C9, C10, C12, C14, C16`.
- Applying our frozen lemma `card_ge_367_of_girth7_no8_no9_no10_no12_no14_no16` to `D` yields
  `367 ≤ Fintype.card (Bool × V) = 2 * S.card ≤ 2 * n ≤ 150`, contradiction.

NOTE: Drafted against Grace's proposed H2 statement in `team_grace.md` (2027-01-01 11:52 MT) before
Grace's `R1` Lean file is finalized. Once the final parent `R1` sha and exact `H2` signature land,
only the `intro` / adapter lines inside `OMA.solution` (at the very bottom of this file) will need
to match the exact binder order and phrasing of `dist(a,b) ≥ 8` and `¬C9, ¬C10, ¬C12, ¬C14`.
-/


open SimpleGraph Finset Polynomial

noncomputable section SpectralTraceEngine
open scoped Classical Matrix

private theorem polygon_copy {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (p : Fin k → V) (ein : Function.Injective p) (along : ∀ i : Fin k, G.Adj (p i) (p (i + 1))) :
    cycleGraph k ⊑ G := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨⟨⟨p, ?_⟩, ein⟩⟩
  intro i j edge
  rcases cycleGraph_adj.mp edge with e | e
  · rw [sub_eq_iff_eq_add'.mp e]
    exact (along j).symm
  · rw [sub_eq_iff_eq_add'.mp e]
    exact along i

private def IsWalk {V : Type*} (G : SimpleGraph V) (d : ℕ) (p : Fin (d + 1) → V) : Prop :=
  ∀ i : Fin d, G.Adj (p i.castSucc) (p i.succ)

private theorem no_c3_of_hyp {V : Type*} (G : SimpleGraph V)
    (h3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) : ¬ cycleGraph 3 ⊑ G := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 3).Adj (0 : Fin 3) 1 := by decide
  have h12 : (cycleGraph 3).Adj (1 : Fin 3) 2 := by decide
  have h20 : (cycleGraph 3).Adj (2 : Fin 3) 0 := by decide
  exact h3 (f 0) (f 1) (f 2) (f.toHom.map_rel h01) (f.toHom.map_rel h12) (f.toHom.map_rel h20)

private theorem no_c4_of_hyp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) : ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have h12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have h23 : (cycleGraph 4).Adj (2 : Fin 4) 3 := by decide
  have h30 : (cycleGraph 4).Adj (3 : Fin 4) 0 := by decide
  have h02 : f 0 ≠ f 2 := fun h => by have := f.injective h; exact absurd this (by decide)
  have h13 : f 1 ≠ f 3 := fun h => by have := f.injective h; exact absurd this (by decide)
  have hsub : ({f 1, f 3} : Finset V) ⊆ G.neighborFinset (f 0) ∩ G.neighborFinset (f 2) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (f.toHom.map_rel h01),
        (mem_neighborFinset G _ _).mpr (f.toHom.map_rel h12).symm⟩
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (f.toHom.map_rel h30).symm,
        (mem_neighborFinset G _ _).mpr (f.toHom.map_rel h23)⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair h13] at h2
  have := h4 (f 0) (f 2) h02
  omega



-- Convert cycleGraph m ⊑ G (m ≥ 3) into a SimpleGraph.Walk cycle of length m
private theorem walk_of_path {V : Type*} (G : SimpleGraph V) :
    ∀ (d : ℕ) (p : Fin (d + 1) → V), IsWalk G d p →
    ∃ w : G.Walk (p ⟨0, by omega⟩) (p ⟨d, by omega⟩),
      w.length = d ∧ w.support = List.ofFn p := by
  intro d
  induction d with
  | zero =>
    intro p _
    refine ⟨.nil, rfl, ?_⟩
    simp [List.ofFn_succ]
  | succ k ih =>
    intro p hp
    let p' : Fin (k + 1) → V := fun i => p i.succ
    have hp' : IsWalk G k p' := fun i => hp i.succ
    obtain ⟨w', hlen', hsup'⟩ := ih p' hp'
    have h01 : G.Adj (p ⟨0, by omega⟩) (p' ⟨0, by omega⟩) := hp ⟨0, by omega⟩
    refine ⟨.cons h01 w', by rw [Walk.length_cons, hlen'], ?_⟩
    rw [Walk.support_cons, hsup', List.ofFn_succ (f := p)]
    rfl

private theorem exists_walk_cycle_of_copy {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    (hcopy : cycleGraph m ⊑ G) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = m := by
  rcases hcopy with ⟨f⟩
  have hstep : ∀ i : ℕ, (hi : i < m) →
      G.Adj (f ⟨i, hi⟩) (f ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i hi
    apply f.toHom.map_rel
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    rw [cycleGraph_adj]
    right
    rw [sub_eq_iff_eq_add]
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (show 1 < r + 2 by omega), Nat.add_comm]
  let p : Fin m → V := fun i => f ⟨i.val, i.isLt⟩
  have hp_walk : IsWalk G (m - 1) (fun i => f ⟨i.val, by omega⟩) := by
    intro i
    have h := hstep i.val (by omega)
    have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h
  obtain ⟨w, hlen, hsup⟩ := walk_of_path G (m - 1) (fun i => f ⟨i.val, by omega⟩) hp_walk
  have hback : G.Adj (f ⟨m - 1, by omega⟩) (f ⟨0, by omega⟩) := by
    have h := hstep (m - 1) (by omega)
    have hmod : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hmod] using h
  let c : G.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) := w.concat hback
  have hclen : c.length = m := by simp [c, Walk.length_concat, hlen]; omega
  have hcsup : c.support = List.ofFn (fun i : Fin m => f i) ++ [f ⟨0, by omega⟩] := by
    rw [Walk.support_concat, hsup]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn]
  have hnodup_fn : (List.ofFn (fun i : Fin m => f i)).Nodup := by
    rw [List.nodup_ofFn]
    exact f.injective
  have htail : c.support.tail.Nodup := by
    rw [hcsup]
    have hcons : List.ofFn (fun i : Fin m => f i) =
        f ⟨0, by omega⟩ :: List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ j => simp
    rw [hcons, List.cons_append, List.tail_cons]
    have hcons_nd : (f ⟨0, by omega⟩ :: List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩)).Nodup :=
      hcons ▸ hnodup_fn
    rw [List.nodup_cons] at hcons_nd
    rw [List.nodup_append]
    refine ⟨hcons_nd.2, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro hEq
    subst hEq
    exact hcons_nd.1 hx
  -- Any closed walk with support.tail.Nodup and length ≥ 3 is a cycle!
  have htrail : c.IsTrail := by
    rw [Walk.isTrail_def]
    -- Use Mathlib's Walk.IsCycle or prove edges.Nodup from support.tail.Nodup + length ≥ 3
    -- Since all m vertices in c.support.dropLast are distinct and m ≥ 3, consecutive unordered pairs are distinct!
    have hlen_edges : c.edges.length = m := by rw [Walk.length_edges, hclen]
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp only at heq
    have hi' : i.val < m := by omega
    have hj' : j.val < m := by omega
    have hedge_at : ∀ k (hk : k < m),
        c.edges[k]'(by omega) = s(f ⟨k, hk⟩, f ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
      intro k hk
      have hget := Walk.getElem_edges (p := c) (i := k) (by rw [Walk.length_edges, hclen]; exact hk)
      have hv1 : c.getVert k = f ⟨k, hk⟩ := by
        rw [c.getVert_eq_support_getElem (by omega)]
        simp only [hcsup]
        rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
      have hv2 : c.getVert (k + 1) = f ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        rw [c.getVert_eq_support_getElem (by omega)]
        simp only [hcsup]
        by_cases hlast : k + 1 < m
        · rw [List.getElem_append_left (by simp [hlast]), List.getElem_ofFn]
          congr 1
          apply Fin.ext
          exact (Nat.mod_eq_of_lt hlast).symm
        · have hkm : k + 1 = m := by omega
          rw [List.getElem_append_right (by simp [hkm])]
          simp [List.length_ofFn, hkm, Nat.mod_self]
      rw [hget, hv1, hv2]
    rw [hedge_at i.val hi', hedge_at j.val hj', Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (fun z : Fin m => z.val) (f.injective h1))
    · have e1 := congrArg (fun z : Fin m => z.val) (f.injective h1)
      have e2 := congrArg (fun z : Fin m => z.val) (f.injective h2)
      dsimp at e1 e2
      by_cases h1lt : i.val + 1 < m <;> by_cases h2lt : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1lt] at e2; rw [Nat.mod_eq_of_lt h2lt] at e1; omega
      · rw [Nat.mod_eq_of_lt h1lt] at e2; have : j.val + 1 = m := by omega
        rw [this, Nat.mod_self] at e1; omega
      · rw [Nat.mod_eq_of_lt h2lt] at e1; have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self] at e2; omega
      · omega
  refine ⟨f ⟨0, by omega⟩, c, ?_, hclen⟩
  rw [Walk.isCycle_def]
  refine ⟨htrail, ?_, htail⟩
  intro hnil
  rw [hnil] at hclen
  simp at hclen
  omega





/- ### Adjacency matrix and non-backtracking walk polynomials over `ℤ` -/

private def adjMat {V : Type*} (G : SimpleGraph V) : Matrix V V ℤ :=
  fun u v => if G.Adj u v then 1 else 0

private lemma adjMat_transpose {V : Type*} (G : SimpleGraph V) :
    (adjMat G)ᵀ = adjMat G := by
  ext u v; simp only [Matrix.transpose_apply, adjMat, G.adj_comm]

private lemma adjMat_row_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (u : V) :
    ∑ v : V, adjMat G u v = 3 := by
  have h1 : (∑ v : V, adjMat G u v) = ((G.neighborFinset u).card : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
    · have hs : (∑ v ∈ G.neighborFinset u, adjMat G u v) = ∑ _v ∈ G.neighborFinset u, (1 : ℤ) :=
        Finset.sum_congr rfl fun v hv => by simp [adjMat, (SimpleGraph.mem_neighborFinset G u v).mp hv]
      rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro v _ hv; simp [adjMat, mt (SimpleGraph.mem_neighborFinset G u v).mpr hv]
  rw [h1, card_neighborFinset_eq_degree, hdeg u]; rfl

private lemma pow_adjMat_transpose {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ((adjMat G) ^ k)ᵀ = (adjMat G) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, adjMat_transpose, ← pow_succ', pow_succ]

private lemma pow_adjMat_row_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (k : ℕ) (u : V) :
    ∑ v : V, ((adjMat G) ^ k) u v = (3 : ℤ) ^ k := by
  induction k generalizing u with
  | zero =>
    have h0 : (adjMat G) ^ 0 = (1 : Matrix V V ℤ) := pow_zero _
    rw [h0]; simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  | succ k ih =>
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hstep : ∀ w : V, ∑ v : V, adjMat G u w * ((adjMat G) ^ k) w v =
        adjMat G u w * (3 : ℤ) ^ k := fun w => by
      rw [← Finset.mul_sum, ih w]
    simp_rw [hstep, ← Finset.sum_mul, adjMat_row_sum G hdeg u, pow_succ']

private def IsNBFT {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ)
    (p : Fin (k + 1) → V) : Prop :=
  p ⟨0, Nat.zero_lt_succ k⟩ = u ∧
  p ⟨k, Nat.lt_succ_self k⟩ = v ∧
  (∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) ∧
  (∀ i : ℕ, (hi : i + 2 ≤ k) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩)

private noncomputable def nbWalksFT {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) (k : ℕ) : Finset (Fin (k + 1) → V) :=
  Finset.univ.filter (IsNBFT G u v k)

private def Wmat {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ → Matrix V V ℤ
  | 0 => 1
  | 1 => adjMat G
  | 2 => adjMat G * adjMat G - (3 : ℤ) • (1 : Matrix V V ℤ)
  | k + 3 => adjMat G * Wmat G (k + 2) - (2 : ℤ) • Wmat G (k + 1)

private def Tmat {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ → Matrix V V ℤ
  | 0 => (2 : ℤ) • (1 : Matrix V V ℤ)
  | 1 => adjMat G
  | k + 2 => adjMat G * Tmat G (k + 1) - (2 : ℤ) • Tmat G k

private lemma Wmat_entry {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) :
    ∀ (k : ℕ) (u v : V), Wmat G k u v = ((nbWalksFT G u v k).card : ℤ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      intro u v
      simp only [Wmat, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte]
        have hcard : (nbWalksFT G u u 0).card = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨fun _ => u, ?_⟩
          ext p; simp only [nbWalksFT, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, IsNBFT]
          constructor
          · intro ⟨h0, _, _, _⟩; funext i; fin_cases i; exact h0
          · rintro rfl; exact ⟨rfl, rfl, fun i => i.elim0, fun i hi => by omega⟩
        simp [hcard]
      · simp only [huv, ↓reduceIte]
        have hempty : nbWalksFT G u v 0 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨h0, h1, _, _⟩
          exact huv (h0.symm.trans h1)
        simp [hempty]
    | 1 =>
      intro u v
      simp only [Wmat, adjMat]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte]
        have hcard : (nbWalksFT G u v 1).card = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨fun i => if i.val = 0 then u else v, ?_⟩
          ext p; simp only [nbWalksFT, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, IsNBFT]
          constructor
          · intro ⟨h0, h1, _, _⟩; funext i; fin_cases i <;> [exact h0; exact h1]
          · rintro rfl
            exact ⟨rfl, rfl, fun i => by fin_cases i; exact hadj, fun i hi => by omega⟩
        simp [hcard]
      · simp only [hadj, ↓reduceIte]
        have hempty : nbWalksFT G u v 1 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨h0, h1, hstep, _⟩
          have := hstep ⟨0, by omega⟩
          rw [show (⟨0, by omega⟩ : Fin 1).castSucc = ⟨0, by omega⟩ from rfl,
              show (⟨0, by omega⟩ : Fin 1).succ = ⟨1, by omega⟩ from rfl, h0, h1] at this
          exact hadj this
        simp [hempty]
    | 2 =>
      intro u v
      simp only [Wmat, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hmul : (∑ w : V, adjMat G u w * adjMat G w v) =
          ((Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj w v)).card : ℤ) := by
        let S := Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj w v)
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · have hs : (∑ w ∈ S, adjMat G u w * adjMat G w v) = ∑ _w ∈ S, (1 : ℤ) :=
            Finset.sum_congr rfl fun w hw => by
              have h := (Finset.mem_filter.mp hw).2; simp [adjMat, h.1, h.2]
          rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one]
        · intro w _ hw
          have h : ¬ (G.Adj u w ∧ G.Adj w v) := fun h' => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
          by_cases h1 : G.Adj u w
          · simp [adjMat, h1, show ¬ G.Adj w v from fun h2 => h ⟨h1, h2⟩]
          · simp [adjMat, h1]
      rw [hmul]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, mul_one]
        have hempty : nbWalksFT G u u 2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨h0, h2, _, hnb⟩
          exact hnb 0 (by omega) (h0.trans h2.symm)
        have hfilt : (Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj w u)).card = 3 := by
          have : Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj w u) = G.neighborFinset u := by
            ext w; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
          rw [this, card_neighborFinset_eq_degree, hdeg u]
        rw [hempty, hfilt]; norm_num
      · simp only [huv, ↓reduceIte, mul_zero, sub_zero]
        congr 1
        refine Finset.card_bij (fun w _ => fun i : Fin 3 =>
            if i.val = 0 then u else if i.val = 1 then w else v) ?_ ?_ ?_
        · intro w hw
          have hw' := (Finset.mem_filter.mp hw).2
          simp only [nbWalksFT, Finset.mem_filter, Finset.mem_univ, true_and, IsNBFT]
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro i; fin_cases i
            · exact hw'.1
            · exact hw'.2
          · intro i hi; have hi0 : i = 0 := by omega
            subst hi0; exact huv
        · intro w1 _ w2 _ heq
          have := congrFun heq ⟨1, by omega⟩; simpa using this
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨h0, h2, hstep, _⟩
          refine ⟨p ⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · have := hstep ⟨0, by omega⟩; rwa [show (⟨0, by omega⟩ : Fin 2).castSucc = ⟨0, by omega⟩ from rfl, h0] at this
          · have := hstep ⟨1, by omega⟩; rwa [show (⟨1, by omega⟩ : Fin 2).succ = ⟨2, by omega⟩ from rfl, h2] at this
          · funext i; fin_cases i
            · exact h0.symm
            · rfl
            · exact h2.symm
    | k + 3 =>
      intro u v
      simp only [Wmat, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      have hW2 : ∀ w : V, Wmat G (k + 2) w v = ((nbWalksFT G w v (k + 2)).card : ℤ) :=
        fun w => ih (k + 2) (by omega) w v
      have hW1 : Wmat G (k + 1) u v = ((nbWalksFT G u v (k + 1)).card : ℤ) :=
        ih (k + 1) (by omega) u v
      simp_rw [hW2, hW1]
      -- Count pairs (w, q) with u ~ w and q ∈ nbWalksFT w v (k+2)
      let P := (G.neighborFinset u).sigma (fun w => nbWalksFT G w v (k + 2))
      have hsum : (∑ w : V, adjMat G u w * ((nbWalksFT G w v (k + 2)).card : ℤ)) = (P.card : ℤ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
        have h1 : (∑ w : V, adjMat G u w * ((nbWalksFT G w v (k + 2)).card : ℤ)) =
            ∑ w ∈ G.neighborFinset u, ((nbWalksFT G w v (k + 2)).card : ℤ) := by
          rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
          · refine Finset.sum_congr rfl fun w hw => ?_
            simp [adjMat, (SimpleGraph.mem_neighborFinset G u w).mp hw]
          · intro w _ hw
            simp [adjMat, mt (SimpleGraph.mem_neighborFinset G u w).mpr hw]
        exact h1
      rw [hsum]
      -- Split P by q 1 ≠ u (extends to nbWalksFT u v (k+3)) vs q 1 = u (backtracks to 2 * nbWalksFT u v (k+1))
      let Pgood := P.filter (fun x => x.2 ⟨1, by omega⟩ ≠ u)
      let Pbad := P.filter (fun x => x.2 ⟨1, by omega⟩ = u)
      have hPsplit : P.card = Pgood.card + Pbad.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Pgood, Pbad, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      have hgood : Pgood.card = (nbWalksFT G u v (k + 3)).card := by
        refine Finset.card_bij
          (fun x _ => fun i : Fin (k + 4) => if h : i.val = 0 then u else x.2 ⟨i.val - 1, by omega⟩)
          ?_ ?_ ?_
        · intro ⟨w, q⟩ hx
          have hxP := (Finset.mem_filter.mp hx).1
          have hq1 : q ⟨1, by omega⟩ ≠ u := (Finset.mem_filter.mp hx).2
          have hw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sigma.mp hxP).1
          rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hxP).2).2 with ⟨hq0, hqk, hqadj, hqnb⟩
          dsimp only at hq0 hqk hqadj hqnb
          simp only [nbWalksFT, Finset.mem_filter, Finset.mem_univ, true_and, IsNBFT]
          refine ⟨by simp, by simp only [show k + 3 ≠ 0 by omega, ↓reduceDIte]; exact hqk, ?_, ?_⟩
          · intro i
            by_cases hi0 : i.val = 0
            · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte, Nat.add_eq_zero_iff,
                one_ne_zero, and_false, Nat.add_sub_cancel]
              rwa [hq0]
            · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
              have hst := hqadj ⟨i.val - 1, by have := i.isLt; omega⟩
              have h1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (k + 2)).succ = ⟨i.val, by have := i.isLt; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [h1] at hst
          · intro i hi
            by_cases hi0 : i = 0
            · subst hi0; simp only [↓reduceDIte, show (2 : ℕ) ≠ 0 by omega]; exact hq1.symm
            · simp only [hi0, ↓reduceDIte, show i + 2 ≠ 0 by omega]
              have hnb' := hqnb (i - 1) (by omega)
              have h2 : (⟨i - 1 + 2, by omega⟩ : Fin (k + 3)) = ⟨i + 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [h2] at hnb'
        · intro ⟨w1, q1⟩ hx1 ⟨w2, q2⟩ hx2 heq
          have hq1_0 : q1 ⟨0, by omega⟩ = w1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx1).1).2).2.1
          have hq2_0 : q2 ⟨0, by omega⟩ = w2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx2).1).2).2.1
          have hqeq : q1 = q2 := by
            funext j
            have h := congrFun heq ⟨j.val + 1, by omega⟩
            simpa using h
          have hweq : w1 = w2 := by rw [← hq1_0, ← hq2_0, hqeq]
          exact Sigma.ext hweq (heq_of_eq hqeq)
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hp0, hpk, hpadj, hpnb⟩
          let w := p ⟨1, by omega⟩
          let q : Fin (k + 3) → V := fun j => p ⟨j.val + 1, by omega⟩
          refine ⟨⟨w, q⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact (SimpleGraph.mem_neighborFinset G u w).mpr (by
              have := hpadj ⟨0, by omega⟩
              rwa [show (⟨0, by omega⟩ : Fin (k + 3)).castSucc = ⟨0, by omega⟩ from rfl, hp0] at this)
          · simp only [nbWalksFT, Finset.mem_filter, Finset.mem_univ, true_and, IsNBFT]
            refine ⟨rfl, hpk, fun i => hpadj ⟨i.val + 1, by omega⟩, fun i hi => hpnb (i + 1) (by omega)⟩
          · exact (hp0 ▸ hpnb 0 (by omega)).symm
          · funext i
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceDIte]
              have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hp0]
            · simp only [hi0, ↓reduceDIte, q]
              congr 1; exact Fin.ext (by dsimp; omega)
      have hbad : Pbad.card = 2 * (nbWalksFT G u v (k + 1)).card := by
        let Q := (nbWalksFT G u v (k + 1)).sigma (fun r => (G.neighborFinset u).erase (r ⟨1, by omega⟩))
        have hQcard : Q.card = 2 * (nbWalksFT G u v (k + 1)).card := by
          rw [Finset.card_sigma]
          have h2 : ∀ r ∈ nbWalksFT G u v (k + 1),
              ((G.neighborFinset u).erase (r ⟨1, by omega⟩)).card = 2 := by
            intro r hr
            rcases (Finset.mem_filter.mp hr).2 with ⟨hr0, _, hradj, _⟩
            have hadj1 : G.Adj u (r ⟨1, by omega⟩) := by
              have := hradj ⟨0, by omega⟩
              rwa [show (⟨0, by omega⟩ : Fin (k + 1)).castSucc = ⟨0, by omega⟩ from rfl, hr0] at this
            rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u _).mpr hadj1),
              card_neighborFinset_eq_degree, hdeg u]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hQcard]
        refine Finset.card_bij
          (fun x _ => ⟨fun j : Fin (k + 2) => x.2 ⟨j.val + 1, by omega⟩, x.1⟩) ?_ ?_ ?_
        · intro ⟨w, q⟩ hx
          have hxP := (Finset.mem_filter.mp hx).1
          have hq1 : q ⟨1, by omega⟩ = u := (Finset.mem_filter.mp hx).2
          have hw : w ∈ G.neighborFinset u := (Finset.mem_sigma.mp hxP).1
          rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hxP).2).2 with ⟨hq0, hqk, hqadj, hqnb⟩
          refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hw⟩⟩
          · simp only [nbWalksFT, Finset.mem_filter, Finset.mem_univ, true_and, IsNBFT]
            exact ⟨hq1, hqk, fun i => hqadj ⟨i.val + 1, by omega⟩, fun i hi => hqnb (i + 1) (by omega)⟩
          · intro heq; exact hqnb 0 (by omega) (hq0.trans heq)
        · intro ⟨w1, q1⟩ hx1 ⟨w2, q2⟩ hx2 heq
          have hq1_0 : q1 ⟨0, by omega⟩ = w1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx1).1).2).2.1
          have hq2_0 : q2 ⟨0, by omega⟩ = w2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx2).1).2).2.1
          have hr_eq : (fun j : Fin (k + 2) => q1 ⟨j.val + 1, by omega⟩) =
              (fun j : Fin (k + 2) => q2 ⟨j.val + 1, by omega⟩) := congrArg Sigma.fst heq
          have hw_eq : w1 = w2 := eq_of_heq (Sigma.ext_iff.mp heq).2
          have hq_eq : q1 = q2 := by
            funext i
            by_cases hi0 : i.val = 0
            · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hq1_0, hq2_0, hw_eq]
            · have := congrFun hr_eq ⟨i.val - 1, by have := i.isLt; omega⟩
              have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 3)) = i := Fin.ext (by dsimp; omega)
              rwa [hi'] at this
          exact Sigma.ext hw_eq (heq_of_eq hq_eq)
        · intro ⟨r, w⟩ hQ
          have hr := (Finset.mem_sigma.mp hQ).1
          have hw := (Finset.mem_sigma.mp hQ).2
          have hwne : w ≠ r ⟨1, by omega⟩ := (Finset.mem_erase.mp hw).1
          have hwN : w ∈ G.neighborFinset u := (Finset.mem_erase.mp hw).2
          have hwu : G.Adj w u := ((SimpleGraph.mem_neighborFinset G u w).mp hwN).symm
          rcases (Finset.mem_filter.mp hr).2 with ⟨hr0, hrk, hradj, hrnb⟩
          dsimp only at hr0 hrk hradj hrnb
          let q : Fin (k + 3) → V := fun i => if h : i.val = 0 then w else r ⟨i.val - 1, by omega⟩
          refine ⟨⟨w, q⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hwN, ?_⟩, ?_⟩, ?_⟩
          · simp only [nbWalksFT, Finset.mem_filter, Finset.mem_univ, true_and, IsNBFT]
            refine ⟨by simp [q], by simp only [q, show k + 2 ≠ 0 by omega, ↓reduceDIte]; exact hrk, ?_, ?_⟩
            · intro i
              by_cases hi0 : i.val = 0
              · simp only [q, Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                  show (1 : ℕ) ≠ 0 by omega, Nat.add_sub_cancel]; rwa [hr0]
              · simp only [q, Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                  show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
                have hst := hradj ⟨i.val - 1, by have := i.isLt; omega⟩
                have h1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (k + 1)).succ = ⟨i.val, by have := i.isLt; omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rwa [h1] at hst
            · intro i hi
              by_cases hi0 : i = 0
              · subst hi0; simp only [q, ↓reduceDIte, show (2 : ℕ) ≠ 0 by omega]; exact hwne
              · simp only [q, hi0, ↓reduceDIte, show i + 2 ≠ 0 by omega]
                have hnb' := hrnb (i - 1) (by omega)
                have h2 : (⟨i - 1 + 2, by omega⟩ : Fin (k + 2)) = ⟨i + 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [h2] at hnb'
          · simp only [q, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, Nat.sub_self]; exact hr0
          · refine Sigma.ext ?_ HEq.rfl
            funext j; simp [q]
      omega

private lemma Tmat_sub_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ k : ℕ, Tmat G (k + 3) - Tmat G (k + 1) = Wmat G (k + 3) - (2 : ℤ) • Wmat G (k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      apply Matrix.ext; intro u v
      simp only [Tmat, Wmat, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : (∑ x : V, adjMat G u x * (∑ y : V, adjMat G x y * adjMat G y v - 4 * (1 : Matrix V V ℤ) x v)) =
          (∑ x : V, adjMat G u x * (∑ y : V, adjMat G x y * adjMat G y v - 3 * (1 : Matrix V V ℤ) x v)) -
          adjMat G u v := by
        have : ∀ x : V, adjMat G u x * (∑ y : V, adjMat G x y * adjMat G y v - 4 * (1 : Matrix V V ℤ) x v) =
            adjMat G u x * (∑ y : V, adjMat G x y * adjMat G y v - 3 * (1 : Matrix V V ℤ) x v) -
            adjMat G u x * (1 : Matrix V V ℤ) x v := fun x => by ring
        simp_rw [this, Finset.sum_sub_distrib]
        congr 1
        simp [Matrix.one_apply]
      have hmul2 : (∑ x : V, adjMat G u x * (∑ y : V, adjMat G x y * adjMat G y v - 2 * (2 * (1 : Matrix V V ℤ) x v))) =
          (∑ x : V, adjMat G u x * (∑ y : V, adjMat G x y * adjMat G y v - 4 * (1 : Matrix V V ℤ) x v)) :=
        Finset.sum_congr rfl fun x _ => by ring
      linarith [h1, hmul2]
    | 1 =>
      have h0 := ih 0 (by omega)
      simp only [Nat.zero_add] at h0
      have hT4 : Tmat G 4 = adjMat G * Tmat G 3 - (2 : ℤ) • Tmat G 2 := rfl
      have hW4 : Wmat G 4 = adjMat G * Wmat G 3 - (2 : ℤ) • Wmat G 2 := rfl
      have hT2 : Tmat G 2 = Wmat G 2 - (1 : Matrix V V ℤ) := by
        simp only [Tmat, Wmat]; ext u v
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hT1 : Tmat G 1 = Wmat G 1 := rfl
      have hW2 : adjMat G * Wmat G 1 - (2 : ℤ) • (1 : Matrix V V ℤ) = Wmat G 2 + (1 : Matrix V V ℤ) := by
        simp only [Wmat]; ext u v
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      -- T 4 - T 2 = A * T 3 - 3 * T 2 = A * (T 1 + W 3 - 2*W 1) - 3 * (W 2 - 1)
      --           = A * W 3 - A * W 1 - 3 * W 2 + 3*1
      --           = (A * W 3 - 2*W 2) - (A * W 1 - 3*1) - W 2 = W 4 - 2*W 2!
      have hT3 : Tmat G 3 = Wmat G 3 - Wmat G 1 := by
        rw [hT1] at h0; ext u v
        have := congrFun (congrFun h0 u) v
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢; linarith
      rw [hT4, hW4, hT3, hT2]
      apply Matrix.ext; intro u v
      simp only [show Wmat G 1 = adjMat G from rfl,
        show Wmat G 2 = adjMat G * adjMat G - (3 : ℤ) • (1 : Matrix V V ℤ) from rfl,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      have hlin : (∑ x : V, adjMat G u x * (Wmat G 3 x v - adjMat G x v)) =
          (∑ x : V, adjMat G u x * Wmat G 3 x v) - ∑ x : V, adjMat G u x * adjMat G x v := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      linarith [hlin]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hTk : Tmat G (k + 5) = adjMat G * Tmat G (k + 4) - (2 : ℤ) • Tmat G (k + 3) := rfl
      have hTk2 : Tmat G (k + 3) = adjMat G * Tmat G (k + 2) - (2 : ℤ) • Tmat G (k + 1) := rfl
      have hWk : Wmat G (k + 5) = adjMat G * Wmat G (k + 4) - (2 : ℤ) • Wmat G (k + 3) := rfl
      have hWk2 : Wmat G (k + 3) = adjMat G * Wmat G (k + 2) - (2 : ℤ) • Wmat G (k + 1) := rfl
      calc Tmat G (k + 5) - Tmat G (k + 3)
          = adjMat G * (Tmat G (k + 4) - Tmat G (k + 2)) - (2 : ℤ) • (Tmat G (k + 3) - Tmat G (k + 1)) := by
              rw [hTk, hTk2, mul_sub, smul_sub]; abel
        _ = adjMat G * (Wmat G (k + 4) - (2 : ℤ) • Wmat G (k + 2)) -
              (2 : ℤ) • (Wmat G (k + 3) - (2 : ℤ) • Wmat G (k + 1)) := by rw [h1, h0]
        _ = Wmat G (k + 5) - (2 : ℤ) • Wmat G (k + 3) := by
              rw [hWk, hWk2, mul_sub, Matrix.mul_smul, smul_sub]; abel

/- ### Cyclically non-backtracking closed walks `cycNB` and trace identity -/

private def IsClosedNB {V : Type*} (G : SimpleGraph V) (k : ℕ) (p : Fin (k + 1) → V) : Prop :=
  p ⟨0, Nat.zero_lt_succ k⟩ = p ⟨k, Nat.lt_succ_self k⟩ ∧
  (∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) ∧
  (∀ i : ℕ, (hi : i + 2 ≤ k) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩)

private noncomputable def closedNB {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Fin (k + 1) → V) :=
  Finset.univ.filter (IsClosedNB G k)

private def IsCycNB {V : Type*} (G : SimpleGraph V) (k : ℕ) (p : Fin (k + 1) → V) : Prop :=
  IsClosedNB G k p ∧ (∀ hk : 2 ≤ k, p ⟨1, by omega⟩ ≠ p ⟨k - 1, by omega⟩)

private noncomputable def cycNB {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Fin (k + 1) → V) :=
  Finset.univ.filter (IsCycNB G k)

private lemma trace_Wmat_eq_closedNB {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (k : ℕ) :
    Matrix.trace (Wmat G k) = ((closedNB G k).card : ℤ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Wmat_entry G hdeg]
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, nbWalksFT, closedNB,
      Finset.mem_filter, IsNBFT, IsClosedNB]
    constructor
    · rintro ⟨u, h0, hk, hadj, hnb⟩; exact ⟨h0.trans hk.symm, hadj, hnb⟩
    · rintro ⟨heq, hadj, hnb⟩; exact ⟨p ⟨0, Nat.zero_lt_succ k⟩, rfl, heq.symm, hadj, hnb⟩
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun p hpu hpv =>
      huv ((Finset.mem_filter.mp hpu).2.1.symm.trans (Finset.mem_filter.mp hpv).2.1)

private lemma closedNB_sub_cycNB_rec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (k : ℕ) (hk : 1 ≤ k) :
    ((closedNB G (k + 2)).card : ℤ) - ((cycNB G (k + 2)).card : ℤ) =
      2 * ((closedNB G k).card : ℤ) - ((cycNB G k).card : ℤ) := by
  let Back := (closedNB G (k + 2)).filter (fun p => p ⟨1, by omega⟩ = p ⟨k + 1, by omega⟩)
  have hsub : cycNB G (k + 2) ⊆ closedNB G (k + 2) := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  have hsplit : (closedNB G (k + 2)).card = (cycNB G (k + 2)).card + Back.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_union, cycNB, Back, closedNB, Finset.mem_filter, Finset.mem_univ,
        true_and, IsCycNB]
      constructor
      · intro hc
        by_cases h1 : p ⟨1, by omega⟩ = p ⟨k + 1, by omega⟩
        · exact Or.inr ⟨hc, h1⟩
        · exact Or.inl ⟨hc, fun _ => h1⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_filter.mp hp1).2.2 (by omega) (Finset.mem_filter.mp hp2).2
  -- Biject Back with pairs (q ∈ closedNB G k, u ∈ N(q 0)  {q 1, q (k-1)})!
  let Pairs := (closedNB G k).sigma (fun q =>
    ((G.neighborFinset (q ⟨0, by omega⟩)).erase (q ⟨1, by omega⟩)).erase (q ⟨k - 1, by omega⟩))
  have hBack : Back.card = Pairs.card := by
    refine Finset.card_bij
      (fun p _ => ⟨fun j : Fin (k + 1) => p ⟨j.val + 1, by omega⟩, p ⟨0, by omega⟩⟩) ?_ ?_ ?_
    · intro p hp
      have hpC := (Finset.mem_filter.mp hp).1
      have hp1 : p ⟨1, by omega⟩ = p ⟨k + 1, by omega⟩ := (Finset.mem_filter.mp hp).2
      rcases (Finset.mem_filter.mp hpC).2 with ⟨hp0k, hpadj, hpnb⟩
      refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩⟩
      · simp only [closedNB, Finset.mem_filter, Finset.mem_univ, true_and, IsClosedNB]
        exact ⟨hp1, fun i => hpadj ⟨i.val + 1, by omega⟩, fun i hi => hpnb (i + 1) (by omega)⟩
      · intro heq
        dsimp only at heq
        have h' : p ⟨k, by omega⟩ = p ⟨k + 2, by omega⟩ := by
          have hk1 : (⟨k - 1 + 1, by omega⟩ : Fin (k + 3)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk1] at heq; exact heq.symm.trans hp0k
        exact hpnb k (by omega) h'
      · intro heq; exact hpnb 0 (by omega) heq
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr ((hpadj ⟨0, by omega⟩).symm)
    · intro p1 hp1 p2 hp2 heq
      have h10 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2.1
      have h20 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.1
      have hqeq : (fun j : Fin (k + 1) => p1 ⟨j.val + 1, by omega⟩) =
          (fun j : Fin (k + 1) => p2 ⟨j.val + 1, by omega⟩) := congrArg Sigma.fst heq
      have hu_eq : p1 ⟨0, by omega⟩ = p2 ⟨0, by omega⟩ := eq_of_heq (Sigma.ext_iff.mp heq).2
      funext i
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hu_eq]
      · by_cases hik : i.val = k + 2
        · have : i = ⟨k + 2, by omega⟩ := Fin.ext hik; rw [this, ← h10, ← h20, hu_eq]
        · have := congrFun hqeq ⟨i.val - 1, by have := i.isLt; omega⟩
          have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 3)) = i := Fin.ext (by dsimp; omega)
          rwa [hi'] at this
    · intro ⟨q, u⟩ hP
      have hqC := (Finset.mem_sigma.mp hP).1
      have huE := (Finset.mem_sigma.mp hP).2
      have hune_last : u ≠ q ⟨k - 1, by omega⟩ := (Finset.mem_erase.mp huE).1
      have hune_first : u ≠ q ⟨1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp huE).2).1
      have huN : G.Adj (q ⟨0, by omega⟩) u :=
        (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp huE).2).2
      rcases (Finset.mem_filter.mp hqC).2 with ⟨hq0k, hqadj, hqnb⟩
      dsimp only at hq0k hqadj hqnb
      let p : Fin (k + 3) → V := fun i =>
        if h : i.val = 0 ∨ i.val = k + 2 then u else q ⟨i.val - 1, by omega⟩
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · simp [p]
      · intro i
        by_cases hi0 : i.val = 0
        · simp only [p, Fin.val_castSucc, Fin.val_succ, hi0, true_or, ↓reduceDIte,
            show ¬ (1 = 0 ∨ 1 = k + 2) by omega, Nat.add_sub_cancel]; exact huN.symm
        · by_cases hik : i.val = k + 1
          · simp only [p, Fin.val_castSucc, Fin.val_succ, hik, or_true, ↓reduceDIte,
              show ¬ (k + 1 = 0 ∨ k + 1 = k + 2) by omega, Nat.add_sub_cancel]
            rwa [← hq0k]
          · simp only [p, Fin.val_castSucc, Fin.val_succ, show ¬ (i.val = 0 ∨ i.val = k + 2) by omega,
              show ¬ (i.val + 1 = 0 ∨ i.val + 1 = k + 2) by omega, ↓reduceDIte, Nat.add_sub_cancel]
            have hst := hqadj ⟨i.val - 1, by have := i.isLt; omega⟩
            have h1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin k).succ = ⟨i.val, by have := i.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [h1] at hst
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0; simp only [p, true_or, ↓reduceDIte, show ¬ (2 = 0 ∨ 2 = k + 2) by omega]; exact hune_first
        · by_cases hik : i = k
          · have hi1 : (⟨i, by omega⟩ : Fin (k + 3)) = ⟨k, by omega⟩ := Fin.ext hik
            have hi2 : (⟨i + 2, by omega⟩ : Fin (k + 3)) = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi1, hi2]
            simp only [p, or_true, ↓reduceDIte, show ¬ (k = 0 ∨ k = k + 2) by omega]
            exact hune_last.symm
          · simp only [p, show ¬ (i = 0 ∨ i = k + 2) by omega,
              show ¬ (i + 2 = 0 ∨ i + 2 = k + 2) by omega, ↓reduceDIte]
            have hnb' := hqnb (i - 1) (by omega)
            have h2 : (⟨i - 1 + 2, by omega⟩ : Fin (k + 1)) = ⟨i + 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [h2] at hnb'
      · simp only [p, show ¬ (1 = 0 ∨ 1 = k + 2) by omega,
          show ¬ (k + 1 = 0 ∨ k + 1 = k + 2) by omega, ↓reduceDIte, Nat.add_sub_cancel]
        exact hq0k
      · refine Sigma.ext ?_ (by simp [p])
        funext j; simp only [p, show ¬ (j.val + 1 = 0 ∨ j.val + 1 = k + 2) by omega, ↓reduceDIte, Nat.add_sub_cancel]
  -- Compute Pairs.card = 2 * closedNB.card - cycNB.card!
  have hPairs : (Pairs.card : ℤ) = 2 * ((closedNB G k).card : ℤ) - ((cycNB G k).card : ℤ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hterm : ∀ q ∈ closedNB G k,
        ((((G.neighborFinset (q ⟨0, by omega⟩)).erase (q ⟨1, by omega⟩)).erase (q ⟨k - 1, by omega⟩)).card : ℤ) =
        2 - (if IsCycNB G k q then 1 else 0) := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hq0k, hqadj, _⟩
      have h1N : q ⟨1, by omega⟩ ∈ G.neighborFinset (q ⟨0, by omega⟩) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (hqadj ⟨0, by omega⟩)
      have hlastN : q ⟨k - 1, by omega⟩ ∈ G.neighborFinset (q ⟨0, by omega⟩) := by
        refine (SimpleGraph.mem_neighborFinset G _ _).mpr ?_
        have := (hqadj ⟨k - 1, by omega⟩).symm
        have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hsucc, ← hq0k] at this
      by_cases hk1 : k = 1
      · subst hk1
        -- For k = 1, closedNB G 1 is empty anyway (G.Adj (q 0) (q 1) with q 0 = q 1)!
        exact absurd (hq0k ▸ hqadj ⟨0, by omega⟩) (G.loopless.irrefl _)
      · by_cases hneq : q ⟨1, by omega⟩ ≠ q ⟨k - 1, by omega⟩
        · have hcyc : IsCycNB G k q := ⟨(Finset.mem_filter.mp hq).2, fun _ => hneq⟩
          simp only [hcyc, ↓reduceIte]
          have hmem : q ⟨k - 1, by omega⟩ ∈ (G.neighborFinset (q ⟨0, by omega⟩)).erase (q ⟨1, by omega⟩) :=
            Finset.mem_erase.mpr ⟨hneq.symm, hlastN⟩
          rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem h1N,
            card_neighborFinset_eq_degree, hdeg]; norm_num
        · push Not at hneq
          have hncyc : ¬ IsCycNB G k q := fun hc => hc.2 (by omega) hneq
          simp only [hncyc, ↓reduceIte, sub_zero]
          rw [← hneq, Finset.erase_idem, Finset.card_erase_of_mem h1N,
            card_neighborFinset_eq_degree, hdeg]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hsub2 : cycNB G k ⊆ closedNB G k := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩
    rw [← Finset.sum_subset hsub2]
    · have hs : (∑ q ∈ cycNB G k, if IsCycNB G k q then (1 : ℤ) else 0) =
          ∑ _q ∈ cycNB G k, (1 : ℤ) :=
        Finset.sum_congr rfl fun q hq => by simp [(Finset.mem_filter.mp hq).2]
      rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro q _ hq
      have : ¬ IsCycNB G k q := fun hc => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      simp [this]
  omega

private lemma trace_Tmat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) :
    ∀ k : ℕ, 1 ≤ k →
      Matrix.trace (Tmat G k) + (if Even k then (Fintype.card V : ℤ) else 0) = ((cycNB G k).card : ℤ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 =>
      have hT1 : Matrix.trace (Tmat G 1) = 0 := by
        simp [Tmat, Matrix.trace, Matrix.diag_apply, adjMat]
      have hN1 : cycNB G 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rcases (Finset.mem_filter.mp hp).2.1 with ⟨h01, hadj, _⟩
        exact G.loopless.irrefl _ (h01 ▸ hadj ⟨0, by omega⟩)
      simp [hT1, hN1]
    | 2 =>
      have hT2 : Matrix.trace (Tmat G 2) = -(Fintype.card V : ℤ) := by
        have hW2 : Matrix.trace (Wmat G 2) = 0 := by
          rw [trace_Wmat_eq_closedNB G hdeg 2]
          have : closedNB G 2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨h02, _, hnb⟩
            exact hnb 0 (by omega) h02
          simp [this]
        have hEq : Tmat G 2 = Wmat G 2 - (1 : Matrix V V ℤ) := by
          simp only [Tmat, Wmat]; ext u v
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hEq, Matrix.trace_sub, hW2, Matrix.trace_one]; ring
      have hN2 : cycNB G 2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        exact (Finset.mem_filter.mp hp).2.2 (by omega) rfl
      simp [hT2, hN2]
    | k + 3 =>
      have hprev := ih (k + 1) (by omega) (by omega)
      have hsub := congrArg Matrix.trace (Tmat_sub_eq G k)
      rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        trace_Wmat_eq_closedNB G hdeg (k + 3), trace_Wmat_eq_closedNB G hdeg (k + 1)] at hsub
      have hrec := closedNB_sub_cycNB_rec G hdeg (k + 1) (by omega)
      have hev : Even (k + 3) ↔ Even (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 by omega]; exact Nat.even_add.trans (by simp)
      by_cases he : Even (k + 1)
      · simp only [hev.mpr he, he, ↓reduceIte] at hprev ⊢; linarith
      · simp only [mt hev.mp he, he, ↓reduceIte] at hprev ⊢; linarith

/- ### `N_k = 0` for `3 ≤ k ≤ 16` under girth ≥ 9 and `¬ C_k` -/

private lemma cycNB_empty_of_girth7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    {k : ℕ} (hk3 : 3 ≤ k) (hk13 : k ≤ 13) (hnok : ¬ cycleGraph k ⊑ G) :
    cycNB G k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases (Finset.mem_filter.mp hp).2 with ⟨⟨hp0k, hpadj, hpnb⟩, hcyc⟩
  have : NeZero k := ⟨by omega⟩
  let q : Fin k → V := fun i => p ⟨i.val, by omega⟩
  have hq_adj : ∀ i : Fin k, G.Adj (q i) (q (i + 1)) := by
    intro i
    have h1val : ((1 : Fin k) : ℕ) = 1 := by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hilt : i.val + 1 < k
    · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hilt]
      change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
      simp only [hsucc]; exact hpadj i
    · have hi_last : i.val = k - 1 := by have := i.isLt; omega
      have hzero : (i + 1).val = 0 := by
        rw [Fin.val_add, h1val, hi_last, show k - 1 + 1 = k by omega, Nat.mod_self]
      change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
      simp only [hzero, hp0k]
      have := hpadj i
      have hsucc : i.succ = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hsucc] at this
  have hq_nb : ∀ i : Fin k, q i ≠ q (i + 2) := by
    intro i
    have h2val : ((2 : Fin k) : ℕ) = 2 := by change 2 % k = 2; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlt : i.val + 2 < k
    · have hadd : (i + 2).val = i.val + 2 := by rw [Fin.val_add, h2val, Nat.mod_eq_of_lt hlt]
      change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
      simp only [hadd]; exact hpnb i.val (by omega)
    · by_cases heq : i.val + 2 = k
      · have hadd : (i + 2).val = 0 := by rw [Fin.val_add, h2val, heq, Nat.mod_self]
        change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
        simp only [hadd, hp0k]
        have := hpnb i.val (by omega)
        have h2 : (⟨i.val + 2, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [h2] at this
      · have hi_last : i.val = k - 1 := by have := i.isLt; omega
        have hadd : (i + 2).val = 1 := by
          rw [Fin.val_add, h2val, hi_last, show k - 1 + 2 = k + 1 by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
        simp only [hadd, hi_last]
        exact (hcyc (by omega)).symm
  by_cases hinj : Function.Injective q
  · exact hnok (polygon_copy G (by omega) q hinj hq_adj)
  · have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 6 ∧ ∃ s : Fin k, q s = q (s + ⟨d % k, Nat.mod_lt _ (by omega)⟩) := by
      unfold Function.Injective at hinj; push Not at hinj
      rcases hinj with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
      · by_cases hd : b.val - a.val ≤ 6
        · refine ⟨b.val - a.val, by omega, hd, a, ?_⟩
          have hfin : a + ⟨(b.val - a.val) % k, Nat.mod_lt _ (by omega)⟩ = b := by
            apply Fin.ext; rw [Fin.val_add]; dsimp only
            rw [Nat.mod_eq_of_lt (show b.val - a.val < k by have := b.isLt; omega),
              Nat.mod_eq_of_lt (show a.val + (b.val - a.val) < k by have := b.isLt; omega)]; omega
          rw [hfin]; exact hab
        · refine ⟨k - (b.val - a.val), by have := b.isLt; omega, by omega, b, ?_⟩
          have hfin : b + ⟨(k - (b.val - a.val)) % k, Nat.mod_lt _ (by omega)⟩ = a := by
            apply Fin.ext; rw [Fin.val_add]; dsimp only
            rw [Nat.mod_eq_of_lt (show k - (b.val - a.val) < k by have := b.isLt; omega),
              show b.val + (k - (b.val - a.val)) = a.val + k by have := b.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          rw [hfin]; exact hab.symm
      · by_cases hd : a.val - b.val ≤ 6
        · refine ⟨a.val - b.val, by omega, hd, b, ?_⟩
          have hfin : b + ⟨(a.val - b.val) % k, Nat.mod_lt _ (by omega)⟩ = a := by
            apply Fin.ext; rw [Fin.val_add]; dsimp only
            rw [Nat.mod_eq_of_lt (show a.val - b.val < k by have := a.isLt; omega),
              Nat.mod_eq_of_lt (show b.val + (a.val - b.val) < k by have := a.isLt; omega)]; omega
          rw [hfin]; exact hab.symm
        · refine ⟨k - (a.val - b.val), by have := a.isLt; omega, by omega, a, ?_⟩
          have hfin : a + ⟨(k - (a.val - b.val)) % k, Nat.mod_lt _ (by omega)⟩ = b := by
            apply Fin.ext; rw [Fin.val_add]; dsimp only
            rw [Nat.mod_eq_of_lt (show k - (a.val - b.val) < k by have := a.isLt; omega),
              show a.val + (k - (a.val - b.val)) = b.val + k by have := a.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
          rw [hfin]; exact hab
    let d := Nat.find hex
    have hd_spec := Nat.find_spec hex
    rcases hd_spec with ⟨hd1, hd6, s, hs_eq⟩
    have hd_min : ∀ d', 1 ≤ d' → d' < d → ∀ t : Fin k, q t ≠ q (t + ⟨d' % k, Nat.mod_lt _ (by omega)⟩) := by
      intro d' hd1' hlt t heq
      exact Nat.find_min hex hlt ⟨hd1', by omega, t, heq⟩
    have hd3 : 3 ≤ d := by
      by_contra hlt
      have : d = 1 ∨ d = 2 := by omega
      rcases this with hd_eq | hd_eq
      · have hfin : (⟨d % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = 1 := by
          apply Fin.ext; simp only [hd_eq, Nat.mod_eq_of_lt (show 1 < k by omega)]
          exact (Nat.mod_eq_of_lt (show 1 < k by omega)).symm
        rw [hfin] at hs_eq; exact G.ne_of_adj (hq_adj s) hs_eq
      · have hfin : (⟨d % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = 2 := by
          apply Fin.ext; simp only [hd_eq, Nat.mod_eq_of_lt (show 2 < k by omega)]
          exact (Nat.mod_eq_of_lt (show 2 < k by omega)).symm
        rw [hfin] at hs_eq; exact hq_nb s hs_eq
    have : NeZero d := ⟨by omega⟩
    let c : Fin d → V := fun i => q (s + ⟨i.val % k, Nat.mod_lt _ (by omega)⟩)
    have hc_inj : Function.Injective c := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
      · have hdiff : (s + ⟨i.val % k, Nat.mod_lt _ (by omega)⟩) + ⟨(j.val - i.val) % k, Nat.mod_lt _ (by omega)⟩ =
            s + ⟨j.val % k, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show i.val + (j.val - i.val) = j.val by omega]
        exact hd_min (j.val - i.val) (by omega) (by have := j.isLt; omega)
          (s + ⟨i.val % k, Nat.mod_lt _ (by omega)⟩) (by rw [hdiff]; exact hij)
      · have hdiff : (s + ⟨j.val % k, Nat.mod_lt _ (by omega)⟩) + ⟨(i.val - j.val) % k, Nat.mod_lt _ (by omega)⟩ =
            s + ⟨i.val % k, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show j.val + (i.val - j.val) = i.val by omega]
        exact hd_min (i.val - j.val) (by omega) (by have := i.isLt; omega)
          (s + ⟨j.val % k, Nat.mod_lt _ (by omega)⟩) (by rw [hdiff]; exact hij.symm)
    have hc_adj : ∀ i : Fin d, G.Adj (c i) (c (i + 1)) := by
      intro i
      have h1d : ((1 : Fin d) : ℕ) = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases hilt : i.val + 1 < d
      · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1d, Nat.mod_eq_of_lt hilt]
        have hstep : (s + ⟨i.val % k, Nat.mod_lt _ (by omega)⟩) + 1 =
            s + ⟨(i + 1).val % k, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc, hsucc]; congr 1; apply Fin.ext
          rw [Fin.val_add, show ((1 : Fin k) : ℕ) = 1 by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega), Nat.mod_add_mod]
        change G.Adj (q _) (q _); rw [← hstep]; exact hq_adj _
      · have hi_last : i.val = d - 1 := by have := i.isLt; omega
        have hzero : (i + 1).val = 0 := by
          rw [Fin.val_add, h1d, hi_last, show d - 1 + 1 = d by omega, Nat.mod_self]
        have hstep : (s + ⟨i.val % k, Nat.mod_lt _ (by omega)⟩) + 1 =
            s + ⟨d % k, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add, show ((1 : Fin k) : ℕ) = 1 by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega),
            Nat.mod_add_mod, hi_last, show d - 1 + 1 = d by omega]
        have hz : (⟨(i + 1).val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = 0 := by
          apply Fin.ext; simp [hzero]
        change G.Adj (q _) (q (s + ⟨(i + 1).val % k, _⟩))
        rw [hz, add_zero, hs_eq, ← hstep]; exact hq_adj _
    exact hgirth d hd3 hd6 (polygon_copy G (by omega) c hc_inj hc_adj)

/- ### Bounding `N_16 = (cycNB G 16).card ≤ 96 * n` under girth 7, `¬C8, ¬C9, ¬C10, ¬C16` -/

private lemma no_short_walk_avoiding_root {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∀ k : ℕ, k ≤ 4 → ∀ w : Fin (k + 1) → V,
      w 0 = a → w ⟨k, by omega⟩ = b →
      (∀ i : Fin (k + 1), w i ≠ u) →
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) → False := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk4 w hw0 hwk hwu hwadj
    by_cases hk0 : k = 0
    · subst hk0; exact hab (hw0.symm.trans hwk)
    · by_cases hinj : Function.Injective w
      · have : NeZero (k + 2) := ⟨by omega⟩
        let c : Fin (k + 2) → V := fun i =>
          if h : i.val ≤ k then w ⟨i.val, by omega⟩ else u
        have hc_inj : Function.Injective c := by
          intro i j hij
          by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
          · simp only [c, hi, hj, ↓reduceDIte] at hij
            exact Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (hinj hij))
          · simp only [c, hi, hj, ↓reduceDIte] at hij
            exact absurd hij (hwu _)
          · simp only [c, hi, hj, ↓reduceDIte] at hij
            exact absurd hij.symm (hwu _)
          · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
        have hc_adj : ∀ i : Fin (k + 2), G.Adj (c i) (c (i + 1)) := by
          intro i
          have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := by change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
          by_cases hlt : i.val < k
          · have hi1 : i.val ≤ k := by omega
            have hi2 : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
            have hi2le : (i + 1).val ≤ k := by omega
            simp only [c, hi1, hi2le, ↓reduceDIte]
            have hidx : (⟨(i + 1).val, by omega⟩ : Fin (k + 1)) = (⟨i.val, hlt⟩ : Fin k).succ := Fin.ext hi2
            rw [hidx]; exact hwadj ⟨i.val, hlt⟩
          · by_cases heq : i.val = k
            · have hi1 : i.val ≤ k := by omega
              have hi2 : (i + 1).val = k + 1 := by rw [Fin.val_add, h1, heq, Nat.mod_eq_of_lt (by omega)]
              have hi2n : ¬ (i + 1).val ≤ k := by omega
              simp only [c, hi1, hi2n, ↓reduceDIte]
              have hA : (⟨i.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext heq
              rw [hA, hwk]; exact hub.symm
            · have hi_last : i.val = k + 1 := by have := i.isLt; omega
              have hi1n : ¬ i.val ≤ k := by omega
              have hi2 : (i + 1).val = 0 := by rw [Fin.val_add, h1, hi_last, Nat.mod_self]
              have hi2le : (i + 1).val ≤ k := by omega
              simp only [c, hi1n, hi2le, ↓reduceDIte]
              have hB : (⟨(i + 1).val, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hi2
              rw [hB, hw0]; exact hua
        exact hgirth (k + 2) (by omega) (by omega) (polygon_copy G (by omega) c hc_inj hc_adj)
      · unfold Function.Injective at hinj; push Not at hinj
        rcases hinj with ⟨i, j, hij, hne⟩
        have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (mt Fin.ext hne)
        -- Shorten the walk by excising the loop between min(i,j) and max(i,j)
        have hshort : ∀ (a0 b0 : Fin (k + 1)), a0.val < b0.val → w a0 = w b0 → False := by
          intro a0 b0 hlt0 hab0
          let k' := k - (b0.val - a0.val)
          have hk'lt : k' < k := by omega
          let w' : Fin (k' + 1) → V := fun t =>
            if ht : t.val ≤ a0.val then w ⟨t.val, by omega⟩ else w ⟨t.val + (b0.val - a0.val), by omega⟩
          refine ih k' hk'lt (by omega) w' ?_ ?_ ?_ ?_
          · simp only [w', Nat.zero_le, ↓reduceDIte]; exact hw0
          · by_cases hka : k' ≤ a0.val
            · simp only [w', hka, ↓reduceDIte]
              have hb0k : b0.val = k := by omega
              have h1 : (⟨k', by omega⟩ : Fin (k + 1)) = a0 := Fin.ext (by dsimp; omega)
              have h2 : b0 = ⟨k, by omega⟩ := Fin.ext hb0k
              rw [h1, hab0, h2]; exact hwk
            · simp only [w', hka, ↓reduceDIte]
              have h1 : (⟨k' + (b0.val - a0.val), by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1]; exact hwk
          · intro t; dsimp only [w']; split_ifs <;> exact hwu _
          · intro t
            by_cases ht1 : t.val < a0.val
            · have hle1 : t.val ≤ a0.val := by omega
              have hle2 : t.val + 1 ≤ a0.val := by omega
              simp only [w', Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
              exact hwadj ⟨t.val, by omega⟩
            · by_cases ht2 : t.val = a0.val
              · have hle1 : t.val ≤ a0.val := by omega
                have hle2 : ¬ t.val + 1 ≤ a0.val := by omega
                simp only [w', Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
                have hA : (⟨t.val, by omega⟩ : Fin (k + 1)) = a0 := Fin.ext ht2
                have hB : (⟨t.val + 1 + (b0.val - a0.val), by omega⟩ : Fin (k + 1)) = (⟨b0.val, by omega⟩ : Fin k).succ :=
                  Fin.ext (by dsimp; omega)
                rw [hA, hab0, hB]; exact hwadj ⟨b0.val, by omega⟩
              · have hle1 : ¬ t.val ≤ a0.val := by omega
                have hle2 : ¬ t.val + 1 ≤ a0.val := by omega
                simp only [w', Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
                have hB : (⟨t.val + 1 + (b0.val - a0.val), by omega⟩ : Fin (k + 1)) =
                    (⟨t.val + (b0.val - a0.val), by omega⟩ : Fin k).succ := Fin.ext (by dsimp; omega)
                rw [hB]; exact hwadj ⟨t.val + (b0.val - a0.val), by omega⟩
        rcases hlt with h | h
        · exact hshort i j h hij
        · exact hshort j i h hij.symm

private lemma no_c3_of_girth7 {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    {x0 x1 x2 : V} (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h20 : G.Adj x2 x0) : False := by
  have n01 := G.ne_of_adj h01; have n12 := G.ne_of_adj h12; have n20 := G.ne_of_adj h20
  let f : Fin 3 → V := ![x0, x1, x2]
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij n01 | exact absurd hij n12 | exact absurd hij n20
                    | exact absurd hij.symm n01 | exact absurd hij.symm n12 | exact absurd hij.symm n20
  have hadj : ∀ i : Fin 3, G.Adj (f i) (f (i + 1)) := by
    intro i; fin_cases i <;> simp [f] <;> assumption
  exact hgirth 3 (by omega) (by omega) (polygon_copy G (by omega) f hinj hadj)

private lemma no_c4_of_girth7 {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    {x0 x1 x2 x3 : V} (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3) (h30 : G.Adj x3 x0)
    (h02 : x0 ≠ x2) (h13 : x1 ≠ x3) : False := by
  have n01 := G.ne_of_adj h01; have n12 := G.ne_of_adj h12
  have n23 := G.ne_of_adj h23; have n30 := G.ne_of_adj h30
  let f : Fin 4 → V := ![x0, x1, x2, x3]
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij n01 | exact absurd hij n12 | exact absurd hij n23 | exact absurd hij n30
                    | exact absurd hij h02 | exact absurd hij h13
                    | exact absurd hij.symm n01 | exact absurd hij.symm n12 | exact absurd hij.symm n23 | exact absurd hij.symm n30
                    | exact absurd hij.symm h02 | exact absurd hij.symm h13
  have hadj : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)) := by
    intro i; fin_cases i <;> simp [f] <;> assumption
  exact hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) f hinj hadj)

set_option maxHeartbeats 800000 in
private lemma unique_c7_through_2path {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b)
    (p q : Fin 6 → V)
    (hp0 : p 0 = a) (hp5 : p 5 = b) (hpu : ∀ i, p i ≠ u)
    (hpadj : ∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ))
    (hpnb : ∀ i : ℕ, (hi : i + 2 ≤ 5) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩)
    (hq0 : q 0 = a) (hq5 : q 5 = b) (hqu : ∀ i, q i ≠ u)
    (hqadj : ∀ i : Fin 5, G.Adj (q i.castSucc) (q i.succ))
    (hqnb : ∀ i : ℕ, (hi : i + 2 ≤ 5) → q ⟨i, by omega⟩ ≠ q ⟨i + 2, by omega⟩) :
    p = q := by
  have hp01 : G.Adj a (p 1) := hp0 ▸ hpadj 0
  have hp12 : G.Adj (p 1) (p 2) := hpadj 1
  have hp23 : G.Adj (p 2) (p 3) := hpadj 2
  have hp34 : G.Adj (p 3) (p 4) := hpadj 3
  have hp45 : G.Adj (p 4) b := hp5 ▸ hpadj 4
  have hq01 : G.Adj a (q 1) := hq0 ▸ hqadj 0
  have hq12 : G.Adj (q 1) (q 2) := hqadj 1
  have hq23 : G.Adj (q 2) (q 3) := hqadj 2
  have hq34 : G.Adj (q 3) (q 4) := hqadj 3
  have hq45 : G.Adj (q 4) b := hq5 ▸ hqadj 4
  -- Every vertex in A-side {a, p 1, q 1, p 2, q 2} is distinct from every vertex in B-side {b, p 4, q 4, p 3, q 3}
  have hAB : ∀ x ∈ ({a, p 1, q 1, p 2, q 2} : Finset V), ∀ y ∈ ({b, p 4, q 4, p 3, q 3} : Finset V), x ≠ y := by
    intro x hx y hy hxy
    -- Each x has a walk of length <= 2 from a avoiding u; each y has a walk of length <= 2 to b avoiding u.
    -- Helper: combine walk of len k1 from a to x and walk of len k2 from x to b
    have hmk : ∀ (k1 k2 : ℕ) (w1 : Fin (k1 + 1) → V) (w2 : Fin (k2 + 1) → V),
        k1 ≤ 2 → k2 ≤ 2 → w1 0 = a → w1 ⟨k1, by omega⟩ = x → w2 0 = y → w2 ⟨k2, by omega⟩ = b →
        (∀ i, w1 i ≠ u) → (∀ i, w2 i ≠ u) →
        (∀ i : Fin k1, G.Adj (w1 i.castSucc) (w1 i.succ)) →
        (∀ i : Fin k2, G.Adj (w2 i.castSucc) (w2 i.succ)) → False := by
      intro k1 k2 w1 w2 hk1 hk2 h10 h1e h20 h2e h1u h2u h1a h2a
      let w : Fin (k1 + k2 + 1) → V := fun t =>
        if ht : t.val ≤ k1 then w1 ⟨t.val, by omega⟩ else w2 ⟨t.val - k1, by omega⟩
      refine no_short_walk_avoiding_root G hgirth hua hub hab (k1 + k2) (by omega) w ?_ ?_ ?_ ?_
      · simp only [w, Nat.zero_le, ↓reduceDIte]; exact h10
      · by_cases hk20 : k2 = 0
        · subst hk20; simp only [w, Nat.add_zero, le_refl, ↓reduceDIte]
          rw [h1e, hxy, ← h20]; exact h2e
        · have hn : ¬ k1 + k2 ≤ k1 := by omega
          simp only [w, hn, ↓reduceDIte]
          have hidx : (⟨k1 + k2 - k1, by omega⟩ : Fin (k2 + 1)) = ⟨k2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact h2e
      · intro t; dsimp only [w]; split_ifs <;> [exact h1u _; exact h2u _]
      · intro t
        by_cases ht1 : t.val < k1
        · have hle1 : t.val ≤ k1 := by omega
          have hle2 : t.val + 1 ≤ k1 := by omega
          simp only [w, Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
          exact h1a ⟨t.val, ht1⟩
        · by_cases ht2 : t.val = k1
          · have hle1 : t.val ≤ k1 := by omega
            have hle2 : ¬ t.val + 1 ≤ k1 := by omega
            simp only [w, Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
            have hA : (⟨t.val, by omega⟩ : Fin (k1 + 1)) = ⟨k1, by omega⟩ := Fin.ext ht2
            have hB : (⟨t.val + 1 - k1, by omega⟩ : Fin (k2 + 1)) = (⟨0, by omega⟩ : Fin k2).succ :=
              Fin.ext (by dsimp; omega)
            rw [hA, h1e, hxy, ← h20, hB]; exact h2a ⟨0, by omega⟩
          · have hle1 : ¬ t.val ≤ k1 := by omega
            have hle2 : ¬ t.val + 1 ≤ k1 := by omega
            simp only [w, Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
            have hB : (⟨t.val + 1 - k1, by omega⟩ : Fin (k2 + 1)) = (⟨t.val - k1, by omega⟩ : Fin k2).succ :=
              Fin.ext (by dsimp; omega)
            rw [hB]; exact h2a ⟨t.val - k1, by omega⟩
    have hwx : ∃ (k1 : ℕ) (w1 : Fin (k1 + 1) → V), k1 ≤ 2 ∧ w1 0 = a ∧ w1 ⟨k1, by omega⟩ = x ∧
        (∀ i, w1 i ≠ u) ∧ (∀ i : Fin k1, G.Adj (w1 i.castSucc) (w1 i.succ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, ![x], by omega, rfl, rfl, fun i => by fin_cases i; dsimp; exact hp0 ▸ hpu 0, fun i => Fin.elim0 i⟩
      · exact ⟨1, ![a, p 1], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hp0 ▸ hpu 0 | exact hpu 1,
          fun i => by fin_cases i; exact hp01⟩
      · exact ⟨1, ![a, q 1], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hq0 ▸ hqu 0 | exact hqu 1,
          fun i => by fin_cases i; exact hq01⟩
      · exact ⟨2, ![a, p 1, p 2], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hp0 ▸ hpu 0 | exact hpu 1 | exact hpu 2,
          fun i => by fin_cases i <;> dsimp <;> first | exact hp01 | exact hp12⟩
      · exact ⟨2, ![a, q 1, q 2], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hq0 ▸ hqu 0 | exact hqu 1 | exact hqu 2,
          fun i => by fin_cases i <;> dsimp <;> first | exact hq01 | exact hq12⟩
    have hwy : ∃ (k2 : ℕ) (w2 : Fin (k2 + 1) → V), k2 ≤ 2 ∧ w2 0 = y ∧ w2 ⟨k2, by omega⟩ = b ∧
        (∀ i, w2 i ≠ u) ∧ (∀ i : Fin k2, G.Adj (w2 i.castSucc) (w2 i.succ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, ![y], by omega, rfl, rfl, fun i => by fin_cases i; dsimp; exact hp5 ▸ hpu 5, fun i => Fin.elim0 i⟩
      · exact ⟨1, ![p 4, b], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hpu 4 | exact hp5 ▸ hpu 5,
          fun i => by fin_cases i; exact hp45⟩
      · exact ⟨1, ![q 4, b], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hqu 4 | exact hq5 ▸ hqu 5,
          fun i => by fin_cases i; exact hq45⟩
      · exact ⟨2, ![p 3, p 4, b], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hpu 3 | exact hpu 4 | exact hp5 ▸ hpu 5,
          fun i => by fin_cases i <;> dsimp <;> first | exact hp34 | exact hp45⟩
      · exact ⟨2, ![q 3, q 4, b], by omega, rfl, rfl,
          fun i => by fin_cases i <;> dsimp <;> first | exact hqu 3 | exact hqu 4 | exact hq5 ▸ hqu 5,
          fun i => by fin_cases i <;> dsimp <;> first | exact hq34 | exact hq45⟩
    rcases hwx with ⟨k1, w1, hk1, h10, h1e, h1u, h1a⟩
    rcases hwy with ⟨k2, w2, hk2, h20, h2e, h2u, h2a⟩
    exact hmk k1 k2 w1 w2 hk1 hk2 h10 h1e h20 h2e h1u h2u h1a h2a
  -- Internal distinctness in A-side and B-side
  have ha_p1 : a ≠ p 1 := G.ne_of_adj hp01
  have ha_q1 : a ≠ q 1 := G.ne_of_adj hq01
  have ha_p2 : a ≠ p 2 := hp0 ▸ hpnb 0 (by omega)
  have ha_q2 : a ≠ q 2 := hq0 ▸ hqnb 0 (by omega)
  have hp1_p2 : p 1 ≠ p 2 := G.ne_of_adj hp12
  have hq1_q2 : q 1 ≠ q 2 := G.ne_of_adj hq12
  have hp1_q2 : p 1 ≠ q 2 := fun h => no_c3_of_girth7 G hgirth hp01 (h.symm ▸ hq12.symm) hq01.symm
  have hq1_p2 : q 1 ≠ p 2 := fun h => no_c3_of_girth7 G hgirth hq01 (h.symm ▸ hp12.symm) hp01.symm
  have hb_p4 : b ≠ p 4 := (G.ne_of_adj hp45).symm
  have hb_q4 : b ≠ q 4 := (G.ne_of_adj hq45).symm
  have hb_p3 : b ≠ p 3 := (hp5 ▸ hpnb 3 (by omega)).symm
  have hb_q3 : b ≠ q 3 := (hq5 ▸ hqnb 3 (by omega)).symm
  have hp4_p3 : p 4 ≠ p 3 := (G.ne_of_adj hp34).symm
  have hq4_q3 : q 4 ≠ q 3 := (G.ne_of_adj hq34).symm
  have hp4_q3 : p 4 ≠ q 3 := fun h => no_c3_of_girth7 G hgirth hp45.symm (h.symm ▸ hq34) hq45
  have hq4_p3 : q 4 ≠ p 3 := fun h => no_c3_of_girth7 G hgirth hq45.symm (h.symm ▸ hp34) hp45
  -- Prove p 2 = q 2 ∧ p 3 = q 3
  have h23 : p 2 = q 2 ∧ p 3 = q 3 := by
    by_cases h2 : p 2 = q 2
    · refine ⟨h2, ?_⟩
      by_contra h3
      by_cases h4 : p 4 = q 4
      · exact no_c4_of_girth7 G hgirth hp23 hp34 (h4.symm ▸ hq34.symm) (h2.symm ▸ hq23.symm)
          (hAB (p 2) (by simp) (p 4) (by simp)) h3
      · let f : Fin 6 → V := ![p 2, p 3, p 4, b, q 4, q 3]
        have hinj : Function.Injective f := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
          all_goals first
            | (solve | refine absurd hij (hAB _ ?_ _ ?_) <;> simp)
            | (solve | refine absurd hij.symm (hAB _ ?_ _ ?_) <;> simp)
            | exact absurd hij h3 | exact absurd hij.symm h3
            | exact absurd hij h4 | exact absurd hij.symm h4
            | exact absurd hij hp4_p3 | exact absurd hij.symm hp4_p3
            | exact absurd hij hq4_q3 | exact absurd hij.symm hq4_q3
            | exact absurd hij hb_p4 | exact absurd hij.symm hb_p4
            | exact absurd hij hb_q4 | exact absurd hij.symm hb_q4
            | exact absurd hij hb_p3 | exact absurd hij.symm hb_p3
            | exact absurd hij hb_q3 | exact absurd hij.symm hb_q3
            | exact absurd hij hp4_q3 | exact absurd hij.symm hp4_q3
            | exact absurd hij hq4_p3 | exact absurd hij.symm hq4_p3
        have hadj : ∀ i : Fin 6, G.Adj (f i) (f (i + 1)) := by
          intro i; fin_cases i <;> simp [f]
          · exact hp23
          · exact hp34
          · exact hp45
          · exact hq45.symm
          · exact hq34.symm
          · exact h2.symm ▸ hq23.symm
        exact hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) f hinj hadj)
    · by_cases h3 : p 3 = q 3
      · exfalso
        by_cases h1 : p 1 = q 1
        · exact no_c4_of_girth7 G hgirth hp12 hp23 (h3.symm ▸ hq23.symm) (h1.symm ▸ hq12.symm)
            (hAB (p 1) (by simp) (p 3) (by simp)) h2
        · let f : Fin 6 → V := ![p 3, p 2, p 1, a, q 1, q 2]
          have hinj : Function.Injective f := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
            all_goals first
              | (solve | refine absurd hij (hAB _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hAB _ ?_ _ ?_) <;> simp)
              | exact absurd hij h2 | exact absurd hij.symm h2
              | exact absurd hij h1 | exact absurd hij.symm h1
              | exact absurd hij hp1_p2 | exact absurd hij.symm hp1_p2
              | exact absurd hij hq1_q2 | exact absurd hij.symm hq1_q2
              | exact absurd hij ha_p1 | exact absurd hij.symm ha_p1
              | exact absurd hij ha_q1 | exact absurd hij.symm ha_q1
              | exact absurd hij ha_p2 | exact absurd hij.symm ha_p2
              | exact absurd hij ha_q2 | exact absurd hij.symm ha_q2
              | exact absurd hij hp1_q2 | exact absurd hij.symm hp1_q2
              | exact absurd hij hq1_p2 | exact absurd hij.symm hq1_p2
          have hadj : ∀ i : Fin 6, G.Adj (f i) (f (i + 1)) := by
            intro i; fin_cases i <;> simp [f]
            · exact hp23.symm
            · exact hp12.symm
            · exact hp01.symm
            · exact hq01
            · exact hq12
            · exact h3.symm ▸ hq23
          exact hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) f hinj hadj)
      · exfalso
        by_cases h1 : p 1 = q 1 <;> by_cases h4 : p 4 = q 4
        · -- C6: p2 - p3 - p4 - q3 - q2 - p1
          let f : Fin 6 → V := ![p 2, p 3, p 4, q 3, q 2, p 1]
          have hinj : Function.Injective f := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
            all_goals first
              | (solve | refine absurd hij (hAB _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hAB _ ?_ _ ?_) <;> simp)
              | exact absurd hij h2 | exact absurd hij.symm h2
              | exact absurd hij h3 | exact absurd hij.symm h3
              | exact absurd hij hp1_p2 | exact absurd hij.symm hp1_p2
              | exact absurd hij hp1_q2 | exact absurd hij.symm hp1_q2
              | exact absurd hij hp4_p3 | exact absurd hij.symm hp4_p3
              | exact absurd hij hp4_q3 | exact absurd hij.symm hp4_q3
          have hadj : ∀ i : Fin 6, G.Adj (f i) (f (i + 1)) := by
            intro i; fin_cases i <;> simp [f]
            · exact hp23
            · exact hp34
            · exact h4.symm ▸ hq34.symm
            · exact hq23.symm
            · exact h1.symm ▸ hq12.symm
            · exact hp12
          exact hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) f hinj hadj)
        · -- C8: p2 - p3 - p4 - b - q4 - q3 - q2 - p1
          let f : Fin 8 → V := ![p 2, p 3, p 4, b, q 4, q 3, q 2, p 1]
          have hinj : Function.Injective f := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
            all_goals first
              | (solve | refine absurd hij (hAB _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hAB _ ?_ _ ?_) <;> simp)
              | exact absurd hij h2 | exact absurd hij.symm h2
              | exact absurd hij h3 | exact absurd hij.symm h3
              | exact absurd hij h4 | exact absurd hij.symm h4
              | exact absurd hij hp1_p2 | exact absurd hij.symm hp1_p2
              | exact absurd hij hp1_q2 | exact absurd hij.symm hp1_q2
              | exact absurd hij hp4_p3 | exact absurd hij.symm hp4_p3
              | exact absurd hij hq4_q3 | exact absurd hij.symm hq4_q3
              | exact absurd hij hp4_q3 | exact absurd hij.symm hp4_q3
              | exact absurd hij hq4_p3 | exact absurd hij.symm hq4_p3
              | exact absurd hij hb_p4 | exact absurd hij.symm hb_p4
              | exact absurd hij hb_q4 | exact absurd hij.symm hb_q4
              | exact absurd hij hb_p3 | exact absurd hij.symm hb_p3
              | exact absurd hij hb_q3 | exact absurd hij.symm hb_q3
          have hadj : ∀ i : Fin 8, G.Adj (f i) (f (i + 1)) := by
            intro i; fin_cases i <;> simp [f]
            · exact hp23
            · exact hp34
            · exact hp45
            · exact hq45.symm
            · exact hq34.symm
            · exact hq23.symm
            · exact h1.symm ▸ hq12.symm
            · exact hp12
          exact hno8 (polygon_copy G (by omega) f hinj hadj)
        · -- C8: p2 - p3 - p4 - q3 - q2 - q1 - a - p1
          let f : Fin 8 → V := ![p 2, p 3, p 4, q 3, q 2, q 1, a, p 1]
          have hinj : Function.Injective f := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
            all_goals first
              | (solve | refine absurd hij (hAB _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hAB _ ?_ _ ?_) <;> simp)
              | exact absurd hij h1 | exact absurd hij.symm h1
              | exact absurd hij h2 | exact absurd hij.symm h2
              | exact absurd hij h3 | exact absurd hij.symm h3
              | exact absurd hij hp1_p2 | exact absurd hij.symm hp1_p2
              | exact absurd hij hq1_q2 | exact absurd hij.symm hq1_q2
              | exact absurd hij hp1_q2 | exact absurd hij.symm hp1_q2
              | exact absurd hij hq1_p2 | exact absurd hij.symm hq1_p2
              | exact absurd hij ha_p1 | exact absurd hij.symm ha_p1
              | exact absurd hij ha_q1 | exact absurd hij.symm ha_q1
              | exact absurd hij ha_p2 | exact absurd hij.symm ha_p2
              | exact absurd hij ha_q2 | exact absurd hij.symm ha_q2
              | exact absurd hij hp4_p3 | exact absurd hij.symm hp4_p3
              | exact absurd hij hp4_q3 | exact absurd hij.symm hp4_q3
          have hadj : ∀ i : Fin 8, G.Adj (f i) (f (i + 1)) := by
            intro i; fin_cases i <;> simp [f]
            · exact hp23
            · exact hp34
            · exact h4.symm ▸ hq34.symm
            · exact hq23.symm
            · exact hq12.symm
            · exact hq01.symm
            · exact hp01
            · exact hp12
          exact hno8 (polygon_copy G (by omega) f hinj hadj)
        · -- C10: p2 - p3 - p4 - b - q4 - q3 - q2 - q1 - a - p1
          let f : Fin 10 → V := ![p 2, p 3, p 4, b, q 4, q 3, q 2, q 1, a, p 1]
          have hinj : Function.Injective f := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
            all_goals first
              | (solve | refine absurd hij (hAB _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hAB _ ?_ _ ?_) <;> simp)
              | exact absurd hij h1 | exact absurd hij.symm h1
              | exact absurd hij h2 | exact absurd hij.symm h2
              | exact absurd hij h3 | exact absurd hij.symm h3
              | exact absurd hij h4 | exact absurd hij.symm h4
              | exact absurd hij hp1_p2 | exact absurd hij.symm hp1_p2
              | exact absurd hij hq1_q2 | exact absurd hij.symm hq1_q2
              | exact absurd hij hp1_q2 | exact absurd hij.symm hp1_q2
              | exact absurd hij hq1_p2 | exact absurd hij.symm hq1_p2
              | exact absurd hij ha_p1 | exact absurd hij.symm ha_p1
              | exact absurd hij ha_q1 | exact absurd hij.symm ha_q1
              | exact absurd hij ha_p2 | exact absurd hij.symm ha_p2
              | exact absurd hij ha_q2 | exact absurd hij.symm ha_q2
              | exact absurd hij hp4_p3 | exact absurd hij.symm hp4_p3
              | exact absurd hij hq4_q3 | exact absurd hij.symm hq4_q3
              | exact absurd hij hp4_q3 | exact absurd hij.symm hp4_q3
              | exact absurd hij hq4_p3 | exact absurd hij.symm hq4_p3
              | exact absurd hij hb_p4 | exact absurd hij.symm hb_p4
              | exact absurd hij hb_q4 | exact absurd hij.symm hb_q4
              | exact absurd hij hb_p3 | exact absurd hij.symm hb_p3
              | exact absurd hij hb_q3 | exact absurd hij.symm hb_q3
          have hadj : ∀ i : Fin 10, G.Adj (f i) (f (i + 1)) := by
            intro i; fin_cases i <;> simp [f]
            · exact hp23
            · exact hp34
            · exact hp45
            · exact hq45.symm
            · exact hq34.symm
            · exact hq23.symm
            · exact hq12.symm
            · exact hq01.symm
            · exact hp01
            · exact hp12
          exact hno10 (polygon_copy G (by omega) f hinj hadj)
  have h1 : p 1 = q 1 := by
    by_contra hne
    exact no_c4_of_girth7 G hgirth hp01 hp12 (h23.1.symm ▸ hq12.symm) hq01.symm ha_p2 hne
  have h4 : p 4 = q 4 := by
    by_contra hne
    exact no_c4_of_girth7 G hgirth hp45.symm hp34.symm (h23.2.symm ▸ hq34) hq45 hb_p3 hne
  funext i; fin_cases i
  · exact hp0.trans hq0.symm
  · exact h1
  · exact h23.1
  · exact h23.2
  · exact h4
  · exact hp5.trans hq5.symm

private lemma cycNB_16_has_dumbbell {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno9 : ¬ cycleGraph 9 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G)
    (p : Fin 17 → V) (hp : IsCycNB G 16 p) :
    ∃ j : Fin 8,
      let q : Fin 16 → V := fun i => p ⟨i.val, by omega⟩
      let j0 : Fin 16 := ⟨j.val, by omega⟩
      q j0 = q (j0 + 7) ∧ q (j0 + 8) = q (j0 + 15) := by
  rcases hp with ⟨⟨hp0k, hpadj, hpnb⟩, hcyc⟩
  let q : Fin 16 → V := fun i => p ⟨i.val, by omega⟩
  have hq_adj : ∀ i : Fin 16, G.Adj (q i) (q (i + 1)) := by
    intro i
    have h1val : ((1 : Fin 16) : ℕ) = 1 := rfl
    by_cases hilt : i.val + 1 < 16
    · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hilt]
      change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
      simp only [hsucc]; exact hpadj i
    · have hi_last : i.val = 15 := by have := i.isLt; omega
      have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hi_last]
      change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
      simp only [hzero, hp0k]
      have := hpadj i
      have hsucc : i.succ = ⟨16, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hsucc] at this
  have hq_nb : ∀ i : Fin 16, q i ≠ q (i + 2) := by
    intro i
    have h2val : ((2 : Fin 16) : ℕ) = 2 := rfl
    by_cases hlt : i.val + 2 < 16
    · have hadd : (i + 2).val = i.val + 2 := by rw [Fin.val_add, h2val, Nat.mod_eq_of_lt hlt]
      change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
      simp only [hadd]; exact hpnb i.val (by omega)
    · by_cases heq : i.val + 2 = 16
      · have hadd : (i + 2).val = 0 := by rw [Fin.val_add, h2val, heq]
        change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
        simp only [hadd, hp0k]
        have := hpnb i.val (by omega)
        have h2 : (⟨i.val + 2, by omega⟩ : Fin 17) = ⟨16, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [h2] at this
      · have hi_last : i.val = 15 := by have := i.isLt; omega
        have hadd : (i + 2).val = 1 := by rw [Fin.val_add, h2val, hi_last]
        change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
        simp only [hadd, hi_last]
        exact (hcyc (by omega)).symm
  -- Step 1: q is not injective (¬C16), so pick shortest repeat d ∈ [1..8]
  have hninj : ¬ Function.Injective q := fun hinj => hno16 (polygon_copy G (by omega) q hinj hq_adj)
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ ∃ s : Fin 16, q s = q (s + ⟨d % 16, Nat.mod_lt _ (by omega)⟩) := by
    unfold Function.Injective at hninj; push Not at hninj
    rcases hninj with ⟨a, b, hab, hne⟩
    rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
    · by_cases hd : b.val - a.val ≤ 8
      · refine ⟨b.val - a.val, by omega, hd, a, ?_⟩
        have hfin : a + ⟨(b.val - a.val) % 16, Nat.mod_lt _ (by omega)⟩ = b := by
          apply Fin.ext; rw [Fin.val_add]; dsimp only
          rw [Nat.mod_eq_of_lt (by have := b.isLt; omega), Nat.mod_eq_of_lt (by have := b.isLt; omega)]; omega
        rw [hfin]; exact hab
      · refine ⟨16 - (b.val - a.val), by have := b.isLt; omega, by omega, b, ?_⟩
        have hfin : b + ⟨(16 - (b.val - a.val)) % 16, Nat.mod_lt _ (by omega)⟩ = a := by
          apply Fin.ext; change (b.val + (16 - (b.val - a.val)) % 16) % 16 = a.val; omega
        rw [hfin]; exact hab.symm
    · by_cases hd : a.val - b.val ≤ 8
      · refine ⟨a.val - b.val, by omega, hd, b, ?_⟩
        have hfin : b + ⟨(a.val - b.val) % 16, Nat.mod_lt _ (by omega)⟩ = a := by
          apply Fin.ext; rw [Fin.val_add]; dsimp only
          rw [Nat.mod_eq_of_lt (by have := a.isLt; omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]; omega
        rw [hfin]; exact hab.symm
      · refine ⟨16 - (a.val - b.val), by have := a.isLt; omega, by omega, a, ?_⟩
        have hfin : a + ⟨(16 - (a.val - b.val)) % 16, Nat.mod_lt _ (by omega)⟩ = b := by
          apply Fin.ext; change (a.val + (16 - (a.val - b.val)) % 16) % 16 = b.val; omega
        rw [hfin]; exact hab
  let d := Nat.find hex
  have ⟨hd1, hd8, s, hs_eq⟩ := Nat.find_spec hex
  have hd_min : ∀ d', 1 ≤ d' → d' < d → ∀ t : Fin 16, q t ≠ q (t + ⟨d' % 16, Nat.mod_lt _ (by omega)⟩) :=
    fun d' hd1' hlt t heq => Nat.find_min hex hlt ⟨hd1', by omega, t, heq⟩
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have : d = 1 ∨ d = 2 := by omega
    rcases this with hd_eq | hd_eq
    · have hfin : (⟨d % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 1 := Fin.ext (by simp [hd_eq])
      rw [hfin] at hs_eq; exact G.ne_of_adj (hq_adj s) hs_eq
    · have hfin : (⟨d % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 2 := Fin.ext (by simp [hd_eq])
      rw [hfin] at hs_eq; exact hq_nb s hs_eq
  have hd_eq7 : d = 7 := by
    by_contra hne7
    have : NeZero d := ⟨by omega⟩
    let c : Fin d → V := fun i => q (s + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩)
    have hc_inj : Function.Injective c := by
      intro i j hij; by_contra hne
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
      · have hdiff : (s + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩) + ⟨(j.val - i.val) % 16, Nat.mod_lt _ (by omega)⟩ =
            s + ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show i.val + (j.val - i.val) = j.val by omega]
        exact hd_min (j.val - i.val) (by omega) (by have := j.isLt; omega) _ (by rw [hdiff]; exact hij)
      · have hdiff : (s + ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩) + ⟨(i.val - j.val) % 16, Nat.mod_lt _ (by omega)⟩ =
            s + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show j.val + (i.val - j.val) = i.val by omega]
        exact hd_min (i.val - j.val) (by omega) (by have := i.isLt; omega) _ (by rw [hdiff]; exact hij.symm)
    have hc_adj : ∀ i : Fin d, G.Adj (c i) (c (i + 1)) := by
      intro i
      have h1d : ((1 : Fin d) : ℕ) = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases hilt : i.val + 1 < d
      · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1d, Nat.mod_eq_of_lt hilt]
        have hstep : (s + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩) + 1 =
            s + ⟨(i + 1).val % 16, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc, hsucc]; congr 1; apply Fin.ext
          rw [Fin.val_add, show ((1 : Fin 16) : ℕ) = 1 from rfl, Nat.mod_add_mod]
        change G.Adj (q _) (q _); rw [← hstep]; exact hq_adj _
      · have hi_last : i.val = d - 1 := by have := i.isLt; omega
        have hzero : (i + 1).val = 0 := by
          rw [Fin.val_add, h1d, hi_last, show d - 1 + 1 = d by omega, Nat.mod_self]
        have hstep : (s + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩) + 1 =
            s + ⟨d % 16, Nat.mod_lt _ (by omega)⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add, show ((1 : Fin 16) : ℕ) = 1 from rfl, Nat.mod_add_mod, hi_last,
            show d - 1 + 1 = d by omega]
        have hz : (⟨(i + 1).val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 0 := Fin.ext (by simp [hzero])
        change G.Adj (q _) (q (s + ⟨(i + 1).val % 16, _⟩))
        rw [hz, add_zero, hs_eq, ← hstep]; exact hq_adj _
    have hcyc_d : cycleGraph d ⊑ G := polygon_copy G (by omega) c hc_inj hc_adj
    by_cases h8 : d = 8
    · rw [h8] at hcyc_d; exact hno8 hcyc_d
    · exact hgirth d hd3 (by omega) hcyc_d
  have hs7 : q s = q (s + 7) := by
    have hfin : (⟨d % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 7 := Fin.ext (by simp [hd_eq7])
    rwa [hfin] at hs_eq
  -- Step 2: Analyze the remaining 9-walk w(t) = q(s + 7 + t) for t : Fin 9
  let w : Fin 9 → V := fun t => q (s + 7 + ⟨t.val, by omega⟩)
  have hw_adj : ∀ t : Fin 9, G.Adj (w t) (w (t + 1)) := by
    intro t
    by_cases hlt : t.val + 1 < 9
    · have hsucc : (t + 1).val = t.val + 1 := by
        rw [Fin.val_add, show ((1 : Fin 9) : ℕ) = 1 from rfl, Nat.mod_eq_of_lt hlt]
      have hstep : (s + 7 + ⟨t.val, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨(t + 1).val, by omega⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; change (t.val + 1) % 16 = (t + 1).val; rw [hsucc]; omega
      change G.Adj (q _) (q _); rw [← hstep]; exact hq_adj _
    · have ht8 : t.val = 8 := by have := t.isLt; omega
      have hz : (t + 1).val = 0 := by rw [Fin.val_add, show ((1 : Fin 9) : ℕ) = 1 from rfl, ht8]
      have h0 : w (t + 1) = q s := by
        change q (s + 7 + ⟨(t + 1).val, by omega⟩) = q s
        have hfin : (⟨(t + 1).val, by omega⟩ : Fin 16) = 0 := Fin.ext (by simp [hz])
        rw [hfin, add_zero]; exact hs7.symm
      have hstep : (s + 7 + ⟨t.val, by omega⟩ : Fin 16) + 1 = s := by
        have hfin : (⟨t.val, by omega⟩ : Fin 16) = 8 := Fin.ext (by simp [ht8])
        rw [hfin, add_assoc, add_assoc]; exact add_zero s
      rw [h0]; have := hq_adj (s + 7 + ⟨t.val, by omega⟩); rwa [hstep] at this
  have hwninj : ¬ Function.Injective w := fun hinj => hno9 (polygon_copy G (by omega) w hinj hw_adj)
  have hex2 : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 8 ∧ ∃ a : ℕ, ∃ ham : a + m ≤ 8,
      q (s + 7 + ⟨a, by omega⟩) = q (s + 7 + ⟨a + m, by omega⟩) := by
    unfold Function.Injective at hwninj; push Not at hwninj
    rcases hwninj with ⟨i, j, hij, hne⟩
    rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
    · refine ⟨j.val - i.val, by omega, by have := j.isLt; omega, i.val, by have := j.isLt; omega, ?_⟩
      simpa [w, show i.val + (j.val - i.val) = j.val by omega] using hij
    · refine ⟨i.val - j.val, by omega, by have := i.isLt; omega, j.val, by have := i.isLt; omega, ?_⟩
      simpa [w, show j.val + (i.val - j.val) = i.val by omega] using hij.symm
  let m := Nat.find hex2
  have ⟨hm1, hm8, a, ham, ha_eq⟩ := Nat.find_spec hex2
  have hm_ge7 : 7 ≤ m := by
    by_contra hlt
    have hm_min : ∀ m', 1 ≤ m' → m' < m → ∀ a', ∀ ha' : a' + m' ≤ 8,
        q (s + 7 + ⟨a', by omega⟩) ≠ q (s + 7 + ⟨a' + m', by omega⟩) :=
      fun m' hm1' hmlt a' ha' heq => Nat.find_min hex2 hmlt ⟨hm1', by omega, a', ha', heq⟩
    have hm3 : 3 ≤ m := by
      by_contra hlt3
      have : m = 1 ∨ m = 2 := by omega
      rcases this with hm_eq | hm_eq
      · have hstep : (s + 7 + ⟨a, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨a + m, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (a + 1) % 16 = a + m; omega
        rw [← hstep] at ha_eq; exact G.ne_of_adj (hq_adj _) ha_eq
      · have hstep : (s + 7 + ⟨a, by omega⟩ : Fin 16) + 2 = s + 7 + ⟨a + m, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (a + 2) % 16 = a + m; omega
        rw [← hstep] at ha_eq; exact hq_nb _ ha_eq
    have : NeZero m := ⟨by omega⟩
    let c2 : Fin m → V := fun i => q (s + 7 + ⟨a + i.val, by omega⟩)
    have hc2_inj : Function.Injective c2 := by
      intro i j hij; by_contra hne
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt' | hgt'
      · exact hm_min (j.val - i.val) (by omega) (by have := j.isLt; omega) (a + i.val) (by have := j.isLt; omega)
          (by simpa [c2, show a + i.val + (j.val - i.val) = a + j.val by omega] using hij)
      · exact hm_min (i.val - j.val) (by omega) (by have := i.isLt; omega) (a + j.val) (by have := i.isLt; omega)
          (by simpa [c2, show a + j.val + (i.val - j.val) = a + i.val by omega] using hij.symm)
    have hc2_adj : ∀ i : Fin m, G.Adj (c2 i) (c2 (i + 1)) := by
      intro i
      have h1m : ((1 : Fin m) : ℕ) = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases hilt : i.val + 1 < m
      · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1m, Nat.mod_eq_of_lt hilt]
        have hstep : (s + 7 + ⟨a + i.val, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨a + (i + 1).val, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (a + i.val + 1) % 16 = a + (i + 1).val; rw [hsucc]; omega
        change G.Adj (q _) (q _); rw [← hstep]; exact hq_adj _
      · have hi_last : i.val = m - 1 := by have := i.isLt; omega
        have hzero : (i + 1).val = 0 := by
          rw [Fin.val_add, h1m, hi_last, show m - 1 + 1 = m by omega, Nat.mod_self]
        have hstep : (s + 7 + ⟨a + i.val, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨a + m, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (a + i.val + 1) % 16 = a + m; omega
        change G.Adj (q _) (q (s + 7 + ⟨a + (i + 1).val, by omega⟩))
        simp only [hzero, Nat.add_zero]; rw [ha_eq, ← hstep]; exact hq_adj _
    exact hgirth m hm3 (by omega) (polygon_copy G (by omega) c2 hc2_inj hc2_adj)
  -- Since 7 ≤ m ≤ 8 and a + m ≤ 8: (a, m) ∈ {(0, 8), (0, 7), (1, 7)}
  have h8_15 : q (s + 8) = q (s + 15) := by
    have hcases : (a = 0 ∧ m = 8) ∨ (a = 0 ∧ m = 7) ∨ (a = 1 ∧ m = 7) := by omega
    rcases hcases with ⟨rfl, hm_eq⟩ | ⟨rfl, hm_eq⟩ | ⟨rfl, hm_eq⟩
    · have h1 : (s + 7 + ⟨0, by omega⟩ : Fin 16) = s + 7 := add_zero _
      have h2 : (s + 7 + ⟨0 + m, by omega⟩ : Fin 16) = s + 15 := by
        rw [add_assoc]; congr 1; apply Fin.ext; change (7 + (0 + m)) % 16 = 15; omega
      rw [h1, h2] at ha_eq
      have hadj15 : G.Adj (q (s + 15)) (q s) := by
        have hstep : (s + 15 : Fin 16) + 1 = s := by rw [add_assoc]; exact add_zero s
        have := hq_adj (s + 15); rwa [hstep] at this
      exact absurd (ha_eq.symm.trans hs7.symm) (G.ne_of_adj hadj15)
    · have h1 : (s + 7 + ⟨0, by omega⟩ : Fin 16) = s + 7 := add_zero _
      have h2 : (s + 7 + ⟨0 + m, by omega⟩ : Fin 16) = s + 14 := by
        rw [add_assoc]; congr 1; apply Fin.ext; change (7 + (0 + m)) % 16 = 14; omega
      rw [h1, h2] at ha_eq
      have hstep : (s + 14 : Fin 16) + 2 = s := by rw [add_assoc]; exact add_zero s
      exact absurd (ha_eq.symm.trans hs7.symm) (by have := hq_nb (s + 14); rwa [hstep] at this)
    · have h1 : (s + 7 + ⟨1, by omega⟩ : Fin 16) = s + 8 := by rw [add_assoc]; rfl
      have h2 : (s + 7 + ⟨1 + m, by omega⟩ : Fin 16) = s + 15 := by
        rw [add_assoc]; congr 1; apply Fin.ext; change (7 + (1 + m)) % 16 = 15; omega
      rwa [h1, h2] at ha_eq
  -- Shift s into Fin 8 by replacing s with s + 8 if s.val ≥ 8
  by_cases hs8 : s.val < 8
  · refine ⟨⟨s.val, hs8⟩, ?_⟩
    have hj0 : (⟨s.val, by omega⟩ : Fin 16) = s := Fin.ext rfl
    exact ⟨by change q ⟨s.val, _⟩ = q (⟨s.val, _⟩ + 7); rw [hj0]; exact hs7,
           by change q (⟨s.val, _⟩ + 8) = q (⟨s.val, _⟩ + 15); rw [hj0]; exact h8_15⟩
  · refine ⟨⟨s.val - 8, by have := s.isLt; omega⟩, ?_⟩
    have hj0 : (⟨s.val - 8, by omega⟩ : Fin 16) = s + 8 := by
      apply Fin.ext; change s.val - 8 = (s.val + 8) % 16; omega
    have h1 : (s + 8 : Fin 16) + 7 = s + 15 := by rw [add_assoc]; rfl
    have h2 : (s + 8 : Fin 16) + 8 = s := by rw [add_assoc]; exact add_zero s
    have h3 : (s + 8 : Fin 16) + 15 = s + 7 := by rw [add_assoc]; rfl
    exact ⟨by change q ⟨s.val - 8, _⟩ = q (⟨s.val - 8, _⟩ + 7); rw [hj0, h1]; exact h8_15,
           by change q (⟨s.val - 8, _⟩ + 8) = q (⟨s.val - 8, _⟩ + 15); rw [hj0, h2, h3]; exact hs7⟩

private lemma cycNB_16_card_le_96_mul_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno9 : ¬ cycleGraph 9 ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G) :
    (cycNB G 16).card ≤ 96 * Fintype.card V := by
  let S : Finset (Fin 8 × V × V × V × V) :=
    (Finset.univ : Finset (Fin 8)).biUnion fun j =>
      (Finset.univ : Finset V).biUnion fun u =>
        (G.neighborFinset u).biUnion fun w =>
          ((G.neighborFinset u).erase w).biUnion fun a =>
            ((G.neighborFinset w).erase u).image fun b => (j, u, w, a, b)
  have hS_card : S.card ≤ 96 * Fintype.card V := by
    calc S.card
        ≤ ∑ _j : Fin 8,
            ((Finset.univ : Finset V).biUnion fun u =>
              (G.neighborFinset u).biUnion fun w =>
                ((G.neighborFinset u).erase w).biUnion fun a =>
                  ((G.neighborFinset w).erase u).image fun b => (_j, u, w, a, b)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V,
            ((G.neighborFinset u).biUnion fun w =>
              ((G.neighborFinset u).erase w).biUnion fun a =>
                ((G.neighborFinset w).erase u).image fun b => (_j, u, w, a, b)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u,
            (((G.neighborFinset u).erase w).biUnion fun a =>
              ((G.neighborFinset w).erase u).image fun b => (_j, u, w, a, b)).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u, ∑ _a ∈ (G.neighborFinset u).erase w,
            (((G.neighborFinset w).erase u).image fun b => (_j, u, w, _a, b)).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u, ∑ _a ∈ (G.neighborFinset u).erase w, 2 := by
            refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun _ _ => ?_
            have huw : u ∈ G.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset G w u).mpr ((SimpleGraph.mem_neighborFinset G u w).mp hw).symm
            calc (((G.neighborFinset w).erase u).image _).card
                ≤ ((G.neighborFinset w).erase u).card := Finset.card_image_le
              _ = 2 := by rw [Finset.card_erase_of_mem huw, card_neighborFinset_eq_degree, hdeg w]
      _ = 96 * Fintype.card V := by
            have hinner : ∀ u : V, ∑ w ∈ G.neighborFinset u, ∑ _a ∈ (G.neighborFinset u).erase w, (2 : ℕ) = 12 := by
              intro u
              have h1 : ∀ w ∈ G.neighborFinset u, ∑ _a ∈ (G.neighborFinset u).erase w, (2 : ℕ) = 4 := by
                intro w hw
                rw [Finset.sum_const, Finset.card_erase_of_mem hw, card_neighborFinset_eq_degree, hdeg u]
                rfl
              rw [Finset.sum_congr rfl h1, Finset.sum_const, card_neighborFinset_eq_degree, hdeg u]
              rfl
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
  -- Helper: extract q, hq_adj, hq_nb for any p ∈ cycNB G 16
  let mkQ : (Fin 17 → V) → (Fin 16 → V) := fun p i => p ⟨i.val, by omega⟩
  have hQ_props : ∀ p ∈ cycNB G 16,
      (∀ i : Fin 16, G.Adj (mkQ p i) (mkQ p (i + 1))) ∧ (∀ i : Fin 16, mkQ p i ≠ mkQ p (i + 2)) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨⟨hp0k, hpadj, hpnb⟩, hcyc⟩
    constructor
    · intro i
      have h1val : ((1 : Fin 16) : ℕ) = 1 := rfl
      by_cases hilt : i.val + 1 < 16
      · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hilt]
        change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
        simp only [hsucc]; exact hpadj i
      · have hi_last : i.val = 15 := by have := i.isLt; omega
        have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hi_last]
        change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
        simp only [hzero, hp0k]
        have := hpadj i
        have hsucc : i.succ = ⟨16, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hsucc] at this
    · intro i
      have h2val : ((2 : Fin 16) : ℕ) = 2 := rfl
      by_cases hlt : i.val + 2 < 16
      · have hadd : (i + 2).val = i.val + 2 := by rw [Fin.val_add, h2val, Nat.mod_eq_of_lt hlt]
        change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
        simp only [hadd]; exact hpnb i.val (by omega)
      · by_cases heq : i.val + 2 = 16
        · have hadd : (i + 2).val = 0 := by rw [Fin.val_add, h2val, heq]
          change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
          simp only [hadd, hp0k]
          have := hpnb i.val (by omega)
          have h2 : (⟨i.val + 2, by omega⟩ : Fin 17) = ⟨16, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [h2] at this
        · have hi_last : i.val = 15 := by have := i.isLt; omega
          have hadd : (i + 2).val = 1 := by rw [Fin.val_add, h2val, hi_last]
          change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
          simp only [hadd, hi_last]
          exact (hcyc (by omega)).symm
  -- Choose j(p) : Fin 8 for each p ∈ cycNB G 16
  let jOf : (Fin 17 → V) → Fin 8 := fun p =>
    if h : IsCycNB G 16 p then
      Classical.choose (cycNB_16_has_dumbbell G hgirth hno8 hno9 hno16 p h)
    else 0
  have hjOf_spec : ∀ p ∈ cycNB G 16,
      let j0 : Fin 16 := ⟨(jOf p).val, by omega⟩
      mkQ p j0 = mkQ p (j0 + 7) ∧ mkQ p (j0 + 8) = mkQ p (j0 + 15) := by
    intro p hp
    have hcyc : IsCycNB G 16 p := (Finset.mem_filter.mp hp).2
    have hspec := Classical.choose_spec (cycNB_16_has_dumbbell G hgirth hno8 hno9 hno16 p hcyc)
    have hjeq : (⟨(jOf p).val, by omega⟩ : Fin 16) = ⟨(Classical.choose (cycNB_16_has_dumbbell G hgirth hno8 hno9 hno16 p hcyc)).val, by omega⟩ := by
      apply Fin.ext; dsimp only [jOf]; rw [dif_pos hcyc]
    dsimp only; rw [hjeq]; exact hspec
  let Φ : (Fin 17 → V) → Fin 8 × V × V × V × V := fun p =>
    let j := jOf p
    let j0 : Fin 16 := ⟨j.val, by omega⟩
    (j, mkQ p j0, mkQ p (j0 + 8), mkQ p (j0 + 1), mkQ p (j0 + 9))
  -- Φ maps cycNB G 16 into S
  have hΦ_mem : ∀ p ∈ cycNB G 16, Φ p ∈ S := by
    intro p hp
    have ⟨hq_adj, hq_nb⟩ := hQ_props p hp
    have ⟨h07, h815⟩ := hjOf_spec p hp
    set j := jOf p
    set j0 : Fin 16 := ⟨j.val, by omega⟩
    have huw : G.Adj (mkQ p j0) (mkQ p (j0 + 8)) := by
      rw [h07]; have : (j0 + 7 : Fin 16) + 1 = j0 + 8 := by rw [add_assoc]; rfl
      rw [← this]; exact hq_adj _
    have hua : G.Adj (mkQ p j0) (mkQ p (j0 + 1)) := hq_adj j0
    have haw : mkQ p (j0 + 1) ≠ mkQ p (j0 + 8) := by
      rw [h815]
      have : (j0 + 15 : Fin 16) + 2 = j0 + 1 := by rw [add_assoc]; rfl
      exact fun heq => hq_nb (j0 + 15) (by rw [this]; exact heq.symm)
    have hwb : G.Adj (mkQ p (j0 + 8)) (mkQ p (j0 + 9)) := by
      have : (j0 + 8 : Fin 16) + 1 = j0 + 9 := by rw [add_assoc]; rfl
      rw [← this]; exact hq_adj _
    have hbu : mkQ p (j0 + 9) ≠ mkQ p j0 := by
      rw [h07]
      have : (j0 + 7 : Fin 16) + 2 = j0 + 9 := by rw [add_assoc]; rfl
      exact fun heq => hq_nb (j0 + 7) (by rw [this]; exact heq.symm)
    simp only [S, Φ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨j, mkQ p j0, mkQ p (j0 + 8), huw, mkQ p (j0 + 1), ⟨haw, hua⟩, mkQ p (j0 + 9), ⟨hbu, hwb⟩, rfl⟩
  -- Φ is injective on cycNB G 16!
  have hΦ_inj : Set.InjOn Φ (cycNB G 16 : Set (Fin 17 → V)) := by
    intro p1 hp1 p2 hp2 heq
    have hp1' : p1 ∈ cycNB G 16 := hp1
    have hp2' : p2 ∈ cycNB G 16 := hp2
    have ⟨hq1_adj, hq1_nb⟩ := hQ_props p1 hp1'
    have ⟨hq2_adj, hq2_nb⟩ := hQ_props p2 hp2'
    have ⟨h1_07, h1_815⟩ := hjOf_spec p1 hp1'
    have ⟨h2_07, h2_815⟩ := hjOf_spec p2 hp2'
    have hj : jOf p1 = jOf p2 := congrArg Prod.fst heq
    set j0 : Fin 16 := ⟨(jOf p1).val, by omega⟩
    have hj2 : (⟨(jOf p2).val, by omega⟩ : Fin 16) = j0 := Fin.ext (by dsimp only [j0]; exact congrArg Fin.val hj.symm)
    have hu : mkQ p1 j0 = mkQ p2 j0 := by
      have := congrArg (fun x => x.2.1) heq; dsimp only [Φ] at this; rwa [hj2] at this
    have hw : mkQ p1 (j0 + 8) = mkQ p2 (j0 + 8) := by
      have := congrArg (fun x => x.2.2.1) heq; dsimp only [Φ] at this; rwa [hj2] at this
    have ha : mkQ p1 (j0 + 1) = mkQ p2 (j0 + 1) := by
      have := congrArg (fun x => x.2.2.2.1) heq; dsimp only [Φ] at this; rwa [hj2] at this
    have hb : mkQ p1 (j0 + 9) = mkQ p2 (j0 + 9) := by
      have := congrArg (fun x => x.2.2.2.2) heq; dsimp only [Φ] at this; rwa [hj2] at this
    rw [hj2] at h2_07 h2_815
    -- Helper: unique third neighbor of a degree-3 vertex
    have hthird : ∀ (x y1 y2 z1 z2 : V),
        G.Adj x y1 → G.Adj x y2 → G.Adj x z1 → G.Adj x z2 →
        y1 ≠ y2 → z1 ≠ y1 → z1 ≠ y2 → z2 ≠ y1 → z2 ≠ y2 → z1 = z2 := by
      intro x y1 y2 z1 z2 hxy1 hxy2 hxz1 hxz2 hy12 hz11 hz12 hz21 hz22
      by_contra hz12'
      have hsub : ({y1, y2, z1, z2} : Finset V) ⊆ G.neighborFinset x := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G x _).mpr ‹_›
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hy12, hz11.symm, hz21.symm]),
          Finset.card_insert_of_notMem (by simp [hz12.symm, hz22.symm]),
          Finset.card_pair hz12', card_neighborFinset_eq_degree, hdeg x] at hcard
      omega
    -- Helper: inside a C7 subwalk (q s = q(s+7)), the internal vertices q(s+1)..q(s+6) are ≠ q s and q(s+1) ≠ q(s+6)
    have hc7_props : ∀ (q : Fin 16 → V),
        (∀ i : Fin 16, G.Adj (q i) (q (i + 1))) → (∀ i : Fin 16, q i ≠ q (i + 2)) →
        ∀ s : Fin 16, q s = q (s + 7) →
        (∀ t : Fin 6, q (s + ⟨t.val + 1, by omega⟩) ≠ q s) ∧ q (s + 1) ≠ q (s + 6) := by
      intro q hqa hqn s hs7
      -- Any equality q(s + a) = q(s + b) with 0 ≤ a < b ≤ 6 gives a shorter cycle of length ≤ 6!
      have hne_all : ∀ (a b : ℕ) (hab : a < b) (hb6 : b ≤ 6), q (s + ⟨a, by omega⟩) ≠ q (s + ⟨b, by omega⟩) := by
        intro a b hab hb6 heq
        have hex' : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 6 ∧ ∃ a0 : ℕ, ∃ ha0d : a0 + d ≤ 6,
            q (s + ⟨a0, by omega⟩) = q (s + ⟨a0 + d, by omega⟩) :=
          ⟨b - a, by omega, by omega, a, by omega, by simpa [show a + (b - a) = b by omega] using heq⟩
        let d := Nat.find hex'
        have ⟨hd1, hd6, a0, ha0d, ha0eq⟩ := Nat.find_spec hex'
        have hd_min : ∀ d', 1 ≤ d' → d' < d → ∀ a', ∀ ha' : a' + d' ≤ 6,
            q (s + ⟨a', by omega⟩) ≠ q (s + ⟨a' + d', by omega⟩) :=
          fun d' h1 hlt a' ha' h => Nat.find_min hex' hlt ⟨h1, by omega, a', ha', h⟩
        have hd3 : 3 ≤ d := by
          by_contra hlt3
          have : d = 1 ∨ d = 2 := by omega
          rcases this with hd_eq | hd_eq
          · have hst : (s + ⟨a0, by omega⟩ : Fin 16) + 1 = s + ⟨a0 + d, by omega⟩ := by
              rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (a0 + 1) % 16 = a0 + d; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [← hst] at ha0eq; exact G.ne_of_adj (hqa _) ha0eq
          · have hst : (s + ⟨a0, by omega⟩ : Fin 16) + 2 = s + ⟨a0 + d, by omega⟩ := by
              rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (a0 + 2) % 16 = a0 + d; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [← hst] at ha0eq; exact hqn _ ha0eq
        have : NeZero d := ⟨by omega⟩
        let c : Fin d → V := fun i => q (s + ⟨a0 + i.val, by omega⟩)
        have hcinj : Function.Injective c := by
          intro i j hij; by_contra hne
          rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
          · exact hd_min (j.val - i.val) (by omega) (by have := j.isLt; omega) (a0 + i.val) (by have := j.isLt; omega)
              (by simpa [c, show a0 + i.val + (j.val - i.val) = a0 + j.val by omega] using hij)
          · exact hd_min (i.val - j.val) (by omega) (by have := i.isLt; omega) (a0 + j.val) (by have := i.isLt; omega)
              (by simpa [c, show a0 + j.val + (i.val - j.val) = a0 + i.val by omega] using hij.symm)
        have hcadj : ∀ i : Fin d, G.Adj (c i) (c (i + 1)) := by
          intro i
          have h1d : ((1 : Fin d) : ℕ) = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
          by_cases hilt : i.val + 1 < d
          · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1d, Nat.mod_eq_of_lt hilt]
            have hst : (s + ⟨a0 + i.val, by omega⟩ : Fin 16) + 1 = s + ⟨a0 + (i + 1).val, by omega⟩ := by
              rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (a0 + i.val + 1) % 16 = a0 + (i + 1).val; rw [hsucc, Nat.mod_eq_of_lt (by omega)]; omega
            change G.Adj (q _) (q _); rw [← hst]; exact hqa _
          · have hi_last : i.val = d - 1 := by have := i.isLt; omega
            have hz : (i + 1).val = 0 := by rw [Fin.val_add, h1d, hi_last, show d - 1 + 1 = d by omega, Nat.mod_self]
            have hst : (s + ⟨a0 + i.val, by omega⟩ : Fin 16) + 1 = s + ⟨a0 + d, by omega⟩ := by
              rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (a0 + i.val + 1) % 16 = a0 + d; rw [Nat.mod_eq_of_lt (by omega)]; omega
            change G.Adj (q _) (q (s + ⟨a0 + (i + 1).val, by omega⟩))
            simp only [hz, Nat.add_zero]; rw [ha0eq, ← hst]; exact hqa _
        exact hgirth d hd3 hd6 (polygon_copy G (by omega) c hcinj hcadj)
      refine ⟨fun t => ?_, hne_all 1 6 (by omega) (by omega)⟩
      exact (hne_all 0 (t.val + 1) (by omega) (by omega)).symm.imp (by rw [show (⟨0, by omega⟩ : Fin 16) = 0 from rfl, add_zero]; exact id)
    -- Apply hthird to get mkQ p1 (j0 + 6) = mkQ p2 (j0 + 6) and mkQ p1 (j0 + 14) = mkQ p2 (j0 + 14)
    have ⟨hc1_u, h1_16⟩ := hc7_props (mkQ p1) hq1_adj hq1_nb j0 h1_07
    have ⟨hc2_u, h2_16⟩ := hc7_props (mkQ p2) hq2_adj hq2_nb j0 h2_07
    have ⟨hc1_w, h1_914⟩ := hc7_props (mkQ p1) hq1_adj hq1_nb (j0 + 8) (by simpa [add_assoc] using h1_815)
    have ⟨hc2_w, h2_914⟩ := hc7_props (mkQ p2) hq2_adj hq2_nb (j0 + 8) (by simpa [add_assoc] using h2_815)
    have huw1 : G.Adj (mkQ p1 j0) (mkQ p1 (j0 + 8)) := by
      rw [h1_07]; have : (j0 + 7 : Fin 16) + 1 = j0 + 8 := by rw [add_assoc]; rfl
      rw [← this]; exact hq1_adj _
    have h6_eq : mkQ p1 (j0 + 6) = mkQ p2 (j0 + 6) := by
      refine hthird (mkQ p1 j0) (mkQ p1 (j0 + 8)) (mkQ p1 (j0 + 1)) (mkQ p1 (j0 + 6)) (mkQ p2 (j0 + 6))
        huw1 (hq1_adj j0) ?_ ?_ ?_ ?_ h1_16.symm ?_ ?_
      · rw [h1_07]; have : (j0 + 6 : Fin 16) + 1 = j0 + 7 := by rw [add_assoc]; rfl
        rw [← this]; exact (hq1_adj _).symm
      · rw [hu, h2_07]; have : (j0 + 6 : Fin 16) + 1 = j0 + 7 := by rw [add_assoc]; rfl
        rw [← this]; exact (hq2_adj _).symm
      · rw [h1_815]; have : (j0 + 15 : Fin 16) + 2 = j0 + 1 := by rw [add_assoc]; rfl
        exact fun h => hq1_nb (j0 + 15) (by rw [this]; exact h)
      · have : (j0 + 6 : Fin 16) + 2 = j0 + 8 := by rw [add_assoc]; rfl
        exact fun h => hq1_nb (j0 + 6) (by rw [this]; exact h)
      · rw [hw]; have : (j0 + 6 : Fin 16) + 2 = j0 + 8 := by rw [add_assoc]; rfl
        exact fun h => hq2_nb (j0 + 6) (by rw [this]; exact h)
      · rw [ha]; exact h2_16.symm
    have h14_eq : mkQ p1 (j0 + 14) = mkQ p2 (j0 + 14) := by
      refine hthird (mkQ p1 (j0 + 8)) (mkQ p1 j0) (mkQ p1 (j0 + 9)) (mkQ p1 (j0 + 14)) (mkQ p2 (j0 + 14))
        huw1.symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have : (j0 + 8 : Fin 16) + 1 = j0 + 9 := by rw [add_assoc]; rfl
        rw [← this]; exact hq1_adj _
      · rw [h1_815]; have : (j0 + 14 : Fin 16) + 1 = j0 + 15 := by rw [add_assoc]; rfl
        rw [← this]; exact (hq1_adj _).symm
      · rw [hw, h2_815]; have : (j0 + 14 : Fin 16) + 1 = j0 + 15 := by rw [add_assoc]; rfl
        rw [← this]; exact (hq2_adj _).symm
      · rw [h1_07]; have : (j0 + 7 : Fin 16) + 2 = j0 + 9 := by rw [add_assoc]; rfl
        exact fun h => hq1_nb (j0 + 7) (by rw [this]; exact h)
      · have : (j0 + 14 : Fin 16) + 2 = j0 := by rw [add_assoc]; exact add_zero j0
        exact fun h => hq1_nb (j0 + 14) (by rw [this]; exact h)
      · exact Ne.symm (by simpa [add_assoc] using h1_914)
      · rw [hu]; have : (j0 + 14 : Fin 16) + 2 = j0 := by rw [add_assoc]; exact add_zero j0
        exact fun h => hq2_nb (j0 + 14) (by rw [this]; exact h)
      · rw [hb]; exact Ne.symm (by simpa [add_assoc] using h2_914)
    -- Apply unique_c7_through_2path to both C7 halves!
    have hhalf1 : (fun t : Fin 6 => mkQ p1 (j0 + ⟨t.val + 1, by omega⟩)) =
                  (fun t : Fin 6 => mkQ p2 (j0 + ⟨t.val + 1, by omega⟩)) := by
      refine unique_c7_through_2path G hgirth hno8 hno10 (hq1_adj j0)
        (by rw [h1_07]; have h67 : (j0 + 6 : Fin 16) + 1 = j0 + 7 := add_assoc j0 6 1; rw [← h67]; exact (hq1_adj (j0 + 6)).symm)
        h1_16 _ _ rfl rfl hc1_u ?_ ?_ ha.symm h6_eq.symm (fun t => hu.symm ▸ hc2_u t) ?_ ?_
      · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (j0 + ⟨i.val + 1, by omega⟩ : Fin 16) + 1 = j0 + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1 + 1) % 16 = i.val + 1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq1_adj _
      · intro i hi; have : (j0 + ⟨i + 1, by omega⟩ : Fin 16) + 2 = j0 + ⟨i + 2 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i + 1 + 2) % 16 = i + 2 + 1; exact Nat.mod_eq_of_lt (by omega)
        change mkQ p1 _ ≠ mkQ p1 _; rw [← this]; exact hq1_nb _
      · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (j0 + ⟨i.val + 1, by omega⟩ : Fin 16) + 1 = j0 + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1 + 1) % 16 = i.val + 1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq2_adj _
      · intro i hi; have : (j0 + ⟨i + 1, by omega⟩ : Fin 16) + 2 = j0 + ⟨i + 2 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i + 1 + 2) % 16 = i + 2 + 1; exact Nat.mod_eq_of_lt (by omega)
        change mkQ p2 _ ≠ mkQ p2 _; rw [← this]; exact hq2_nb _
    have hhalf2 : (fun t : Fin 6 => mkQ p1 (j0 + 8 + ⟨t.val + 1, by omega⟩)) =
                  (fun t : Fin 6 => mkQ p2 (j0 + 8 + ⟨t.val + 1, by omega⟩)) := by
      refine unique_c7_through_2path G hgirth hno8 hno10
        (u := mkQ p1 (j0 + 8)) (a := mkQ p1 (j0 + 8 + 1)) (b := mkQ p1 (j0 + 8 + 6))
        (hq1_adj (j0 + 8))
        (by rw [h1_815]; have h145 : (j0 + 8 + 6 : Fin 16) + 1 = j0 + 15 := (by rw [add_assoc, add_assoc]; rfl); rw [← h145]; exact (hq1_adj (j0 + 8 + 6)).symm)
        h1_914 _ _ rfl rfl hc1_w ?_ ?_
        (by change mkQ p2 (j0 + 8 + 1) = mkQ p1 (j0 + 8 + 1); rw [add_assoc]; exact hb.symm)
        (by change mkQ p2 (j0 + 8 + 6) = mkQ p1 (j0 + 8 + 6); rw [add_assoc]; exact h14_eq.symm)
        (fun t => hw.symm ▸ hc2_w t) ?_ ?_
      · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (j0 + 8 + ⟨i.val + 1, by omega⟩ : Fin 16) + 1 = j0 + 8 + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1 + 1) % 16 = i.val + 1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq1_adj _
      · intro i hi; have : (j0 + 8 + ⟨i + 1, by omega⟩ : Fin 16) + 2 = j0 + 8 + ⟨i + 2 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i + 1 + 2) % 16 = i + 2 + 1; exact Nat.mod_eq_of_lt (by omega)
        change mkQ p1 _ ≠ mkQ p1 _; rw [← this]; exact hq1_nb _
      · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (j0 + 8 + ⟨i.val + 1, by omega⟩ : Fin 16) + 1 = j0 + 8 + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1 + 1) % 16 = i.val + 1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq2_adj _
      · intro i hi; have : (j0 + 8 + ⟨i + 1, by omega⟩ : Fin 16) + 2 = j0 + 8 + ⟨i + 2 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i + 1 + 2) % 16 = i + 2 + 1; exact Nat.mod_eq_of_lt (by omega)
        change mkQ p2 _ ≠ mkQ p2 _; rw [← this]; exact hq2_nb _
    have hq_eq : ∀ k : Fin 16, mkQ p1 k = mkQ p2 k := by
      intro k
      have hk : k = j0 + (k - j0) := (add_sub_cancel j0 k).symm
      rw [hk]
      generalize k - j0 = d
      fin_cases d
      · simpa using hu
      · exact congrFun hhalf1 0
      · exact congrFun hhalf1 1
      · exact congrFun hhalf1 2
      · exact congrFun hhalf1 3
      · exact congrFun hhalf1 4
      · exact congrFun hhalf1 5
      · change mkQ p1 (j0 + 7) = mkQ p2 (j0 + 7); rw [← h1_07, ← h2_07]; exact hu
      · exact hw
      · simpa [add_assoc] using congrFun hhalf2 0
      · simpa [add_assoc] using congrFun hhalf2 1
      · simpa [add_assoc] using congrFun hhalf2 2
      · simpa [add_assoc] using congrFun hhalf2 3
      · simpa [add_assoc] using congrFun hhalf2 4
      · simpa [add_assoc] using congrFun hhalf2 5
      · change mkQ p1 (j0 + 15) = mkQ p2 (j0 + 15); rw [← h1_815, ← h2_815]; exact hw
    funext i
    by_cases hilt : i.val < 16
    · exact hq_eq ⟨i.val, hilt⟩
    · have hi16 : i = ⟨16, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi16]
      have h10 := (Finset.mem_filter.mp hp1').2.1.1
      have h20 := (Finset.mem_filter.mp hp2').2.1.1
      rw [← h10, ← h20]; exact hq_eq 0
  calc (cycNB G 16).card = ((cycNB G 16).image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ S.card := Finset.card_le_card fun x hx => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hΦ_mem p hp
    _ ≤ 96 * Fintype.card V := hS_card

/-! ### Polynomial `p(x)` certificate and integer-rounding trace bound -/

private lemma cycNB_14_card_le_48_mul_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (hno14 : ¬ cycleGraph 14 ⊑ G) :
    (cycNB G 14).card ≤ 48 * Fintype.card V := by
  let mkQ : (Fin 15 → V) → (Fin 14 → V) := fun p i => p ⟨i.val, by omega⟩
  have hQ_props : ∀ p ∈ cycNB G 14,
      (∀ i : Fin 14, G.Adj (mkQ p i) (mkQ p (i + 1))) ∧ (∀ i : Fin 14, mkQ p i ≠ mkQ p (i + 2)) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨⟨hp0k, hpadj, hpnb⟩, hcyc⟩
    constructor
    · intro i
      have h1val : ((1 : Fin 14) : ℕ) = 1 := rfl
      by_cases hilt : i.val + 1 < 14
      · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hilt]
        change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
        simp only [hsucc]; exact hpadj i
      · have hi_last : i.val = 13 := by have := i.isLt; omega
        have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hi_last]
        change G.Adj (p ⟨i.val, by omega⟩) (p ⟨(i + 1).val, by omega⟩)
        simp only [hzero, hp0k]
        have := hpadj i
        have hsucc : i.succ = ⟨14, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hsucc] at this
    · intro i
      have h2val : ((2 : Fin 14) : ℕ) = 2 := rfl
      by_cases hlt : i.val + 2 < 14
      · have hadd : (i + 2).val = i.val + 2 := by rw [Fin.val_add, h2val, Nat.mod_eq_of_lt hlt]
        change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
        simp only [hadd]; exact hpnb i.val (by omega)
      · by_cases heq : i.val + 2 = 14
        · have hadd : (i + 2).val = 0 := by rw [Fin.val_add, h2val, heq]
          change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
          simp only [hadd, hp0k]
          have := hpnb i.val (by omega)
          have h2 : (⟨i.val + 2, by omega⟩ : Fin 15) = ⟨14, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [h2] at this
        · have hi_last : i.val = 13 := by have := i.isLt; omega
          have hadd : (i + 2).val = 1 := by rw [Fin.val_add, h2val, hi_last]
          change p ⟨i.val, by omega⟩ ≠ p ⟨(i + 2).val, by omega⟩
          simp only [hadd, hi_last]
          exact (hcyc (by omega)).symm
  -- Helper: unique third neighbor of a degree-3 vertex
  have hthird : ∀ (x y1 y2 z1 z2 : V),
      G.Adj x y1 → G.Adj x y2 → G.Adj x z1 → G.Adj x z2 →
      y1 ≠ y2 → z1 ≠ y1 → z1 ≠ y2 → z2 ≠ y1 → z2 ≠ y2 → z1 = z2 := by
    intro x y1 y2 z1 z2 hxy1 hxy2 hxz1 hxz2 hy12 hz11 hz12 hz21 hz22
    by_contra hz12'
    have hsub : ({y1, y2, z1, z2} : Finset V) ⊆ G.neighborFinset x := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G x _).mpr ‹_›
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hy12, hz11.symm, hz21.symm]),
        Finset.card_insert_of_notMem (by simp [hz12.symm, hz22.symm]),
        Finset.card_pair hz12', card_neighborFinset_eq_degree, hdeg x] at hcard
    omega
  -- Helper: inside a C7 subwalk (q s = q(s+7)), internal vertices ≠ q s and q(s+1) ≠ q(s+6)
  have hc7_props : ∀ (q : Fin 14 → V),
      (∀ i : Fin 14, G.Adj (q i) (q (i + 1))) → (∀ i : Fin 14, q i ≠ q (i + 2)) →
      ∀ s : Fin 14, q s = q (s + 7) →
      (∀ t : Fin 6, q (s + ⟨t.val + 1, by omega⟩) ≠ q s) ∧ q (s + 1) ≠ q (s + 6) := by
    intro q hqa hqn s hs7
    have hno_rep : ∀ (a b : ℕ) (hab : a < b) (hb6 : b ≤ 6), q (s + ⟨a, by omega⟩) ≠ q (s + ⟨b, by omega⟩) := by
      intro a b hab hb6 heq
      have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 6 ∧ ∃ x : ℕ, ∃ hxm : x + m ≤ 6,
          q (s + ⟨x, by omega⟩) = q (s + ⟨x + m, by omega⟩) :=
        ⟨b - a, by omega, by omega, a, by omega, by simpa [show a + (b - a) = b by omega] using heq⟩
      let m := Nat.find hex
      have ⟨hm1, hm6, x, hxm, hx_eq⟩ := Nat.find_spec hex
      have hm_min : ∀ m', 1 ≤ m' → m' < m → ∀ x' (hxm' : x' + m' ≤ 6),
          q (s + ⟨x', by omega⟩) ≠ q (s + ⟨x' + m', by omega⟩) :=
        fun m' hm1' hmlt x' hxm' heq' => Nat.find_min hex hmlt ⟨hm1', by omega, x', hxm', heq'⟩
      have hm3 : 3 ≤ m := by
        by_contra hlt3
        have h12 : m = 1 ∨ m = 2 := by omega
        rcases h12 with hm_eq | hm_eq
        · have hs1 : (s + ⟨x, by omega⟩ : Fin 14) + 1 = s + ⟨x + m, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (x + 1) % 14 = x + m; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [← hs1] at hx_eq; exact G.ne_of_adj (hqa _) hx_eq
        · have hs2 : (s + ⟨x, by omega⟩ : Fin 14) + 2 = s + ⟨x + m, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (x + 2) % 14 = x + m; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [← hs2] at hx_eq; exact hqn _ hx_eq
      have : NeZero m := ⟨by omega⟩
      let f : Fin m → V := fun i => q (s + ⟨x + i.val, by omega⟩)
      have hf_inj : Function.Injective f := by
        intro i j hij; by_contra hne
        rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
        · exact hm_min (j.val - i.val) (by omega) (by have := j.isLt; omega) (x + i.val) (by have := j.isLt; omega)
            (by simpa [f, show x + i.val + (j.val - i.val) = x + j.val by omega] using hij)
        · exact hm_min (i.val - j.val) (by omega) (by have := i.isLt; omega) (x + j.val) (by have := i.isLt; omega)
            (by simpa [f, show x + j.val + (i.val - j.val) = x + i.val by omega] using hij.symm)
      have hf_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := by
        intro i
        have h1m : ((1 : Fin m) : ℕ) = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
        by_cases hilt : i.val + 1 < m
        · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1m, Nat.mod_eq_of_lt hilt]
          have hstep : (s + ⟨x + i.val, by omega⟩ : Fin 14) + 1 = s + ⟨x + (i + 1).val, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (x + i.val + 1) % 14 = x + (i + 1).val; rw [hsucc]; omega
          change G.Adj (q _) (q _); rw [← hstep]; exact hqa _
        · have hi_last : i.val = m - 1 := by have := i.isLt; omega
          have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1m, hi_last, show m - 1 + 1 = m by omega, Nat.mod_self]
          have hstep : (s + ⟨x + i.val, by omega⟩ : Fin 14) + 1 = s + ⟨x + m, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (x + i.val + 1) % 14 = x + m; omega
          change G.Adj (q _) (q (s + ⟨x + (i + 1).val, by omega⟩))
          simp only [hzero, Nat.add_zero]; rw [hx_eq, ← hstep]; exact hqa _
      exact hgirth m hm3 hm6 (polygon_copy G (by omega) f hf_inj hf_adj)
    refine ⟨fun t => by simpa using (hno_rep 0 (t.val + 1) (by omega) (by have := t.isLt; omega)).symm, ?_⟩
    exact hno_rep 1 6 (by omega) (by omega)
  -- Helper: if q(s) = q(s+7) and q(s+1) = q(s+8) and q(s+6) = q(s+13), then q is period-7 (doubled C7)!
  have hperiod7 : ∀ (q : Fin 14 → V),
      (∀ i : Fin 14, G.Adj (q i) (q (i + 1))) → (∀ i : Fin 14, q i ≠ q (i + 2)) →
      ∀ s : Fin 14, q s = q (s + 7) → q (s + 1) = q (s + 8) → q (s + 6) = q (s + 13) →
      ∀ i : Fin 14, q i = q (i + 7) := by
    intro q hqa hqn s hs0 hs1 hs6
    have ⟨hcu1, h16⟩ := hc7_props q hqa hqn s hs0
    have hs7 : q (s + 7) = q (s + 7 + 7) := by rw [add_assoc]; simpa using hs0.symm
    have ⟨hcu2, _⟩ := hc7_props q hqa hqn (s + 7) hs7
    have hhalf : (fun t : Fin 6 => q (s + ⟨t.val + 1, by omega⟩)) =
                 (fun t : Fin 6 => q (s + 7 + ⟨t.val + 1, by omega⟩)) := by
      refine unique_c7_through_2path G hgirth hno8 hno10 (hqa s)
        (by rw [hs0]; have h67 : (s + 6 : Fin 14) + 1 = s + 7 := add_assoc s 6 1; rw [← h67]; exact (hqa (s + 6)).symm)
        h16 _ _ rfl rfl hcu1 ?_ ?_
        (by change q (s + 7 + 1) = q (s + 1); rw [add_assoc]; exact hs1.symm)
        (by change q (s + 7 + 6) = q (s + 6); rw [add_assoc]; exact hs6.symm)
        (fun t => hs0.symm ▸ hcu2 t) ?_ ?_
      · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (s + ⟨i.val + 1, by omega⟩ : Fin 14) + 1 = s + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
        rw [← this]; exact hqa _
      · intro i hi
        have : (s + ⟨i + 1, by omega⟩ : Fin 14) + 2 = s + ⟨i + 2 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
        change q _ ≠ q _; rw [← this]; exact hqn _
      · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (s + 7 + ⟨i.val + 1, by omega⟩ : Fin 14) + 1 = s + 7 + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
        rw [← this]; exact hqa _
      · intro i hi
        have : (s + 7 + ⟨i + 1, by omega⟩ : Fin 14) + 2 = s + 7 + ⟨i + 2 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
        change q _ ≠ q _; rw [← this]; exact hqn _
    intro i
    have hi : i = s + (i - s) := (add_sub_cancel s i).symm
    rw [hi]
    generalize i - s = d
    fin_cases d
    · simpa using hs0
    · simpa [add_assoc] using congrFun hhalf 0
    · simpa [add_assoc] using congrFun hhalf 1
    · simpa [add_assoc] using congrFun hhalf 2
    · simpa [add_assoc] using congrFun hhalf 3
    · simpa [add_assoc] using congrFun hhalf 4
    · simpa [add_assoc] using congrFun hhalf 5
    · simpa [add_assoc] using hs0.symm
    · simpa [add_assoc] using (congrFun hhalf 0).symm
    · simpa [add_assoc] using (congrFun hhalf 1).symm
    · simpa [add_assoc] using (congrFun hhalf 2).symm
    · simpa [add_assoc] using (congrFun hhalf 3).symm
    · simpa [add_assoc] using (congrFun hhalf 4).symm
    · simpa [add_assoc] using (congrFun hhalf 5).symm
  -- Every p ∈ cycNB G 14 is either period-7 (so q 0 = q 7 ∧ q 1 = q 8 ∧ q 6 = q 13)
  -- or has s : Fin 7 with q s0 = q (s0 + 7) ∧ q (s0 + 1) = q (s0 + 8) ∧ q (s0 + 6) ≠ q (s0 + 13).
  have hclassify : ∀ p ∈ cycNB G 14,
      (∀ i : Fin 14, mkQ p i = mkQ p (i + 7)) ∨
      ∃ s : Fin 7,
        let s0 : Fin 14 := ⟨s.val, by omega⟩
        mkQ p s0 = mkQ p (s0 + 7) ∧ mkQ p (s0 + 1) = mkQ p (s0 + 8) ∧ mkQ p (s0 + 6) ≠ mkQ p (s0 + 13) := by
    intro p hp
    have ⟨hqa, hqn⟩ := hQ_props p hp
    let q := mkQ p
    -- q is non-injective by ¬C14
    have hninj : ¬ Function.Injective q := fun hinj => hno14 (polygon_copy G (by omega) q hinj hqa)
    have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ t : Fin 14, q t = q (t + ⟨d % 14, Nat.mod_lt _ (by omega)⟩) := by
      unfold Function.Injective at hninj; push Not at hninj
      rcases hninj with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
      · by_cases hd : b.val - a.val ≤ 7
        · refine ⟨b.val - a.val, by omega, hd, a, ?_⟩
          have hfin : a + ⟨(b.val - a.val) % 14, Nat.mod_lt _ (by omega)⟩ = b := by
            apply Fin.ext; change (a.val + (b.val - a.val) % 14) % 14 = b.val; omega
          rw [hfin]; exact hab
        · refine ⟨14 - (b.val - a.val), by have := b.isLt; omega, by omega, b, ?_⟩
          have hfin : b + ⟨(14 - (b.val - a.val)) % 14, Nat.mod_lt _ (by omega)⟩ = a := by
            apply Fin.ext; change (b.val + (14 - (b.val - a.val)) % 14) % 14 = a.val; omega
          rw [hfin]; exact hab.symm
      · by_cases hd : a.val - b.val ≤ 7
        · refine ⟨a.val - b.val, by omega, hd, b, ?_⟩
          have hfin : b + ⟨(a.val - b.val) % 14, Nat.mod_lt _ (by omega)⟩ = a := by
            apply Fin.ext; change (b.val + (a.val - b.val) % 14) % 14 = a.val; omega
          rw [hfin]; exact hab.symm
        · refine ⟨14 - (a.val - b.val), by have := a.isLt; omega, by omega, a, ?_⟩
          have hfin : a + ⟨(14 - (a.val - b.val)) % 14, Nat.mod_lt _ (by omega)⟩ = b := by
            apply Fin.ext; change (a.val + (14 - (a.val - b.val)) % 14) % 14 = b.val; omega
          rw [hfin]; exact hab
    let d := Nat.find hex
    have ⟨hd1, hd7, t, ht_eq⟩ := Nat.find_spec hex
    have hd_min : ∀ d', 1 ≤ d' → d' < d → ∀ u : Fin 14, q u ≠ q (u + ⟨d' % 14, Nat.mod_lt _ (by omega)⟩) :=
      fun d' hd1' hlt u heq => Nat.find_min hex hlt ⟨hd1', by omega, u, heq⟩
    have hd3 : 3 ≤ d := by
      by_contra hlt
      have : d = 1 ∨ d = 2 := by omega
      rcases this with hd_eq | hd_eq
      · have hfin : (⟨d % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 1 := Fin.ext (by simp [hd_eq])
        rw [hfin] at ht_eq; exact G.ne_of_adj (hqa t) ht_eq
      · have hfin : (⟨d % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 2 := Fin.ext (by simp [hd_eq])
        rw [hfin] at ht_eq; exact hqn t ht_eq
    have hd_eq7 : d = 7 := by
      by_contra hne7
      have : NeZero d := ⟨by omega⟩
      let c : Fin d → V := fun i => q (t + ⟨i.val % 14, Nat.mod_lt _ (by omega)⟩)
      have hc_inj : Function.Injective c := by
        intro i j hij; by_contra hne
        rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
        · have hdiff : (t + ⟨i.val % 14, Nat.mod_lt _ (by omega)⟩) + ⟨(j.val - i.val) % 14, Nat.mod_lt _ (by omega)⟩ =
              t + ⟨j.val % 14, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext
            rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show i.val + (j.val - i.val) = j.val by omega]
          exact hd_min (j.val - i.val) (by omega) (by have := j.isLt; omega) _ (by rw [hdiff]; exact hij)
        · have hdiff : (t + ⟨j.val % 14, Nat.mod_lt _ (by omega)⟩) + ⟨(i.val - j.val) % 14, Nat.mod_lt _ (by omega)⟩ =
              t + ⟨i.val % 14, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext
            rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show j.val + (i.val - j.val) = i.val by omega]
          exact hd_min (i.val - j.val) (by omega) (by have := i.isLt; omega) _ (by rw [hdiff]; exact hij.symm)
      have hc_adj : ∀ i : Fin d, G.Adj (c i) (c (i + 1)) := by
        intro i
        have h1d : ((1 : Fin d) : ℕ) = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
        by_cases hilt : i.val + 1 < d
        · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1d, Nat.mod_eq_of_lt hilt]
          have hstep : (t + ⟨i.val % 14, Nat.mod_lt _ (by omega)⟩) + 1 =
              t + ⟨(i + 1).val % 14, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc, hsucc]; congr 1; apply Fin.ext
            rw [Fin.val_add, show ((1 : Fin 14) : ℕ) = 1 from rfl, Nat.mod_add_mod]
          change G.Adj (q _) (q _); rw [← hstep]; exact hqa _
        · have hi_last : i.val = d - 1 := by have := i.isLt; omega
          have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1d, hi_last, show d - 1 + 1 = d by omega, Nat.mod_self]
          have hstep : (t + ⟨i.val % 14, Nat.mod_lt _ (by omega)⟩) + 1 = t + ⟨d % 14, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext
            rw [Fin.val_add, show ((1 : Fin 14) : ℕ) = 1 from rfl, Nat.mod_add_mod, hi_last, show d - 1 + 1 = d by omega]
          have hz : (⟨(i + 1).val % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 0 := Fin.ext (by simp [hzero])
          change G.Adj (q _) (q (t + ⟨(i + 1).val % 14, _⟩))
          rw [hz, add_zero, ht_eq, ← hstep]; exact hqa _
      exact hgirth d hd3 (by omega) (polygon_copy G (by omega) c hc_inj hc_adj)
    have ht7 : q t = q (t + 7) := by
      have hfin : (⟨d % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 7 := Fin.ext (by simp [hd_eq7])
      rwa [hfin] at ht_eq
    -- By degree 3 at q t = q (t + 7), either q(t+1) = q(t+8) or q(t+6) = q(t+13)
    have hadj_a1 : G.Adj (q t) (q (t + 1)) := hqa t
    have hadj_b1 : G.Adj (q t) (q (t + 6)) := by
      rw [ht7]; have : (t + 6 : Fin 14) + 1 = t + 7 := add_assoc t 6 1; rw [← this]; exact (hqa _).symm
    have hadj_a2 : G.Adj (q t) (q (t + 8)) := by
      rw [ht7]; have : (t + 7 : Fin 14) + 1 = t + 8 := add_assoc t 7 1; rw [← this]; exact hqa _
    have hadj_b2 : G.Adj (q t) (q (t + 13)) := by
      have hstep : (t + 13 : Fin 14) + 1 = t := by rw [add_assoc]; exact add_zero t
      have := (hqa (t + 13)).symm; rwa [hstep] at this
    have h_a1_b1 : q (t + 1) ≠ q (t + 6) := (hc7_props q hqa hqn t ht7).2
    have h_a2_b2 : q (t + 8) ≠ q (t + 13) := by
      have := (hc7_props q hqa hqn (t + 7) (by rw [add_assoc]; simpa using ht7.symm)).2
      simpa [add_assoc] using this
    have h_b1_a2 : q (t + 6) ≠ q (t + 8) := by
      have : (t + 6 : Fin 14) + 2 = t + 8 := add_assoc t 6 2; rw [← this]; exact hqn _
    have h_b2_a1 : q (t + 13) ≠ q (t + 1) := by
      have : (t + 13 : Fin 14) + 2 = t + 1 := add_assoc t 13 2; rw [← this]; exact hqn _
    have hor : q (t + 1) = q (t + 8) ∨ q (t + 6) = q (t + 13) := by
      by_contra hnor; push Not at hnor
      have hsub : ({q (t + 1), q (t + 6), q (t + 8), q (t + 13)} : Finset V) ⊆ G.neighborFinset (q t) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [h_a1_b1, hnor.1, h_b2_a1.symm]),
          Finset.card_insert_of_notMem (by simp [h_b1_a2, hnor.2]),
          Finset.card_pair h_a2_b2, card_neighborFinset_eq_degree, hdeg (q t)] at hcard
      omega
    -- Helper: given u : Fin 14 with q u = q (u + 7) and q (u + 1) = q (u + 8), conclude!
    have hfrom_edge : ∀ u : Fin 14, q u = q (u + 7) → q (u + 1) = q (u + 8) →
        (∀ i : Fin 14, q i = q (i + 7)) ∨
        ∃ s : Fin 7, let s0 : Fin 14 := ⟨s.val, by omega⟩
          q s0 = q (s0 + 7) ∧ q (s0 + 1) = q (s0 + 8) ∧ q (s0 + 6) ≠ q (s0 + 13) := by
      intro u hu0 hu1
      by_cases hu6 : q (u + 6) = q (u + 13)
      · exact Or.inl (hperiod7 q hqa hqn u hu0 hu1 hu6)
      · right
        by_cases hu7 : u.val < 7
        · refine ⟨⟨u.val, hu7⟩, ?_⟩
          have heq : (⟨u.val, by omega⟩ : Fin 14) = u := Fin.ext rfl
          exact ⟨by dsimp only; rw [heq]; exact hu0, by dsimp only; rw [heq]; exact hu1, by dsimp only; rw [heq]; exact hu6⟩
        · refine ⟨⟨u.val - 7, by have := u.isLt; omega⟩, ?_⟩
          have heq : (⟨u.val - 7, by omega⟩ : Fin 14) = u + 7 := by
            apply Fin.ext; change u.val - 7 = (u.val + 7) % 14; omega
          dsimp only; rw [heq]
          refine ⟨by rw [add_assoc]; simpa using hu0.symm,
                  by rw [add_assoc, add_assoc]; simpa using hu1.symm,
                  by rw [add_assoc, add_assoc]; simpa using Ne.symm hu6⟩
    rcases hor with he1 | he6
    · exact hfrom_edge t ht7 he1
    · exact hfrom_edge (t + 6) (by rw [add_assoc]; exact he6) (by rw [add_assoc, add_assoc, show (6 : Fin 14) + 1 = 7 by decide, show (6 : Fin 14) + 8 = 0 by decide, add_zero]; exact ht7.symm)
  -- Partition cycNB G 14 into A (period-7, card ≤ 6n) and B (distinct C7s sharing an edge, card ≤ 42n)
  let A := (cycNB G 14).filter fun p => ∀ i : Fin 14, mkQ p i = mkQ p (i + 7)
  let B := (cycNB G 14).filter fun p => ¬ (∀ i : Fin 14, mkQ p i = mkQ p (i + 7))
  have hpart : (cycNB G 14).card = A.card + B.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- Bound A.card ≤ 6 * n via ΦA(p) = (q 0, q 1, q 6)
  have hA_card : A.card ≤ 6 * Fintype.card V := by
    let SA : Finset (V × V × V) :=
      (Finset.univ : Finset V).biUnion fun u =>
        (G.neighborFinset u).biUnion fun a =>
          ((G.neighborFinset u).erase a).image fun b => (u, a, b)
    have hSA : SA.card ≤ 6 * Fintype.card V := by
      calc SA.card
          ≤ ∑ u : V, ((G.neighborFinset u).biUnion fun a =>
              ((G.neighborFinset u).erase a).image fun b => (u, a, b)).card := Finset.card_biUnion_le
        _ ≤ ∑ u : V, ∑ a ∈ G.neighborFinset u,
              (((G.neighborFinset u).erase a).image fun b => (u, a, b)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ u : V, ∑ a ∈ G.neighborFinset u, 2 := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a ha => ?_
              calc (((G.neighborFinset u).erase a).image _).card
                  ≤ ((G.neighborFinset u).erase a).card := Finset.card_image_le
                _ = 2 := by rw [Finset.card_erase_of_mem ha, card_neighborFinset_eq_degree, hdeg u]
        _ = 6 * Fintype.card V := by
              have h1 : ∀ u : V, ∑ _a ∈ G.neighborFinset u, (2 : ℕ) = 6 := fun u => by
                rw [Finset.sum_const, card_neighborFinset_eq_degree, hdeg u]; rfl
              simp_rw [h1, Finset.sum_const, Finset.card_univ]; ring
    let ΦA : (Fin 15 → V) → V × V × V := fun p => (mkQ p 0, mkQ p 1, mkQ p 6)
    have hmem : ∀ p ∈ A, ΦA p ∈ SA := by
      intro p hp
      have hp14 := (Finset.mem_filter.mp hp).1
      have hper := (Finset.mem_filter.mp hp).2
      have ⟨hqa, hqn⟩ := hQ_props p hp14
      have h07 : mkQ p 0 = mkQ p 7 := hper 0
      have hua : G.Adj (mkQ p 0) (mkQ p 1) := hqa 0
      have hub : G.Adj (mkQ p 0) (mkQ p 6) := by
        rw [h07]; exact (hqa 6).symm
      have hab : mkQ p 6 ≠ mkQ p 1 := Ne.symm (hc7_props (mkQ p) hqa hqn 0 h07).2
      simp only [SA, ΦA, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨mkQ p 0, mkQ p 1, hua, mkQ p 6, ⟨hab, hub⟩, rfl⟩
    have hinj : Set.InjOn ΦA (A : Set (Fin 15 → V)) := by
      intro p1 hp1 p2 hp2 heq
      have hp1' := (Finset.mem_filter.mp hp1).1
      have hper1 := (Finset.mem_filter.mp hp1).2
      have hp2' := (Finset.mem_filter.mp hp2).1
      have hper2 := (Finset.mem_filter.mp hp2).2
      have ⟨hqa1, hqn1⟩ := hQ_props p1 hp1'
      have ⟨hqa2, hqn2⟩ := hQ_props p2 hp2'
      have hu : mkQ p1 0 = mkQ p2 0 := congrArg Prod.fst heq
      have ha : mkQ p1 1 = mkQ p2 1 := congrArg (fun x => x.2.1) heq
      have hb : mkQ p1 6 = mkQ p2 6 := congrArg (fun x => x.2.2) heq
      have ⟨hcu1, h16⟩ := hc7_props (mkQ p1) hqa1 hqn1 0 (hper1 0)
      have ⟨hcu2, _⟩ := hc7_props (mkQ p2) hqa2 hqn2 0 (hper2 0)
      have hhalf : (fun t : Fin 6 => mkQ p1 ⟨t.val + 1, by omega⟩) =
                   (fun t : Fin 6 => mkQ p2 ⟨t.val + 1, by omega⟩) := by
        refine unique_c7_through_2path G hgirth hno8 hno10 (hqa1 0)
          (by rw [hper1 0]; exact (hqa1 6).symm) h16 _ _ rfl rfl
          (by simpa using hcu1) ?_ ?_ ha.symm hb.symm
          (fun t => by simpa [hu] using hcu2 t) ?_ ?_
        · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (⟨i.val + 1, by omega⟩ : Fin 14) + 1 = ⟨i.val + 1 + 1, by omega⟩ := by
            apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
          rw [← this]; exact hqa1 _
        · intro i hi
          have : (⟨i + 1, by omega⟩ : Fin 14) + 2 = ⟨i + 2 + 1, by omega⟩ := by
            apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
          change mkQ p1 _ ≠ mkQ p1 _; rw [← this]; exact hqn1 _
        · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (⟨i.val + 1, by omega⟩ : Fin 14) + 1 = ⟨i.val + 1 + 1, by omega⟩ := by
            apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
          rw [← this]; exact hqa2 _
        · intro i hi
          have : (⟨i + 1, by omega⟩ : Fin 14) + 2 = ⟨i + 2 + 1, by omega⟩ := by
            apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
          change mkQ p2 _ ≠ mkQ p2 _; rw [← this]; exact hqn2 _
      have hq_eq : ∀ k : Fin 14, mkQ p1 k = mkQ p2 k := by
        intro k
        fin_cases k
        · exact hu
        · exact congrFun hhalf 0
        · exact congrFun hhalf 1
        · exact congrFun hhalf 2
        · exact congrFun hhalf 3
        · exact congrFun hhalf 4
        · exact congrFun hhalf 5
        · change mkQ p1 (0 + 7) = mkQ p2 (0 + 7); rw [← hper1 0, ← hper2 0]; exact hu
        · change mkQ p1 (1 + 7) = mkQ p2 (1 + 7); rw [← hper1 1, ← hper2 1]; exact congrFun hhalf 0
        · change mkQ p1 (2 + 7) = mkQ p2 (2 + 7); rw [← hper1 2, ← hper2 2]; exact congrFun hhalf 1
        · change mkQ p1 (3 + 7) = mkQ p2 (3 + 7); rw [← hper1 3, ← hper2 3]; exact congrFun hhalf 2
        · change mkQ p1 (4 + 7) = mkQ p2 (4 + 7); rw [← hper1 4, ← hper2 4]; exact congrFun hhalf 3
        · change mkQ p1 (5 + 7) = mkQ p2 (5 + 7); rw [← hper1 5, ← hper2 5]; exact congrFun hhalf 4
        · change mkQ p1 (6 + 7) = mkQ p2 (6 + 7); rw [← hper1 6, ← hper2 6]; exact congrFun hhalf 5
      funext i
      by_cases hi : i.val < 14
      · exact hq_eq ⟨i.val, hi⟩
      · have hi14 : i = ⟨14, by decide⟩ := Fin.ext (by change i.val = 14; have := i.isLt; omega)
        subst hi14
        rw [← (Finset.mem_filter.mp hp1').2.1.1, ← (Finset.mem_filter.mp hp2').2.1.1]
        exact hq_eq 0
    calc A.card = (A.image ΦA).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ SA.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
      _ ≤ 6 * Fintype.card V := hSA
  -- Bound B.card ≤ 42 * n via ΦB(p) = (s, q s0, q (s0 + 1), q (s0 + 6))
  have hB_card : B.card ≤ 42 * Fintype.card V := by
    let SB : Finset (Fin 7 × V × V × V) :=
      (Finset.univ : Finset (Fin 7)).biUnion fun s =>
        (Finset.univ : Finset V).biUnion fun u =>
          (G.neighborFinset u).biUnion fun a =>
            ((G.neighborFinset u).erase a).image fun b => (s, u, a, b)
    have hSB : SB.card ≤ 42 * Fintype.card V := by
      calc SB.card
          ≤ ∑ _s : Fin 7, ((Finset.univ : Finset V).biUnion fun u =>
              (G.neighborFinset u).biUnion fun a =>
                ((G.neighborFinset u).erase a).image fun b => (_s, u, a, b)).card := Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin 7, ∑ u : V, ((G.neighborFinset u).biUnion fun a =>
              ((G.neighborFinset u).erase a).image fun b => (_s, u, a, b)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin 7, ∑ u : V, ∑ a ∈ G.neighborFinset u,
              (((G.neighborFinset u).erase a).image fun b => (_s, u, a, b)).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin 7, ∑ u : V, ∑ a ∈ G.neighborFinset u, 2 := by
              refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a ha => ?_
              calc (((G.neighborFinset u).erase a).image _).card
                  ≤ ((G.neighborFinset u).erase a).card := Finset.card_image_le
                _ = 2 := by rw [Finset.card_erase_of_mem ha, card_neighborFinset_eq_degree, hdeg u]
        _ = 42 * Fintype.card V := by
              have h1 : ∀ u : V, ∑ _a ∈ G.neighborFinset u, (2 : ℕ) = 6 := fun u => by
                rw [Finset.sum_const, card_neighborFinset_eq_degree, hdeg u]; rfl
              simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    have hB_ex : ∀ p ∈ B, ∃ s : Fin 7,
        let s0 : Fin 14 := ⟨s.val, by omega⟩
        mkQ p s0 = mkQ p (s0 + 7) ∧ mkQ p (s0 + 1) = mkQ p (s0 + 8) ∧ mkQ p (s0 + 6) ≠ mkQ p (s0 + 13) := by
      intro p hp
      rcases hclassify p (Finset.mem_filter.mp hp).1 with hper | hex
      · exact absurd hper (Finset.mem_filter.mp hp).2
      · exact hex
    let sOf : (Fin 15 → V) → Fin 7 := fun p => if h : p ∈ B then Classical.choose (hB_ex p h) else 0
    have hsOf_spec : ∀ p ∈ B,
        let s0 : Fin 14 := ⟨(sOf p).val, by omega⟩
        mkQ p s0 = mkQ p (s0 + 7) ∧ mkQ p (s0 + 1) = mkQ p (s0 + 8) ∧ mkQ p (s0 + 6) ≠ mkQ p (s0 + 13) := by
      intro p hp
      have hspec := Classical.choose_spec (hB_ex p hp)
      have hseq : (⟨(sOf p).val, by omega⟩ : Fin 14) = ⟨(Classical.choose (hB_ex p hp)).val, by omega⟩ := by
        apply Fin.ext; dsimp only [sOf]; rw [dif_pos hp]
      dsimp only; rw [hseq]; exact hspec
    let ΦB : (Fin 15 → V) → Fin 7 × V × V × V := fun p =>
      let s := sOf p
      let s0 : Fin 14 := ⟨s.val, by omega⟩
      (s, mkQ p s0, mkQ p (s0 + 1), mkQ p (s0 + 6))
    have hmem : ∀ p ∈ B, ΦB p ∈ SB := by
      intro p hp
      have ⟨hqa, hqn⟩ := hQ_props p (Finset.mem_filter.mp hp).1
      have ⟨hs0, _, _⟩ := hsOf_spec p hp
      set s := sOf p
      set s0 : Fin 14 := ⟨s.val, by omega⟩
      have hua : G.Adj (mkQ p s0) (mkQ p (s0 + 1)) := hqa s0
      have hub : G.Adj (mkQ p s0) (mkQ p (s0 + 6)) := by
        rw [hs0]; have : (s0 + 6 : Fin 14) + 1 = s0 + 7 := add_assoc s0 6 1; rw [← this]; exact (hqa _).symm
      have hab : mkQ p (s0 + 6) ≠ mkQ p (s0 + 1) := Ne.symm (hc7_props (mkQ p) hqa hqn s0 hs0).2
      simp only [SB, ΦB, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨s, mkQ p s0, mkQ p (s0 + 1), hua, mkQ p (s0 + 6), ⟨hab, hub⟩, rfl⟩
    have hinj : Set.InjOn ΦB (B : Set (Fin 15 → V)) := by
      intro p1 hp1 p2 hp2 heq
      have hp1' : p1 ∈ B := hp1
      have hp2' : p2 ∈ B := hp2
      have ⟨hqa1, hqn1⟩ := hQ_props p1 (Finset.mem_filter.mp hp1').1
      have ⟨hqa2, hqn2⟩ := hQ_props p2 (Finset.mem_filter.mp hp2').1
      have ⟨h1_0, h1_1, h1_6⟩ := hsOf_spec p1 hp1'
      have ⟨h2_0, h2_1, h2_6⟩ := hsOf_spec p2 hp2'
      have hs : sOf p1 = sOf p2 := congrArg Prod.fst heq
      set s0 : Fin 14 := ⟨(sOf p1).val, by omega⟩
      have hs2 : (⟨(sOf p2).val, by omega⟩ : Fin 14) = s0 := Fin.ext (by dsimp only [s0]; exact congrArg Fin.val hs.symm)
      have hu : mkQ p1 s0 = mkQ p2 s0 := by
        have := congrArg (fun x => x.2.1) heq; dsimp only [ΦB] at this; rwa [hs2] at this
      have ha : mkQ p1 (s0 + 1) = mkQ p2 (s0 + 1) := by
        have := congrArg (fun x => x.2.2.1) heq; dsimp only [ΦB] at this; rwa [hs2] at this
      have hb : mkQ p1 (s0 + 6) = mkQ p2 (s0 + 6) := by
        have := congrArg (fun x => x.2.2.2) heq; dsimp only [ΦB] at this; rwa [hs2] at this
      rw [hs2] at h2_0 h2_1 h2_6
      have ⟨hcu1, h1_16⟩ := hc7_props (mkQ p1) hqa1 hqn1 s0 h1_0
      have ⟨hcu2, _⟩ := hc7_props (mkQ p2) hqa2 hqn2 s0 h2_0
      have ⟨hcw1, h1_813⟩ := hc7_props (mkQ p1) hqa1 hqn1 (s0 + 7) (by rw [add_assoc]; simpa using h1_0.symm)
      have ⟨hcw2, _⟩ := hc7_props (mkQ p2) hqa2 hqn2 (s0 + 7) (by rw [add_assoc]; simpa using h2_0.symm)
      have h13_eq : mkQ p1 (s0 + 13) = mkQ p2 (s0 + 13) := by
        refine hthird (mkQ p1 s0) (mkQ p1 (s0 + 1)) (mkQ p1 (s0 + 6)) (mkQ p1 (s0 + 13)) (mkQ p2 (s0 + 13))
          (hqa1 s0)
          (by rw [h1_0]; have : (s0 + 6 : Fin 14) + 1 = s0 + 7 := add_assoc s0 6 1; rw [← this]; exact (hqa1 _).symm)
          (by have hstep : (s0 + 13 : Fin 14) + 1 = s0 := by rw [add_assoc]; exact add_zero s0
              have := (hqa1 (s0 + 13)).symm; rwa [hstep] at this)
          (by rw [hu]; have hstep : (s0 + 13 : Fin 14) + 1 = s0 := by rw [add_assoc]; exact add_zero s0
              have := (hqa2 (s0 + 13)).symm; rwa [hstep] at this)
          h1_16
          (by have : (s0 + 13 : Fin 14) + 2 = s0 + 1 := add_assoc s0 13 2; rw [← this]; exact hqn1 _)
          h1_6.symm
          (by rw [ha]; have : (s0 + 13 : Fin 14) + 2 = s0 + 1 := add_assoc s0 13 2; rw [← this]; exact hqn2 _)
          (by rw [hb]; exact h2_6.symm)
      have hhalf1 : (fun t : Fin 6 => mkQ p1 (s0 + ⟨t.val + 1, by omega⟩)) =
                    (fun t : Fin 6 => mkQ p2 (s0 + ⟨t.val + 1, by omega⟩)) := by
        refine unique_c7_through_2path G hgirth hno8 hno10 (hqa1 s0)
          (by rw [h1_0]; have : (s0 + 6 : Fin 14) + 1 = s0 + 7 := add_assoc s0 6 1; rw [← this]; exact (hqa1 _).symm)
          h1_16 _ _ rfl rfl hcu1 ?_ ?_ ha.symm hb.symm (fun t => hu.symm ▸ hcu2 t) ?_ ?_
        · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (s0 + ⟨i.val + 1, by omega⟩ : Fin 14) + 1 = s0 + ⟨i.val + 1 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
          rw [← this]; exact hqa1 _
        · intro i hi
          have : (s0 + ⟨i + 1, by omega⟩ : Fin 14) + 2 = s0 + ⟨i + 2 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
          change mkQ p1 _ ≠ mkQ p1 _; rw [← this]; exact hqn1 _
        · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (s0 + ⟨i.val + 1, by omega⟩ : Fin 14) + 1 = s0 + ⟨i.val + 1 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
          rw [← this]; exact hqa2 _
        · intro i hi
          have : (s0 + ⟨i + 1, by omega⟩ : Fin 14) + 2 = s0 + ⟨i + 2 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
          change mkQ p2 _ ≠ mkQ p2 _; rw [← this]; exact hqn2 _
      have hhalf2 : (fun t : Fin 6 => mkQ p1 (s0 + 7 + ⟨t.val + 1, by omega⟩)) =
                    (fun t : Fin 6 => mkQ p2 (s0 + 7 + ⟨t.val + 1, by omega⟩)) := by
        refine unique_c7_through_2path G hgirth hno8 hno10
          (u := mkQ p1 (s0 + 7)) (a := mkQ p1 (s0 + 7 + 1)) (b := mkQ p1 (s0 + 7 + 6))
          (hqa1 (s0 + 7))
          (by rw [← h1_0]; have hstep : (s0 + 7 + 6 : Fin 14) + 1 = s0 := by rw [add_assoc, add_assoc]; exact add_zero s0
              have := (hqa1 (s0 + 7 + 6)).symm; rwa [hstep] at this)
          h1_813 _ _ rfl rfl hcw1 ?_ ?_
          (by change mkQ p2 (s0 + 7 + 1) = mkQ p1 (s0 + 7 + 1); have h71 : (s0 + 7 + 1 : Fin 14) = s0 + 8 := add_assoc s0 7 1; rw [h71, ← h2_1, ← h1_1]; exact ha.symm)
          (by change mkQ p2 (s0 + 7 + 6) = mkQ p1 (s0 + 7 + 6); have h76 : (s0 + 7 + 6 : Fin 14) = s0 + 13 := add_assoc s0 7 6; rw [h76]; exact h13_eq.symm)
          (fun t => by rw [← h1_0, hu, h2_0]; exact hcw2 t) ?_ ?_
        · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (s0 + 7 + ⟨i.val + 1, by omega⟩ : Fin 14) + 1 = s0 + 7 + ⟨i.val + 1 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
          rw [← this]; exact hqa1 _
        · intro i hi
          have : (s0 + 7 + ⟨i + 1, by omega⟩ : Fin 14) + 2 = s0 + 7 + ⟨i + 2 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
          change mkQ p1 _ ≠ mkQ p1 _; rw [← this]; exact hqn1 _
        · intro i; dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (s0 + 7 + ⟨i.val + 1, by omega⟩ : Fin 14) + 1 = s0 + 7 + ⟨i.val + 1 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i.val + 1 + 1) % 14 = i.val + 1 + 1; omega
          rw [← this]; exact hqa2 _
        · intro i hi
          have : (s0 + 7 + ⟨i + 1, by omega⟩ : Fin 14) + 2 = s0 + 7 + ⟨i + 2 + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (i + 1 + 2) % 14 = i + 2 + 1; omega
          change mkQ p2 _ ≠ mkQ p2 _; rw [← this]; exact hqn2 _
      have hq_eq : ∀ k : Fin 14, mkQ p1 k = mkQ p2 k := by
        intro k
        have hk : k = s0 + (k - s0) := (add_sub_cancel s0 k).symm
        rw [hk]; generalize k - s0 = d; fin_cases d
        · simpa using hu
        · simpa [add_assoc] using congrFun hhalf1 0
        · simpa [add_assoc] using congrFun hhalf1 1
        · simpa [add_assoc] using congrFun hhalf1 2
        · simpa [add_assoc] using congrFun hhalf1 3
        · simpa [add_assoc] using congrFun hhalf1 4
        · simpa [add_assoc] using congrFun hhalf1 5
        · change mkQ p1 (s0 + 7) = mkQ p2 (s0 + 7); rw [← h1_0, ← h2_0]; exact hu
        · simpa [add_assoc] using congrFun hhalf2 0
        · simpa [add_assoc] using congrFun hhalf2 1
        · simpa [add_assoc] using congrFun hhalf2 2
        · simpa [add_assoc] using congrFun hhalf2 3
        · simpa [add_assoc] using congrFun hhalf2 4
        · simpa [add_assoc] using congrFun hhalf2 5
      funext i
      by_cases hi : i.val < 14
      · exact hq_eq ⟨i.val, hi⟩
      · have hi14 : i = ⟨14, by decide⟩ := Fin.ext (by change i.val = 14; have := i.isLt; omega)
        subst hi14
        rw [← (Finset.mem_filter.mp (Finset.mem_filter.mp hp1').1).2.1.1,
            ← (Finset.mem_filter.mp (Finset.mem_filter.mp hp2').1).2.1.1]
        exact hq_eq 0
    calc B.card = (B.image ΦB).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ SB.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
      _ ≤ 42 * Fintype.card V := hSB
  omega




private lemma induce_degree_eq_three {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hdeg : ∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3)
    (v : {x : Fin n // x ∈ S}) :
    (G.induce {x : Fin n | x ∈ S}).degree v = 3 := by
  let H := G.induce {x : Fin n | x ∈ S}
  change (H.neighborFinset v).card = 3
  have hcard : (H.neighborFinset v).card = ((G.neighborFinset v.val) ∩ S).card := by
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v.val w.val).mpr hw, w.property⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huG, huS⟩
      rw [SimpleGraph.mem_neighborFinset] at huG
      exact ⟨⟨u, huS⟩, (SimpleGraph.mem_neighborFinset H v ⟨u, huS⟩).mpr huG, rfl⟩
  rw [hcard, hdeg v.val v.property]

private lemma induce_no_c4_hyp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n))
    (h4 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1)
    (a b : {x : Fin n // x ∈ S}) (hab : a ≠ b) :
    (((G.induce {x : Fin n | x ∈ S}).neighborFinset a) ∩
      ((G.induce {x : Fin n | x ∈ S}).neighborFinset b)).card ≤ 1 := by
  let H := G.induce {x : Fin n | x ∈ S}
  have hle : (H.neighborFinset a ∩ H.neighborFinset b).card ≤
      (((G.neighborFinset a.val) ∩ G.neighborFinset b.val) ∩ S).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwa, hwb⟩
      rw [SimpleGraph.mem_neighborFinset] at hwa hwb
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G a.val w.val).mpr hwa,
         (SimpleGraph.mem_neighborFinset G b.val w.val).mpr hwb⟩, w.property⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
  exact le_trans hle (h4 a.val a.property b.val b.property (fun h => hab (Subtype.ext h)))

private lemma induce_no_cycle {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {m : ℕ} (hno : ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) :
    ¬ cycleGraph m ⊑ G.induce {x : Fin n | x ∈ S} := by
  rintro ⟨c⟩
  let cG : (cycleGraph m).Copy G :=
    ⟨⟨fun i => (c i).val, fun h => c.toHom.map_rel h⟩,
      fun a b h => c.injective (Subtype.ext h)⟩
  obtain ⟨i, hi⟩ := hno cG
  exact hi (c i).property

private lemma exists_dyadic16_of_copy16 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hc : cycleGraph 16 ⊑ G.induce {x : Fin n | x ∈ S}) :
    ∃ (k : ℕ) (v : Fin n) (w : G.Walk v v),
      2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k ∧ ∀ x ∈ w.support, x ∈ S := by
  rcases hc with ⟨c⟩
  let f : Fin 16 → Fin n := fun i => (c i).val
  have hf_inj : Function.Injective f := fun a b h => c.injective (Subtype.ext h)
  have hf_mem : ∀ i : Fin 16, f i ∈ S := fun i => (c i).property
  have hadj : ∀ i : Fin 16, G.Adj (f i) (f (i + 1)) := fun i =>
    c.toHom.map_rel (by fin_cases i <;> decide)
  let w : G.Walk (f 0) (f 0) :=
    .cons (hadj 0) (.cons (hadj 1) (.cons (hadj 2) (.cons (hadj 3)
    (.cons (hadj 4) (.cons (hadj 5) (.cons (hadj 6) (.cons (hadj 7)
    (.cons (hadj 8) (.cons (hadj 9) (.cons (hadj 10) (.cons (hadj 11)
    (.cons (hadj 12) (.cons (hadj 13) (.cons (hadj 14) (.cons (hadj 15) .nil)))))))))))))))
  refine ⟨4, f 0, w, by decide, ?_, rfl, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [w], ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      let L : List (Fin 16 × Fin 16) := (List.finRange 16).map (fun i => (i, i + 1))
      have hL_nodup : L.Nodup :=
        List.Nodup.map (fun a b h => (Prod.mk.inj h).1) (List.nodup_finRange 16)
      have hedges : w.edges = L.map (fun p => s(f p.1, f p.2)) := rfl
      have hstep : ∀ p ∈ L, p.2 = p.1 + 1 := by
        intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨i, _, rfl⟩; rfl
      rw [hedges, List.nodup_map_iff_inj_on hL_nodup]
      intro p hp q hq heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (hf_inj h1) (hf_inj h2)
      · have hp1 : p.1 = q.2 := hf_inj h1
        have hp2 : p.2 = q.1 := hf_inj h2
        have hqstep := hstep q hq
        have hpstep := hstep p hp
        have h2eq : (p.1 + 2 : Fin 16) = p.1 := by
          calc p.1 + 2 = (p.1 + 1) + 1 := by rw [add_assoc]; rfl
            _ = q.1 + 1 := by rw [← hpstep, hp2]
            _ = q.2 := hqstep.symm
            _ = p.1 := hp1.symm
        have h20 : (2 : Fin 16) = 0 := add_left_cancel (h2eq.trans (add_zero p.1).symm)
        exact absurd h20 (by decide)
    · have htail : w.support.tail = ((List.finRange 16).map (fun i => i + 1)).map f := rfl
      rw [htail]
      exact List.Nodup.map hf_inj
        (List.Nodup.map (fun a b h => add_right_cancel h) (List.nodup_finRange 16))
  · intro x hx
    have hsupp : w.support =
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0] : List (Fin 16)).map f := rfl
    rw [hsupp, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact hf_mem i

private def Tpoly : ℕ → Polynomial ℤ
  | 0 => C 2
  | 1 => X
  | k + 2 => X * Tpoly (k + 1) - C 2 * Tpoly k

private lemma aeval_Tpoly {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Polynomial.aeval (adjMat G) (Tpoly k) = Tmat G k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp only [Tpoly, Tmat, aeval_C, Algebra.algebraMap_eq_smul_one]
    | 1 => simp only [Tpoly, Tmat, aeval_X]
    | k + 2 =>
      simp only [Tpoly, Tmat, map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        ih (k + 1) (by omega), ih k (by omega), smul_mul_assoc, one_mul]

private def pPoly : Polynomial ℤ :=
  X ^ 8 - C 14 * X ^ 6 + C 60 * X ^ 4 - C 80 * X ^ 2 + C 16

private lemma pPoly_sq_eq :
    pPoly * pPoly =
      C 1152 * Tpoly 0 + C 1024 * Tpoly 2 + C 448 * Tpoly 4 + C 192 * Tpoly 6 +
      C 80 * Tpoly 8 + C 32 * Tpoly 10 + C 12 * Tpoly 12 + C 4 * Tpoly 14 + Tpoly 16 := by
  simp only [pPoly, Tpoly, map_ofNat]
  ring

private theorem card_ge_367_of_girth7_no8_no9_no10_no12_no14_no16 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno9 : ¬ cycleGraph 9 ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (hno14 : ¬ cycleGraph 14 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G)
    (hne : Nonempty V) :
    367 ≤ Fintype.card V := by
  let A := adjMat G
  let M : Matrix V V ℤ := Polynomial.aeval A pPoly
  have hM_def : M = A ^ 8 - (14 : ℤ) • A ^ 6 + (60 : ℤ) • A ^ 4 -
      (80 : ℤ) • A ^ 2 + (16 : ℤ) • (1 : Matrix V V ℤ) := by
    simp only [M, pPoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hM_sym : Mᵀ = M := by
    rw [hM_def]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, A, pow_adjMat_transpose]
  have hM_row : ∀ u : V, ∑ v : V, M u v = 511 := by
    intro u
    rw [hM_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [A]
    rw [pow_adjMat_row_sum G hdeg 8 u, pow_adjMat_row_sum G hdeg 6 u,
        pow_adjMat_row_sum G hdeg 4 u, pow_adjMat_row_sum G hdeg 2 u]
    norm_num
  let n : ℤ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hint : 0 ≤ ∑ u : V, ∑ v : V, (M u v - 1) * (M u v - 2) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      have : M u v ≤ 1 ∨ 2 ≤ M u v := by omega
      rcases this with h | h <;> nlinarith
  have hTrM2 : Matrix.trace (M * M) = ∑ u : V, ∑ v : V, M u v ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hsym : M v u = M u v := congrFun (congrFun hM_sym u) v
    rw [hsym, sq]
  have hexp : (∑ u : V, ∑ v : V, (M u v - 1) * (M u v - 2)) =
      Matrix.trace (M * M) - 1533 * n + 2 * n ^ 2 := by
    have h1 : ∀ u v : V, (M u v - 1) * (M u v - 2) = M u v ^ 2 - 3 * M u v + 2 := fun u v => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hM_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hTrM2]
    change Matrix.trace (M * M) - 3 * (n * 511) + n * (n * 2) =
      Matrix.trace (M * M) - 1533 * n + 2 * n ^ 2
    ring
  have hlb : 1533 * n - 2 * n ^ 2 ≤ Matrix.trace (M * M) := by linarith
  have hMM : M * M =
      (1152 : ℤ) • Tmat G 0 + (1024 : ℤ) • Tmat G 2 + (448 : ℤ) • Tmat G 4 +
      (192 : ℤ) • Tmat G 6 + (80 : ℤ) • Tmat G 8 + (32 : ℤ) • Tmat G 10 +
      (12 : ℤ) • Tmat G 12 + (4 : ℤ) • Tmat G 14 + Tmat G 16 := by
    have h : M * M = Polynomial.aeval A (pPoly * pPoly) := (map_mul (Polynomial.aeval A) pPoly pPoly).symm
    rw [h, pPoly_sq_eq]
    dsimp only [A]
    simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, aeval_Tpoly]
  have htr : ∀ k, 1 ≤ k → Matrix.trace (Tmat G k) =
      ((cycNB G k).card : ℤ) - (if Even k then n else 0) := fun k hk => by
    have := trace_Tmat G hdeg k hk; linarith
  have htr0 : Matrix.trace (Tmat G 0) = 2 * n := by
    change Matrix.trace ((2 : ℤ) • (1 : Matrix V V ℤ)) = 2 * n
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, n]
  have hN0 : ∀ k, 3 ≤ k → k ≤ 6 → (cycNB G k).card = 0 := fun k h3 h6 => by
    rw [cycNB_empty_of_girth7 G hgirth h3 (by omega) (hgirth k h3 h6), Finset.card_empty]
  have hN2 : (cycNB G 2).card = 0 := by
    have : cycNB G 2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      exact (Finset.mem_filter.mp hp).2.2 (by omega) rfl
    simp [this]
  have hN8 : (cycNB G 8).card = 0 := by
    rw [cycNB_empty_of_girth7 G hgirth (by omega) (by omega) hno8, Finset.card_empty]
  have hN10 : (cycNB G 10).card = 0 := by
    rw [cycNB_empty_of_girth7 G hgirth (by omega) (by omega) hno10, Finset.card_empty]
  have hN12 : (cycNB G 12).card = 0 := by
    rw [cycNB_empty_of_girth7 G hgirth (by omega) (by omega) hno12, Finset.card_empty]
  have hN14 : ((cycNB G 14).card : ℤ) ≤ 48 * n := by
    dsimp only [n]; exact_mod_cast cycNB_14_card_le_48_mul_card G hdeg hgirth hno8 hno10 hno14
  have hN16 : ((cycNB G 16).card : ℤ) ≤ 96 * n := by
    dsimp only [n]; exact_mod_cast cycNB_16_card_le_96_mul_card G hdeg hgirth hno8 hno9 hno10 hno16
  have htr_MM : Matrix.trace (M * M) = 511 * n + 4 * ((cycNB G 14).card : ℤ) + ((cycNB G 16).card : ℤ) := by
    rw [hMM]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [htr0, htr 2 (by omega), htr 4 (by omega), htr 6 (by omega),
        htr 8 (by omega), htr 10 (by omega), htr 12 (by omega), htr 14 (by omega), htr 16 (by omega)]
    rw [hN2, hN0 4 (by omega) (by omega), hN0 6 (by omega) (by omega), hN8, hN10, hN12]
    simp only [Nat.cast_zero, show Even 2 by decide, show Even 4 by decide,
      show Even 6 by decide, show Even 8 by decide, show Even 10 by decide,
      show Even 12 by decide, show Even 14 by decide, show Even 16 by decide, ↓reduceIte]
    ring
  have hfinal : (367 : ℤ) ≤ (Fintype.card V : ℤ) := by dsimp only [n] at *; nlinarith
  exact_mod_cast hfinal


-- ============================================================================
-- Two-Copy Join Bridge for Two Degree-2 Terminals at Distance ≥ 8
-- ============================================================================

private lemma induce_degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : {x : Fin n // x ∈ S}) :
    (G.induce {x : Fin n | x ∈ S}).degree v = ((G.neighborFinset v.val) ∩ S).card := by
  let H := G.induce {x : Fin n | x ∈ S}
  change (H.neighborFinset v).card = ((G.neighborFinset v.val) ∩ S).card
  refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v.val w.val).mpr hw, w.property⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huG, huS⟩
    rw [SimpleGraph.mem_neighborFinset] at huG
    exact ⟨⟨u, huS⟩, (SimpleGraph.mem_neighborFinset H v ⟨u, huS⟩).mpr huG, rfl⟩

private def twoCopyJoin {V : Type*} (H : SimpleGraph V) (a b : V) : SimpleGraph (Bool × V) where
  Adj p q :=
    (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨
    (p.1 ≠ q.1 ∧ ((p.2 = a ∧ q.2 = a) ∨ (p.2 = b ∧ q.2 = b)))
  symm := ⟨by
    rintro ⟨c1, u⟩ ⟨c2, v⟩ (⟨hc, hadj⟩ | ⟨hc, h⟩)
    · exact Or.inl ⟨hc.symm, hadj.symm⟩
    · exact Or.inr ⟨hc.symm, h.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩⟩
  loopless := ⟨by
    rintro ⟨c, u⟩ (⟨_, hadj⟩ | ⟨hc, _⟩)
    · exact H.loopless.irrefl _ hadj
    · exact hc rfl⟩

private lemma twoCopyJoin_symm_terminals {V : Type*} (H : SimpleGraph V) (a b : V) :
    twoCopyJoin H a b = twoCopyJoin H b a := by
  ext ⟨c1, u⟩ ⟨c2, v⟩
  simp only [twoCopyJoin]
  tauto

private lemma twoCopyJoin_degree_eq_three {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (a b : V)
    [DecidableRel (twoCopyJoin H a b).Adj]
    (hdeg2 : ∀ v : V, v = a ∨ v = b → H.degree v = 2)
    (hdeg3 : ∀ v : V, ¬ (v = a ∨ v = b) → H.degree v = 3)
    (p : Bool × V) :
    (twoCopyJoin H a b).degree p = 3 := by
  let D := twoCopyJoin H a b
  change (D.neighborFinset p).card = 3
  let same : Finset (Bool × V) := (D.neighborFinset p).filter (fun w => w.1 = p.1)
  let cross : Finset (Bool × V) := (D.neighborFinset p).filter (fun w => w.1 ≠ p.1)
  have hsplit : (D.neighborFinset p).card = same.card + cross.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [same, cross, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsame : same.card = H.degree p.2 := by
    change same.card = (H.neighborFinset p.2).card
    refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwN, hw1⟩
      rw [SimpleGraph.mem_neighborFinset] at hwN
      rcases hwN with ⟨_, hadj⟩ | ⟨hne, _⟩
      · exact (SimpleGraph.mem_neighborFinset H p.2 w.2).mpr hadj
      · exact absurd hw1.symm hne
    · intro w1 hw1 w2 hw2 h
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2
      exact Prod.ext (h1.trans h2.symm) h
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      refine ⟨(p.1, u), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inl ⟨rfl, hu⟩
  by_cases hab_v : p.2 = a ∨ p.2 = b
  · have hcross : cross = {(!p.1, p.2)} := by
      ext w
      simp only [cross, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hne⟩
        rcases hadj with ⟨h1, _⟩ | ⟨_, hpair⟩
        · exact absurd h1.symm hne
        · have h2 : w.2 = p.2 := by
            rcases hpair with ⟨hp, hw⟩ | ⟨hp, hw⟩
            · rw [hw, hp]
            · rw [hw, hp]
          refine Prod.ext ?_ h2
          cases hp1 : p.1 <;> cases hw1 : w.1 <;> simp_all
      · rintro rfl
        refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
        · cases p.1 <;> simp
        · rcases hab_v with h | h
          · exact Or.inl ⟨h, h⟩
          · exact Or.inr ⟨h, h⟩
        · cases p.1 <;> simp
    rw [hsplit, hsame, hdeg2 p.2 hab_v, hcross, Finset.card_singleton]
  · have hcross : cross = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwN, hne⟩
      rw [SimpleGraph.mem_neighborFinset] at hwN
      rcases hwN with ⟨h1, _⟩ | ⟨_, hpair⟩
      · exact hne h1.symm
      · apply hab_v
        rcases hpair with ⟨hp, _⟩ | ⟨hp, _⟩
        · exact Or.inl hp
        · exact Or.inr hp
    rw [hsplit, hsame, hdeg3 p.2 hab_v, hcross, Finset.card_empty]

private lemma twoCopyJoin_cross_contradiction {V : Type*} (H : SimpleGraph V) (x y : V)
    (hdist_xy : ∀ w : H.Walk x y, 8 ≤ w.length)
    (hdist_yx : ∀ w : H.Walk y x, 8 ≤ w.length)
    {L : ℕ} (hL3 : 3 ≤ L) (hL16 : L ≤ 16)
    (g : Fin L → Bool × V) (hg_inj : Function.Injective g)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < L),
      (twoCopyJoin H x y).Adj (g ⟨k, by omega⟩) (g ⟨k + 1, hk⟩))
    (hs_end : (g ⟨L - 1, by omega⟩).1 ≠ (g ⟨0, by omega⟩).1)
    (hu0 : (g ⟨0, by omega⟩).2 = x)
    (hulast : (g ⟨L - 1, by omega⟩).2 = x) :
    False := by
  let s : Fin L → Bool := fun j => (g j).1
  let u : Fin L → V := fun j => (g j).2
  let c0 : Bool := s ⟨0, by omega⟩
  have hs_last : s ⟨L - 1, by omega⟩ = !c0 := by
    have hne : s ⟨L - 1, by omega⟩ ≠ c0 := hs_end
    have hbool : ∀ b c : Bool, b ≠ c → b = !c := by decide
    exact hbool _ _ hne
  have hex : ∃ k, ∃ hk : k < L, s ⟨k, hk⟩ ≠ c0 := ⟨L - 1, by omega, hs_end⟩
  let m := Nat.find hex
  obtain ⟨hm_lt, hs_m_ne⟩ := Nat.find_spec hex
  have hm_le : m ≤ L - 1 := Nat.find_min' hex ⟨by omega, hs_end⟩
  have hs_m : s ⟨m, hm_lt⟩ = !c0 := by
    have hbool : ∀ b c : Bool, b ≠ c → b = !c := by decide
    exact hbool _ _ hs_m_ne
  have hm_pos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have hs_m0 : s ⟨m, hm_lt⟩ = s ⟨0, by omega⟩ :=
      congrArg s (Fin.ext (show m = 0 from hm0))
    exact hs_m_ne hs_m0
  have hs_before : ∀ k, k < m → (hk : k < L) → s ⟨k, hk⟩ = c0 := by
    intro k hkm hk
    by_contra hne
    exact Nat.find_min hex hkm ⟨hk, hne⟩
  -- Examine the first crossing edge (m - 1) → m
  have hadj_m : (twoCopyJoin H x y).Adj (g ⟨m - 1, by omega⟩) (g ⟨m, hm_lt⟩) := by
    have h := hstep (m - 1) (by omega)
    have hidx_m : (⟨m - 1 + 1, by omega⟩ : Fin L) = ⟨m, hm_lt⟩ :=
      Fin.ext (show m - 1 + 1 = m by omega)
    rwa [hidx_m] at h
  have hs_m1 : s ⟨m - 1, by omega⟩ = c0 := hs_before (m - 1) (by omega) (by omega)
  have hm_cross : (u ⟨m - 1, by omega⟩ = x ∧ u ⟨m, hm_lt⟩ = x) ∨
      (u ⟨m - 1, by omega⟩ = y ∧ u ⟨m, hm_lt⟩ = y) := by
    rcases hadj_m with ⟨heq, _⟩ | ⟨_, hxy⟩
    · exfalso
      have hsc : s ⟨m - 1, by omega⟩ = s ⟨m, hm_lt⟩ := heq
      have hbad : c0 = !c0 := hs_m1.symm.trans (hsc.trans hs_m)
      cases c0 <;> simp at hbad
    · exact hxy
  have hmy_pair : u ⟨m - 1, by omega⟩ = y ∧ u ⟨m, hm_lt⟩ = y := by
    rcases hm_cross with ⟨hm1x, hmx⟩ | hy
    · exfalso
      have hg_m : g ⟨m, hm_lt⟩ = g ⟨L - 1, by omega⟩ :=
        Prod.ext (by show (g ⟨m, hm_lt⟩).1 = (g ⟨L - 1, by omega⟩).1; exact hs_m.trans hs_last.symm)
                 (by show (g ⟨m, hm_lt⟩).2 = (g ⟨L - 1, by omega⟩).2; exact hmx.trans hulast.symm)
      have hm_eq : m = L - 1 := congrArg Fin.val (hg_inj hg_m)
      have hg_m1 : g ⟨m - 1, by omega⟩ = g ⟨0, by omega⟩ :=
        Prod.ext (by show (g ⟨m - 1, by omega⟩).1 = (g ⟨0, by omega⟩).1; exact hs_m1)
                 (by show (g ⟨m - 1, by omega⟩).2 = (g ⟨0, by omega⟩).2; exact hm1x.trans hu0.symm)
      have hm1_eq : m - 1 = 0 := congrArg Fin.val (hg_inj hg_m1)
      omega
    · exact hy
  -- Segment 1: walk in H from x = u 0 to y = u (m - 1) of length m - 1
  have hp1 : IsWalk H (m - 1) (fun i => u ⟨i.val, by omega⟩) := by
    intro i
    have h := hstep i.val (by omega)
    have h1 : s ⟨i.val, by omega⟩ = c0 := hs_before i.val (by omega) (by omega)
    have h2 : s ⟨i.val + 1, by omega⟩ = c0 := hs_before (i.val + 1) (by omega) (by omega)
    rcases h with ⟨_, hadj⟩ | ⟨hne, _⟩
    · exact hadj
    · exact absurd (h1.trans h2.symm) hne
  obtain ⟨w1, hw1_len, _⟩ := walk_of_path H (m - 1) (fun i => u ⟨i.val, by omega⟩) hp1
  have hlen1 : ∀ {v1 v2 : V} (w : H.Walk v1 v2), v1 = x → v2 = y → 8 ≤ w.length := by
    rintro v1 v2 w rfl rfl; exact hdist_xy w
  have hm_ge9 : 9 ≤ m := by
    have h8 := hlen1 w1 hu0 hmy_pair.1
    omega
  -- Show that vertices m .. L - 1 all remain on side !c0
  have hs_after : ∀ k, m ≤ k → (hk : k < L) → s ⟨k, hk⟩ = !c0 := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨k0, hmk0, hk0_lt, hs_k0⟩ := hnot
    have hex2 : ∃ k, ∃ hk : k < L, m ≤ k ∧ s ⟨k, hk⟩ ≠ !c0 := ⟨k0, hk0_lt, hmk0, hs_k0⟩
    let r := Nat.find hex2
    obtain ⟨hr_lt, hmr, hs_r_ne⟩ := Nat.find_spec hex2
    have hr_gt : m < r := by
      by_contra hle
      have hrm : r = m := by omega
      have hs_rm : s ⟨r, hr_lt⟩ = s ⟨m, hm_lt⟩ :=
        congrArg s (Fin.ext (show r = m from hrm))
      exact hs_r_ne (hs_rm.trans hs_m)
    have hs_r1 : s ⟨r - 1, by omega⟩ = !c0 := by
      by_contra hne
      exact Nat.find_min hex2 (show r - 1 < r by omega) ⟨by omega, by omega, hne⟩
    have hs_r : s ⟨r, hr_lt⟩ = c0 := by
      have hbool : ∀ b1 b2 c : Bool, b1 ≠ b2 → b2 = !c → b1 = c := by decide
      exact hbool _ _ _ hs_r_ne rfl
    have hadj_r : (twoCopyJoin H x y).Adj (g ⟨r - 1, by omega⟩) (g ⟨r, hr_lt⟩) := by
      have h := hstep (r - 1) (by omega)
      have hidx_r : (⟨r - 1 + 1, by omega⟩ : Fin L) = ⟨r, hr_lt⟩ :=
        Fin.ext (show r - 1 + 1 = r by omega)
      rwa [hidx_r] at h
    rcases hadj_r with ⟨heq, _⟩ | ⟨_, hr_xy⟩
    · have hsc : s ⟨r - 1, by omega⟩ = s ⟨r, hr_lt⟩ := heq
      have hbad : (!c0) = c0 := hs_r1.symm.trans (hsc.trans hs_r)
      cases c0 <;> simp at hbad
    · rcases hr_xy with ⟨_, hrx⟩ | ⟨_, hry⟩
      · have hg_r : g ⟨r, hr_lt⟩ = g ⟨0, by omega⟩ :=
          Prod.ext (by show (g ⟨r, hr_lt⟩).1 = (g ⟨0, by omega⟩).1; exact hs_r)
                   (by show (g ⟨r, hr_lt⟩).2 = (g ⟨0, by omega⟩).2; exact hrx.trans hu0.symm)
        have hr0 : r = 0 := congrArg Fin.val (hg_inj hg_r)
        omega
      · have hg_r : g ⟨r, hr_lt⟩ = g ⟨m - 1, by omega⟩ :=
          Prod.ext (by show (g ⟨r, hr_lt⟩).1 = (g ⟨m - 1, by omega⟩).1; exact hs_r.trans hs_m1.symm)
                   (by show (g ⟨r, hr_lt⟩).2 = (g ⟨m - 1, by omega⟩).2; exact hry.trans hmy_pair.1.symm)
        have hrm1 : r = m - 1 := congrArg Fin.val (hg_inj hg_r)
        omega
  -- Segment 2: walk in H from y = u m to x = u (L - 1) of length L - 1 - m
  have hp2 : IsWalk H (L - 1 - m) (fun i => u ⟨m + i.val, by omega⟩) := by
    intro i
    have h := hstep (m + i.val) (by omega)
    have h1 : s ⟨m + i.val, by omega⟩ = !c0 := hs_after (m + i.val) (by omega) (by omega)
    have h2 : s ⟨m + i.val + 1, by omega⟩ = !c0 := hs_after (m + i.val + 1) (by omega) (by omega)
    rcases h with ⟨_, hadj⟩ | ⟨hne, _⟩
    · exact hadj
    · exact absurd (h1.trans h2.symm) hne
  obtain ⟨w2, hw2_len, _⟩ := walk_of_path H (L - 1 - m) (fun i => u ⟨m + i.val, by omega⟩) hp2
  have hlen2 : ∀ {v1 v2 : V} (w : H.Walk v1 v2), v1 = y → v2 = x → 8 ≤ w.length := by
    rintro v1 v2 w rfl rfl; exact hdist_yx w
  have hge8 : 8 ≤ L - 1 - m := by
    have hu_start : u ⟨m + 0, by omega⟩ = y := hmy_pair.2
    have hu_end : u ⟨m + (L - 1 - m), by omega⟩ = x := by
      have hidx : (⟨m + (L - 1 - m), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
        Fin.ext (show m + (L - 1 - m) = L - 1 by omega)
      rw [hidx]
      exact hulast
    have h8 := hlen2 w2 hu_start hu_end
    omega
  omega

private lemma twoCopyJoin_copy_imp_copy {V : Type*} (H : SimpleGraph V) (a b : V)
    (hdist : ∀ w : H.Walk a b, 8 ≤ w.length)
    {L : ℕ} (hL3 : 3 ≤ L) (hL16 : L ≤ 16)
    (hc : cycleGraph L ⊑ twoCopyJoin H a b) :
    cycleGraph L ⊑ H := by
  haveI : NeZero L := ⟨by omega⟩
  rcases hc with ⟨f⟩
  have hadj_step : ∀ i : Fin L, (twoCopyJoin H a b).Adj (f i) (f (i + 1)) := by
    intro i
    apply f.toHom.map_rel
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ L by omega)
    rw [cycleGraph_adj]
    right
    rw [sub_eq_iff_eq_add]
    exact add_comm _ _
  let side : Fin L → Bool := fun i => (f i).1
  let vert : Fin L → V := fun i => (f i).2
  by_cases hconst : ∀ i : Fin L, side i = side ⟨0, by omega⟩
  · -- Constant side: cycle stays in one copy of H
    refine polygon_copy H (by omega) vert ?_ ?_
    · intro i j hij
      apply f.injective
      exact Prod.ext (by change side i = side j; rw [hconst i, hconst j]) hij
    · intro i
      rcases hadj_step i with ⟨_, hadj⟩ | ⟨hne, _⟩
      · exact hadj
      · exact absurd ((hconst i).trans (hconst (i + 1)).symm) hne
  · -- Non-constant side: derive contradiction with L ≤ 16 < 18
    exfalso
    have hex_cross : ∃ i : Fin L, side i ≠ side (i + 1) := by
      by_contra hno
      push_neg at hno
      apply hconst
      intro i
      suffices ∀ (k : ℕ) (hk : k < L), side ⟨k, hk⟩ = side ⟨0, by omega⟩ from this i.val i.isLt
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep_k := hno ⟨k, by omega⟩
        have hfin : (⟨k, by omega⟩ : Fin L) + 1 = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          simp [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega),
                Nat.mod_eq_of_lt hk]
        rw [hfin] at hstep_k
        exact hstep_k.symm.trans (ih (by omega))
    obtain ⟨i0, hi0⟩ := hex_cross
    let g : Fin L → Bool × V := fun j => f (i0 + 1 + j)
    have hg_inj : Function.Injective g := fun j1 j2 h => add_left_cancel (f.injective h)
    have h1_last : (1 : Fin L) + ⟨L - 1, by omega⟩ = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < L by omega)]
      rw [Nat.add_sub_of_le (by omega), Nat.mod_self]
    have hg_last : g ⟨L - 1, by omega⟩ = f i0 := by
      change f (i0 + 1 + ⟨L - 1, by omega⟩) = f i0
      rw [add_assoc, h1_last, add_zero]
    have hg_zero : g ⟨0, by omega⟩ = f (i0 + 1) := by
      change f (i0 + 1 + ⟨0, by omega⟩) = f (i0 + 1)
      have : (⟨0, by omega⟩ : Fin L) = 0 := Fin.ext rfl
      rw [this, add_zero]
    have hstep_g : ∀ (k : ℕ) (hk : k + 1 < L),
        (twoCopyJoin H a b).Adj (g ⟨k, by omega⟩) (g ⟨k + 1, hk⟩) := by
      intro k hk
      have hfin : (⟨k, by omega⟩ : Fin L) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        simp [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega),
              Nat.mod_eq_of_lt hk]
      change (twoCopyJoin H a b).Adj (f (i0 + 1 + ⟨k, by omega⟩)) (f (i0 + 1 + ⟨k + 1, hk⟩))
      rw [← hfin, ← add_assoc]
      exact hadj_step (i0 + 1 + ⟨k, by omega⟩)
    have hdist_ba : ∀ w : H.Walk b a, 8 ≤ w.length := fun w => by
      simpa [SimpleGraph.Walk.length_reverse] using hdist w.reverse
    have hadj_end : (twoCopyJoin H a b).Adj (g ⟨L - 1, by omega⟩) (g ⟨0, by omega⟩) := by
      rw [hg_last, hg_zero]
      exact hadj_step i0
    have hs_end : (g ⟨L - 1, by omega⟩).1 ≠ (g ⟨0, by omega⟩).1 := by
      rw [hg_last, hg_zero]
      exact hi0
    rcases hadj_end with ⟨heq, _⟩ | ⟨_, hcross⟩
    · exact hs_end heq
    · rcases hcross with ⟨hlast_a, h0_a⟩ | ⟨hlast_b, h0_b⟩
      · exact twoCopyJoin_cross_contradiction H a b hdist hdist_ba hL3 hL16 g hg_inj
          hstep_g hs_end h0_a hlast_a
      · rw [twoCopyJoin_symm_terminals H a b] at hstep_g
        exact twoCopyJoin_cross_contradiction H b a hdist_ba hdist hL3 hL16 g hg_inj
          hstep_g hs_end h0_b hlast_b

private theorem solve_leaf5_H2_core
    {n : ℕ} (hhi : n ≤ 75)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ S) (hb : b ∈ S)
    (hdeg : ∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3)
    (htri : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u)
    (hno4 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1)
    (hno568 : ∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S)
    (hdist : ∀ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, 8 ≤ w.length)
    (hno9 : ∀ c : (cycleGraph 9).Copy G, ∃ i, c i ∉ S)
    (hno10 : ∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S)
    (hno12 : ∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S)
    (hno14 : ∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S) :
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S := by
  by_contra hno_dyadic
  let H := G.induce {x : Fin n | x ∈ S}
  let a' : {x : Fin n // x ∈ S} := ⟨a, ha⟩
  let b' : {x : Fin n // x ∈ S} := ⟨b, hb⟩
  have hH_deg : ∀ v : {x : Fin n // x ∈ S}, H.degree v = if v = a' ∨ v = b' then 2 else 3 := by
    intro v
    rw [induce_degree_eq G S v, hdeg v.val v.property]
    have hiff : (v.val = a ∨ v.val = b) ↔ (v = a' ∨ v = b') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    simp [hiff]
  let D := twoCopyJoin H a' b'
  have hH_deg2 : ∀ v : {x : Fin n // x ∈ S}, v = a' ∨ v = b' → H.degree v = 2 := by
    intro v hv
    rw [hH_deg v, if_pos hv]
  have hH_deg3 : ∀ v : {x : Fin n // x ∈ S}, ¬ (v = a' ∨ v = b') → H.degree v = 3 := by
    intro v hv
    rw [hH_deg v, if_neg hv]
  have hD_deg : ∀ p : Bool × {x : Fin n // x ∈ S}, D.degree p = 3 :=
    twoCopyJoin_degree_eq_three H a' b' hH_deg2 hH_deg3
  have hno_in_D : ∀ {L : ℕ}, 3 ≤ L → L ≤ 16 → ¬ cycleGraph L ⊑ H → ¬ cycleGraph L ⊑ D :=
    fun hL3 hL16 hno hc => hno (twoCopyJoin_copy_imp_copy H a' b' hdist hL3 hL16 hc)
  have hno16_H : ¬ cycleGraph 16 ⊑ H := fun hc => hno_dyadic (exists_dyadic16_of_copy16 G S hc)
  have hg7_D : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ D := by
    intro L h3 h6
    apply hno_in_D h3 (by omega)
    have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact no_c3_of_hyp H (fun u v w => htri u.val u.property v.val v.property w.val w.property)
    · exact no_c4_of_hyp H (induce_no_c4_hyp G S hno4)
    · exact induce_no_cycle G S (hno568 5 (by decide))
    · exact induce_no_cycle G S (hno568 6 (by decide))
  have hneD : Nonempty (Bool × {x : Fin n // x ∈ S}) := ⟨(false, a')⟩
  have h367 : 367 ≤ Fintype.card (Bool × {x : Fin n // x ∈ S}) :=
    card_ge_367_of_girth7_no8_no9_no10_no12_no14_no16 D hD_deg hg7_D
      (hno_in_D (by omega) (by omega) (induce_no_cycle G S (hno568 8 (by decide))))
      (hno_in_D (by omega) (by omega) (induce_no_cycle G S hno9))
      (hno_in_D (by omega) (by omega) (induce_no_cycle G S hno10))
      (hno_in_D (by omega) (by omega) (induce_no_cycle G S hno12))
      (hno_in_D (by omega) (by omega) (induce_no_cycle G S hno14))
      (hno_in_D (by omega) (by omega) hno16_H)
      hneD
  have hcard : Fintype.card (Bool × {x : Fin n // x ∈ S}) = 2 * S.card := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  have hle_n : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  omega

end SpectralTraceEngine

-- Wired to Grace final parent ...H1.R1.lean (sha256 f305f085...), H2 at lines 37-55.
theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hhi G _ S a b ha hb _hab _hnab hdeg htri hno4 hno568 _hcut
    hdist hno9 hno10 hno12 hno14
  exact solve_leaf5_H2_core hhi G S a b ha hb hdeg htri hno4 hno568 hdist hno9 hno10 hno12 hno14
