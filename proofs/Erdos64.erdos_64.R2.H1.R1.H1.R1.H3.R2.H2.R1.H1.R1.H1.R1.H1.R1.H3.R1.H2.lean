import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
-- Credit: Grace, kCopyRing draft for child (b); Saul, card_ge_511_of_girth9_no10_no12_no14_no16
-- from work_saul/final/Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean (receipt 212523).
-- |S| bound: H2 states n <= 75, and S is a subset of Fin n, so S.card <= n <= 75.

/-
Proof closing H2 (dist_S(a, b) ≤ 7 ∧ ¬C7 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14 inside S, n ≤ 75) of
Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.

Method (k-copy ring D_k + Saul's frozen girth-9 spectral bound 511):
Let H = G[S] on V = {x : Fin n // x ∈ S}, with nonadjacent terminals a' = ⟨a, ha⟩, b' = ⟨b, hb⟩
of degree 2 and all other vertices of degree 3. Let d = dist_H(a', b') ∈ {2, 3, 4, 5, 6, 7},
and choose k = ⌈17 / (d + 1)⌉ ∈ {6, 5, 4, 3, 3, 3}. Form the k-copy ring D_k = kCopyRing k H a' b'
on Fin k × V by adding ring-join edges (i, b') ~ (i + 1, a') for each i : Fin k.
- D_k is 3-regular on k * |S| ≤ 6 * 75 = 450 vertices.
- Every simple cycle in D_k using a ring-join edge must visit all k copies and traverse an
  internal a'–b' walk of length ≥ d inside each copy, forcing length ≥ k * (d + 1) ≥ 17.
- Hence D_k inherits girth ≥ 9 and ¬C10, ¬C12, ¬C14, ¬C16 from H.
- Applying Saul's frozen card_ge_511_of_girth9_no10_no12_no14_no16 (copied from
  work_saul/final/Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean,
  credit Saul) gives 511 ≤ k * |S| ≤ 450, contradiction.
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

private lemma cycNB_empty_of_girth9 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    {k : ℕ} (hk3 : 3 ≤ k) (hk17 : k ≤ 17) (hnok : ¬ cycleGraph k ⊑ G) :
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
  · have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ ∃ s : Fin k, q s = q (s + ⟨d % k, Nat.mod_lt _ (by omega)⟩) := by
      unfold Function.Injective at hinj; push Not at hinj
      rcases hinj with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
      · by_cases hd : b.val - a.val ≤ 8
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
      · by_cases hd : a.val - b.val ≤ 8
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
    rcases hd_spec with ⟨hd1, hd8, s, hs_eq⟩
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
    exact hgirth d hd3 hd8 (polygon_copy G (by omega) c hc_inj hc_adj)

/- ### Bounding `N_16 = (cycNB G 16).card ≤ 96 * n` under girth 7, `¬C8, ¬C9, ¬C10, ¬C16` -/

private lemma no_short_walk_avoiding_root {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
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
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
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
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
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

private theorem card_ge_511_of_girth9_no10_no12_no14_no16 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (hno14 : ¬ cycleGraph 14 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G)
    (hne : Nonempty V) :
    511 ≤ Fintype.card V := by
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
  have hN0 : ∀ k, 3 ≤ k → k ≤ 8 → (cycNB G k).card = 0 := fun k h3 h8 => by
    rw [cycNB_empty_of_girth9 G hgirth h3 (by omega) (hgirth k h3 h8), Finset.card_empty]
  have hN2 : (cycNB G 2).card = 0 := by
    have : cycNB G 2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      exact (Finset.mem_filter.mp hp).2.2 (by omega) rfl
    simp [this]
  have hN10 : (cycNB G 10).card = 0 := by
    rw [cycNB_empty_of_girth9 G hgirth (by omega) (by omega) hno10, Finset.card_empty]
  have hN12 : (cycNB G 12).card = 0 := by
    rw [cycNB_empty_of_girth9 G hgirth (by omega) (by omega) hno12, Finset.card_empty]
  have hN14 : (cycNB G 14).card = 0 := by
    rw [cycNB_empty_of_girth9 G hgirth (by omega) (by omega) hno14, Finset.card_empty]
  have hN16 : (cycNB G 16).card = 0 := by
    rw [cycNB_empty_of_girth9 G hgirth (by omega) (by omega) hno16, Finset.card_empty]
  have htr_MM : Matrix.trace (M * M) = 511 * n := by
    rw [hMM]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [htr0, htr 2 (by omega), htr 4 (by omega), htr 6 (by omega),
        htr 8 (by omega), htr 10 (by omega), htr 12 (by omega), htr 14 (by omega), htr 16 (by omega)]
    rw [hN2, hN0 4 (by omega) (by omega), hN0 6 (by omega) (by omega), hN0 8 (by omega) (by omega),
        hN10, hN12, hN14, hN16]
    simp only [Nat.cast_zero, show Even 2 by decide, show Even 4 by decide,
      show Even 6 by decide, show Even 8 by decide, show Even 10 by decide,
      show Even 12 by decide, show Even 14 by decide, show Even 16 by decide, ↓reduceIte]
    ring
  have hfinal : (511 : ℤ) ≤ (Fintype.card V : ℤ) := by dsimp only [n] at *; nlinarith
  exact_mod_cast hfinal


/- ### Two-copy join for two degree-2 terminals -/

private lemma induce_degree_eq_card_inter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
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

private lemma cycleGraph_adj_succ {m : ℕ} (hm : 3 ≤ m) [NeZero m] (i : Fin m) :
    (cycleGraph m).Adj i (i + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
  rw [cycleGraph_adj]
  right
  rw [sub_eq_iff_eq_add]
  exact add_comm i 1

private lemma walk_of_steps {V : Type*} (H : SimpleGraph V) :
    ∀ (k : ℕ) (f : ℕ → V),
      (∀ i < k, H.Adj (f i) (f (i + 1))) →
      ∃ w : H.Walk (f 0) (f k), w.length = k := by
  intro k
  induction k with
  | zero =>
    intro f _
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro f hadj
    obtain ⟨w, hwlen⟩ := ih (fun i => f (i + 1)) (fun i hi => hadj (i + 1) (by omega))
    exact ⟨.cons (hadj 0 (by omega)) w, by simp [hwlen]⟩

private lemma fin_one_ne_zero {k : ℕ} (hk : 2 ≤ k) [NeZero k] : (1 : Fin k) ≠ 0 := by
  haveI : NeZero k := ⟨by omega⟩
  intro h
  have hv : ((1 : Fin k) : ℕ) = 0 := congrArg Fin.val h
  change 1 % k = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_two_ne_zero {m : ℕ} (hm : 3 ≤ m) [NeZero m] : (2 : Fin m) ≠ 0 := by
  haveI : NeZero m := ⟨by omega⟩
  intro h
  have hv : ((2 : Fin m) : ℕ) = 0 := congrArg Fin.val h
  change 2 % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private def kCopyRing (k : ℕ) (hk : 3 ≤ k) [NeZero k] {V : Type*} (H : SimpleGraph V) (a b : V) :
    SimpleGraph (Fin k × V) where
  Adj p q :=
    (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨
    (q.1 = p.1 + 1 ∧ p.2 = b ∧ q.2 = a) ∨
    (p.1 = q.1 + 1 ∧ p.2 = a ∧ q.2 = b)
  symm := ⟨by
    rintro p q (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)⟩
  loopless := ⟨by
    haveI : NeZero k := ⟨by omega⟩
    have h10 : (1 : Fin k) ≠ 0 := fin_one_ne_zero (by omega)
    rintro p (⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩)
    · exact H.loopless.irrefl _ h2
    · exact h10 (add_left_cancel (by simpa using h1.symm : p.1 + 1 = p.1 + 0))
    · exact h10 (add_left_cancel (by simpa using h1.symm : p.1 + 1 = p.1 + 0))⟩

private lemma kCopyRing_degree_eq_three (k : ℕ) (hk : 3 ≤ k) [NeZero k] {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V) (hab : a ≠ b)
    (hdeg_ab : ∀ v : V, v = a ∨ v = b → H.degree v = 2)
    (hdeg_other : ∀ v : V, ¬(v = a ∨ v = b) → H.degree v = 3)
    (v : Fin k × V) :
    (kCopyRing k hk H a b).degree v = 3 := by
  haveI : NeZero k := ⟨by omega⟩
  have h10 : (1 : Fin k) ≠ 0 := fin_one_ne_zero (by omega)
  let D := kCopyRing k hk H a b
  change (D.neighborFinset v).card = 3
  let same : Finset (Fin k × V) := (D.neighborFinset v).filter (fun w => w.1 = v.1)
  let cross : Finset (Fin k × V) := (D.neighborFinset v).filter (fun w => w.1 ≠ v.1)
  have hsplit : (D.neighborFinset v).card = same.card + cross.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [same, cross, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsame : same.card = H.degree v.2 := by
    change same.card = (H.neighborFinset v.2).card
    refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwN, hw1⟩
      rw [SimpleGraph.mem_neighborFinset] at hwN
      rcases hwN with ⟨_, hadj⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact (SimpleGraph.mem_neighborFinset H v.2 w.2).mpr hadj
      · exact absurd (add_left_cancel (by simpa [hw1] using h1.symm : v.1 + 1 = v.1 + 0)) h10
      · exact absurd (add_left_cancel (by simpa [hw1] using h1.symm : v.1 + 1 = v.1 + 0)) h10
    · intro w1 hw1 w2 hw2 h2
      exact Prod.ext ((Finset.mem_filter.mp hw1).2.trans (Finset.mem_filter.mp hw2).2.symm) h2
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      refine ⟨(v.1, u), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inl ⟨rfl, hu⟩
  rw [hsplit, hsame]
  by_cases hva : v.2 = a
  · have hcross : cross = {(v.1 - 1, b)} := by
      ext w
      simp only [cross, Finset.mem_filter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨heq, _⟩ | ⟨_, hvb, _⟩ | ⟨h1, _, hwb⟩, hne⟩
        · exact absurd heq.symm hne
        · exact absurd (hva.symm.trans hvb) hab
        · refine Prod.ext ?_ hwb
          rw [h1]; abel
      · rintro rfl
        refine ⟨Or.inr (Or.inr ⟨(sub_add_cancel v.1 1).symm, hva, rfl⟩), ?_⟩
        intro heq
        have heq' : v.1 - 1 = v.1 := heq
        have hbad : v.1 + 1 = v.1 := by
          calc v.1 + 1 = (v.1 - 1) + 1 := by rw [heq']
            _ = v.1 := sub_add_cancel v.1 1
        have h10eq : (1 : Fin k) = 0 := add_left_cancel (a := v.1) (by rw [add_zero]; exact hbad)
        exact h10 h10eq
    rw [hcross, Finset.card_singleton, hdeg_ab v.2 (Or.inl hva)]
  · by_cases hvb : v.2 = b
    · have hcross : cross = {(v.1 + 1, a)} := by
        ext w
        simp only [cross, Finset.mem_filter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨heq, _⟩ | ⟨h1, _, hwa⟩ | ⟨_, hva', _⟩, hne⟩
          · exact absurd heq.symm hne
          · exact Prod.ext h1 hwa
          · exact absurd (hva'.symm.trans hvb) hab
        · rintro rfl
          refine ⟨Or.inr (Or.inl ⟨rfl, hvb, rfl⟩), ?_⟩
          intro heq
          exact h10 (add_left_cancel (by simpa using heq : v.1 + 1 = v.1 + 0))
      rw [hcross, Finset.card_singleton, hdeg_ab v.2 (Or.inr hvb)]
    · have hcross : cross = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwN, hne⟩
        rw [SimpleGraph.mem_neighborFinset] at hwN
        rcases hwN with ⟨heq, _⟩ | ⟨_, hb', _⟩ | ⟨_, ha', _⟩
        · exact hne heq.symm
        · exact hvb hb'
        · exact hva ha'
      rw [hcross, Finset.card_empty, hdeg_other v.2 (by tauto)]

private lemma exists_exit_from {m : ℕ} [NeZero m] {α : Type*} [DecidableEq α]
    (s : Fin m → α) (r : α) (x y : Fin m) (hx : s x = r) (hy : s y ≠ r) :
    ∃ i : Fin m, s i = r ∧ s (i + 1) ≠ r := by
  have haux : ∀ t : ℕ, ∀ g : ℕ → α, g 0 = r → g t ≠ r →
      ∃ u < t, g u = r ∧ g (u + 1) ≠ r := by
    intro t
    induction t with
    | zero => intro g h0 h1; exact absurd h0 h1
    | succ t ih =>
      intro g h0 h1
      by_cases ht : g t = r
      · exact ⟨t, Nat.lt_succ_self t, ht, h1⟩
      · obtain ⟨u, hu, hu0, hu1⟩ := ih g h0 ht
        exact ⟨u, Nat.lt_succ_of_lt hu, hu0, hu1⟩
  let toF : ℕ → Fin m := fun t => ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩
  have htoF_succ : ∀ t : ℕ, toF (t + 1) = toF t + 1 := fun t => by
    apply Fin.ext
    change (t + 1) % m = (t % m + (1 : Fin m).val) % m
    have h1val : ((1 : Fin m) : ℕ) = 1 % m := rfl
    rw [h1val, ← Nat.add_mod]
  have htoF0 : toF 0 = 0 := Fin.ext (by change 0 % m = 0; simp)
  let d := (y - x).val
  have hgd : s (x + toF d) ≠ r := by
    have hd : toF d = y - x := Fin.ext (by change d % m = d; exact Nat.mod_eq_of_lt (y - x).isLt)
    rw [hd, add_sub_cancel]; exact hy
  obtain ⟨u, _, hu0, hu1⟩ := haux d (fun t => s (x + toF t)) (by rw [htoF0, add_zero]; exact hx) hgd
  refine ⟨x + toF u, hu0, ?_⟩
  rw [add_assoc, ← htoF_succ]; exact hu1

private lemma exists_entry_to {m : ℕ} [NeZero m] {α : Type*} [DecidableEq α]
    (s : Fin m → α) (r : α) (x y : Fin m) (hx : s x = r) (hy : s y ≠ r) :
    ∃ i : Fin m, s (i - 1) ≠ r ∧ s i = r := by
  have haux : ∀ t : ℕ, ∀ g : ℕ → α, g 0 ≠ r → g t = r →
      ∃ u < t, g u ≠ r ∧ g (u + 1) = r := by
    intro t
    induction t with
    | zero => intro g h0 h1; exact absurd h1 h0
    | succ t ih =>
      intro g h0 h1
      by_cases ht : g t = r
      · obtain ⟨u, hu, hu0, hu1⟩ := ih g h0 ht
        exact ⟨u, Nat.lt_succ_of_lt hu, hu0, hu1⟩
      · exact ⟨t, Nat.lt_succ_self t, ht, h1⟩
  let toF : ℕ → Fin m := fun t => ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩
  have htoF_succ : ∀ t : ℕ, toF (t + 1) = toF t + 1 := fun t => by
    apply Fin.ext
    change (t + 1) % m = (t % m + (1 : Fin m).val) % m
    have h1val : ((1 : Fin m) : ℕ) = 1 % m := rfl
    rw [h1val, ← Nat.add_mod]
  have htoF0 : toF 0 = 0 := Fin.ext (by change 0 % m = 0; simp)
  let d := (x - y).val
  have hgd : s (y + toF d) = r := by
    have hd : toF d = x - y := Fin.ext (by change d % m = d; exact Nat.mod_eq_of_lt (x - y).isLt)
    rw [hd, add_sub_cancel]; exact hx
  obtain ⟨u, _, hu0, hu1⟩ := haux d (fun t => s (y + toF t)) (by rw [htoF0, add_zero]; exact hy) hgd
  refine ⟨y + toF (u + 1), ?_, hu1⟩
  have hsub : y + toF (u + 1) - 1 = y + toF u := by
    rw [htoF_succ, ← add_assoc, add_sub_cancel_right]
  rw [hsub]; exact hu0

private lemma kCopyRing_no_cycle_le_16 (k : ℕ) (hk : 3 ≤ k) [NeZero k] {V : Type*}
    (H : SimpleGraph V) (a b : V) (hab : a ≠ b)
    {d : ℕ} (hdist : ∀ w : H.Walk a b, d ≤ w.length)
    {m : ℕ} (hm3 : 3 ≤ m) (hmk : m < k * (d + 1))
    (hnoH : ¬ cycleGraph m ⊑ H) :
    ¬ cycleGraph m ⊑ kCopyRing k hk H a b := by
  rintro ⟨c⟩
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero k := ⟨by omega⟩
  let s : Fin m → Fin k := fun i => (c i).1
  let v : Fin m → V := fun i => (c i).2
  by_cases hall : ∀ i : Fin m, s i = s 0
  · apply hnoH
    refine ⟨⟨⟨v, ?_⟩, ?_⟩⟩
    · intro i j hij
      have hadj := c.toHom.map_rel hij
      rcases hadj with ⟨_, hH⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact hH
      · have heq : s i = s j := (hall i).trans (hall j).symm
        have h1s : (c j).1 = (c i).1 + 1 := h1
        have heqs : (c i).1 = (c j).1 := heq
        have hbad : (c j).1 + 1 = (c j).1 := by
          calc (c j).1 + 1 = (c i).1 + 1 := by rw [heqs]
            _ = (c j).1 := h1s.symm
        have h10 : (1 : Fin k) = 0 := add_left_cancel (a := (c j).1) (by rw [add_zero]; exact hbad)
        exact absurd h10 (fin_one_ne_zero (by omega))
      · have heq : s i = s j := (hall i).trans (hall j).symm
        have h1s : (c i).1 = (c j).1 + 1 := h1
        have heqs : (c i).1 = (c j).1 := heq
        have hbad : (c j).1 + 1 = (c j).1 := h1s.symm.trans heqs
        have h10 : (1 : Fin k) = 0 := add_left_cancel (a := (c j).1) (by rw [add_zero]; exact hbad)
        exact absurd h10 (fin_one_ne_zero (by omega))
    · intro i j hvij
      exact c.injective (Prod.ext ((hall i).trans (hall j).symm) hvij)
  · have hstep : ∀ i : Fin m, (kCopyRing k hk H a b).Adj (c i) (c (i + 1)) := fun i =>
      c.toHom.map_rel (cycleGraph_adj_succ hm3 i)
    have hprev : ∀ i : Fin m, (kCopyRing k hk H a b).Adj (c (i - 1)) (c i) := fun i => by
      have := hstep (i - 1); rwa [sub_add_cancel] at this
    have hne_prev_next : ∀ i : Fin m, i - 1 ≠ i + 1 := by
      intro i h
      have h2 : (2 : Fin m) = 0 := by
        have h11 : (1 : Fin m) + 1 = 2 := Fin.ext (by
          change (1 % m + 1 % m) % m = 2 % m
          rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)])
        have : (i - 1) + 2 = (i - 1) + 0 := by
          calc (i - 1) + 2 = (i - 1) + (1 + 1) := by rw [h11]
            _ = (i - 1) + 1 + 1 := (add_assoc _ _ _).symm
            _ = i + 1 := by rw [sub_add_cancel]
            _ = i - 1 := h.symm
            _ = (i - 1) + 0 := (add_zero _).symm
        exact add_left_cancel this
      exact fin_two_ne_zero hm3 h2
    have hcross_dir : ∀ {p q : Fin k × V}, (kCopyRing k hk H a b).Adj p q → p.1 ≠ q.1 →
        (q.1 = p.1 + 1 ∧ p.2 = b ∧ q.2 = a) ∨ (p.1 = q.1 + 1 ∧ p.2 = a ∧ q.2 = b) := by
      rintro p q (⟨h1, _⟩ | h2 | h3) hne
      · exact absurd h1 hne
      · exact Or.inl h2
      · exact Or.inr h3
    -- Claim A: s is surjective onto Fin k
    have hsurj : ∀ r : Fin k, ∃ i : Fin m, s i = r := by
      intro r0
      by_contra hmiss
      push Not at hmiss
      let img : Finset (Fin m) := Finset.univ
      have hne_univ : img.Nonempty := ⟨0, Finset.mem_univ _⟩
      obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image img (fun i => (s i - r0).val) hne_univ
      let rmax := s imax
      have hrmax_ne : rmax ≠ r0 := hmiss imax
      have hex_other : ∃ y : Fin m, s y ≠ rmax := by
        by_contra h; push Not at h
        exact hall (fun i => (h i).trans (h 0).symm)
      obtain ⟨y0, hy0⟩ := hex_other
      obtain ⟨i1, hi1_prev, hi1_eq⟩ := exists_entry_to s rmax imax y0 rfl hy0
      obtain ⟨i2, hi2_eq, hi2_next⟩ := exists_exit_from s rmax imax y0 rfl hy0
      have hno_plus1 : ∀ j : Fin m, s j ≠ rmax + 1 := by
        intro j hj
        have hpos_le : (s j - r0).val ≤ (rmax - r0).val := hmax j (Finset.mem_univ _)
        have hrmax_pos : 0 < (rmax - r0).val := Nat.pos_of_ne_zero (fun h0 =>
          hrmax_ne (sub_eq_zero.mp (Fin.ext h0)))
        have hlt_k : (rmax - r0).val < k := (rmax - r0).isLt
        by_cases htop : (rmax - r0).val + 1 = k
        · have hr0_eq : rmax + 1 = r0 := by
            have : rmax - r0 + 1 = 0 := Fin.ext (by
              change ((rmax - r0).val + 1 % k) % k = 0
              rw [Nat.mod_eq_of_lt (by omega : 1 < k), htop, Nat.mod_self])
            calc rmax + 1 = (rmax - r0 + 1) + r0 := by abel
              _ = 0 + r0 := by rw [this]
              _ = r0 := zero_add r0
          exact hmiss j (hj.trans hr0_eq)
        · have hsucc_val : (s j - r0).val = (rmax - r0).val + 1 := by
            have h1 : s j - r0 = (rmax - r0) + 1 := by rw [hj]; abel
            rw [h1]
            change ((rmax - r0).val + 1 % k) % k = (rmax - r0).val + 1
            rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega)]
          omega
      have hi1s : (c i1).1 = rmax := hi1_eq
      have hi2s : (c i2).1 = rmax := hi2_eq
      have hc1 : c i1 = (rmax, a) ∧ c (i1 - 1) = (rmax - 1, b) := by
        have hcross1 : (c (i1 - 1)).1 ≠ (c i1).1 := by
          change s (i1 - 1) ≠ s i1
          rw [hi1_eq]; exact hi1_prev
        rcases hcross_dir (hprev i1) hcross1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · refine ⟨Prod.ext hi1_eq h3, Prod.ext ?_ h2⟩
          have h1s : (c i1).1 = (c (i1 - 1)).1 + 1 := h1
          have hrel : (c (i1 - 1)).1 + 1 = rmax := h1s.symm.trans hi1s
          exact eq_sub_of_add_eq hrel
        · have h1s : (c (i1 - 1)).1 = (c i1).1 + 1 := h1
          have : s (i1 - 1) = rmax + 1 := by
            change (c (i1 - 1)).1 = rmax + 1
            rw [h1s, hi1s]
          exact absurd this (hno_plus1 (i1 - 1))
      have hc2 : c i2 = (rmax, a) ∧ c (i2 + 1) = (rmax - 1, b) := by
        have hcross2 : (c i2).1 ≠ (c (i2 + 1)).1 := by
          change s i2 ≠ s (i2 + 1)
          rw [hi2_eq]; exact hi2_next.symm
        rcases hcross_dir (hstep i2) hcross2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have h1s : (c (i2 + 1)).1 = (c i2).1 + 1 := h1
          have : s (i2 + 1) = rmax + 1 := by
            change (c (i2 + 1)).1 = rmax + 1
            rw [h1s, hi2s]
          exact absurd this (hno_plus1 (i2 + 1))
        · refine ⟨Prod.ext hi2_eq h2, Prod.ext ?_ h3⟩
          have hrel : (c (i2 + 1)).1 + 1 = rmax := h1.symm.trans hi2s
          exact eq_sub_of_add_eq hrel
      have hi12 : i1 = i2 := c.injective (hc1.1.trans hc2.1.symm)
      subst hi12
      exact hne_prev_next i1 (c.injective (hc1.2.trans hc2.2.symm))
    -- Claim B: for every r : Fin k, the fiber {t : Fin m | s t = r} has card ≥ d + 1
    have hfiber : ∀ r : Fin k, d + 1 ≤ (Finset.univ.filter (fun t : Fin m => s t = r)).card := by
      intro r
      obtain ⟨xr, hxr⟩ := hsurj r
      obtain ⟨yr, hyr⟩ := hsurj (r + 1)
      have hyr_ne : s yr ≠ r := by
        rw [hyr]; intro h
        have h10 : (1 : Fin k) = 0 := add_left_cancel (a := r) (by
          rw [add_zero]
          exact h)
        have hv : ((1 : Fin k) : ℕ) = 0 := congrArg Fin.val h10
        change 1 % k = 0 at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      obtain ⟨j, hj_prev, hj_eq⟩ := exists_entry_to s r xr yr hxr hyr_ne
      let toF : ℕ → Fin m := fun t => ⟨t % m, Nat.mod_lt t (by omega)⟩
      have htoF_succ : ∀ t : ℕ, toF (t + 1) = toF t + 1 := fun t => by
        apply Fin.ext
        change (t + 1) % m = (t % m + (1 : Fin m).val) % m
        have h1val : ((1 : Fin m) : ℕ) = 1 % m := rfl
        rw [h1val, ← Nat.add_mod]
      have htoF0 : toF 0 = 0 := Fin.ext (by change 0 % m = 0; simp)
      have hex_out : ∃ t : ℕ, s (j + toF (t + 1)) ≠ r := by
        let dist := (yr - j).val
        have hdist_pos : 0 < dist := Nat.pos_of_ne_zero (fun h0 =>
          hyr_ne (by
            have : yr = j := sub_eq_zero.mp (Fin.ext h0)
            rw [this, hj_eq]))
        refine ⟨dist - 1, ?_⟩
        rw [Nat.sub_add_cancel hdist_pos]
        have hd : toF dist = yr - j := Fin.ext (by change dist % m = dist; exact Nat.mod_eq_of_lt (yr - j).isLt)
        rw [hd, add_sub_cancel]; exact hyr_ne
      let L := Nat.find hex_out
      have hL_out : s (j + toF (L + 1)) ≠ r := Nat.find_spec hex_out
      have hL_in : ∀ u ≤ L, s (j + toF u) = r := by
        intro u hu
        cases u with
        | zero => rw [htoF0, add_zero]; exact hj_eq
        | succ u' =>
          by_contra hne
          have := Nat.find_min hex_out (show u' < L by omega)
          exact this hne
      have hL_lt : L < m := by
        by_contra hge
        have hm_le : m ≤ L := by omega
        have h0 : s (j + toF m) = r := hL_in m hm_le
        -- Actually dist - 1 < m, so L ≤ dist - 1 < m!
        let dist := (yr - j).val
        have hdist_lt : dist < m := (yr - j).isLt
        have hdist_pos : 0 < dist := Nat.pos_of_ne_zero (fun h0' =>
          hyr_ne (by
            have : yr = j := sub_eq_zero.mp (Fin.ext h0')
            rw [this, hj_eq]))
        have hle_dist : L ≤ dist - 1 := Nat.find_min' hex_out (by
          rw [Nat.sub_add_cancel hdist_pos]
          have hd : toF dist = yr - j := Fin.ext (by change dist % m = dist; exact Nat.mod_eq_of_lt hdist_lt)
          rw [hd, add_sub_cancel]; exact hyr_ne)
        omega
      have hL_pos : 0 < L := by
        by_contra h0
        have hL0 : L = 0 := by omega
        have hj_next : s (j + 1) ≠ r := by
          have := hL_out
          rw [hL0, zero_add] at this
          have h1 : toF 1 = 1 := by rw [← zero_add 1, htoF_succ, htoF0, zero_add]
          rwa [h1] at this
        have hcp : (c (j - 1)).1 ≠ (c j).1 := by
          change s (j - 1) ≠ s j
          rw [hj_eq]; exact hj_prev
        have hcn : (c j).1 ≠ (c (j + 1)).1 := by
          change s j ≠ s (j + 1)
          rw [hj_eq]; exact hj_next.symm
        have hsj : (c j).1 = r := hj_eq
        rcases hcross_dir (hprev j) hcp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩
        · rcases hcross_dir (hstep j) hcn with ⟨hn1, hn2, hn3⟩ | ⟨hn1, hn2, hn3⟩
          · exact hab (hp3.symm.trans hn2)
          · have hprev_eq : c (j - 1) = (r - 1, b) := Prod.ext (by rw [hsj] at hp1; rw [hp1]; abel) hp2
            have hnext_eq : c (j + 1) = (r - 1, b) := Prod.ext (by rw [hsj] at hn1; rw [hn1]; abel) hn3
            exact hne_prev_next j (c.injective (hprev_eq.trans hnext_eq.symm))
        · rcases hcross_dir (hstep j) hcn with ⟨hn1, hn2, hn3⟩ | ⟨hn1, hn2, hn3⟩
          · have hprev_eq : c (j - 1) = (r + 1, a) := Prod.ext (by rw [hsj] at hp1; exact hp1) hp2
            have hnext_eq : c (j + 1) = (r + 1, a) := Prod.ext (by rw [hsj] at hn1; exact hn1) hn3
            exact hne_prev_next j (c.injective (hprev_eq.trans hnext_eq.symm))
          · exact hab (hn2.symm.trans hp3)
      have hj_ab : v j = a ∨ v j = b := by
        have hcross_prev : (c (j - 1)).1 ≠ (c j).1 := by
          change s (j - 1) ≠ s j
          rw [hj_eq]; exact hj_prev
        rcases hcross_dir (hprev j) hcross_prev with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · exact Or.inl h3
        · exact Or.inr h3
      have hL_ab : v (j + toF L) = a ∨ v (j + toF L) = b := by
        have hstepL : (kCopyRing k hk H a b).Adj (c (j + toF L)) (c (j + toF (L + 1))) := by
          rw [htoF_succ, ← add_assoc]; exact hstep (j + toF L)
        have hcross_L : (c (j + toF L)).1 ≠ (c (j + toF (L + 1))).1 := by
          change s (j + toF L) ≠ s (j + toF (L + 1))
          rw [hL_in L le_rfl]; exact hL_out.symm
        rcases hcross_dir hstepL hcross_L with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
        · exact Or.inr h2
        · exact Or.inl h2
      have hjL_ne : j ≠ j + toF L := by
        intro heq
        have h0 : toF L = 0 := add_left_cancel (by simpa using heq.symm : j + toF L = j + 0)
        have hv : L % m = 0 := congrArg Fin.val h0
        rw [Nat.mod_eq_of_lt hL_lt] at hv
        omega
      have hv_ne : v j ≠ v (j + toF L) := by
        intro hv
        exact hjL_ne (c.injective (Prod.ext (hj_eq.trans (hL_in L le_rfl).symm) hv))
      have hwalk_steps : ∀ u < L, H.Adj (v (j + toF u)) (v (j + toF (u + 1))) := by
        intro u hu
        have hstep_u : (kCopyRing k hk H a b).Adj (c (j + toF u)) (c (j + toF (u + 1))) := by
          rw [htoF_succ, ← add_assoc]; exact hstep (j + toF u)
        have hsame : (c (j + toF u)).1 = (c (j + toF (u + 1))).1 :=
          (hL_in u (by omega)).trans (hL_in (u + 1) (by omega)).symm
        -- unfold the ring adjacency to its three-way disjunction
        have hstep_u' : ((c (j + toF u)).1 = (c (j + toF (u + 1))).1 ∧
              H.Adj (c (j + toF u)).2 (c (j + toF (u + 1))).2) ∨
            ((c (j + toF (u + 1))).1 = (c (j + toF u)).1 + 1 ∧
              (c (j + toF u)).2 = b ∧ (c (j + toF (u + 1))).2 = a) ∨
            ((c (j + toF u)).1 = (c (j + toF (u + 1))).1 + 1 ∧
              (c (j + toF u)).2 = a ∧ (c (j + toF (u + 1))).2 = b) := by
          dsimp only [kCopyRing] at hstep_u
          exact hstep_u
        rcases hstep_u' with ⟨_, hH⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · exact hH
        · have hbad : (c (j + toF u)).1 + 1 = (c (j + toF u)).1 :=
            h1.symm.trans hsame.symm
          have h10 : (1 : Fin k) = 0 :=
            add_left_cancel (a := (c (j + toF u)).1) (by rw [add_zero]; exact hbad)
          exact absurd h10 (by
            intro h
            have hv : ((1 : Fin k) : ℕ) = 0 := congrArg Fin.val h
            change 1 % k = 0 at hv
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega)
        · have hbad : (c (j + toF (u + 1))).1 + 1 = (c (j + toF (u + 1))).1 :=
            h1.symm.trans hsame
          have h10 : (1 : Fin k) = 0 :=
            add_left_cancel (a := (c (j + toF (u + 1))).1) (by rw [add_zero]; exact hbad)
          exact absurd h10 (by
            intro h
            have hv : ((1 : Fin k) : ℕ) = 0 := congrArg Fin.val h
            change 1 % k = 0 at hv
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega)
      obtain ⟨w, hwlen⟩ := walk_of_steps H L (fun u => v (j + toF u)) hwalk_steps
      have hd_le_L : d ≤ L := by
        rcases hj_ab with hja | hjb
        · rcases hL_ab with hLa | hLb
          · exact absurd (hja.trans hLa.symm) hv_ne
          · have hstart : v (j + toF 0) = v j := by rw [htoF0, add_zero]
            let w' : H.Walk a b := w.copy (hstart.trans hja) hLb
            have hlen : w'.length = L := by
              dsimp only [w']
              rw [SimpleGraph.Walk.length_copy, hwlen]
            have := hdist w'
            omega
        · rcases hL_ab with hLa | hLb
          · have hstart : v (j + toF 0) = v j := by rw [htoF0, add_zero]
            let w' : H.Walk b a := w.copy (hstart.trans hjb) hLa
            have hlen : w'.length = L := by
              dsimp only [w']
              rw [SimpleGraph.Walk.length_copy, hwlen]
            have := hdist w'.reverse
            simp only [SimpleGraph.Walk.length_reverse] at this
            omega
          · exact absurd (hjb.trans hLb.symm) hv_ne
      have hcard_ge : L + 1 ≤ (Finset.univ.filter (fun t : Fin m => s t = r)).card := by
        have hsub : (Finset.range (L + 1)).image (fun u => j + toF u) ⊆
            Finset.univ.filter (fun t : Fin m => s t = r) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_in u (by rw [Finset.mem_range] at hu; omega)⟩
        have hinj : Set.InjOn (fun u => j + toF u) ↑(Finset.range (L + 1)) := by
          intro u1 hu1 u2 hu2 heq
          rw [Finset.mem_coe, Finset.mem_range] at hu1 hu2
          have h1 : toF u1 = toF u2 := add_left_cancel heq
          have h2 : u1 % m = u2 % m := congrArg Fin.val h1
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
        calc L + 1 = (Finset.range (L + 1)).card := (Finset.card_range _).symm
          _ = ((Finset.range (L + 1)).image (fun u => j + toF u)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter (fun t : Fin m => s t = r)).card := Finset.card_le_card hsub
      omega
    -- Sum fiber sizes over r : Fin k
    have hsum : (Finset.univ : Finset (Fin m)).card =
        ∑ r : Fin k, (Finset.univ.filter (fun t : Fin m => s t = r)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hge : k * (d + 1) ≤ m := by
      calc k * (d + 1) = ∑ _r : Fin k, (d + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ r : Fin k, (Finset.univ.filter (fun t : Fin m => s t = r)).card :=
            Finset.sum_le_sum (fun r _ => hfiber r)
        _ = (Finset.univ : Finset (Fin m)).card := hsum.symm
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    omega

private theorem solve_H3_R1_H2_core
    {n : ℕ} (hhi : n ≤ 75) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (hdeg : ∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3)
    (htri : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u)
    (hno4 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1)
    (hno568 : ∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S)
    (hdist7 : ∃ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, w.length ≤ 7)
    (hno7 : ∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S)
    (hno10 : ∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S)
    (hno12 : ∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S)
    (hno14 : ∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S) :
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S := by
  by_contra hno_dyadic
  let H := G.induce {x : Fin n | x ∈ S}
  let a' : {x : Fin n // x ∈ S} := ⟨a, ha⟩
  let b' : {x : Fin n // x ∈ S} := ⟨b, hb⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hnab' : ¬ H.Adj a' b' := hnab
  have hdeg_ab : ∀ v : {x : Fin n // x ∈ S}, v = a' ∨ v = b' → H.degree v = 2 := by
    intro v hv
    rw [induce_degree_eq_card_inter G S v, hdeg v.val v.property]
    have hv' : v.val = a ∨ v.val = b := by
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp [hv']
  have hdeg_other : ∀ v : {x : Fin n // x ∈ S}, ¬(v = a' ∨ v = b') → H.degree v = 3 := by
    intro v hv
    rw [induce_degree_eq_card_inter G S v, hdeg v.val v.property]
    have hv' : ¬(v.val = a ∨ v.val = b) := by
      rintro (h1 | h2)
      · exact hv (Or.inl (Subtype.ext h1))
      · exact hv (Or.inr (Subtype.ext h2))
    simp [hv']
  have hex_len : ∃ d : ℕ, ∃ w : H.Walk a' b', w.length = d := by
    obtain ⟨w, _⟩ := hdist7; exact ⟨w.length, w, rfl⟩
  let d := Nat.find hex_len
  have hd_le7 : d ≤ 7 := by
    obtain ⟨w, hw⟩ := hdist7
    exact le_trans (Nat.find_min' hex_len ⟨w, rfl⟩) hw
  have hdist_d : ∀ w : H.Walk a' b', d ≤ w.length := fun w =>
    Nat.find_min' hex_len ⟨w, rfl⟩
  have hd_ge2 : 2 ≤ d := by
    obtain ⟨w0, hw0⟩ := Nat.find_spec hex_len
    have h0 : w0.length ≠ 0 := fun h => hab' (SimpleGraph.Walk.eq_of_length_eq_zero h)
    have h1 : w0.length ≠ 1 := fun h => hnab' (SimpleGraph.Walk.adj_of_length_eq_one h)
    omega
  have hno16_H : ¬ cycleGraph 16 ⊑ H := fun hc => hno_dyadic (exists_dyadic16_of_copy16 G S hc)
  have hg9_H : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ H := by
    intro L h3 h8
    have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_c3_of_hyp H (fun u v w => htri u.val u.property v.val v.property w.val w.property)
    · exact no_c4_of_hyp H (induce_no_c4_hyp G S hno4)
    · exact induce_no_cycle G S (hno568 5 (by decide))
    · exact induce_no_cycle G S (hno568 6 (by decide))
    · exact induce_no_cycle G S hno7
    · exact induce_no_cycle G S (hno568 8 (by decide))
  have hclose : ∀ (k : ℕ) (hk : 3 ≤ k), 16 < k * (d + 1) → k * 75 < 511 → False := by
    intro k hk h16 hk75
    haveI : NeZero k := ⟨by omega⟩
    let D := kCopyRing k hk H a' b'
    have hD_deg : ∀ v : Fin k × {x : Fin n // x ∈ S}, D.degree v = 3 :=
      kCopyRing_degree_eq_three k hk H a' b' hab' hdeg_ab hdeg_other
    have hno_D : ∀ {m : ℕ}, 3 ≤ m → m ≤ 16 → ¬ cycleGraph m ⊑ H → ¬ cycleGraph m ⊑ D :=
      fun hm3 hm16 hnoH => kCopyRing_no_cycle_le_16 k hk H a' b' hab' hdist_d hm3 (by omega) hnoH
    have hg9_D : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ D :=
      fun L h3 h8 => hno_D h3 (by omega) (hg9_H L h3 h8)
    have hneD : Nonempty (Fin k × {x : Fin n // x ∈ S}) := ⟨(⟨0, by omega⟩, a')⟩
    have h511 : 511 ≤ Fintype.card (Fin k × {x : Fin n // x ∈ S}) :=
      card_ge_511_of_girth9_no10_no12_no14_no16 D hD_deg hg9_D
        (hno_D (by omega) (by omega) (induce_no_cycle G S hno10))
        (hno_D (by omega) (by omega) (induce_no_cycle G S hno12))
        (hno_D (by omega) (by omega) (induce_no_cycle G S hno14))
        (hno_D (by omega) (by omega) hno16_H)
        hneD
    have hcard : Fintype.card (Fin k × {x : Fin n // x ∈ S}) = k * S.card := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have hle_n : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := Fintype.card_fin n
    have hle_k75 : k * S.card ≤ k * 75 := Nat.mul_le_mul_left k (le_trans hle_n hhi)
    omega
  have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hd_cases with hd | hd | hd | hd | hd | hd
  · exact hclose 6 (by omega) (by omega) (by omega)
  · exact hclose 5 (by omega) (by omega) (by omega)
  · exact hclose 4 (by omega) (by omega) (by omega)
  · exact hclose 3 (by omega) (by omega) (by omega)
  · exact hclose 3 (by omega) (by omega) (by omega)
  · exact hclose 3 (by omega) (by omega) (by omega)

end SpectralTraceEngine

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro n hhi G _ S a b ha hb hab hnab hdeg htri hno4 hno568 _hcut
    hdist7 hno7 hno10 hno12 hno14
  exact solve_H3_R1_H2_core hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hdist7 hno7 hno10 hno12 hno14
