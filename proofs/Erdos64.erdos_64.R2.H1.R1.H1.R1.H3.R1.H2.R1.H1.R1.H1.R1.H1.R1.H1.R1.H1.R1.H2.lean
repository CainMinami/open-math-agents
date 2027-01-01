import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset Matrix Polynomial
open scoped BigOperators Classical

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

private lemma unique_c7_through_3path {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b)
    (p q : Fin 6 → V)
    (hp0 : p 0 = a) (hp5 : p 5 = b) (hpu : ∀ i, p i ≠ u)
    (hpadj : ∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ))
    (hpnb : ∀ i : ℕ, (hi : i + 2 ≤ 5) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩)
    (hq0 : q 0 = a) (hq5 : q 5 = b) (hqu : ∀ i, q i ≠ u)
    (hqadj : ∀ i : Fin 5, G.Adj (q i.castSucc) (q i.succ))
    (hqnb : ∀ i : ℕ, (hi : i + 2 ≤ 5) → q ⟨i, by omega⟩ ≠ q ⟨i + 2, by omega⟩)
    (hpq1 : p 1 = q 1) :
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
      · exact absurd (no_c4_of_girth7 G hgirth hp12 hp23 (h3.symm ▸ hq23.symm) (hpq1.symm ▸ hq12.symm)
            (hAB (p 1) (by simp) (p 3) (by simp)) h2) id
      · exfalso
        have h1 : p 1 = q 1 := hpq1
        by_cases h4 : p 4 = q 4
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

/-! ### Uniqueness of short simple paths and C7+C9 / dumbbell dichotomy -/

private def IsSimplePath {V : Type*} (G : SimpleGraph V) (d : ℕ) (p : Fin (d + 1) → V) : Prop :=
  IsWalk G d p ∧ Function.Injective p

-- Two distinct simple paths with the same endpoints yield a simple cycle of length ≤ p + q.
private theorem two_distinct_paths_cycle {V : Type*} {G : SimpleGraph V} {p q : ℕ}
    {P : Fin (p + 1) → V} {Q : Fin (q + 1) → V}
    (hP : IsSimplePath G p P) (hQ : IsSimplePath G q Q)
    (hstart : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩)
    (hend : P ⟨p, by omega⟩ = Q ⟨q, by omega⟩)
    (hne : p ≠ q ∨ ∃ i : ℕ, ∃ hi : i ≤ p, ∃ hi' : i ≤ q, P ⟨i, by omega⟩ ≠ Q ⟨i, by omega⟩) :
    ∃ L : ℕ, 3 ≤ L ∧ L ≤ p + q ∧ cycleGraph L ⊑ G := by
  have hex_div : ∃ r : ℕ, ∃ hrp : r < p, ∃ hrq : r < q, P ⟨r + 1, by omega⟩ ≠ Q ⟨r + 1, by omega⟩ := by
    by_contra! hall
    have hagree : ∀ i : ℕ, (hip : i ≤ p) → (hiq : i ≤ q) → P ⟨i, by omega⟩ = Q ⟨i, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _ _; exact hstart
      | succ j ih =>
        intro hjp hjq
        exact hall j (by omega) (by omega)
    rcases hne with hpq | ⟨i, hip, hiq, hdiff⟩
    · rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have h1 := hagree p (le_refl p) (by omega)
        have h2 : Q ⟨p, by omega⟩ = Q ⟨q, by omega⟩ := h1.symm.trans hend
        have h3 := congrArg Fin.val (hQ.2 h2)
        dsimp at h3; omega
      · have h1 := hagree q (by omega) (le_refl q)
        have h2 : P ⟨q, by omega⟩ = P ⟨p, by omega⟩ := h1.trans hend.symm
        have h3 := congrArg Fin.val (hP.2 h2)
        dsimp at h3; omega
    · exact hdiff (hagree i hip hiq)
  let r := Nat.find hex_div
  have hr_spec := Nat.find_spec hex_div
  have hr_lt_p : r < p := hr_spec.1
  have hr_lt_q : r < q := hr_spec.2.1
  have hr_ne : P ⟨r + 1, by omega⟩ ≠ Q ⟨r + 1, by omega⟩ := hr_spec.2.2
  have hr_eq : P ⟨r, by omega⟩ = Q ⟨r, by omega⟩ := by
    by_cases hr0 : r = 0
    · have hp0 : (⟨r, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext hr0
      have hq0 : (⟨r, by omega⟩ : Fin (q + 1)) = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hp0, hq0]; exact hstart
    · have hmin := Nat.find_min hex_div (show r - 1 < r by omega)
      push Not at hmin
      have heq := hmin (by omega) (by omega)
      have hp1 : (⟨r - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hq1 : (⟨r - 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hp1, hq1] at heq
      exact heq
  have hex_meet : ∃ a : ℕ, r < a ∧ ∃ ha : a ≤ p, ∃ b : ℕ, r < b ∧ ∃ hb : b ≤ q, P ⟨a, by omega⟩ = Q ⟨b, by omega⟩ :=
    ⟨p, hr_lt_p, le_refl p, q, hr_lt_q, le_refl q, hend⟩
  let a := Nat.find hex_meet
  have ha_spec := Nat.find_spec hex_meet
  have ha_gt : r < a := ha_spec.1
  have ha_le : a ≤ p := ha_spec.2.1
  obtain ⟨b, hb_gt, hb_le, hab_eq⟩ := ha_spec.2.2
  let L := (a - r) + (b - r)
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have ha1 : a = r + 1 := by omega
    have hb1 : b = r + 1 := by omega
    have h1 : (⟨a, by omega⟩ : Fin (p + 1)) = ⟨r + 1, by omega⟩ := Fin.ext ha1
    have h2 : (⟨b, by omega⟩ : Fin (q + 1)) = ⟨r + 1, by omega⟩ := Fin.ext hb1
    rw [h1, h2] at hab_eq
    exact hr_ne hab_eq
  have hLle : L ≤ p + q := by omega
  have : NeZero L := ⟨by omega⟩
  let cyc : Fin L → V := fun i =>
    if hi : i.val ≤ a - r then P ⟨r + i.val, by omega⟩
    else Q ⟨r + L - i.val, by omega⟩
  refine ⟨L, hL3, hLle, polygon_copy G (by omega) cyc ?_ ?_⟩
  · intro i j hij
    by_cases hi : i.val ≤ a - r <;> by_cases hj : j.val ≤ a - r
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      have hv := congrArg Fin.val (hP.2 hij)
      dsimp at hv; apply Fin.ext; omega
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      by_cases hi0 : i.val = 0
      · have hidx : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hidx, hr_eq] at hij
        have hv := congrArg Fin.val (hQ.2 hij)
        dsimp at hv; omega
      · by_cases hia : i.val = a - r
        · have hidx : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx, hab_eq] at hij
          have hv := congrArg Fin.val (hQ.2 hij)
          dsimp at hv; omega
        · have hmin := Nat.find_min hex_meet (show r + i.val < a by omega)
          exfalso
          exact hmin ⟨by omega, by omega, r + L - j.val, by omega, by omega, hij⟩
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      by_cases hj0 : j.val = 0
      · have hidx : (⟨r + j.val, by omega⟩ : Fin (p + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hidx, hr_eq] at hij
        have hv := congrArg Fin.val (hQ.2 hij)
        dsimp at hv; omega
      · by_cases hja : j.val = a - r
        · have hidx : (⟨r + j.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx, hab_eq] at hij
          have hv := congrArg Fin.val (hQ.2 hij)
          dsimp at hv; omega
        · have hmin := Nat.find_min hex_meet (show r + j.val < a by omega)
          exfalso
          exact hmin ⟨by omega, by omega, r + L - i.val, by omega, by omega, hij.symm⟩
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      have hv := congrArg Fin.val (hQ.2 hij)
      dsimp at hv; apply Fin.ext; omega
  · intro i
    have h1 : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : i.val + 1 = L
    · have hsucc : (i + 1 : Fin L) = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_add, h1, hlast, Nat.mod_self]
      rw [hsucc]
      have h0_le : (0 : ℕ) ≤ a - r := Nat.zero_le _
      by_cases hi_le : i.val ≤ a - r
      · simp only [cyc, hi_le, h0_le, ↓reduceDIte, Nat.add_zero]
        have hidx1 : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx1, hab_eq, hr_eq]
        have hq := hQ.1 ⟨r, hr_lt_q⟩
        have hidx2 : (⟨b, by omega⟩ : Fin (q + 1)) = (⟨r, hr_lt_q⟩ : Fin q).succ := by
          apply Fin.ext; dsimp; omega
        rw [hidx2]
        exact hq.symm
      · simp only [cyc, hi_le, h0_le, ↓reduceDIte, Nat.add_zero]
        rw [hr_eq]
        have hq := hQ.1 ⟨r, hr_lt_q⟩
        have hidx : (⟨r + L - i.val, by omega⟩ : Fin (q + 1)) = (⟨r, hr_lt_q⟩ : Fin q).succ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]
        exact hq.symm
    · have hsucc_val : (i + 1 : Fin L).val = i.val + 1 := by
        rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hi1 : i.val + 1 ≤ a - r
      · have hi0 : i.val ≤ a - r := by omega
        simp only [cyc, hi0, hsucc_val, hi1, ↓reduceDIte]
        have hp := hP.1 ⟨r + i.val, by omega⟩
        have hidx1 : (⟨r + i.val, by omega⟩ : Fin p).castSucc = ⟨r + i.val, by omega⟩ := rfl
        have hidx2 : (⟨r + i.val, by omega⟩ : Fin p).succ = ⟨r + (i.val + 1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        simpa [hidx1, hidx2] using hp
      · by_cases hi0 : i.val = a - r
        · have hi0' : i.val ≤ a - r := by omega
          simp only [cyc, hi0', hsucc_val, hi1, ↓reduceDIte]
          have hidx_a : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx_a, hab_eq]
          have hq := hQ.1 ⟨b - 1, by omega⟩
          have hq1 : (⟨b - 1, by omega⟩ : Fin q).castSucc = ⟨r + L - (i.val + 1), by omega⟩ := by
            apply Fin.ext; dsimp; omega
          have hq2 : (⟨b - 1, by omega⟩ : Fin q).succ = ⟨b, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hq1, hq2] at hq
          exact hq.symm
        · have hi0' : ¬ i.val ≤ a - r := by omega
          simp only [cyc, hi0', hsucc_val, hi1, ↓reduceDIte]
          have hq := hQ.1 ⟨r + L - (i.val + 1), by omega⟩
          have hq1 : (⟨r + L - (i.val + 1), by omega⟩ : Fin q).castSucc = ⟨r + L - (i.val + 1), by omega⟩ := rfl
          have hq2 : (⟨r + L - (i.val + 1), by omega⟩ : Fin q).succ = ⟨r + L - i.val, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hq1, hq2] at hq
          exact hq.symm

private lemma unique_short_simple_path {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    {k : ℕ} (hk : k ≤ 3)
    {P Q : Fin (k + 1) → V}
    (hP : IsSimplePath G k P) (hQ : IsSimplePath G k Q)
    (h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩)
    (he : P ⟨k, by omega⟩ = Q ⟨k, by omega⟩) : P = Q := by
  by_contra hne
  have hdiff : ∃ i : ℕ, ∃ hi : i ≤ k, ∃ hi' : i ≤ k, P ⟨i, by omega⟩ ≠ Q ⟨i, by omega⟩ := by
    by_contra! hall
    apply hne; funext x; exact hall x.val (by omega) (by omega)
  obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle hP hQ h0 he (Or.inr hdiff)
  exact hgirth L hL3 (by omega) hcyc

private lemma no_diff_len_simple_paths {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    {p q : ℕ} (hpq : p ≠ q) (hsum : p + q ≤ 6)
    {P : Fin (p + 1) → V} {Q : Fin (q + 1) → V}
    (hP : IsSimplePath G p P) (hQ : IsSimplePath G q Q)
    (h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩)
    (he : P ⟨p, by omega⟩ = Q ⟨q, by omega⟩) : False := by
  obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle hP hQ h0 he (Or.inl hpq)
  exact hgirth L hL3 (by omega) hcyc

private lemma sub_simple_path {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin (k + 1) → V} (hP : IsSimplePath G k P)
    (a b : ℕ) (hab : a ≤ b) (hbk : b ≤ k) :
    IsSimplePath G (b - a) (fun i => P ⟨a + i.val, by omega⟩) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h := hP.1 ⟨a + i.val, by omega⟩
    have h1 : (⟨a + i.val, by omega⟩ : Fin k).castSucc = ⟨a + i.val, by omega⟩ := rfl
    have h2 : (⟨a + i.val, by omega⟩ : Fin k).succ = ⟨a + (i.val + 1), by omega⟩ := by
      apply Fin.ext; dsimp; omega
    simpa [h1, h2] using h
  · have hv := congrArg Fin.val (hP.2 hij)
    dsimp at hv; apply Fin.ext; omega

private lemma polygon_of_disjoint_paths {V : Type*} (G : SimpleGraph V)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {P : Fin (p + 1) → V} {Q : Fin (q + 1) → V}
    (hP : IsSimplePath G p P) (hQ : IsSimplePath G q Q)
    (h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩)
    (he : P ⟨p, by omega⟩ = Q ⟨q, by omega⟩)
    (hdisj : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      1 ≤ i.val → i.val < p → 1 ≤ j.val → j.val < q → P i ≠ Q j) :
    cycleGraph (p + q) ⊑ G := by
  have : NeZero (p + q) := ⟨by omega⟩
  let cyc : Fin (p + q) → V := fun i =>
    if hi : i.val ≤ p then P ⟨i.val, by omega⟩
    else Q ⟨p + q - i.val, by omega⟩
  refine polygon_copy G (by omega) cyc ?_ ?_
  · intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    by_cases hi : i.val ≤ p <;> by_cases hj : j.val ≤ p
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (hP.2 hij); dsimp at this; apply Fin.ext; omega
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      by_cases hi0 : i.val = 0
      · have : (⟨i.val, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, h0] at hij
        have := congrArg Fin.val (hQ.2 hij); dsimp at this; omega
      · by_cases hip : i.val = p
        · have : (⟨i.val, by omega⟩ : Fin (p + 1)) = ⟨p, by omega⟩ := Fin.ext hip
          rw [this, he] at hij
          have := congrArg Fin.val (hQ.2 hij); dsimp at this; omega
        · exact absurd hij (hdisj ⟨i.val, by omega⟩ ⟨p + q - j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      by_cases hj0 : j.val = 0
      · have : (⟨j.val, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this, h0] at hij
        have := congrArg Fin.val (hQ.2 hij); dsimp at this; omega
      · by_cases hjp : j.val = p
        · have : (⟨j.val, by omega⟩ : Fin (p + 1)) = ⟨p, by omega⟩ := Fin.ext hjp
          rw [this, he] at hij
          have := congrArg Fin.val (hQ.2 hij); dsimp at this; omega
        · exact absurd hij.symm (hdisj ⟨j.val, by omega⟩ ⟨p + q - i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (hQ.2 hij); dsimp at this; apply Fin.ext; omega
  · intro i
    have h1 : (1 : Fin (p + q)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : i.val + 1 = p + q
    · have hsucc : (i + 1 : Fin (p + q)) = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_add, h1, hlast, Nat.mod_self]
      rw [hsucc]
      have h0le : (0 : ℕ) ≤ p := Nat.zero_le _
      by_cases hile : i.val ≤ p
      · simp only [cyc, hile, h0le, ↓reduceDIte]
        have hip : (⟨i.val, by omega⟩ : Fin (p + 1)) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hip, he, h0]
        have hq0 := hQ.1 ⟨0, by omega⟩
        have hq1 : (⟨0, by omega⟩ : Fin q).succ = ⟨q, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hq1] at hq0; exact hq0.symm
      · simp only [cyc, hile, h0le, ↓reduceDIte]
        rw [h0]
        have hq0 := hQ.1 ⟨0, by omega⟩
        have hq1 : (⟨p + q - i.val, by omega⟩ : Fin (q + 1)) = (⟨0, by omega⟩ : Fin q).succ :=
          Fin.ext (by dsimp; omega)
        rw [hq1]; exact hq0.symm
    · have hsucc_val : (i + 1 : Fin (p + q)).val = i.val + 1 := by
        rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hi1 : i.val + 1 ≤ p
      · have hi0 : i.val ≤ p := by omega
        simp only [cyc, hi0, hsucc_val, hi1, ↓reduceDIte]
        have := hP.1 ⟨i.val, by omega⟩
        simpa using this
      · by_cases hi0 : i.val = p
        · have hi0' : i.val ≤ p := by omega
          simp only [cyc, hi0', hsucc_val, hi1, ↓reduceDIte]
          have hip : (⟨i.val, by omega⟩ : Fin (p + 1)) = ⟨p, by omega⟩ := Fin.ext hi0
          rw [hip, he]
          have hq := hQ.1 ⟨q - 1, by omega⟩
          have hq1 : (⟨q - 1, by omega⟩ : Fin q).castSucc = ⟨p + q - (i.val + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hq2 : (⟨q - 1, by omega⟩ : Fin q).succ = ⟨q, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hq1, hq2] at hq; exact hq.symm
        · have hi0' : ¬ i.val ≤ p := by omega
          simp only [cyc, hi0', hsucc_val, hi1, ↓reduceDIte]
          have hq := hQ.1 ⟨p + q - (i.val + 1), by omega⟩
          have hq1 : (⟨p + q - (i.val + 1), by omega⟩ : Fin q).castSucc = ⟨p + q - (i.val + 1), by omega⟩ := rfl
          have hq2 : (⟨p + q - (i.val + 1), by omega⟩ : Fin q).succ = ⟨p + q - i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hq1, hq2] at hq; exact hq.symm

private lemma unique_4path_of_girth7_no8 {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    {P Q : Fin 5 → V}
    (hP : IsSimplePath G 4 P) (hQ : IsSimplePath G 4 Q)
    (h0 : P 0 = Q 0) (h4 : P 4 = Q 4) : P = Q := by
  by_cases hinter : ∃ (i j : Fin 5), 1 ≤ i.val ∧ i.val < 4 ∧ 1 ≤ j.val ∧ j.val < 4 ∧ P i = Q j
  · rcases hinter with ⟨i, j, hi1, hi4, hj1, hj4, hij⟩
    by_cases heq : i.val = j.val
    · have hij' : P i = Q i := by rwa [show j = i from Fin.ext heq.symm] at hij
      have hpre := unique_short_simple_path G hgirth (k := i.val) (by omega)
        (sub_simple_path hP 0 i.val (by omega) (by omega))
        (sub_simple_path hQ 0 i.val (by omega) (by omega))
        (by simpa using h0)
        (by
          have hi' : (⟨0 + i.val, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
          simpa [hi'] using hij')
      have hsuf := unique_short_simple_path G hgirth (k := 4 - i.val) (by omega)
        (sub_simple_path hP i.val 4 (by omega) (by omega))
        (sub_simple_path hQ i.val 4 (by omega) (by omega))
        (by
          have hi' : (⟨i.val + 0, by omega⟩ : Fin 5) = i := Fin.ext rfl
          simpa [hi'] using hij')
        (by
          have h4' : (⟨i.val + (4 - i.val), by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp; omega)
          simpa [h4'] using h4)
      funext x
      by_cases hx : x.val ≤ i.val
      · have := congrFun hpre ⟨x.val, by omega⟩
        have hx' : (⟨0 + x.val, by omega⟩ : Fin 5) = x := Fin.ext (by dsimp; omega)
        simpa [hx'] using this
      · have := congrFun hsuf ⟨x.val - i.val, by omega⟩
        have hx' : (⟨i.val + (x.val - i.val), by omega⟩ : Fin 5) = x := Fin.ext (by dsimp; omega)
        simpa [hx'] using this
    · by_cases hsum : i.val + j.val ≤ 6
      · exact False.elim (no_diff_len_simple_paths G hgirth heq hsum
          (sub_simple_path hP 0 i.val (by omega) (by omega))
          (sub_simple_path hQ 0 j.val (by omega) (by omega))
          (by simpa using h0)
          (by
            have hi' : (⟨0 + i.val, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
            have hj' : (⟨0 + j.val, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
            simpa [hi', hj'] using hij))
      · exact False.elim (no_diff_len_simple_paths G hgirth (by omega) (by omega)
          (sub_simple_path hP i.val 4 (by omega) (by omega))
          (sub_simple_path hQ j.val 4 (by omega) (by omega))
          (by
            have hi' : (⟨i.val + 0, by omega⟩ : Fin 5) = i := Fin.ext rfl
            have hj' : (⟨j.val + 0, by omega⟩ : Fin 5) = j := Fin.ext rfl
            simpa [hi', hj'] using hij)
          (by
            have h4i : (⟨i.val + (4 - i.val), by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp; omega)
            have h4j : (⟨j.val + (4 - j.val), by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp; omega)
            simpa [h4i, h4j] using h4))
  · push Not at hinter
    exact absurd (polygon_of_disjoint_paths G (by omega) (by omega) hP hQ h0 h4 hinter) hno8

private lemma unique_5path_of_girth7_no8_no10 {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    {P Q : Fin 6 → V}
    (hP : IsSimplePath G 5 P) (hQ : IsSimplePath G 5 Q)
    (h0 : P 0 = Q 0) (h5 : P 5 = Q 5) : P = Q := by
  have hunique_le4 : ∀ (k : ℕ) (_ : k ≤ 4) (A B : Fin (k + 1) → V),
      IsSimplePath G k A → IsSimplePath G k B →
      A ⟨0, by omega⟩ = B ⟨0, by omega⟩ → A ⟨k, by omega⟩ = B ⟨k, by omega⟩ → A = B := by
    intro k hk A B hA hB hA0 hAk
    by_cases hk3 : k ≤ 3
    · exact unique_short_simple_path G hgirth hk3 hA hB hA0 hAk
    · have hk4 : k = 4 := by omega
      subst hk4; exact unique_4path_of_girth7_no8 G hgirth hno8 hA hB hA0 hAk
  by_cases hinter : ∃ (i j : Fin 6), 1 ≤ i.val ∧ i.val < 5 ∧ 1 ≤ j.val ∧ j.val < 5 ∧ P i = Q j
  · rcases hinter with ⟨i, j, hi1, hi5, hj1, hj5, hij⟩
    by_cases heq : i.val = j.val
    · have hij' : P i = Q i := by rwa [show j = i from Fin.ext heq.symm] at hij
      have hpre := hunique_le4 i.val (by omega) _ _
        (sub_simple_path hP 0 i.val (by omega) (by omega))
        (sub_simple_path hQ 0 i.val (by omega) (by omega))
        (by simpa using h0)
        (by
          have hi' : (⟨0 + i.val, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
          simpa [hi'] using hij')
      have hsuf := hunique_le4 (5 - i.val) (by omega) _ _
        (sub_simple_path hP i.val 5 (by omega) (by omega))
        (sub_simple_path hQ i.val 5 (by omega) (by omega))
        (by
          have hi' : (⟨i.val + 0, by omega⟩ : Fin 6) = i := Fin.ext rfl
          simpa [hi'] using hij')
        (by
          have h5' : (⟨i.val + (5 - i.val), by omega⟩ : Fin 6) = 5 := Fin.ext (by dsimp; omega)
          simpa [h5'] using h5)
      funext x
      by_cases hx : x.val ≤ i.val
      · have := congrFun hpre ⟨x.val, by omega⟩
        have hx' : (⟨0 + x.val, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
        simpa [hx'] using this
      · have := congrFun hsuf ⟨x.val - i.val, by omega⟩
        have hx' : (⟨i.val + (x.val - i.val), by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
        simpa [hx'] using this
    · by_cases hsum : i.val + j.val ≤ 6
      · exact False.elim (no_diff_len_simple_paths G hgirth heq hsum
          (sub_simple_path hP 0 i.val (by omega) (by omega))
          (sub_simple_path hQ 0 j.val (by omega) (by omega))
          (by simpa using h0)
          (by
            have hi' : (⟨0 + i.val, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
            have hj' : (⟨0 + j.val, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
            simpa [hi', hj'] using hij))
      · exact False.elim (no_diff_len_simple_paths G hgirth (by omega) (by omega)
          (sub_simple_path hP i.val 5 (by omega) (by omega))
          (sub_simple_path hQ j.val 5 (by omega) (by omega))
          (by
            have hi' : (⟨i.val + 0, by omega⟩ : Fin 6) = i := Fin.ext rfl
            have hj' : (⟨j.val + 0, by omega⟩ : Fin 6) = j := Fin.ext rfl
            simpa [hi', hj'] using hij)
          (by
            have h5i : (⟨i.val + (5 - i.val), by omega⟩ : Fin 6) = 5 := Fin.ext (by show i.val + (5 - i.val) = 5; omega)
            have h5j : (⟨j.val + (5 - j.val), by omega⟩ : Fin 6) = 5 := Fin.ext (by show j.val + (5 - j.val) = 5; omega)
            simpa [h5i, h5j] using h5))
  · push Not at hinter
    exact absurd (polygon_of_disjoint_paths G (by omega) (by omega) hP hQ h0 h5 hinter) hno10

private lemma no_4_6_disjoint_start {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    {P : Fin 5 → V} {Q : Fin 7 → V}
    (hP : IsSimplePath G 4 P) (hQ : IsSimplePath G 6 Q)
    (h0 : P 0 = Q 0) (he : P 4 = Q 6) (h1ne : P 1 ≠ Q 1) : False := by
  have hnot35 : P 3 ≠ Q 5 := by
    intro h35
    have hP3 := sub_simple_path hP 0 3 (by omega) (by omega)
    have hQ5 := sub_simple_path hQ 0 5 (by omega) (by omega)
    by_cases hinter : ∃ (i : Fin 4) (j : Fin 6), 1 ≤ i.val ∧ i.val < 3 ∧ 1 ≤ j.val ∧ j.val < 5 ∧
        P ⟨i.val, by omega⟩ = Q ⟨j.val, by omega⟩
    · rcases hinter with ⟨i, j, hi1, hi3, hj1, hj5, hij⟩
      obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle
        (sub_simple_path hP 0 i.val (by omega) (by omega))
        (sub_simple_path hQ 0 j.val (by omega) (by omega))
        (by simpa using h0) (by simpa using hij)
        (Or.inr ⟨1, by omega, by omega, by simpa using h1ne⟩)
      exact hgirth L hL3 (by omega) hcyc
    · push Not at hinter
      exact hno8 (polygon_of_disjoint_paths G (p := 3) (q := 5) (by omega) (by omega) hP3 hQ5
        (by simpa using h0) (by simpa using h35) (fun i j hi1 hi3 hj1 hj5 => by
          simpa using hinter i j hi1 hi3 hj1 hj5))
  by_cases hinter : ∃ (i : Fin 5) (j : Fin 7), 1 ≤ i.val ∧ i.val < 4 ∧ 1 ≤ j.val ∧ j.val < 6 ∧ P i = Q j
  · rcases hinter with ⟨i, j, hi1, hi4, hj1, hj6, hij⟩
    by_cases hsum : i.val + j.val ≤ 6
    · obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle
        (sub_simple_path hP 0 i.val (by omega) (by omega))
        (sub_simple_path hQ 0 j.val (by omega) (by omega))
        (by simpa using h0)
        (by
          have hi' : (⟨0 + i.val, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
          have hj' : (⟨0 + j.val, by omega⟩ : Fin 7) = j := Fin.ext (by dsimp; omega)
          simpa [hi', hj'] using hij)
        (Or.inr ⟨1, by omega, by omega, by simpa using h1ne⟩)
      exact hgirth L hL3 (by omega) hcyc
    · have hdiff_len : 4 - i.val ≠ 6 - j.val := by
        intro heq
        have hi3 : i = 3 := Fin.ext (by omega)
        have hj5 : j = 5 := Fin.ext (by omega)
        rw [hi3, hj5] at hij; exact hnot35 hij
      exact no_diff_len_simple_paths G hgirth hdiff_len (by omega)
        (sub_simple_path hP i.val 4 (by omega) (by omega))
        (sub_simple_path hQ j.val 6 (by omega) (by omega))
        (by
          have hi' : (⟨i.val + 0, by omega⟩ : Fin 5) = i := Fin.ext rfl
          have hj' : (⟨j.val + 0, by omega⟩ : Fin 7) = j := Fin.ext rfl
          simpa [hi', hj'] using hij)
        (by
          have h4i : (⟨i.val + (4 - i.val), by omega⟩ : Fin 5) = 4 := Fin.ext (by show i.val + (4 - i.val) = 4; omega)
          have h6j : (⟨j.val + (6 - j.val), by omega⟩ : Fin 7) = 6 := Fin.ext (by show j.val + (6 - j.val) = 6; omega)
          simpa [h4i, h6j] using he)
  · push Not at hinter
    exact hno10 (polygon_of_disjoint_paths G (p := 4) (q := 6) (by omega) (by omega) hP hQ h0 he hinter)

private def isDumbbell16 {V : Type*} (p : Fin 17 → V) : Prop :=
  ∃ j : Fin 8,
    let q : Fin 16 → V := fun i => p ⟨i.val, by omega⟩
    let j0 : Fin 16 := ⟨j.val, by omega⟩
    q j0 = q (j0 + 7) ∧ q (j0 + 8) = q (j0 + 15)

private lemma cycNB_16_dichotomy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G)
    (p : Fin 17 → V) (hp : IsCycNB G 16 p) :
    isDumbbell16 p ∨
    ∃ s : Fin 16,
      let q : Fin 16 → V := fun i => p ⟨i.val, by omega⟩
      q s = q (s + 7) ∧
      q (s + 1) ≠ q (s + 8) ∧
      q (s + 8) ≠ q (s + 15) ∧
      Function.Injective (fun t : Fin 7 => q (s + ⟨t.val, by omega⟩)) ∧
      Function.Injective (fun t : Fin 9 => q (s + 7 + ⟨t.val, by omega⟩)) := by
  by_cases hdumb : isDumbbell16 p
  · exact Or.inl hdumb
  · right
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
    have ⟨hd1, hd8, s0, hs0_eq⟩ := Nat.find_spec hex
    have hd_min : ∀ d', 1 ≤ d' → d' < d → ∀ t : Fin 16, q t ≠ q (t + ⟨d' % 16, Nat.mod_lt _ (by omega)⟩) :=
      fun d' hd1' hlt t heq => Nat.find_min hex hlt ⟨hd1', by omega, t, heq⟩
    have hd3 : 3 ≤ d := by
      by_contra hlt
      have : d = 1 ∨ d = 2 := by omega
      rcases this with hd_eq | hd_eq
      · have hfin : (⟨d % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 1 := Fin.ext (by simp [hd_eq])
        rw [hfin] at hs0_eq; exact G.ne_of_adj (hq_adj s0) hs0_eq
      · have hfin : (⟨d % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 2 := Fin.ext (by simp [hd_eq])
        rw [hfin] at hs0_eq; exact hq_nb s0 hs0_eq
    have hd_eq7 : d = 7 := by
      by_contra hne7
      have : NeZero d := ⟨by omega⟩
      let c : Fin d → V := fun i => q (s0 + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩)
      have hc_inj : Function.Injective c := by
        intro i j hij; by_contra hne
        rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
        · have hdiff : (s0 + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩) + ⟨(j.val - i.val) % 16, Nat.mod_lt _ (by omega)⟩ =
              s0 + ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext
            rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show i.val + (j.val - i.val) = j.val by omega]
          exact hd_min (j.val - i.val) (by omega) (by have := j.isLt; omega) _ (by rw [hdiff]; exact hij)
        · have hdiff : (s0 + ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩) + ⟨(i.val - j.val) % 16, Nat.mod_lt _ (by omega)⟩ =
              s0 + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext
            rw [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, show j.val + (i.val - j.val) = i.val by omega]
          exact hd_min (i.val - j.val) (by omega) (by have := i.isLt; omega) _ (by rw [hdiff]; exact hij.symm)
      have hc_adj : ∀ i : Fin d, G.Adj (c i) (c (i + 1)) := by
        intro i
        have h1d : ((1 : Fin d) : ℕ) = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
        by_cases hilt : i.val + 1 < d
        · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1d, Nat.mod_eq_of_lt hilt]
          have hstep : (s0 + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩) + 1 =
              s0 + ⟨(i + 1).val % 16, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc, hsucc]; congr 1; apply Fin.ext
            rw [Fin.val_add, show ((1 : Fin 16) : ℕ) = 1 from rfl, Nat.mod_add_mod]
          change G.Adj (q _) (q _); rw [← hstep]; exact hq_adj _
        · have hi_last : i.val = d - 1 := by have := i.isLt; omega
          have hzero : (i + 1).val = 0 := by
            rw [Fin.val_add, h1d, hi_last, show d - 1 + 1 = d by omega, Nat.mod_self]
          have hstep : (s0 + ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩) + 1 =
              s0 + ⟨d % 16, Nat.mod_lt _ (by omega)⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext
            rw [Fin.val_add, show ((1 : Fin 16) : ℕ) = 1 from rfl, Nat.mod_add_mod, hi_last,
              show d - 1 + 1 = d by omega]
          have hz : (⟨(i + 1).val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 0 := Fin.ext (by simp [hzero])
          change G.Adj (q _) (q (s0 + ⟨(i + 1).val % 16, _⟩))
          rw [hz, add_zero, hs0_eq, ← hstep]; exact hq_adj _
      have hcyc_d : cycleGraph d ⊑ G := polygon_copy G (by omega) c hc_inj hc_adj
      by_cases h8 : d = 8
      · rw [h8] at hcyc_d; exact hno8 hcyc_d
      · exact hgirth d hd3 (by omega) hcyc_d
    have hs0_7 : q s0 = q (s0 + 7) := by
      have hfin : (⟨d % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = 7 := Fin.ext (by simp [hd_eq7])
      rwa [hfin] at hs0_eq
    have hex_s : ∃ s : Fin 16, q s = q (s + 7) ∧ q (s + 1) ≠ q (s + 8) := by
      by_contra! hall
      let ofN : ℕ → Fin 16 := fun k => ⟨k % 16, Nat.mod_lt _ (by omega)⟩
      have hofN_succ : ∀ m : ℕ, ofN (m + 1) = ofN m + 1 := fun m => by
        apply Fin.ext; change (m + 1) % 16 = (m % 16 + 1) % 16; omega
      have hper : ∀ k : ℕ, q (s0 + ofN k) = q (s0 + ofN k + 7) := by
        intro k
        induction k with
        | zero =>
          have h0 : ofN 0 = 0 := rfl
          rw [h0, add_zero]; exact hs0_7
        | succ m ih =>
          have := hall (s0 + ofN m) ih
          have h1 : s0 + ofN (m + 1) = s0 + ofN m + 1 := by rw [hofN_succ, add_assoc]
          rw [h1, add_assoc (s0 + ofN m)]; exact this
      have h7 : ∀ t : Fin 16, q t = q (t + 7) := fun t => by
        have ht : t = s0 + ofN (t - s0).val := by
          have hof : ofN (t - s0).val = t - s0 := by
            apply Fin.ext; change (t - s0).val % 16 = (t - s0).val
            exact Nat.mod_eq_of_lt (t - s0).isLt
          rw [hof, add_sub_cancel]
        rw [ht]; exact hper (t - s0).val
      have hstep7 : q s0 = q (s0 + 1) := by
        have h77 : ∀ n : ℕ, q s0 = q (s0 + ofN n * 7) := by
          intro n; induction n with
          | zero =>
            have h0 : ofN 0 * 7 = 0 := rfl
            rw [h0, add_zero]
          | succ m ih =>
            rw [ih, h7 (s0 + ofN m * 7)]; congr 1
            rw [hofN_succ, add_mul, one_mul, add_assoc]
        have h49 : ofN 7 * 7 = (1 : Fin 16) := Fin.ext rfl
        have := h77 7
        rwa [h49] at this
      exact G.ne_of_adj (hq_adj s0) hstep7
    obtain ⟨s, hs7, hs18⟩ := hex_s
    have h7_inj : Function.Injective (fun t : Fin 7 => q (s + ⟨t.val, by omega⟩)) := by
      intro i j hij; by_contra hne
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
      · have hdiff : (s + ⟨i.val, by omega⟩) + ⟨(j.val - i.val) % 16, Nat.mod_lt _ (by omega)⟩ =
            s + ⟨j.val, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add]; dsimp only
          rw [Nat.mod_eq_of_lt (by have := j.isLt; omega), Nat.mod_eq_of_lt (by have := j.isLt; omega)]; omega
        exact hd_min (j.val - i.val) (by omega) (by have := j.isLt; omega) _ (by rw [hdiff]; exact hij)
      · have hdiff : (s + ⟨j.val, by omega⟩) + ⟨(i.val - j.val) % 16, Nat.mod_lt _ (by omega)⟩ =
            s + ⟨i.val, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add]; dsimp only
          rw [Nat.mod_eq_of_lt (by have := i.isLt; omega), Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
        exact hd_min (i.val - j.val) (by omega) (by have := i.isLt; omega) _ (by rw [hdiff]; exact hij.symm)
    have h9_inj : Function.Injective (fun t : Fin 9 => q (s + 7 + ⟨t.val, by omega⟩)) := by
      by_contra hninj9
      unfold Function.Injective at hninj9; push Not at hninj9
      rcases hninj9 with ⟨i, j, hij, hne⟩
      have hex2 : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 8 ∧ ∃ a : ℕ, ∃ _ham : a + m ≤ 8,
          q (s + 7 + ⟨a, by omega⟩) = q (s + 7 + ⟨a + m, by omega⟩) := by
        rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
        · refine ⟨j.val - i.val, by omega, by have := j.isLt; omega, i.val, by have := j.isLt; omega, ?_⟩
          simpa [show i.val + (j.val - i.val) = j.val by omega] using hij
        · refine ⟨i.val - j.val, by omega, by have := i.isLt; omega, j.val, by have := i.isLt; omega, ?_⟩
          simpa [show j.val + (i.val - j.val) = i.val by omega] using hij.symm
      let m := Nat.find hex2
      have ⟨hm1, hm8, a, ham, ha_eq⟩ := Nat.find_spec hex2
      have hm_ge7 : 7 ≤ m := by
        by_contra hlt
        have hdiff : (s + 7 + ⟨a, by omega⟩ : Fin 16) + ⟨m % 16, Nat.mod_lt _ (by omega)⟩ =
            s + 7 + ⟨a + m, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add]; dsimp only
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hd_min m hm1 (by omega) _ (by rw [hdiff]; exact ha_eq)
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
      apply hdumb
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
    have h815_ne : q (s + 8) ≠ q (s + 15) := fun h => by
      have := h9_inj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨8, by omega⟩) (by
        have h1 : s + 7 + ⟨1, by omega⟩ = s + 8 := by rw [add_assoc]; rfl
        have h2 : s + 7 + ⟨8, by omega⟩ = s + 15 := by rw [add_assoc]; rfl
        dsimp only; rw [h1, h2]; exact h)
      simp at this
    exact ⟨s, hs7, hs18, h815_ne, h7_inj, h9_inj⟩

private lemma cycNB_16_dumbbells_card_le_384 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) :
    ((cycNB G 16).filter isDumbbell16).card ≤ 384 * Fintype.card V := by
  let D := (cycNB G 16).filter isDumbbell16
  let S : Finset (Fin 8 × V × V × V × V × V × V) :=
    (Finset.univ : Finset (Fin 8)).biUnion fun j =>
      (Finset.univ : Finset V).biUnion fun u =>
        (G.neighborFinset u).biUnion fun w =>
          ((G.neighborFinset u).erase w).biUnion fun a =>
            ((G.neighborFinset w).erase u).biUnion fun b =>
              ((G.neighborFinset a).erase u).biUnion fun c1 =>
                ((G.neighborFinset b).erase w).image fun c2 => (j, u, w, a, b, c1, c2)
  have hS_card : S.card ≤ 384 * Fintype.card V := by
    have herase2 : ∀ x y : V, G.Adj x y → ((G.neighborFinset y).erase x).card = 2 := by
      intro x y hxy
      have hmem : x ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm
      rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, hdeg y]
    calc S.card
        ≤ ∑ _j : Fin 8,
            ((Finset.univ : Finset V).biUnion fun u =>
              (G.neighborFinset u).biUnion fun w =>
                ((G.neighborFinset u).erase w).biUnion fun a =>
                  ((G.neighborFinset w).erase u).biUnion fun b =>
                    ((G.neighborFinset a).erase u).biUnion fun c1 =>
                      ((G.neighborFinset b).erase w).image fun c2 => (_j, u, w, a, b, c1, c2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V,
            ((G.neighborFinset u).biUnion fun w =>
              ((G.neighborFinset u).erase w).biUnion fun a =>
                ((G.neighborFinset w).erase u).biUnion fun b =>
                  ((G.neighborFinset a).erase u).biUnion fun c1 =>
                    ((G.neighborFinset b).erase w).image fun c2 => (_j, u, w, a, b, c1, c2)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u,
            (((G.neighborFinset u).erase w).biUnion fun a =>
              ((G.neighborFinset w).erase u).biUnion fun b =>
                ((G.neighborFinset a).erase u).biUnion fun c1 =>
                  ((G.neighborFinset b).erase w).image fun c2 => (_j, u, w, a, b, c1, c2)).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u, ∑ a ∈ (G.neighborFinset u).erase w,
            (((G.neighborFinset w).erase u).biUnion fun b =>
              ((G.neighborFinset a).erase u).biUnion fun c1 =>
                ((G.neighborFinset b).erase w).image fun c2 => (_j, u, w, a, b, c1, c2)).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u, ∑ a ∈ (G.neighborFinset u).erase w,
            ∑ b ∈ (G.neighborFinset w).erase u,
              (((G.neighborFinset a).erase u).biUnion fun c1 =>
                ((G.neighborFinset b).erase w).image fun c2 => (_j, u, w, a, b, c1, c2)).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u, ∑ a ∈ (G.neighborFinset u).erase w,
            ∑ b ∈ (G.neighborFinset w).erase u, ∑ _c1 ∈ (G.neighborFinset a).erase u,
              (((G.neighborFinset b).erase w).image fun c2 => (_j, u, w, a, b, _c1, c2)).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 8, ∑ u : V, ∑ w ∈ G.neighborFinset u, ∑ a ∈ (G.neighborFinset u).erase w,
            ∑ b ∈ (G.neighborFinset w).erase u, ∑ _c1 ∈ (G.neighborFinset a).erase u, 2 := by
            refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun a _ =>
                Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun _ _ => ?_
            have hwb : G.Adj w b := (SimpleGraph.mem_neighborFinset G w b).mp (Finset.mem_erase.mp hb).2
            calc (((G.neighborFinset b).erase w).image _).card
                ≤ ((G.neighborFinset b).erase w).card := Finset.card_image_le
              _ = 2 := herase2 w b hwb
      _ = 384 * Fintype.card V := by
            have hinner : ∀ u : V,
                ∑ w ∈ G.neighborFinset u, ∑ a ∈ (G.neighborFinset u).erase w,
                  ∑ b ∈ (G.neighborFinset w).erase u, ∑ _c1 ∈ (G.neighborFinset a).erase u, (2 : ℕ) = 48 := by
              intro u
              have h1 : ∀ w ∈ G.neighborFinset u,
                  ∑ a ∈ (G.neighborFinset u).erase w,
                    ∑ b ∈ (G.neighborFinset w).erase u, ∑ _c1 ∈ (G.neighborFinset a).erase u, (2 : ℕ) = 16 := by
                intro w hw
                have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
                have h2 : ∀ a ∈ (G.neighborFinset u).erase w,
                    ∑ b ∈ (G.neighborFinset w).erase u, ∑ _c1 ∈ (G.neighborFinset a).erase u, (2 : ℕ) = 8 := by
                  intro a ha
                  have hua : G.Adj u a := (SimpleGraph.mem_neighborFinset G u a).mp (Finset.mem_erase.mp ha).2
                  have h3 : ∀ b ∈ (G.neighborFinset w).erase u,
                      ∑ _c1 ∈ (G.neighborFinset a).erase u, (2 : ℕ) = 4 := by
                    intro b _
                    rw [Finset.sum_const, herase2 u a hua]; rfl
                  rw [Finset.sum_congr rfl h3, Finset.sum_const, herase2 u w huw]; rfl
                rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem hw,
                  card_neighborFinset_eq_degree, hdeg u]; rfl
              rw [Finset.sum_congr rfl h1, Finset.sum_const, card_neighborFinset_eq_degree, hdeg u]; rfl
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
    if h : isDumbbell16 p then Classical.choose h else 0
  have hjOf_spec : ∀ p ∈ D,
      let j0 : Fin 16 := ⟨(jOf p).val, by omega⟩
      mkQ p j0 = mkQ p (j0 + 7) ∧ mkQ p (j0 + 8) = mkQ p (j0 + 15) := by
    intro p hp
    have hd : isDumbbell16 p := (Finset.mem_filter.mp hp).2
    have hspec := Classical.choose_spec hd
    have hjeq : (⟨(jOf p).val, by omega⟩ : Fin 16) = ⟨(Classical.choose hd).val, by omega⟩ := by
      apply Fin.ext; dsimp only [jOf]; rw [dif_pos hd]
    dsimp only; rw [hjeq]; exact hspec
  let Φ : (Fin 17 → V) → Fin 8 × V × V × V × V × V × V := fun p =>
    let j := jOf p
    let j0 : Fin 16 := ⟨j.val, by omega⟩
    (j, mkQ p j0, mkQ p (j0 + 8), mkQ p (j0 + 1), mkQ p (j0 + 9), mkQ p (j0 + 2), mkQ p (j0 + 10))
  -- Φ maps cycNB G 16 into S
  have hΦ_mem : ∀ p ∈ D, Φ p ∈ S := by
    intro p hp
    have ⟨hq_adj, hq_nb⟩ := hQ_props p (Finset.mem_filter.mp hp).1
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
    have hac1 : G.Adj (mkQ p (j0 + 1)) (mkQ p (j0 + 2)) := by
      have : (j0 + 1 : Fin 16) + 1 = j0 + 2 := by rw [add_assoc]; rfl
      rw [← this]; exact hq_adj _
    have hc1u : mkQ p (j0 + 2) ≠ mkQ p j0 := (hq_nb j0).symm
    have hbc2 : G.Adj (mkQ p (j0 + 9)) (mkQ p (j0 + 10)) := by
      have : (j0 + 9 : Fin 16) + 1 = j0 + 10 := by rw [add_assoc]; rfl
      rw [← this]; exact hq_adj _
    have hc2w : mkQ p (j0 + 10) ≠ mkQ p (j0 + 8) := by
      have : (j0 + 8 : Fin 16) + 2 = j0 + 10 := by rw [add_assoc]; rfl
      rw [← this]; exact (hq_nb (j0 + 8)).symm
    simp only [S, Φ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨j, mkQ p j0, mkQ p (j0 + 8), huw, mkQ p (j0 + 1), ⟨haw, hua⟩, mkQ p (j0 + 9), ⟨hbu, hwb⟩,
      mkQ p (j0 + 2), ⟨hc1u, hac1⟩, mkQ p (j0 + 10), ⟨hc2w, hbc2⟩, rfl⟩
  -- Φ is injective on cycNB G 16!
  have hΦ_inj : Set.InjOn Φ (D : Set (Fin 17 → V)) := by
    intro p1 hp1 p2 hp2 heq
    have hp1' : p1 ∈ D := hp1
    have hp2' : p2 ∈ D := hp2
    have ⟨hq1_adj, hq1_nb⟩ := hQ_props p1 (Finset.mem_filter.mp hp1').1
    have ⟨hq2_adj, hq2_nb⟩ := hQ_props p2 (Finset.mem_filter.mp hp2').1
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
      have := congrArg (fun x => x.2.2.2.2.1) heq; dsimp only [Φ] at this; rwa [hj2] at this
    have hc1 : mkQ p1 (j0 + 2) = mkQ p2 (j0 + 2) := by
      have := congrArg (fun x => x.2.2.2.2.2.1) heq; dsimp only [Φ] at this; rwa [hj2] at this
    have hc2 : mkQ p1 (j0 + 10) = mkQ p2 (j0 + 10) := by
      have := congrArg (fun x => x.2.2.2.2.2.2) heq; dsimp only [Φ] at this; rwa [hj2] at this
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
      refine unique_c7_through_3path G hgirth hno8 (hq1_adj j0)
        (by rw [h1_07]; have h67 : (j0 + 6 : Fin 16) + 1 = j0 + 7 := add_assoc j0 6 1; rw [← h67]; exact (hq1_adj (j0 + 6)).symm)
        h1_16 _ _ rfl rfl hc1_u ?_ ?_ ha.symm h6_eq.symm (fun t => hu.symm ▸ hc2_u t) ?_ ?_ hc1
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
      refine unique_c7_through_3path G hgirth hno8
        (u := mkQ p1 (j0 + 8)) (a := mkQ p1 (j0 + 8 + 1)) (b := mkQ p1 (j0 + 8 + 6))
        (hq1_adj (j0 + 8))
        (by rw [h1_815]; have h145 : (j0 + 8 + 6 : Fin 16) + 1 = j0 + 15 := (by rw [add_assoc, add_assoc]; rfl); rw [← h145]; exact (hq1_adj (j0 + 8 + 6)).symm)
        h1_914 _ _ rfl rfl hc1_w ?_ ?_
        (by change mkQ p2 (j0 + 8 + 1) = mkQ p1 (j0 + 8 + 1); rw [add_assoc]; exact hb.symm)
        (by change mkQ p2 (j0 + 8 + 6) = mkQ p1 (j0 + 8 + 6); rw [add_assoc]; exact h14_eq.symm)
        (fun t => hw.symm ▸ hc2_w t) ?_ ?_
        (by change mkQ p1 (j0 + 8 + 2) = mkQ p2 (j0 + 8 + 2); rw [add_assoc]; exact hc2)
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
      have h10 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1').1).2.1.1
      have h20 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2').1).2.1.1
      rw [← h10, ← h20]; exact hq_eq 0
  calc D.card = (D.image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ S.card := Finset.card_le_card fun x hx => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hΦ_mem p hp
    _ ≤ 384 * Fintype.card V := hS_card

/-! ### Polynomial `p(x)` certificate and integer-rounding trace bound -/


private lemma no_3_5_disjoint_start {V : Type*} (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    {P : Fin 4 → V} {Q : Fin 6 → V}
    (hP : IsSimplePath G 3 P) (hQ : IsSimplePath G 5 Q)
    (h0 : P 0 = Q 0) (he : P 3 = Q 5) (h1ne : P 1 ≠ Q 1) : False := by
  by_cases hinter : ∃ (i : Fin 4) (j : Fin 6), 1 ≤ i.val ∧ i.val < 3 ∧ 1 ≤ j.val ∧ j.val < 5 ∧ P i = Q j
  · rcases hinter with ⟨i, j, hi1, hi3, hj1, hj5, hij⟩
    obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle
      (sub_simple_path hP 0 i.val (by omega) (by omega))
      (sub_simple_path hQ 0 j.val (by omega) (by omega))
      (by simpa using h0)
      (by
        have hi' : (⟨0 + i.val, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
        have hj' : (⟨0 + j.val, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
        simpa [hi', hj'] using hij)
      (Or.inr ⟨1, by omega, by omega, by simpa using h1ne⟩)
    exact hgirth L hL3 (by omega) hcyc
  · push Not at hinter
    exact hno8 (polygon_of_disjoint_paths G (p := 3) (q := 5) (by omega) (by omega) hP hQ h0 he hinter)

private lemma cubic_third_neighbor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (v x y z1 z2 : V)
    (hx : G.Adj v x) (hy : G.Adj v y) (hz1 : G.Adj v z1) (hz2 : G.Adj v z2)
    (hxy : x ≠ y) (hxz1 : x ≠ z1) (hyz1 : y ≠ z1) (hxz2 : x ≠ z2) (hyz2 : y ≠ z2) :
    z1 = z2 := by
  by_contra hne
  have hsub : ({x, y, z1, z2} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, z1, z2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hxy, hxz1, hyz1, hxz2, hyz2, hne]
  have hle := Finset.card_le_card hsub
  rw [hcard, ← SimpleGraph.degree, hdeg v] at hle; omega

private lemma c7c9_h15_eq_6 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (q : Fin 16 → V) (s : Fin 16)
    (hq_adj : ∀ i : Fin 16, G.Adj (q i) (q (i + 1)))
    (hq_nb : ∀ i : Fin 16, q i ≠ q (i + 2))
    (hs7 : q s = q (s + 7)) (hs18 : q (s + 1) ≠ q (s + 8)) (hs815 : q (s + 8) ≠ q (s + 15))
    (h7inj : Function.Injective (fun t : Fin 7 => q (s + ⟨t.val, by omega⟩))) :
    q (s + 15) = q (s + 6) := by
  have h16 : q (s + 1) ≠ q (s + 6) := fun h => by
    have := h7inj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨6, by omega⟩) h; simp at this
  have hadj_1 : G.Adj (q s) (q (s + 1)) := hq_adj s
  have hadj_6 : G.Adj (q s) (q (s + 6)) := by
    rw [hs7]; have : (s + 6 : Fin 16) + 1 = s + 7 := by rw [add_assoc]; rfl
    rw [← this]; exact (hq_adj _).symm
  have hadj_8 : G.Adj (q s) (q (s + 8)) := by
    rw [hs7]; have : (s + 7 : Fin 16) + 1 = s + 8 := by rw [add_assoc]; rfl
    rw [← this]; exact hq_adj _
  have hadj_15 : G.Adj (q s) (q (s + 15)) := by
    have h16' : (s + 15 : Fin 16) + 1 = s := by rw [add_assoc]; exact add_zero s
    have h := hq_adj (s + 15); rw [h16'] at h; exact h.symm
  have h68 : q (s + 6) ≠ q (s + 8) := by
    have : (s + 6 : Fin 16) + 2 = s + 8 := by rw [add_assoc]; rfl
    rw [← this]; exact hq_nb _
  have h115 : q (s + 1) ≠ q (s + 15) := by
    have : (s + 15 : Fin 16) + 2 = s + 1 := by rw [add_assoc]; rfl
    exact Ne.symm (by rw [← this]; exact hq_nb _)
  exact (cubic_third_neighbor G hdeg (q s) (q (s + 1)) (q (s + 8)) (q (s + 6)) (q (s + 15))
    hadj_1 hadj_8 hadj_6 hadj_15 hs18 h16 h68.symm h115 hs815).symm

private lemma c7c9_h14_eq_5_cross_eq7 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (q : Fin 16 → V) (s : Fin 16)
    (hq_adj : ∀ i : Fin 16, G.Adj (q i) (q (i + 1)))
    (hs7 : q s = q (s + 7))
    (h7inj : Function.Injective (fun t : Fin 7 => q (s + ⟨t.val, by omega⟩)))
    (h9inj : Function.Injective (fun t : Fin 9 => q (s + 7 + ⟨t.val, by omega⟩)))
    (h156 : q (s + 15) = q (s + 6))
    (hP_c7 : IsSimplePath G 6 (fun i : Fin 7 => q (s + ⟨i.val, by omega⟩)))
    (hQ_c9_rev : IsSimplePath G 8 (fun i : Fin 9 =>
        if h : i.val = 0 then q s else q (s + ⟨16 - i.val, by omega⟩)))
    (i j : ℕ) (hi6 : i ≤ 6) (hi0 : i ≠ 0) (hi6' : i ≠ 6)
    (hj7 : 7 ≤ j) (hj13 : j ≤ 13)
    (hD : ¬ j - i ≤ 6) (hC : ¬ i + (14 - j) ≤ 6)
    (hij : q (s + ⟨i, by omega⟩) = q (s + ⟨21 - j, by omega⟩)) :
    False := by
  have h16_ne : q (s + 1) ≠ q (s + 6) := fun h => by
    have := h7inj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨6, by omega⟩) h; simp at this
  have hj_eq : j = i + 7 := by omega
  by_cases hi12 : i ≤ 2
  · -- hP_c7[0..i] (len i) vs hQ_c9_rev[0..i+2] (len i+2), sum = 2i + 2 ≤ 6!
    have hPu := sub_simple_path hP_c7 0 i (by omega) (by omega)
    have hQu := sub_simple_path hQ_c9_rev 0 (i + 2) (by omega) (by omega)
    exact no_diff_len_simple_paths G hgirth (by omega) (by omega) hPu hQu
      (by simp)
      (by
        dsimp only
        rw [dif_neg (by omega)]
        have h1 : (⟨0 + (i - 0), by omega⟩ : Fin 16) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨16 - (0 + (i + 2 - 0)), by omega⟩ : Fin 16) = ⟨21 - j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hij)
  · by_cases hi45 : 4 ≤ i
    · -- Paths from b = q(s+6) to q(s+i): rev hP_c7[i..6] (len 6-i) vs b-u-z..q(s+14-j) (len 8-i)!
      -- Wait: b-u-z..q(s+21-j): t=0 -> b=q(s+15), t=1 -> u=q(s+7), t=2 -> z=q(s+8), ..., t=8-i -> q(s+14-i)=q(s+21-j)!
      have hPb : IsSimplePath G (6 - i) (fun t : Fin (6 - i + 1) => q (s + ⟨6 - t.val, by omega⟩)) := by
        refine ⟨fun t => ?_, fun t1 t2 ht => ?_⟩
        · dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (s + ⟨6 - (t.val + 1), by omega⟩ : Fin 16) + 1 = s + ⟨6 - t.val, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
            change (6 - (t.val + 1) + 1) % 16 = 6 - t.val
            rw [show 6 - (t.val + 1) + 1 = 6 - t.val by omega, Nat.mod_eq_of_lt (by omega)]
          rw [← this]; exact (hq_adj _).symm
        · have := congrArg Fin.val (h7inj (a₁ := ⟨6 - t1.val, by omega⟩) (a₂ := ⟨6 - t2.val, by omega⟩) ht)
          dsimp at this; exact Fin.ext (by omega)
      have hQb : IsSimplePath G (8 - i) (fun t : Fin (8 - i + 1) =>
          if t.val = 0 then q (s + 15) else q (s + 7 + ⟨t.val - 1, by omega⟩)) := by
        refine ⟨fun t => ?_, fun t1 t2 ht => ?_⟩
        · dsimp only [Fin.val_castSucc, Fin.val_succ]
          by_cases ht0 : t.val = 0
          · simp only [ht0, ↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega, Nat.add_sub_cancel]
            have : (s + 15 : Fin 16) + 1 = s := by rw [add_assoc]; exact add_zero s
            have h := hq_adj (s + 15); rw [this, hs7] at h; simpa using h
          · simp only [ht0, show t.val + 1 ≠ 0 by omega, ↓reduceIte]
            have : (s + 7 + ⟨t.val - 1, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨t.val + 1 - 1, by omega⟩ := by
              rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
              change (t.val - 1 + 1) % 16 = t.val + 1 - 1
              rw [show t.val - 1 + 1 = t.val + 1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            rw [← this]; exact hq_adj _
        · by_cases h1 : t1.val = 0 <;> by_cases h2 : t2.val = 0
          · exact Fin.ext (by omega)
          · simp only [h1, h2, ↓reduceIte] at ht
            have h15' : q (s + 15) = q (s + 7 + ⟨8, by omega⟩) := by congr 1; rw [add_assoc]; rfl
            rw [h15'] at ht; have := congrArg Fin.val (h9inj (a₁ := ⟨8, by omega⟩) (a₂ := ⟨t2.val - 1, by omega⟩) ht); dsimp at this; omega
          · simp only [h1, h2, ↓reduceIte] at ht
            have h15' : q (s + 15) = q (s + 7 + ⟨8, by omega⟩) := by congr 1; rw [add_assoc]; rfl
            rw [h15'] at ht; have := congrArg Fin.val (h9inj (a₁ := ⟨t1.val - 1, by omega⟩) (a₂ := ⟨8, by omega⟩) ht); dsimp at this; omega
          · simp only [h1, h2, ↓reduceIte] at ht
            have := congrArg Fin.val (h9inj (a₁ := ⟨t1.val - 1, by omega⟩) (a₂ := ⟨t2.val - 1, by omega⟩) ht); dsimp at this; exact Fin.ext (by omega)
      exact no_diff_len_simple_paths G hgirth (by omega) (by omega) hPb hQb
        (by simp [h156])
        (by
          simp only [show 8 - i ≠ 0 by omega, ↓reduceIte]
          have h1 : (⟨6 - (6 - i), by omega⟩ : Fin 16) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (s + 7 + ⟨8 - i - 1, by omega⟩ : Fin 16) = s + ⟨21 - j, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; change (7 + (8 - i - 1)) % 16 = 21 - j; omega
          rw [h1, h2]; exact hij)
    · -- i = 3, j = 10: hP_c7[0..3] (len 3) vs hQ_c9_rev[0..5] (len 5)
      have hi3 : i = 3 := by omega
      subst hi3
      have hP3 := sub_simple_path hP_c7 0 3 (by omega) (by omega)
      have hQ5 := sub_simple_path hQ_c9_rev 0 5 (by omega) (by omega)
      exact no_3_5_disjoint_start G hgirth hno8 hP3 hQ5 (by simp)
        (by
          dsimp only
          rw [dif_neg (by decide)]
          have h1 : (⟨0 + (3 : Fin 4).val, by omega⟩ : Fin 16) = ⟨3, by omega⟩ := Fin.ext rfl
          have h2 : (⟨16 - (0 + (5 : Fin 6).val), by omega⟩ : Fin 16) = ⟨21 - j, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact hij)
        (by dsimp only; simpa [h156] using h16_ne)

private lemma c7c9_h14_eq_5_no_cross {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (q : Fin 16 → V) (s : Fin 16)
    (hq_adj : ∀ i : Fin 16, G.Adj (q i) (q (i + 1)))
    (hs7 : q s = q (s + 7)) (hs18 : q (s + 1) ≠ q (s + 8))
    (h7inj : Function.Injective (fun t : Fin 7 => q (s + ⟨t.val, by omega⟩)))
    (h9inj : Function.Injective (fun t : Fin 9 => q (s + 7 + ⟨t.val, by omega⟩)))
    (h156 : q (s + 15) = q (s + 6)) (h145 : q (s + 14) ≠ q (s + 5))
    (hP_c7 : IsSimplePath G 6 (fun i : Fin 7 => q (s + ⟨i.val, by omega⟩)))
    (hQ_c9_rev : IsSimplePath G 8 (fun i : Fin 9 =>
        if h : i.val = 0 then q s else q (s + ⟨16 - i.val, by omega⟩)))
    (i j : ℕ) (hi6 : i ≤ 6) (hi0 : i ≠ 0) (hi6' : i ≠ 6)
    (hj7 : 7 ≤ j) (hj13 : j ≤ 13)
    (hij : q (s + ⟨i, by omega⟩) = q (s + ⟨21 - j, by omega⟩)) :
    False := by
  have h16_ne : q (s + 1) ≠ q (s + 6) := fun h => by
    have := h7inj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨6, by omega⟩) h; simp at this
  by_cases hD : j - i ≤ 6
  · -- Paths from b = q(s+6) to q(s+i): reverse of hP_c7[i..6] (len 6-i) and hQ_c9_rev[1..j-5] (len j-6)
    have hPb : IsSimplePath G (6 - i) (fun t : Fin (6 - i + 1) => q (s + ⟨6 - t.val, by omega⟩)) := by
      refine ⟨fun t => ?_, fun t1 t2 ht => ?_⟩
      · dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (s + ⟨6 - (t.val + 1), by omega⟩ : Fin 16) + 1 = s + ⟨6 - t.val, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          change (6 - (t.val + 1) + 1) % 16 = 6 - t.val
          rw [show 6 - (t.val + 1) + 1 = 6 - t.val by omega, Nat.mod_eq_of_lt (by omega)]
        rw [← this]; exact (hq_adj _).symm
      · have := congrArg Fin.val (h7inj (a₁ := ⟨6 - t1.val, by omega⟩) (a₂ := ⟨6 - t2.val, by omega⟩) ht)
        dsimp at this; exact Fin.ext (by omega)
    have hQb := sub_simple_path hQ_c9_rev 1 (j - 5) (by omega) (by omega)
    have hstart : (fun t : Fin (6 - i + 1) => q (s + ⟨6 - t.val, by omega⟩)) ⟨0, by omega⟩ =
        (fun t : Fin (j - 5 - 1 + 1) => if h : (1 + t.val) = 0 then q s else q (s + ⟨16 - (1 + t.val), by omega⟩)) ⟨0, by omega⟩ := by
      simp [h156]
    have hend : (fun t : Fin (6 - i + 1) => q (s + ⟨6 - t.val, by omega⟩)) ⟨6 - i, by omega⟩ =
        (fun t : Fin (j - 5 - 1 + 1) => if h : (1 + t.val) = 0 then q s else q (s + ⟨16 - (1 + t.val), by omega⟩)) ⟨j - 5 - 1, by omega⟩ := by
      dsimp only
      simp only [show 1 + (j - 5 - 1) ≠ 0 by omega, ↓reduceDIte]
      have h1 : 6 - (6 - i) = i := by omega
      have h2 : 16 - (1 + (j - 5 - 1)) = 21 - j := by omega
      simp only [h1, h2]; exact hij
    have hne_paths : (6 - i) ≠ (j - 5 - 1) ∨ ∃ r : ℕ, ∃ hr1 : r ≤ 6 - i, ∃ hr2 : r ≤ j - 5 - 1,
        q (s + ⟨6 - r, by omega⟩) ≠ (if h : 1 + r = 0 then q s else q (s + ⟨16 - (1 + r), by omega⟩)) := by
      refine Or.inr ⟨1, by omega, by omega, ?_⟩
      simp only [show 1 + 1 ≠ 0 by omega, ↓reduceDIte]
      exact fun h => h145 h.symm
    obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle hPb hQb hstart hend hne_paths
    exact hgirth L hL3 (by omega) hcyc
  · by_cases hC : i + (14 - j) ≤ 6
    · -- Paths from u = q(s) to q(s+i): hP_c7[0..i] (len i) and C9[0..14-j] (len 14-j)
      have hPu := sub_simple_path hP_c7 0 i (by omega) (by omega)
      have hQu : IsSimplePath G (14 - j) (fun t : Fin (14 - j + 1) => q (s + 7 + ⟨t.val, by omega⟩)) := by
        refine ⟨fun t => ?_, fun t1 t2 ht => ?_⟩
        · dsimp only [Fin.val_castSucc, Fin.val_succ]
          have : (s + 7 + ⟨t.val, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨t.val + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (t.val + 1) % 16 = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
          rw [← this]; exact hq_adj _
        · have := congrArg Fin.val (h9inj (a₁ := ⟨t1.val, by omega⟩) (a₂ := ⟨t2.val, by omega⟩) ht)
          dsimp at this; exact Fin.ext this
      have hstart : (fun t : Fin (i - 0 + 1) => q (s + ⟨0 + t.val, by omega⟩)) ⟨0, by omega⟩ =
          q (s + 7 + ⟨0, by omega⟩) := by simp [hs7]
      have hend : (fun t : Fin (i - 0 + 1) => q (s + ⟨0 + t.val, by omega⟩)) ⟨i - 0, by omega⟩ =
          q (s + 7 + ⟨14 - j, by omega⟩) := by
        dsimp only
        have h1 : (s + ⟨0 + (i - 0), by omega⟩ : Fin 16) = s + ⟨i, by omega⟩ := by congr 1; apply Fin.ext; dsimp; omega
        have h2 : (s + 7 + ⟨14 - j, by omega⟩ : Fin 16) = s + ⟨21 - j, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; change (7 + (14 - j)) % 16 = 21 - j; omega
        rw [h1, h2]; exact hij
      have hne_paths : (i - 0) ≠ (14 - j) ∨ ∃ r : ℕ, ∃ hr1 : r ≤ i - 0, ∃ hr2 : r ≤ 14 - j,
          q (s + ⟨0 + r, by omega⟩) ≠ q (s + 7 + ⟨r, by omega⟩) := by
        refine Or.inr ⟨1, by omega, by omega, ?_⟩
        have h1 : (s + ⟨0 + 1, by omega⟩ : Fin 16) = s + 1 := rfl
        have h2 : (s + 7 + ⟨1, by omega⟩ : Fin 16) = s + 8 := by rw [add_assoc]; rfl
        rw [h1, h2]; exact hs18
      obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle hPu hQu hstart hend hne_paths
      exact hgirth L hL3 (by omega) hcyc
    · exact c7c9_h14_eq_5_cross_eq7 G hgirth hno8 q s hq_adj hs7 h7inj h9inj h156 hP_c7 hQ_c9_rev i j hi6 hi0 hi6' hj7 hj13 hD hC hij

private lemma c7c9_h14_eq_5 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno14 : ¬ cycleGraph 14 ⊑ G)
    (q : Fin 16 → V) (s : Fin 16)
    (hq_adj : ∀ i : Fin 16, G.Adj (q i) (q (i + 1)))
    (hs7 : q s = q (s + 7)) (hs18 : q (s + 1) ≠ q (s + 8))
    (h7inj : Function.Injective (fun t : Fin 7 => q (s + ⟨t.val, by omega⟩)))
    (h9inj : Function.Injective (fun t : Fin 9 => q (s + 7 + ⟨t.val, by omega⟩)))
    (h156 : q (s + 15) = q (s + 6)) :
    q (s + 14) = q (s + 5) := by
  by_contra h145
  let r : Fin 14 → V := fun i =>
    if i.val ≤ 6 then q (s + ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩)
    else q (s + ⟨(21 - i.val) % 16, Nat.mod_lt _ (by decide)⟩)
  have hr_adj : ∀ i : Fin 14, G.Adj (r i) (r (i + 1)) := by
    intro i
    have h1val : ((1 : Fin 14) : ℕ) = 1 := rfl
    by_cases hi5 : i.val < 6
    · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hle1 : i.val ≤ 6 := by omega
      have hle2 : (i + 1).val ≤ 6 := by omega
      simp only [r]; rw [if_pos hle1, if_pos hle2]; simp only [hsucc, Nat.mod_eq_of_lt (show i.val < 16 by omega), Nat.mod_eq_of_lt (show i.val + 1 < 16 by omega)]
      have : (s + ⟨i.val, by omega⟩ : Fin 16) + 1 = s + ⟨i.val + 1, by omega⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1) % 16 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
      rw [← this]; exact hq_adj _
    · by_cases hi6 : i.val = 6
      · have hsucc : (i + 1).val = 7 := by rw [Fin.val_add, h1val, hi6]
        have hle1 : i.val ≤ 6 := by omega
        have hle2 : ¬ (i + 1).val ≤ 6 := by omega
        simp only [r, hle1, hle2, ↓reduceIte, hi6, hsucc]; simp only [Nat.reduceMod, Fin.mk_zero]
        change G.Adj (q (s + 6)) (q (s + 14))
        rw [← h156]
        have : (s + 14 : Fin 16) + 1 = s + 15 := by rw [add_assoc]; rfl
        rw [← this]; exact (hq_adj _).symm
      · by_cases hi13 : i.val = 13
        · have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hi13]
          have hle1 : ¬ i.val ≤ 6 := by omega
          have hle2 : (i + 1).val ≤ 6 := by omega
          simp only [r, hle1, hle2, ↓reduceIte, hi13, hzero]; simp only [Nat.reduceMod, Fin.mk_zero]
          change G.Adj (q (s + 8)) (q (s + 0))
          rw [add_zero, hs7]
          have : (s + 7 : Fin 16) + 1 = s + 8 := by rw [add_assoc]; rfl
          rw [← this]; exact (hq_adj _).symm
        · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
          have hle1 : ¬ i.val ≤ 6 := by omega
          have hle2 : ¬ (i + 1).val ≤ 6 := by omega
          simp only [r]; rw [if_neg hle1, if_neg hle2]; simp only [hsucc, Nat.mod_eq_of_lt (show 21 - i.val < 16 by omega), Nat.mod_eq_of_lt (show 21 - (i.val + 1) < 16 by omega)]
          have : (s + ⟨21 - (i.val + 1), by omega⟩ : Fin 16) + 1 = s + ⟨21 - i.val, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
            change (21 - (i.val + 1) + 1) % 16 = 21 - i.val
            rw [show 21 - (i.val + 1) + 1 = 21 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
          rw [← this]; exact (hq_adj _).symm
  have hP_c7 : IsSimplePath G 6 (fun i : Fin 7 => q (s + ⟨i.val, by omega⟩)) := by
    refine ⟨fun i => ?_, fun i j hij => h7inj hij⟩
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    have : (s + ⟨i.val, by omega⟩ : Fin 16) + 1 = s + ⟨i.val + 1, by omega⟩ := by
      rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1) % 16 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
    rw [← this]; exact hq_adj _
  have hQ_c9_rev : IsSimplePath G 8 (fun i : Fin 9 =>
      if h : i.val = 0 then q s else q (s + ⟨16 - i.val, by have := i.isLt; omega⟩)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · dsimp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, show (0 : ℕ) + 1 ≠ 0 by omega]
        have : (s + 15 : Fin 16) + 1 = s := by rw [add_assoc]; exact add_zero s
        have h := hq_adj (s + 15); rw [this] at h; exact h.symm
      · simp only [hi0, show i.val + 1 ≠ 0 by omega, ↓reduceDIte]
        have : (s + ⟨16 - (i.val + 1), by omega⟩ : Fin 16) + 1 = s + ⟨16 - i.val, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          change (16 - (i.val + 1) + 1) % 16 = 16 - i.val
          rw [show 16 - (i.val + 1) + 1 = 16 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
        rw [← this]; exact (hq_adj _).symm
    · by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceDIte] at hij
        have h0 : q s = q (s + 7 + ⟨0, by omega⟩) := by simp [hs7]
        have hj' : q (s + ⟨16 - j.val, by omega⟩) = q (s + 7 + ⟨9 - j.val, by omega⟩) := by
          congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 16 - j.val = (7 + (9 - j.val)) % 16; omega
        rw [h0, hj'] at hij
        have := congrArg Fin.val (h9inj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨9 - j.val, by omega⟩) hij); dsimp at this; omega
      · simp only [hi0, hj0, ↓reduceDIte] at hij
        have h0 : q s = q (s + 7 + ⟨0, by omega⟩) := by simp [hs7]
        have hi' : q (s + ⟨16 - i.val, by omega⟩) = q (s + 7 + ⟨9 - i.val, by omega⟩) := by
          congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 16 - i.val = (7 + (9 - i.val)) % 16; omega
        rw [h0, hi'] at hij
        have := congrArg Fin.val (h9inj (a₁ := ⟨9 - i.val, by omega⟩) (a₂ := ⟨0, by omega⟩) hij); dsimp at this; omega
      · simp only [hi0, hj0, ↓reduceDIte] at hij
        have hi' : q (s + ⟨16 - i.val, by omega⟩) = q (s + 7 + ⟨9 - i.val, by omega⟩) := by
          congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 16 - i.val = (7 + (9 - i.val)) % 16; omega
        have hj' : q (s + ⟨16 - j.val, by omega⟩) = q (s + 7 + ⟨9 - j.val, by omega⟩) := by
          congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 16 - j.val = (7 + (9 - j.val)) % 16; omega
        rw [hi', hj'] at hij
        have := congrArg Fin.val (h9inj (a₁ := ⟨9 - i.val, by omega⟩) (a₂ := ⟨9 - j.val, by omega⟩) hij); dsimp at this; exact Fin.ext (by omega)
  -- If r is injective -> C14; else some i ∈ 0..6 and j ∈ 7..13 have r i = r j!
  by_cases hrinj : Function.Injective r
  · exact hno14 (polygon_copy G (by omega) r hrinj hr_adj)
  · unfold Function.Injective at hrinj; push Not at hrinj
    rcases hrinj with ⟨a, b, hab, hne⟩
    -- Note r on 0..6 is injective (h7inj) and r on 7..13 is injective (h9inj)!
    -- So one of a, b is in 0..6 and the other in 7..13!
    have hcross : ∃ (i : ℕ) (j : ℕ), ∃ _ : i ≤ 6, ∃ _ : 7 ≤ j, ∃ _ : j ≤ 13,
        q (s + ⟨i, by omega⟩) = q (s + ⟨21 - j, by omega⟩) := by
      by_cases ha : a.val ≤ 6 <;> by_cases hb : b.val ≤ 6
      · simp only [r, ha, hb, ↓reduceIte] at hab; simp only [Nat.mod_eq_of_lt (show a.val < 16 by omega), Nat.mod_eq_of_lt (show b.val < 16 by omega)] at hab
        have := congrArg Fin.val (h7inj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
        exact absurd (Fin.ext (by simpa using this)) hne
      · simp only [r, ha, hb, ↓reduceIte] at hab; simp only [Nat.mod_eq_of_lt (show a.val < 16 by omega), Nat.mod_eq_of_lt (show 21 - b.val < 16 by omega)] at hab
        exact ⟨a.val, b.val, ha, by omega, by omega, hab⟩
      · simp only [r, ha, hb, ↓reduceIte] at hab; simp only [Nat.mod_eq_of_lt (show 21 - a.val < 16 by omega), Nat.mod_eq_of_lt (show b.val < 16 by omega)] at hab
        exact ⟨b.val, a.val, hb, by omega, by omega, hab.symm⟩
      · simp only [r, ha, hb, ↓reduceIte] at hab; simp only [Nat.mod_eq_of_lt (show 21 - a.val < 16 by omega), Nat.mod_eq_of_lt (show 21 - b.val < 16 by omega)] at hab
        have ha' : q (s + ⟨21 - a.val, by omega⟩) = q (s + 7 + ⟨14 - a.val, by omega⟩) := by
          congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 21 - a.val = (7 + (14 - a.val)) % 16; omega
        have hb' : q (s + ⟨21 - b.val, by omega⟩) = q (s + 7 + ⟨14 - b.val, by omega⟩) := by
          congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 21 - b.val = (7 + (14 - b.val)) % 16; omega
        rw [ha', hb'] at hab
        have := congrArg Fin.val (h9inj (a₁ := ⟨14 - a.val, by omega⟩) (a₂ := ⟨14 - b.val, by omega⟩) hab); dsimp at this
        exact absurd (Fin.ext (by omega)) hne
    rcases hcross with ⟨i, j, hi6, hj7, hj13, hij⟩
    -- Note i ≠ 0 (since q(s) = q(s+7) ≠ q(s+21-j) by h9inj) and i ≠ 6 (since q(s+6) = q(s+15) ≠ q(s+21-j) by h9inj)!
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      have h1 : q (s + ⟨0, by omega⟩) = q (s + 7 + ⟨0, by omega⟩) := by simp [hs7]
      have h2 : q (s + ⟨21 - j, by omega⟩) = q (s + 7 + ⟨14 - j, by omega⟩) := by
        congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 21 - j = (7 + (14 - j)) % 16; omega
      rw [h1, h2] at hij; have := congrArg Fin.val (h9inj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨14 - j, by omega⟩) hij); dsimp at this; omega
    have hi6' : i ≠ 6 := by
      intro h6; subst h6
      have h1 : q (s + ⟨6, by omega⟩) = q (s + 7 + ⟨8, by omega⟩) := by
        have : (s + 7 + ⟨8, by omega⟩ : Fin 16) = s + 15 := by rw [add_assoc]; rfl
        rw [this]; exact h156.symm
      have h2 : q (s + ⟨21 - j, by omega⟩) = q (s + 7 + ⟨14 - j, by omega⟩) := by
        congr 1; rw [add_assoc]; congr 1; apply Fin.ext; change 21 - j = (7 + (14 - j)) % 16; omega
      rw [h1, h2] at hij; have := congrArg Fin.val (h9inj (a₁ := ⟨8, by omega⟩) (a₂ := ⟨14 - j, by omega⟩) hij); dsimp at this; omega
    -- Now 1 ≤ i ≤ 5 and 7 ≤ j ≤ 13! Let k = j - 5 ∈ [2..8], so q(s+i) = Q_c9_rev(k)!
    -- Wait: Q_c9_rev(0) = u, Q_c9_rev(1) = b, Q_c9_rev(k) = q(s+16-k) = q(s+21-j) for k = j - 5!
    -- Path 1 from u to q(s+i): hP_c7[0..i] (length i).
    -- Path 2 from u to q(s+21-j): hQ_c9_rev[0..j-5] (length j - 5).
    -- Note P1(1) = q(s+1) ≠ q(s+6) = q(s+15) = Q2(1)!
    -- Path 3 from b to q(s+i): hP_c7[i..6] (length 6 - i).
    -- Path 4 from b to q(s+21-j): hQ_c9_rev[1..j-5] (length j - 6).
    -- Path 5 from u to q(s+21-j) going the OTHER way on C9: q(s+7)..q(s+21-j) (length 14 - j)!
    -- Look at the TWO sums to u:
    --   Sum A (via b): i + (j - 5)
    --   Sum B (direct via z): i + (14 - j)
    --   Notice (i + (j - 5)) + (i + (14 - j)) = 2i + 9, wait!
    --   Even better: look at Sum C (via u, direct): i + (14 - j), AND Sum D (via b, direct): (6 - i) + (j - 6) = j - i!
    --   LOOK AT SUM C + SUM D: (i + 14 - j) + (j - i) = 14!
    --   AND Sum C = i + 14 - j, Sum D = j - i!
    --   Since both are positive integers summing to 14:
    --     - If j - i ≤ 6: paths hP_c7[i..6] (len 6-i) and hQ_c9_rev[1..j-5] (len j-6) between q(s+i) and b!
    --       Note (6-i) + (j-6) = j - i ≤ 6! Are they distinct? If 6-i = j-6 then j+i = 12, and at b: q(s+5) ≠ q(s+14) (h145)!!
    --       SO THEY ARE ALWAYS DISTINCT -> cycle ≤ 6 (hgirth)!!
    --     - If i + 14 - j ≤ 6: paths hP_c7[0..i] (len i) and C9[0..14-j] (len 14-j) between u and q(s+i)!
    --       Note i + (14-j) ≤ 6! Are they distinct? At u: q(s+1) ≠ q(s+8) (hs18)!!
    --       SO THEY ARE ALWAYS DISTINCT -> cycle ≤ 6 (hgirth)!!
    --     - Otherwise j - i = 7 (the ONLY remaining case since (j - i) + (i + 14 - j) = 14!):
    --       Then j = i + 7!
    --       Now look at Sum A = i + (j - 5) = 2i + 2 and Sum E = (6-i) + (14-j+1) = 14 - 2i!
    --       * i ∈ {1, 2}: Sum A = 2i + 2 ≤ 6! Paths hP_c7[0..i] (len i) and hQ_c9_rev[0..i+2] (len i+2 ≠ i) -> cycle ≤ 6 (hgirth)!
    --       * i ∈ {4, 5}: Sum E = 14 - 2i ≤ 6! Paths hP_c7[i..6] (len 6-i) and b-u-z..q(s+14-i) (len 8-i ≠ 6-i) -> cycle ≤ 6 (hgirth)!
    --       * i = 3, j = 10: hP_c7[0..3] (len 3) vs hQ_c9_rev[0..5] (len 5), with P 1 = q(s+1) ≠ q(s+6) = Q 1 -> no_3_5_disjoint_start -> contradiction!
    exact c7c9_h14_eq_5_no_cross G hgirth hno8 q s hq_adj hs7 hs18 h7inj h9inj h156 h145 hP_c7 hQ_c9_rev i j hi6 hi0 hi6' hj7 hj13 hij

private lemma c7c9_h13_eq_4 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno12 : ¬ cycleGraph 12 ⊑ G)
    (q : Fin 16 → V) (s : Fin 16)
    (hq_adj : ∀ i : Fin 16, G.Adj (q i) (q (i + 1)))
    (hq_nb : ∀ i : Fin 16, q i ≠ q (i + 2))
    (hs7 : q s = q (s + 7)) (hs18 : q (s + 1) ≠ q (s + 8))
    (h145 : q (s + 14) = q (s + 5)) :
    q (s + 13) = q (s + 4) := by
  by_contra h134
  let w : Fin 13 → V := fun i =>
    if h1 : i.val ≤ 5 then q (s + ⟨i.val, by omega⟩)
    else if h2 : i.val ≤ 11 then q (s + ⟨19 - i.val, by omega⟩)
    else q s
  have hw_cyc : IsCycNB G 12 w := by
    refine ⟨⟨by simp [w], fun i => ?_, fun i hi => ?_⟩, ?_⟩
    · by_cases hi4 : i.val < 5
      · simp only [w, Fin.val_castSucc, Fin.val_succ, show i.val ≤ 5 by omega, show i.val + 1 ≤ 5 by omega, ↓reduceDIte]
        have : (s + ⟨i.val, by omega⟩ : Fin 16) + 1 = s + ⟨i.val + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1) % 16 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq_adj _
      · by_cases hi5 : i.val = 5
        · simp only [w, Fin.val_castSucc, Fin.val_succ, hi5, show (5 : ℕ) ≤ 5 by omega, show ¬ (6 : ℕ) ≤ 5 by omega, show (6 : ℕ) ≤ 11 by omega, ↓reduceDIte]
          change G.Adj (q (s + 5)) (q (s + 13))
          rw [← h145]
          have : (s + 13 : Fin 16) + 1 = s + 14 := by rw [add_assoc]; rfl
          rw [← this]; exact (hq_adj _).symm
        · by_cases hi11 : i.val = 11
          · simp only [w, Fin.val_castSucc, Fin.val_succ, hi11, show ¬ (11 : ℕ) ≤ 5 by omega, show (11 : ℕ) ≤ 11 by omega,
              show ¬ (12 : ℕ) ≤ 5 by omega, show ¬ (12 : ℕ) ≤ 11 by omega, ↓reduceDIte]
            change G.Adj (q (s + 8)) (q s)
            rw [hs7]; have : (s + 7 : Fin 16) + 1 = s + 8 := by rw [add_assoc]; rfl
            rw [← this]; exact (hq_adj _).symm
          · simp only [w, Fin.val_castSucc, Fin.val_succ, show ¬ i.val ≤ 5 by omega, show i.val ≤ 11 by omega,
              show ¬ i.val + 1 ≤ 5 by omega, show i.val + 1 ≤ 11 by omega, ↓reduceDIte]
            have : (s + ⟨19 - (i.val + 1), by omega⟩ : Fin 16) + 1 = s + ⟨19 - i.val, by omega⟩ := by
              rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
              change (19 - (i.val + 1) + 1) % 16 = 19 - i.val
              rw [show 19 - (i.val + 1) + 1 = 19 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
            rw [← this]; exact (hq_adj _).symm
    · by_cases hi3 : i ≤ 3
      · simp only [w, show i ≤ 5 by omega, show i + 2 ≤ 5 by omega, ↓reduceDIte]
        have : (s + ⟨i, by omega⟩ : Fin 16) + 2 = s + ⟨i + 2, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i + 2) % 16 = i + 2; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq_nb _
      · by_cases hi4 : i = 4
        · subst hi4
          simp only [w, show (4 : ℕ) ≤ 5 by omega, show ¬ (6 : ℕ) ≤ 5 by omega, show (6 : ℕ) ≤ 11 by omega, ↓reduceDIte]
          exact fun h => h134 h.symm
        · by_cases hi5 : i = 5
          · subst hi5
            simp only [w, show (5 : ℕ) ≤ 5 by omega, show ¬ (7 : ℕ) ≤ 5 by omega, show (7 : ℕ) ≤ 11 by omega, ↓reduceDIte]
            change q (s + 5) ≠ q (s + 12)
            rw [← h145]
            have : (s + 12 : Fin 16) + 2 = s + 14 := by rw [add_assoc]; rfl
            exact Ne.symm (by rw [← this]; exact hq_nb _)
          · by_cases hi10 : i = 10
            · subst hi10
              simp only [w, show ¬ (10 : ℕ) ≤ 5 by omega, show (10 : ℕ) ≤ 11 by omega,
                show ¬ (12 : ℕ) ≤ 5 by omega, show ¬ (12 : ℕ) ≤ 11 by omega, ↓reduceDIte]
              change q (s + 9) ≠ q s
              rw [hs7]; have : (s + 7 : Fin 16) + 2 = s + 9 := by rw [add_assoc]; rfl
              exact Ne.symm (by rw [← this]; exact hq_nb _)
            · simp only [w, show ¬ i ≤ 5 by omega, show i ≤ 11 by omega,
                show ¬ i + 2 ≤ 5 by omega, show i + 2 ≤ 11 by omega, ↓reduceDIte]
              have : (s + ⟨19 - (i + 2), by omega⟩ : Fin 16) + 2 = s + ⟨19 - i, by omega⟩ := by
                rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
                change (19 - (i + 2) + 2) % 16 = 19 - i
                rw [show 19 - (i + 2) + 2 = 19 - i by omega, Nat.mod_eq_of_lt (by omega)]
              exact Ne.symm (by rw [← this]; exact hq_nb _)
    · intro _
      simp only [w, show (1 : ℕ) ≤ 5 by omega, show ¬ (11 : ℕ) ≤ 5 by omega, show (11 : ℕ) ≤ 11 by omega, ↓reduceDIte]
      exact hs18
  have hempty := cycNB_empty_of_girth7 G hgirth (k := 12) (by omega) (by omega) hno12
  have hmem : w ∈ cycNB G 12 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_cyc⟩
  rw [hempty] at hmem; exact Finset.notMem_empty _ hmem

private lemma c7c9_h12_ne_3 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (q : Fin 16 → V) (s : Fin 16)
    (hq_adj : ∀ i : Fin 16, G.Adj (q i) (q (i + 1)))
    (hs7 : q s = q (s + 7)) (hs18 : q (s + 1) ≠ q (s + 8))
    (h7inj : Function.Injective (fun t : Fin 7 => q (s + ⟨t.val, by omega⟩)))
    (h9inj : Function.Injective (fun t : Fin 9 => q (s + 7 + ⟨t.val, by omega⟩))) :
    q (s + 12) ≠ q (s + 3) := by
  intro h123
  have hP : IsSimplePath G 3 (fun i : Fin 4 => q (s + ⟨i.val, by omega⟩)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · dsimp only [Fin.val_castSucc, Fin.val_succ]
      have : (s + ⟨i.val, by omega⟩ : Fin 16) + 1 = s + ⟨i.val + 1, by omega⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1) % 16 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
      rw [← this]; exact hq_adj _
    · have := congrArg Fin.val (h7inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij)
      dsimp at this; exact Fin.ext this
  have hQ : IsSimplePath G 5 (fun i : Fin 6 => q (s + 7 + ⟨i.val, by omega⟩)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · dsimp only [Fin.val_castSucc, Fin.val_succ]
      have : (s + 7 + ⟨i.val, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨i.val + 1, by omega⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1) % 16 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
      rw [← this]; exact hq_adj _
    · have := congrArg Fin.val (h9inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij)
      dsimp at this; exact Fin.ext this
  exact no_3_5_disjoint_start G hgirth hno8 hP hQ
    (by simpa using hs7) (by simpa [add_assoc] using h123.symm) (by simpa [add_assoc] using hs18)

private lemma cycNB_16_c7c9_card_le_192_no12_no14 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (hno14 : ¬ cycleGraph 14 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G) :
    ((cycNB G 16).filter (fun p => ¬ isDumbbell16 p)).card ≤ 192 * Fintype.card V := by
  let C := (cycNB G 16).filter (fun p => ¬ isDumbbell16 p)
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
  have hthird : ∀ v x y z1 z2 : V,
      G.Adj v x → G.Adj v y → G.Adj v z1 → G.Adj v z2 →
      x ≠ y → x ≠ z1 → y ≠ z1 → x ≠ z2 → y ≠ z2 → z1 = z2 := by
    intro v x y z1 z2 hx hy hz1 hz2 hxy hxz1 hyz1 hxz2 hyz2
    by_contra hne
    have hsub : ({x, y, z1, z2} : Finset V) ⊆ G.neighborFinset v := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [SimpleGraph.mem_neighborFinset]; rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({x, y, z1, z2} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hyz1, hyz2]
      · simp [hxy, hxz1, hxz2]
    have hle := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree, hdeg v] at hle; omega
  have hex_s : ∀ p ∈ C, ∃ s : Fin 16,
      mkQ p s = mkQ p (s + 7) ∧ mkQ p (s + 1) ≠ mkQ p (s + 8) ∧ mkQ p (s + 8) ≠ mkQ p (s + 15) ∧
      Function.Injective (fun t : Fin 7 => mkQ p (s + ⟨t.val, by omega⟩)) ∧
      Function.Injective (fun t : Fin 9 => mkQ p (s + 7 + ⟨t.val, by omega⟩)) := by
    intro p hp
    have hcyc : IsCycNB G 16 p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hnd : ¬ isDumbbell16 p := (Finset.mem_filter.mp hp).2
    rcases cycNB_16_dichotomy G hgirth hno8 hno16 p hcyc with hd | hs
    · exact absurd hd hnd
    · exact hs
  let sOf : (Fin 17 → V) → Fin 16 := fun p =>
    if h : p ∈ C then Classical.choose (hex_s p h) else 0
  have hsOf_spec : ∀ p ∈ C,
      let s := sOf p
      mkQ p s = mkQ p (s + 7) ∧ mkQ p (s + 1) ≠ mkQ p (s + 8) ∧ mkQ p (s + 8) ≠ mkQ p (s + 15) ∧
      Function.Injective (fun t : Fin 7 => mkQ p (s + ⟨t.val, by omega⟩)) ∧
      Function.Injective (fun t : Fin 9 => mkQ p (s + 7 + ⟨t.val, by omega⟩)) := by
    intro p hp
    have hspec := Classical.choose_spec (hex_s p hp)
    have hseq : sOf p = Classical.choose (hex_s p hp) := dif_pos hp
    dsimp only; rw [hseq]; exact hspec
  have h15_eq_6 : ∀ p ∈ C, mkQ p (sOf p + 15) = mkQ p (sOf p + 6) := by
    intro p hp
    obtain ⟨hq_adj, hq_nb⟩ := hQ_props p (Finset.mem_filter.mp hp).1
    obtain ⟨hs7, hs18, hs815, h7inj, _⟩ := hsOf_spec p hp
    exact c7c9_h15_eq_6 G hdeg (mkQ p) (sOf p) hq_adj hq_nb hs7 hs18 hs815 h7inj
  have h14_eq_5 : ∀ p ∈ C, mkQ p (sOf p + 14) = mkQ p (sOf p + 5) := by
    intro p hp
    obtain ⟨hq_adj, _⟩ := hQ_props p (Finset.mem_filter.mp hp).1
    obtain ⟨hs7, hs18, _, h7inj, h9inj⟩ := hsOf_spec p hp
    exact c7c9_h14_eq_5 G hgirth hno8 hno14 (mkQ p) (sOf p) hq_adj hs7 hs18 h7inj h9inj (h15_eq_6 p hp)
  have h13_eq_4 : ∀ p ∈ C, mkQ p (sOf p + 13) = mkQ p (sOf p + 4) := by
    intro p hp
    obtain ⟨hq_adj, hq_nb⟩ := hQ_props p (Finset.mem_filter.mp hp).1
    obtain ⟨hs7, hs18, _, _, _⟩ := hsOf_spec p hp
    exact c7c9_h13_eq_4 G hgirth hno12 (mkQ p) (sOf p) hq_adj hq_nb hs7 hs18 (h14_eq_5 p hp)
  have h12_ne_3 : ∀ p ∈ C, mkQ p (sOf p + 12) ≠ mkQ p (sOf p + 3) := by
    intro p hp
    obtain ⟨hq_adj, _⟩ := hQ_props p (Finset.mem_filter.mp hp).1
    obtain ⟨hs7, hs18, _, h7inj, h9inj⟩ := hsOf_spec p hp
    exact c7c9_h12_ne_3 G hgirth hno8 (mkQ p) (sOf p) hq_adj hs7 hs18 h7inj h9inj
  -- Step D: Inject C into S = Fin 16 × V × N(u) × (N(u){a}) × (N(a){u}) (size <= 192 * n)!
  let S : Finset (Fin 16 × V × V × V × V) :=
    (Finset.univ : Finset (Fin 16)).biUnion fun s =>
      (Finset.univ : Finset V).biUnion fun u =>
        (G.neighborFinset u).biUnion fun a =>
          ((G.neighborFinset u).erase a).biUnion fun b =>
            ((G.neighborFinset a).erase u).image fun c => (s, u, a, b, c)
  have hS_card : S.card ≤ 192 * Fintype.card V := by
    calc S.card
        ≤ ∑ _s : Fin 16, ∑ u : V, ∑ a ∈ G.neighborFinset u,
            ∑ _b ∈ (G.neighborFinset u).erase a, (2 : ℕ) := by
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ => ?_)
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ => ?_)
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a ha => ?_)
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun b _ => ?_)
          have hua : u ∈ G.neighborFinset a :=
            (SimpleGraph.mem_neighborFinset G a u).mpr ((SimpleGraph.mem_neighborFinset G u a).mp ha).symm
          calc (((G.neighborFinset a).erase u).image _).card
              ≤ ((G.neighborFinset a).erase u).card := Finset.card_image_le
            _ = 2 := by rw [Finset.card_erase_of_mem hua, card_neighborFinset_eq_degree, hdeg a]
      _ = 192 * Fintype.card V := by
          have hinner : ∀ u : V, ∑ a ∈ G.neighborFinset u, ∑ _b ∈ (G.neighborFinset u).erase a, (2 : ℕ) = 12 := by
            intro u
            have h1 : ∀ a ∈ G.neighborFinset u, ∑ _b ∈ (G.neighborFinset u).erase a, (2 : ℕ) = 4 := by
              intro a ha
              rw [Finset.sum_const, Finset.card_erase_of_mem ha, card_neighborFinset_eq_degree, hdeg u]; rfl
            rw [Finset.sum_congr rfl h1, Finset.sum_const, card_neighborFinset_eq_degree, hdeg u]; rfl
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  let Φ : (Fin 17 → V) → Fin 16 × V × V × V × V := fun p =>
    let s := sOf p
    (s, mkQ p s, mkQ p (s + 1), mkQ p (s + 6), mkQ p (s + 2))
  have hΦ_mem : ∀ p ∈ C, Φ p ∈ S := by
    intro p hp
    obtain ⟨hq_adj, hq_nb⟩ := hQ_props p (Finset.mem_filter.mp hp).1
    obtain ⟨hs7, _, _, h7inj, _⟩ := hsOf_spec p hp
    let s := sOf p
    have h16 : mkQ p (s + 1) ≠ mkQ p (s + 6) := fun h => by
      have := h7inj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨6, by omega⟩) h; simp at this
    have h2u : mkQ p (s + 2) ≠ mkQ p s := (hq_nb s).symm
    simp only [S, Φ, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨s, mkQ p s, mkQ p (s + 1), hq_adj s, mkQ p (s + 6),
      ⟨h16.symm, by rw [hs7]; have : (s + 6 : Fin 16) + 1 = s + 7 := (by rw [add_assoc]; rfl); rw [← this]; exact (hq_adj _).symm⟩,
      mkQ p (s + 2),
      ⟨h2u, by have : (s + 1 : Fin 16) + 1 = s + 2 := (by rw [add_assoc]; rfl); rw [← this]; exact hq_adj _⟩, rfl⟩
  have hΦ_inj : Set.InjOn Φ (C : Set (Fin 17 → V)) := by
    intro p1 hp1 p2 hp2 hfeq
    have hs : sOf p1 = sOf p2 := congrArg Prod.fst hfeq
    let s := sOf p1
    have hu : mkQ p1 s = mkQ p2 s := by simpa [Φ, s, hs] using congrArg (fun x => x.2.1) hfeq
    have ha : mkQ p1 (s + 1) = mkQ p2 (s + 1) := by simpa [Φ, s, hs] using congrArg (fun x => x.2.2.1) hfeq
    have hb : mkQ p1 (s + 6) = mkQ p2 (s + 6) := by simpa [Φ, s, hs] using congrArg (fun x => x.2.2.2.1) hfeq
    have hc : mkQ p1 (s + 2) = mkQ p2 (s + 2) := by simpa [Φ, s, hs] using congrArg (fun x => x.2.2.2.2) hfeq
    obtain ⟨hq1_adj, hq1_nb⟩ := hQ_props p1 (Finset.mem_filter.mp hp1).1
    obtain ⟨hq2_adj, hq2_nb⟩ := hQ_props p2 (Finset.mem_filter.mp hp2).1
    obtain ⟨h1_07, h1_18, _, h1_7inj, h1_9inj⟩ := hsOf_spec p1 hp1
    obtain ⟨h2_07, h2_18, _, h2_7inj, h2_9inj⟩ := hsOf_spec p2 hp2
    have h15_1 : mkQ p1 (s + 15) = mkQ p1 (s + 6) := h15_eq_6 p1 hp1
    have h15_2 : mkQ p2 (s + 15) = mkQ p2 (s + 6) := by dsimp only [s]; rw [hs]; exact h15_eq_6 p2 hp2
    have h14_1 : mkQ p1 (s + 14) = mkQ p1 (s + 5) := h14_eq_5 p1 hp1
    have h14_2 : mkQ p2 (s + 14) = mkQ p2 (s + 5) := by dsimp only [s]; rw [hs]; exact h14_eq_5 p2 hp2
    have h13_1 : mkQ p1 (s + 13) = mkQ p1 (s + 4) := h13_eq_4 p1 hp1
    have h13_2 : mkQ p2 (s + 13) = mkQ p2 (s + 4) := by dsimp only [s]; rw [hs]; exact h13_eq_4 p2 hp2
    have h12_1 : mkQ p1 (s + 12) ≠ mkQ p1 (s + 3) := h12_ne_3 p1 hp1
    have h12_2 : mkQ p2 (s + 12) ≠ mkQ p2 (s + 3) := by dsimp only [s]; rw [hs]; exact h12_ne_3 p2 hp2
    rw [← hs] at h2_07 h2_18 h2_7inj h2_9inj
    -- 1) q(s+2..s+6) is a simple 4-path on C7 -> uniquely determined!
    have hP1 : IsSimplePath G 4 (fun i : Fin 5 => mkQ p1 (s + ⟨i.val + 2, by omega⟩)) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (s + ⟨i.val + 2, by omega⟩ : Fin 16) + 1 = s + ⟨i.val + 1 + 2, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 2 + 1) % 16 = i.val + 1 + 2; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq1_adj _
      · have := congrArg Fin.val (h1_7inj (a₁ := ⟨i.val + 2, by omega⟩) (a₂ := ⟨j.val + 2, by omega⟩) hij)
        dsimp at this; exact Fin.ext (by omega)
    have hP2 : IsSimplePath G 4 (fun i : Fin 5 => mkQ p2 (s + ⟨i.val + 2, by omega⟩)) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (s + ⟨i.val + 2, by omega⟩ : Fin 16) + 1 = s + ⟨i.val + 1 + 2, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 2 + 1) % 16 = i.val + 1 + 2; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq2_adj _
      · have := congrArg Fin.val (h2_7inj (a₁ := ⟨i.val + 2, by omega⟩) (a₂ := ⟨j.val + 2, by omega⟩) hij)
        dsimp at this; exact Fin.ext (by omega)
    have h4c7 := unique_4path_of_girth7_no8 G hgirth hno8 hP1 hP2 hc hb
    have h3_eq : mkQ p1 (s + 3) = mkQ p2 (s + 3) := congrFun h4c7 1
    have h4_eq : mkQ p1 (s + 4) = mkQ p2 (s + 4) := congrFun h4c7 2
    have h5_eq : mkQ p1 (s + 5) = mkQ p2 (s + 5) := congrFun h4c7 3
    have h07_eq : mkQ p1 (s + 7) = mkQ p2 (s + 7) := by rw [← h1_07, ← h2_07]; exact hu
    have h15_eq : mkQ p1 (s + 15) = mkQ p2 (s + 15) := by rw [h15_1, h15_2]; exact hb
    have h14_eq : mkQ p1 (s + 14) = mkQ p2 (s + 14) := by rw [h14_1, h14_2]; exact h5_eq
    have h13_eq : mkQ p1 (s + 13) = mkQ p2 (s + 13) := by rw [h13_1, h13_2]; exact h4_eq
    -- 2) q(s+8) is the unique 3rd neighbor of u = q(s)
    have h16 : mkQ p1 (s + 1) ≠ mkQ p1 (s + 6) := fun h => by
      have := h1_7inj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨6, by omega⟩) h; simp at this
    have h68_1 : mkQ p1 (s + 6) ≠ mkQ p1 (s + 8) := by
      have : (s + 6 : Fin 16) + 2 = s + 8 := by rw [add_assoc]; rfl
      rw [← this]; exact hq1_nb _
    have h68_2 : mkQ p2 (s + 6) ≠ mkQ p2 (s + 8) := by
      have : (s + 6 : Fin 16) + 2 = s + 8 := by rw [add_assoc]; rfl
      rw [← this]; exact hq2_nb _
    have h8_eq : mkQ p1 (s + 8) = mkQ p2 (s + 8) := by
      refine hthird (mkQ p1 s) (mkQ p1 (s + 1)) (mkQ p1 (s + 6)) (mkQ p1 (s + 8)) (mkQ p2 (s + 8))
        (hq1_adj s)
        (by rw [h1_07]; have : (s + 6 : Fin 16) + 1 = s + 7 := (by rw [add_assoc]; rfl); rw [← this]; exact (hq1_adj _).symm)
        (by rw [h1_07]; have : (s + 7 : Fin 16) + 1 = s + 8 := (by rw [add_assoc]; rfl); rw [← this]; exact hq1_adj _)
        (by rw [hu, h2_07]; have : (s + 7 : Fin 16) + 1 = s + 8 := (by rw [add_assoc]; rfl); rw [← this]; exact hq2_adj _)
        h16 h1_18 h68_1 (by rw [ha]; exact h2_18) (by rw [hb]; exact h68_2)
    -- 3) q(s+12) is the unique 3rd neighbor of q(s+4) = q(s+13) besides q(s+5) and q(s+3)
    have h12_eq : mkQ p1 (s + 12) = mkQ p2 (s + 12) := by
      have h35 : mkQ p1 (s + 3) ≠ mkQ p1 (s + 5) := by
        have : (s + 3 : Fin 16) + 2 = s + 5 := by rw [add_assoc]; rfl
        rw [← this]; exact hq1_nb _
      have h125_1 : mkQ p1 (s + 5) ≠ mkQ p1 (s + 12) := by
        rw [← h14_1]; have : (s + 12 : Fin 16) + 2 = s + 14 := by rw [add_assoc]; rfl
        exact Ne.symm (by rw [← this]; exact hq1_nb _)
      have h125_2 : mkQ p2 (s + 5) ≠ mkQ p2 (s + 12) := by
        rw [← h14_2]; have : (s + 12 : Fin 16) + 2 = s + 14 := by rw [add_assoc]; rfl
        exact Ne.symm (by rw [← this]; exact hq2_nb _)
      refine hthird (mkQ p1 (s + 4)) (mkQ p1 (s + 5)) (mkQ p1 (s + 3)) (mkQ p1 (s + 12)) (mkQ p2 (s + 12))
        (by have : (s + 4 : Fin 16) + 1 = s + 5 := (by rw [add_assoc]; rfl); rw [← this]; exact hq1_adj _)
        (by have : (s + 3 : Fin 16) + 1 = s + 4 := (by rw [add_assoc]; rfl); rw [← this]; exact (hq1_adj _).symm)
        (by rw [← h13_1]; have : (s + 12 : Fin 16) + 1 = s + 13 := (by rw [add_assoc]; rfl); rw [← this]; exact (hq1_adj _).symm)
        (by rw [h4_eq, ← h13_2]; have : (s + 12 : Fin 16) + 1 = s + 13 := (by rw [add_assoc]; rfl); rw [← this]; exact (hq2_adj _).symm)
        h35.symm h125_1 h12_1.symm (by rw [h5_eq]; exact h125_2) (by rw [h3_eq]; exact h12_2.symm)
    -- 4) q(s+8..s+12) is a simple 4-path on C9 -> uniquely determined!
    have hQ1 : IsSimplePath G 4 (fun i : Fin 5 => mkQ p1 (s + 7 + ⟨i.val + 1, by omega⟩)) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (s + 7 + ⟨i.val + 1, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1 + 1) % 16 = i.val + 1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq1_adj _
      · have := congrArg Fin.val (h1_9inj (a₁ := ⟨i.val + 1, by omega⟩) (a₂ := ⟨j.val + 1, by omega⟩) hij)
        dsimp at this; exact Fin.ext (by omega)
    have hQ2 : IsSimplePath G 4 (fun i : Fin 5 => mkQ p2 (s + 7 + ⟨i.val + 1, by omega⟩)) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [Fin.val_castSucc, Fin.val_succ]
        have : (s + 7 + ⟨i.val + 1, by omega⟩ : Fin 16) + 1 = s + 7 + ⟨i.val + 1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (i.val + 1 + 1) % 16 = i.val + 1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [← this]; exact hq2_adj _
      · have := congrArg Fin.val (h2_9inj (a₁ := ⟨i.val + 1, by omega⟩) (a₂ := ⟨j.val + 1, by omega⟩) hij)
        dsimp at this; exact Fin.ext (by omega)
    have h4c9 := unique_4path_of_girth7_no8 G hgirth hno8 hQ1 hQ2
      (by simpa [add_assoc] using h8_eq) (by simpa [add_assoc] using h12_eq)
    have hq_eq : ∀ k : Fin 16, mkQ p1 k = mkQ p2 k := by
      intro k
      have hk : k = s + (k - s) := (add_sub_cancel s k).symm
      rw [hk]; generalize k - s = d
      fin_cases d
      · simpa using hu
      · exact ha
      · exact hc
      · exact h3_eq
      · exact h4_eq
      · exact h5_eq
      · exact hb
      · exact h07_eq
      · simpa [add_assoc] using congrFun h4c9 0
      · simpa [add_assoc] using congrFun h4c9 1
      · simpa [add_assoc] using congrFun h4c9 2
      · simpa [add_assoc] using congrFun h4c9 3
      · simpa [add_assoc] using congrFun h4c9 4
      · exact h13_eq
      · exact h14_eq
      · exact h15_eq
    funext i
    by_cases hilt : i.val < 16
    · exact hq_eq ⟨i.val, hilt⟩
    · have hi16 : i = ⟨16, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi16]
      have h10 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2.1.1
      have h20 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.1.1
      rw [← h10, ← h20]; exact hq_eq 0
  calc C.card = (C.image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ S.card := Finset.card_le_card fun x hx => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hΦ_mem p hp
    _ ≤ 192 * Fintype.card V := hS_card

private lemma cycNB_16_card_le_576_no12_no14 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (hno14 : ¬ cycleGraph 14 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G) :
    (cycNB G 16).card ≤ 576 * Fintype.card V := by
  have hsplit : (cycNB G 16).card ≤
      ((cycNB G 16).filter isDumbbell16).card + ((cycNB G 16).filter (fun p => ¬ isDumbbell16 p)).card := by
    have hsub : cycNB G 16 ⊆ (cycNB G 16).filter isDumbbell16 ∪ (cycNB G 16).filter (fun p => ¬ isDumbbell16 p) := by
      intro p hp
      by_cases h : isDumbbell16 p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1 := cycNB_16_dumbbells_card_le_384 G hdeg hgirth hno8
  have h2 := cycNB_16_c7c9_card_le_192_no12_no14 G hdeg hgirth hno8 hno12 hno14 hno16
  omega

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
  X ^ 8 - C 16 * X ^ 6 + C 83 * X ^ 4 - C 152 * X ^ 2 + C 64

private lemma pPoly_sq_eq :
    pPoly * pPoly =
      C 864 + C 144 * Tpoly 4 + C 25 * Tpoly 8 + C 6 * Tpoly 12 + Tpoly 16 := by
  simp only [pPoly, Tpoly, map_ofNat]
  ring

private theorem card_ge_79_of_girth7_no8_no12_no14_no16 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (hno14 : ¬ cycleGraph 14 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G)
    (hne : Nonempty V) :
    79 ≤ Fintype.card V := by
  let A := adjMat G
  let M : Matrix V V ℤ := Polynomial.aeval A pPoly
  have hM_def : M = A ^ 8 - (16 : ℤ) • A ^ 6 + (83 : ℤ) • A ^ 4 -
      (152 : ℤ) • A ^ 2 + (64 : ℤ) • (1 : Matrix V V ℤ) := by
    simp only [M, pPoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hM_sym : Mᵀ = M := by
    rw [hM_def]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, A, pow_adjMat_transpose]
  have hM_row : ∀ u : V, ∑ v : V, M u v = 316 := by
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
  have hint : 0 ≤ ∑ u : V, ∑ v : V, (M u v - 3) * (M u v - 4) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      have : M u v ≤ 3 ∨ 4 ≤ M u v := by omega
      rcases this with h | h <;> nlinarith
  have hTrM2 : Matrix.trace (M * M) = ∑ u : V, ∑ v : V, M u v ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hsym : M v u = M u v := congrFun (congrFun hM_sym u) v
    rw [hsym, sq]
  have hexp : (∑ u : V, ∑ v : V, (M u v - 3) * (M u v - 4)) =
      Matrix.trace (M * M) - 2212 * n + 12 * n ^ 2 := by
    have h1 : ∀ u v : V, (M u v - 3) * (M u v - 4) = M u v ^ 2 - 7 * M u v + 12 := fun u v => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hM_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hTrM2]
    change Matrix.trace (M * M) - 7 * (n * 316) + n * (n * 12) =
      Matrix.trace (M * M) - 2212 * n + 12 * n ^ 2
    ring
  have hlb : 2212 * n - 12 * n ^ 2 ≤ Matrix.trace (M * M) := by linarith
  have hMM : M * M =
      (864 : ℤ) • (1 : Matrix V V ℤ) + (144 : ℤ) • Tmat G 4 + (25 : ℤ) • Tmat G 8 +
      (6 : ℤ) • Tmat G 12 + Tmat G 16 := by
    have h : M * M = Polynomial.aeval A (pPoly * pPoly) := (map_mul (Polynomial.aeval A) pPoly pPoly).symm
    rw [h, pPoly_sq_eq]
    dsimp only [A]
    simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, aeval_Tpoly]
  have htr : ∀ k, 1 ≤ k → Matrix.trace (Tmat G k) =
      ((cycNB G k).card : ℤ) - (if Even k then n else 0) := fun k hk => by
    have := trace_Tmat G hdeg k hk; linarith
  have hN4 : (cycNB G 4).card = 0 := by
    rw [cycNB_empty_of_girth7 G hgirth (by omega) (by omega) (hgirth 4 (by omega) (by omega)), Finset.card_empty]
  have hN8 : (cycNB G 8).card = 0 := by
    rw [cycNB_empty_of_girth7 G hgirth (by omega) (by omega) hno8, Finset.card_empty]
  have hN12 : (cycNB G 12).card = 0 := by
    rw [cycNB_empty_of_girth7 G hgirth (by omega) (by omega) hno12, Finset.card_empty]
  have hN16 : ((cycNB G 16).card : ℤ) ≤ 576 * n := by
    dsimp only [n]; exact_mod_cast cycNB_16_card_le_576_no12_no14 G hdeg hgirth hno8 hno12 hno14 hno16
  have htr_MM : Matrix.trace (M * M) = 688 * n + ((cycNB G 16).card : ℤ) := by
    rw [hMM]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
    rw [htr 4 (by omega), htr 8 (by omega), htr 12 (by omega), htr 16 (by omega)]
    rw [hN4, hN8, hN12]
    simp only [Nat.cast_zero, show Even 4 by decide, show Even 8 by decide,
      show Even 12 by decide, show Even 16 by decide, ↓reduceIte]
    dsimp only [n]; ring
  have hfinal : (79 : ℤ) ≤ (Fintype.card V : ℤ) := by dsimp only [n] at *; nlinarith
  exact_mod_cast hfinal

end SpectralTraceEngine

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hn75 G _ _hconn hdeg hno3 hno4 hno5 hno6 hno8 hno16 _hc7 _hc9 _hc10 hno12 hno14 _hfar _heven hn38
  have hg7 : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G := by
    intro L h3 h6
    have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact no_c3_of_hyp G hno3
    · exact no_c4_of_hyp G hno4
    · exact hno5
    · exact hno6
  have hge79 : 79 ≤ n := by
    simpa using card_ge_79_of_girth7_no8_no12_no14_no16 G hdeg hg7 hno8 hno12 hno14 hno16 ⟨0, by omega⟩
  omega
