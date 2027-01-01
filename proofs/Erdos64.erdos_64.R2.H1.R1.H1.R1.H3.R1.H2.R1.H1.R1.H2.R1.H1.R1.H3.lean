import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Direct proof closing `H3` (bipartite ∧ C₁₀ ∧ C₁₂ ∧ ¬C₁₄ (bound 338 ≤ n > 300, +38 margin)) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1`.

Using the integer adjacency matrix `A` and non-backtracking walk polynomials `T_k(A)` with
`Tr(T_k(A)) + n * 1_{k even} = N_k`, together with bipartiteness (which rules out `C_7`,
makes `M = p(A)` block-diagonal on equal color classes `V0, V1` of size `m = n / 2`, and
gives `(M u v - 1)(M u v - 2) ≥ 0` on `V0 × V0` and `V1 × V1`), we obtain
`3 * 313 * n - n^2 ≤ Tr(M^2)`, yielding `338 ≤ n`, contradicting `n ≤ 300`.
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
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    {k : ℕ} (hk3 : 3 ≤ k) (hk16 : k ≤ 16) (hnok : ¬ cycleGraph k ⊑ G) :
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
  · -- Pick shortest non-trivial repeat of q: minimal d ≥ 1 with ∃ s : Fin k, q s = q (s + d)!
    have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ ∃ s : Fin k, q s = q (s + ⟨d % k, Nat.mod_lt _ (by omega)⟩) := by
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
    -- d cannot be 1 (loopless) or 2 (hq_nb)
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
    -- Build cycleGraph d ⊑ G!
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

/- ### Polynomial `p(x)` certificate and Cauchy-Schwarz trace bound -/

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
  X ^ 8 - C 15 * X ^ 6 + C 67 * X ^ 4 - C 83 * X ^ 2 + C 7

private lemma pPoly_sq_eq :
    pPoly * pPoly =
      C 689 + C 94 * Tpoly 2 + C (-29) * Tpoly 4 + C 12 * Tpoly 6 + C 9 * Tpoly 8 +
      C (-1) * Tpoly 12 + C 2 * Tpoly 14 + Tpoly 16 := by
  simp only [pPoly, Tpoly, map_neg, map_one, map_ofNat]
  ring

private lemma pow_adjMat_even_bip_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : V → Bool) (hbip : ∀ a b, G.Adj a b → s a ≠ s b) :
    ∀ k : ℕ, ∀ u v : V, s u ≠ s v → ((adjMat G) ^ (2 * k)) u v = 0 := by
  intro k
  induction k with
  | zero =>
    intro u v hne
    have huv : u ≠ v := fun h => hne (by rw [h])
    simp [huv]
  | succ k ih =>
    intro u v hne
    have hpow : (adjMat G) ^ (2 * (k + 1)) = adjMat G * (adjMat G * (adjMat G) ^ (2 * k)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', pow_succ']
    rw [hpow, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hux : G.Adj u x
    · rw [Matrix.mul_apply]
      have hsx : s x ≠ s u := (hbip u x hux).symm
      have hinner : ∑ y : V, adjMat G x y * ((adjMat G) ^ (2 * k)) y v = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hxy : G.Adj x y
        · have hsy : s y = s u := by
            have := hbip x y hxy
            cases hu : s u <;> cases hx : s x <;> cases hy : s y <;> simp_all
          rw [ih y v (by rw [hsy]; exact hne), mul_zero]
        · simp [adjMat, hxy]
      rw [hinner, mul_zero]
    · simp [adjMat, hux]

private lemma walk_even_iff_same_color {V : Type*} (G : SimpleGraph V)
    (s : V → Bool) (hbip : ∀ a b, G.Adj a b → s a ≠ s b) :
    ∀ {u v : V} (w : G.Walk u v), Even w.length ↔ s u = s v := by
  intro u v w
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hne : s a ≠ s b := hbip a b hab
    cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> simp_all

private lemma no_c7_of_bip {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Bool) (hbip : ∀ a b, G.Adj a b → s a ≠ s b) :
    ¬ cycleGraph 7 ⊑ G := by
  intro h7
  obtain ⟨v, c, _, hlen⟩ := exists_walk_cycle_of_copy G (by omega) h7
  have hev : Even c.length := (walk_even_iff_same_color G s hbip c).mpr rfl
  rw [hlen] at hev
  exact (by decide : ¬ Even 7) hev

private theorem card_ge_338_of_bip {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno14 : ¬ cycleGraph 14 ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G)
    (s : V → Bool) (hbip : ∀ a b, G.Adj a b → s a ≠ s b)
    (hne : Nonempty V) :
    338 ≤ Fintype.card V := by
  let A := adjMat G
  let M : Matrix V V ℤ := Polynomial.aeval A pPoly
  have hM_def : M = A ^ 8 - (15 : ℤ) • A ^ 6 + (67 : ℤ) • A ^ 4 -
      (83 : ℤ) • A ^ 2 + (7 : ℤ) • (1 : Matrix V V ℤ) := by
    simp only [M, pPoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hM_sym : Mᵀ = M := by
    rw [hM_def]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, A, pow_adjMat_transpose]
  have hM_row : ∀ u : V, ∑ v : V, M u v = 313 := by
    intro u
    rw [hM_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [A]
    rw [pow_adjMat_row_sum G hdeg 8 u, pow_adjMat_row_sum G hdeg 6 u,
        pow_adjMat_row_sum G hdeg 4 u, pow_adjMat_row_sum G hdeg 2 u]
    norm_num
  have hM_bip : ∀ u v : V, s u ≠ s v → M u v = 0 := by
    intro u v hne
    rw [hM_def]
    have huv : u ≠ v := fun h => hne (by rw [h])
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, huv, ↓reduceIte, mul_zero, add_zero]
    have h8 := pow_adjMat_even_bip_zero G s hbip 4 u v hne
    have h6 := pow_adjMat_even_bip_zero G s hbip 3 u v hne
    have h4 := pow_adjMat_even_bip_zero G s hbip 2 u v hne
    have h2 := pow_adjMat_even_bip_zero G s hbip 1 u v hne
    dsimp only [A]
    simp [h8, h6, h4, h2]
  let V0 : Finset V := Finset.univ.filter (fun v => s v = false)
  let V1 : Finset V := Finset.univ.filter (fun v => s v = true)
  have hdisj : Disjoint V0 V1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
  have hunion : V0 ∪ V1 = Finset.univ := by
    ext v; simp only [V0, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s v <;> simp
  have hcard_sum : V0.card + V1.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcard_eq : V0.card = V1.card := by
    have hsum0 : ∑ u ∈ V0, ∑ v ∈ V1, adjMat G u v = 3 * (V0.card : ℤ) := by
      have hrow : ∀ u ∈ V0, ∑ v ∈ V1, adjMat G u v = 3 := by
        intro u hu
        have hsu : s u = false := (Finset.mem_filter.mp hu).2
        have : ∑ v ∈ V1, adjMat G u v = ∑ v : V, adjMat G u v := by
          refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
          have hsv : s v = false := by
            simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            cases h : s v <;> simp_all
          simp only [adjMat]
          rw [if_neg fun hadj => hbip u v hadj (hsu.trans hsv.symm)]
        rw [this, adjMat_row_sum G hdeg u]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum1 : ∑ v ∈ V1, ∑ u ∈ V0, adjMat G v u = 3 * (V1.card : ℤ) := by
      have hrow : ∀ v ∈ V1, ∑ u ∈ V0, adjMat G v u = 3 := by
        intro v hv
        have hsv : s v = true := (Finset.mem_filter.mp hv).2
        have : ∑ u ∈ V0, adjMat G v u = ∑ u : V, adjMat G v u := by
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          have hsu : s u = true := by
            simp only [V0, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            cases h : s u <;> simp_all
          simp only [adjMat]
          rw [if_neg fun hadj => hbip v u hadj (hsv.trans hsu.symm)]
        rw [this, adjMat_row_sum G hdeg v]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hswap : ∑ u ∈ V0, ∑ v ∈ V1, adjMat G u v = ∑ v ∈ V1, ∑ u ∈ V0, adjMat G v u := by
      calc ∑ u ∈ V0, ∑ v ∈ V1, adjMat G u v
          = ∑ v ∈ V1, ∑ u ∈ V0, adjMat G u v := Finset.sum_comm
        _ = ∑ v ∈ V1, ∑ u ∈ V0, adjMat G v u :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by simp [adjMat, SimpleGraph.adj_comm]
    have : (V0.card : ℤ) = (V1.card : ℤ) := by linarith
    exact_mod_cast this
  let n : ℤ := Fintype.card V
  let m : ℤ := V0.card
  have hn_eq : n = 2 * m := by
    dsimp only [n, m]
    have : Fintype.card V = 2 * V0.card := by omega
    exact_mod_cast this
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hrow0 : ∀ u ∈ V0, ∑ v ∈ V0, M u v = 313 := by
    intro u hu
    have hsu : s u = false := (Finset.mem_filter.mp hu).2
    have : ∑ v ∈ V0, M u v = ∑ v : V, M u v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hM_bip u v ?_
      simp only [V0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hsu]; exact Ne.symm hv
    rw [this, hM_row u]
  have hrow1 : ∀ u ∈ V1, ∑ v ∈ V1, M u v = 313 := by
    intro u hu
    have hsu : s u = true := (Finset.mem_filter.mp hu).2
    have : ∑ v ∈ V1, M u v = ∑ v : V, M u v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hM_bip u v ?_
      simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hsu]; exact Ne.symm hv
    rw [this, hM_row u]
  have hint_le : ∀ z : ℤ, 3 * z - 2 ≤ z ^ 2 := fun z => by
    have : 0 ≤ (z - 1) * (z - 2) := by
      by_cases h : z ≤ 1
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  have h0_ge : 3 * (m * 313) - 2 * m ^ 2 ≤ ∑ u ∈ V0, ∑ v ∈ V0, M u v ^ 2 := by
    have h1 : ∑ u ∈ V0, ∑ v ∈ V0, (3 * M u v - 2) ≤ ∑ u ∈ V0, ∑ v ∈ V0, M u v ^ 2 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hint_le (M u v)
    have h2 : ∑ u ∈ V0, ∑ v ∈ V0, (3 * M u v - 2) = 3 * (m * 313) - 2 * m ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs : ∑ u ∈ V0, ∑ v ∈ V0, M u v = m * 313 := by
        rw [Finset.sum_congr rfl hrow0, Finset.sum_const, nsmul_eq_mul]
      rw [hs, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change 3 * (m * 313) - m * (m * 2) = _
      ring
    linarith
  have h1_ge : 3 * (m * 313) - 2 * m ^ 2 ≤ ∑ u ∈ V1, ∑ v ∈ V1, M u v ^ 2 := by
    have h1 : ∑ u ∈ V1, ∑ v ∈ V1, (3 * M u v - 2) ≤ ∑ u ∈ V1, ∑ v ∈ V1, M u v ^ 2 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hint_le (M u v)
    have h2 : ∑ u ∈ V1, ∑ v ∈ V1, (3 * M u v - 2) = 3 * (m * 313) - 2 * m ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs : ∑ u ∈ V1, ∑ v ∈ V1, M u v = m * 313 := by
        rw [Finset.sum_congr rfl hrow1, Finset.sum_const, nsmul_eq_mul, ← hcard_eq]
      rw [hs, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hcard_eq]
      change 3 * (m * 313) - m * (m * 2) = _
      ring
    linarith
  have hTrM2 : Matrix.trace (M * M) = ∑ u : V, ∑ v : V, M u v ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hsym : M v u = M u v := congrFun (congrFun hM_sym u) v
    rw [hsym, sq]
  have hTr_ge : (∑ u ∈ V0, ∑ v ∈ V0, M u v ^ 2) + (∑ u ∈ V1, ∑ v ∈ V1, M u v ^ 2) ≤ Matrix.trace (M * M) := by
    rw [hTrM2, ← hunion, Finset.sum_union hdisj]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
    · refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => sq_nonneg _

  have hMM : M * M = (689 : ℤ) • (1 : Matrix V V ℤ) + (94 : ℤ) • Tmat G 2 +
      (-29 : ℤ) • Tmat G 4 + (12 : ℤ) • Tmat G 6 + (9 : ℤ) • Tmat G 8 +
      (-1 : ℤ) • Tmat G 12 + (2 : ℤ) • Tmat G 14 + Tmat G 16 := by
    have h : M * M = Polynomial.aeval A (pPoly * pPoly) := (map_mul (Polynomial.aeval A) pPoly pPoly).symm
    rw [h, pPoly_sq_eq]
    dsimp only [A]
    simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, aeval_Tpoly,
      smul_mul_assoc, one_mul]
  have htr : ∀ k, 1 ≤ k → Matrix.trace (Tmat G k) =
      ((cycNB G k).card : ℤ) - (if Even k then n else 0) := fun k hk => by
    have := trace_Tmat G hdeg k hk
    dsimp only [n]; linarith
  have hN0 : ∀ k, 3 ≤ k → k ≤ 8 → (cycNB G k).card = 0 := by
    intro k hk3 hk8
    rw [cycNB_empty_of_girth9 G hgirth hk3 (by omega) (hgirth k hk3 hk8), Finset.card_empty]
  have hN2 : (cycNB G 2).card = 0 := by
    have : cycNB G 2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      exact (Finset.mem_filter.mp hp).2.2 (by omega) rfl
    simp [this]
  have hN14 : (cycNB G 14).card = 0 := by
    rw [cycNB_empty_of_girth9 G hgirth (by omega) (by omega) hno14, Finset.card_empty]
  have hN16 : (cycNB G 16).card = 0 := by
    rw [cycNB_empty_of_girth9 G hgirth (by omega) (by omega) hno16, Finset.card_empty]
  have hN12_nn : (0 : ℤ) ≤ ((cycNB G 12).card : ℤ) := Nat.cast_nonneg _
  have htr_MM : Matrix.trace (M * M) ≤ 601 * n := by
    rw [hMM]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
    rw [htr 2 (by omega), htr 4 (by omega), htr 6 (by omega), htr 8 (by omega),
        htr 12 (by omega), htr 14 (by omega), htr 16 (by omega)]
    rw [hN2, hN0 4 (by omega) (by omega), hN0 6 (by omega) (by omega),
        hN0 8 (by omega) (by omega), hN14, hN16]
    simp only [Nat.cast_zero, show Even 2 by decide, show Even 4 by decide,
      show Even 6 by decide, show Even 8 by decide, show Even 12 by decide,
      show Even 14 by decide, show Even 16 by decide, ↓reduceIte]
    dsimp only [n]; linarith
  have hfinal : (338 : ℤ) ≤ (Fintype.card V : ℤ) := by dsimp only [n] at *; nlinarith
  exact_mod_cast hfinal

end SpectralTraceEngine

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n _hn150 hn300 _hn300' G _ _hconn hdeg hno3 hno4 hno5 hno6 hno8 hbip _h10 _h12 hno14 _hfar _heven _hn25
  rcases hbip with ⟨s, hs⟩
  by_cases h16 : cycleGraph 16 ⊑ G
  · obtain ⟨v, c, hc, hlen⟩ := exists_walk_cycle_of_copy G (by omega) h16
    exact ⟨4, v, c, by omega, hc, by norm_num; exact hlen⟩
  · have hno7 : ¬ cycleGraph 7 ⊑ G := no_c7_of_bip G s hs
    have hg9 : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G := by
      intro L h3 h8
      have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_c3_of_hyp G hno3
      · exact no_c4_of_hyp G hno4
      · exact hno5
      · exact hno6
      · exact hno7
      · exact hno8
    have hge : 338 ≤ n := by
      simpa using card_ge_338_of_bip G hdeg hg9 hno14 h16 s hs ⟨0, by omega⟩
    omega
