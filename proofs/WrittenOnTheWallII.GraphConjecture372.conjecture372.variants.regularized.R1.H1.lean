import OMAReductions.R_WrittenOnTheWallII_GraphConjecture372_conjecture372_variants_regularized_R1

-- Step WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.regularized.R1.H1: hypothesis H1 of reduction WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.regularized.R1
-- Credit: @jagong-cmu

/-!
# Step H1 of the reduction R1 for WOWII Conjecture 372 (regularized)

A tree with path cover number at most two is two vertex-disjoint paths `p`, `q` plus one
bridge edge (a single path is split after its first vertex). An edge count (a tree has
`n - 1` edges) shows that there are no other edges. A minimum total dominating set, pulled
back to index sets of the two paths, bounds their lengths, and one parity class on each path
(chosen to contain an end of the bridge) is a vertex cover of at most that size.
-/

namespace OMA.WOW372H1

open Finset SimpleGraph

lemma cnt_le (X S : Finset ℕ) (h : ∀ x ∈ X, x + 1 ∈ S ∨ x - 1 ∈ S) : X.card ≤ S.card * 2 := by
  refine (card_le_card (t := S.biUnion fun s => {s - 1, s + 1}) fun x hx => mem_biUnion.mpr ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun _ _ => card_le_two)
  rcases h x hx with h | h <;> exact ⟨_, h, by simp <;> omega⟩

/-- If the end `i` of the bridge is in `S` and `i` is even, the bound has no slack. -/
lemma side {m i : ℕ} {S : Finset ℕ} (hm : i < m) (dom : ∀ a < m, a ≠ i → a + 1 ∈ S ∨ a - 1 ∈ S)
    (hiS : i ∈ S) (hi : i % 2 = 0) : m ≤ S.card * 2 := by
  have h1 := cnt_le (range (i - 1)) (S.filter (· < i)) fun x hx => by
    rw [mem_range] at hx
    simpa [show x + 1 < i by omega, show x - 1 < i by omega] using dom x (by omega) (by omega)
  have h2 := cnt_le (Ico (i + 2) m) (S.filter (i < ·)) fun x hx => by
    rw [mem_Ico] at hx
    simpa [show i < x + 1 by omega, show i < x - 1 by omega] using dom x (by omega) (by omega)
  have h3 : (S.filter (· < i)).card + (S.filter (i < ·)).card < S.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h => h.asymm), ← filter_or]
    exact card_lt_card (filter_ssubset.mpr ⟨i, hiS, by omega⟩)
  simp at h1 h2
  omega

/-- The arithmetic core: parity classes `r`, `s` of the two paths, containing `i` or `j`. -/
lemma core {m l i j : ℕ} (hi : i < m) (hj : j < l) {SA SB : Finset ℕ}
    (domA : ∀ a < m, a ≠ i → a + 1 ∈ SA ∨ a - 1 ∈ SA)
    (domB : ∀ b < l, b ≠ j ∨ i ∉ SA → b + 1 ∈ SB ∨ b - 1 ∈ SB) :
    ∃ r < 2, ∃ s < 2, (i % 2 = r ∨ j % 2 = s) ∧
      (m + 1 - r) / 2 + (l + 1 - s) / 2 ≤ SA.card + SB.card := by
  have A := cnt_le ((range m).erase i) SA fun a ha => by
    simp at ha; exact domA a ha.2 ha.1
  have B := cnt_le ((range l).erase j) SB fun a ha => by
    simp at ha; exact domB a ha.2 (.inl ha.1)
  simp [hi, hj] at A B
  by_cases h : i ∈ SA
  · have := side hi domA h
    exact ⟨i % 2, by omega, 1, by omega, .inl rfl, by omega⟩
  · have := cnt_le (range l) SB fun b hb => domB b (mem_range.mp hb) (.inr h)
    rw [card_range] at this
    exact ⟨1, by omega, j % 2, by omega, .inr rfl, by omega⟩

variable {α : Type} [Fintype α] [DecidableEq α] {T : SimpleGraph α}

lemma two_walks [Nontrivial α] (hp : T.pathCoverNumber ≤ 2) :
    ∃ a b c d, ∃ (p : T.Walk a b) (q : T.Walk c d),
      p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ ∀ v, v ∈ p.support ∨ v ∈ q.support := by
  have hne : {k | ∃ P : Finset (Finset α), P.card = k ∧ T.IsPathCover P}.Nonempty :=
    ⟨_, univ.image ({·}), rfl,
      forall_mem_image.mpr fun _ _ => forall_mem_image.mpr fun _ _ h => by simpa using h,
      fun _ _ => by simp,
      forall_mem_image.mpr fun x _ => ⟨x, x, .nil, .nil, rfl⟩⟩
  obtain ⟨P, hk, hd, hc, hw⟩ := Nat.sInf_mem hne
  have : P.card ≤ 2 := hk ▸ hp
  have hsu := fun v => mem_biUnion.mp (hc (mem_univ v))
  obtain h | h | h : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  · simp [card_eq_zero.mp h] at hsu
  · obtain ⟨s, rfl⟩ := card_eq_one.mp h
    obtain ⟨x, y, p, hpp, rfl⟩ := hw s (mem_singleton_self s)
    simp at hsu
    cases p with
    | nil => exact (exists_ne x).elim fun v hv => (hv (by simpa using hsu v)).elim
    | cons _ q =>
      have := (Walk.cons_isPath_iff _ _).mp hpp
      exact ⟨x, x, _, _, .nil, q, .nil, this.1, by simpa using this.2, by simpa using hsu⟩
  · obtain ⟨s, t, hst, rfl⟩ := card_eq_two.mp h
    obtain ⟨x, y, p, hpp, rfl⟩ := hw s (by simp)
    obtain ⟨z, w, q, hqq, rfl⟩ := hw t (by simp)
    exact ⟨x, y, z, w, p, q, hpp, hqq,
      List.disjoint_toFinset_iff_disjoint.mp (hd _ (by simp) _ (by simp) hst), by simpa using hsu⟩

variable {a b c d u v : α} {p : T.Walk a b} {q : T.Walk c d} {i r : ℕ} {C : Finset α}

lemma dom_side {j : ℕ} {D : Finset α} (hp : p.IsPath) (h : p.support.Disjoint q.support)
    (hE : ∀ u v, T.Adj u v → s(u, v) = s(p.getVert i, q.getVert j) ∨ s(u, v) ∈ p.edges ∨ s(u, v) ∈ q.edges)
    (hi : i ≤ p.length) (hj : j ≤ q.length) (hD : ∀ v, ∃ w ∈ D, T.Adj v w) (k : ℕ) (hk : k < p.length + 1)
    (hk' : k ≠ i ∨ j ∉ (range (q.length + 1)).filter (q.getVert · ∈ D)) :
    k + 1 ∈ (range (p.length + 1)).filter (p.getVert · ∈ D) ∨
      k - 1 ∈ (range (p.length + 1)).filter (p.getVert · ∈ D) := by
  obtain ⟨w, hwD, hadj⟩ := hD (p.getVert k)
  have inj := fun x (hx : x ≤ p.length) => hp.getVert_injOn hx (show k ≤ p.length by omega)
  simp only [mem_filter, mem_range] at hk' ⊢
  rcases hE _ _ hadj with he | he | he
  · rcases Sym2.eq_iff.mp he with ⟨h1, rfl⟩ | ⟨h1, _⟩
    · exact (hk'.elim (· (inj i hi h1.symm).symm) (· ⟨by omega, hwD⟩)).elim
    · exact (h (p.getVert_mem_support k) (h1 ▸ q.getVert_mem_support j)).elim
  · obtain ⟨x, hx, he⟩ := p.mk_mem_edges_iff_exists.mp he
    rcases Sym2.eq_iff.mp he with ⟨h1, rfl⟩ | ⟨rfl, h1⟩
    · obtain rfl := inj x (by omega) h1
      exact .inl ⟨by omega, hwD⟩
    · obtain rfl := inj (x + 1) hx h1
      exact .inr ⟨by omega, hwD⟩
  · exact (h (p.getVert_mem_support k) (q.fst_mem_support_of_mem_edges he)).elim

lemma sym2_cover {x y : α} (h : s(x, y) = s(u, v)) (hc : x ∈ C ∨ y ∈ C) : u ∈ C ∨ v ∈ C := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hc, hc.symm]

lemma walk_cover (hr : r < 2) (h : ∀ y ≤ p.length, y % 2 = r → p.getVert y ∈ C) (he : s(u, v) ∈ p.edges) :
    u ∈ C ∨ v ∈ C := by
  obtain ⟨x, hx, he⟩ := p.mk_mem_edges_iff_exists.mp he
  exact sym2_cover he ((by omega : x % 2 = r ∨ (x + 1) % 2 = r).imp (h _ (by omega)) (h _ (by omega)))

lemma main (hT : T.IsTree) (hn : 2 ≤ Fintype.card α) (hp : T.pathCoverNumber ≤ 2) :
    T.vertexCoverNum.toNat ≤ T.totalDominationNumber := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
  refine le_csInf ⟨_, univ, fun v => by simpa using hT.connected.preconnected.exists_adj_of_nontrivial v, rfl⟩
    fun _ ⟨D, hD, hc⟩ => hc ▸ ?_
  obtain ⟨a, b, c, d, p, q, hpp, hqq, hdis, hcov⟩ := two_walks hp
  obtain ⟨⟨⟨x, y⟩, hxy⟩, -, hx, hy⟩ := (hT.connected a c).some.exists_boundary_dart {v | v ∈ p.support}
    p.start_mem_support fun h => hdis h q.start_mem_support
  replace hy := (hcov y).resolve_left hy
  have hnd : (s(x, y) :: (p.edges ++ q.edges)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim
        (fun h => hdis (p.snd_mem_support_of_mem_edges h) hy)
        (fun h => hdis hx (q.fst_mem_support_of_mem_edges h)),
      List.nodup_append'.mpr ⟨hpp.isTrail.edges_nodup, hqq.isTrail.edges_nodup, fun e => e.ind
        fun _ _ h1 h2 => hdis (p.fst_mem_support_of_mem_edges h1) (q.fst_mem_support_of_mem_edges h2)⟩⟩
  have hE : (s(x, y) :: (p.edges ++ q.edges)).toFinset = T.edgeFinset := by
    refine eq_of_subset_of_card_le (fun e he => mem_edgeFinset.mpr ?_) ?_
    · simp at he
      rcases he with rfl | h | h
      exacts [hxy, p.edges_subset_edgeSet h, q.edges_subset_edgeSet h]
    · have h1 := hT.card_edgeFinset
      have h2 := (card_le_card (show univ ⊆ (p.support ++ q.support).toFinset from
        fun v _ => by simpa using hcov v)).trans (List.toFinset_card_le _)
      rw [List.toFinset_card_of_nodup hnd]
      simp at h1 h2 ⊢; omega
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hE' : ∀ u v, T.Adj u v → s(u, v) = s(p.getVert i, q.getVert j) ∨ s(u, v) ∈ p.edges ∨
      s(u, v) ∈ q.edges := fun u v h => by
    simpa only [List.mem_toFinset, List.mem_cons, List.mem_append] using hE.ge (mem_edgeFinset.mpr h)
  obtain ⟨r, hr, s, hs, hrs, hle⟩ := core (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj)
    (fun k hk h => dom_side hpp hdis hE' hi hj hD k hk (.inl h))
    (dom_side hqq hdis.symm (fun u v h => (hE' u v h).imp (·.trans Sym2.eq_swap) .symm) hj hi hD)
  let C := (range ((p.length + 2 - r) / 2)).image (fun k => p.getVert (2 * k + r)) ∪
    (range ((q.length + 2 - s) / 2)).image (fun k => q.getVert (2 * k + s))
  have hf : ∀ y ≤ p.length, y % 2 = r → p.getVert y ∈ C := fun y _ _ =>
    mem_union_left _ (mem_image.mpr ⟨y / 2, mem_range.mpr (by omega), congrArg p.getVert (by omega)⟩)
  have hg : ∀ y ≤ q.length, y % 2 = s → q.getVert y ∈ C := fun y _ _ =>
    mem_union_right _ (mem_image.mpr ⟨y / 2, mem_range.mpr (by omega), congrArg q.getVert (by omega)⟩)
  have hcover : T.IsVertexCover (C : Set α) := fun u v h => by
    rcases hE' u v h with h | h | h
    exacts [sym2_cover h.symm (hrs.imp (hf i hi) (hg j hj)), walk_cover hr hf h, walk_cover hs hg h]
  have hC : T.vertexCoverNum ≤ C.card := by simpa using hcover.vertexCoverNum_le
  refine (ENat.toNat_le_of_le_natCast hC).trans ((card_union_le _ _).trans
    ((add_le_add (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le)).trans
      (hle.trans ?_)))
  rw [← card_disjSum]
  refine card_le_card_of_injOn (Sum.elim p.getVert q.getVert) (by rintro (k | k) h <;> simp_all) ?_
  rintro (x | x) hx (y | y) hy e <;> simp at hx hy e ⊢
  exacts [hpp.getVert_injOn (by simp; omega) (by simp; omega) e,
    hdis (p.getVert_mem_support _) (e ▸ q.getVert_mem_support _),
    hdis (e ▸ p.getVert_mem_support _) (q.getVert_mem_support _),
    hqq.getVert_injOn (by simp; omega) (by simp; omega) e]

end OMA.WOW372H1

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture372_conjecture372_variants_regularized_R1.H1 := by
  intro _ _ _ _
  exact OMA.WOW372H1.main
