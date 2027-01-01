import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
Exact two-C5 overlap classification, universal local C5 cap (|E2(x)| <= 12),
and bowtie-only floor raise (73 -> 80) for H1.R1.H1.R1.H2.

Let E2(x) = { (z1, z2) in N2(x)^2 : M.Adj z1 z2 } (so |E2(x)| = 2 * (# C5s through x)).
1. No single-edge C5 overlap (no_single_edge_C5_overlap):
   Under no C3, C4, C8, two C5s through x sharing an edge (x, p1) with distinct second
   parents p2 != p2' must share their neighbor z1 of p1 (else x-p2-z2-z1-p1-z1'-z2'-p2'-x
   is a C8), forming a Theta(2,3,3) (two C5s sharing a 2-path).
2. Universal local cap (card_E2_le_12):
   For every vertex x, each of its 4 neighbors p in N1(x) contributes at most 3 pairs
   to E2(x), hence |E2(x)| <= 12 (at most 6 C5s through any vertex).
3. Clean 2-way split on Theta(2,3,3) vs Bowtie-only:
   - H1 (Bowtie-only: no Theta(2,3,3) anywhere in M):
     The parent map e |-> pi_x(e.1) is injective on E2(x) into N1(x) (card 4), so
     |E2(x)| <= 4 for all x (card_E2_le_4_of_no_theta). Combined with the dense-C5 bound
     |V| * (104 - |V|) <= 6 * sum_x |E2(x)| <= 24 * |V|, this raises the floor 73 -> 80
     and forces an exact bowtie witness (exists x, |E2(x)| = 4).
   - H2 (Theta(2,3,3) present):
     Keeps 73 <= |V| <= 100 and the dense-C5 bound, adds the universal local cap
     (forall x, |E2(x)| <= 12), and provides an explicit Theta(2,3,3) witness.
-/

-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

section H2Split

private theorem squareOfCommonNeighbors {V : Type*} {G : SimpleGraph V} {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : G.Adj x p) (yp : G.Adj y p)
    (xq : G.Adj x q) (yq : G.Adj y q) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk x x := .cons xp (.cons yp.symm (.cons yq (.cons xq.symm .nil)))
  refine ⟨c, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [show c = _ from rfl, Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff, yp.ne.symm, pq, xp.ne.symm, yq.ne, xy.symm, xq.ne.symm]
  · exact (by decide : 3 ≤ 4)

private lemma shortSquare {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  obtain ⟨p, hp, hl⟩ := squareOfCommonNeighbors ac bd ab bc.symm da.symm cd
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, hl⟩

private theorem eightOfTrace {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (parity : ∀ i j, v i = v j → i.val % 2 = j.val % 2) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  by_cases inj : Function.Injective v
  · have numerical : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
    let hom : cycleGraph 8 →g G := ⟨v, fun {i j} h => by
      rcases numerical i j h with hj | hi
      · exact hj ▸ edge i
      · exact hi ▸ (edge j).symm⟩
    exact .inr ⟨hom.toCopy inj⟩
  · obtain ⟨i, j, hit, ij⟩ := Function.not_injective_iff.mp inj
    have near : ∀ k m : Fin 8, k.val % 2 = m.val % 2 → k ≠ m →
        m = k + 2 ∨ k = m + 2 ∨ m = k + 4 := by decide
    rcases near i j (parity i j hit) ij with e | e | e
    · exact (turn i (e ▸ hit)).elim
    · exact (turn j (e ▸ hit.symm)).elim
    have opp : v (i + 4) = v i := e ▸ hit.symm
    have hops : ∀ k : Fin 8,
        (k + 1) + 1 = k + 2 ∧ (k + 2) + 1 = k + 3 ∧ (k + 3) + 1 = k + 4 ∧ (k + 1) + 2 = k + 3 := by
      decide
    obtain ⟨h1, h2, h3, h4⟩ := hops i
    exact .inl (shortSquare (edge i) (h1 ▸ edge (i + 1)) (h2 ▸ edge (i + 2))
      (opp ▸ h3 ▸ edge (i + 3)) (turn i) (h4 ▸ turn (i + 1)))

private theorem eightWithoutTriangles {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  apply eightOfTrace v edge turn
  have three (i : Fin 8) : v i ≠ v (i + 3) := by
    have step : ∀ j : Fin 8, (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := step i
    have e := edge (i + 1)
    have e' := edge (i + 2)
    rw [s] at e; rw [t] at e'
    intro h; rw [← h] at e'
    exact tri _ _ _ (edge i) e e'
  have odd : ∀ i j : Fin 8, i.val % 2 ≠ j.val % 2 →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 3 ∨ i = j + 3 := by decide
  intro i j eq
  by_contra h
  rcases odd i j h with e | e | e | e
  · exact (edge i).ne (e ▸ eq)
  · exact (edge j).ne (e ▸ eq.symm)
  · exact three i (e ▸ eq)
  · exact three j (e ▸ eq.symm)

variable {V : Type} {M : SimpleGraph V}

private lemma noTrace
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) {a b c d e f g h : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (gh : M.Adj g h) (ha : M.Adj h a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fh : f ≠ h) (ga : g ≠ a) (hb : h ≠ b) : False := by
  let v : Fin 8 → V := ![a, b, c, d, e, f, g, h]
  have step : ∀ i, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fg
    · exact gh
    · exact ha
  have turn : ∀ i, v i ≠ v (i + 2) := by
    intro i; fin_cases i
    · exact ac
    · exact bd
    · exact ce
    · exact df
    · exact eg
    · exact fh
    · exact ga
    · exact hb
  rcases eightWithoutTriangles v step turn tri with h4 | h8
  · exact no4 h4
  · exact no8 h8

variable [Fintype V] [DecidableRel M.Adj]

private noncomputable def E2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset (V × V) :=
  (univ ×ˢ univ).filter fun p : V × V =>
    (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
    (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
    M.Adj p.1 p.2

private lemma mem_E2_iff (x : V) (p : V × V) :
    p ∈ E2 M x ↔
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
      M.Adj p.1 p.2 := by
  simp only [E2, mem_filter, mem_product, mem_univ, true_and]

omit [Fintype V] [DecidableRel M.Adj] in
/-- No two C5s through x can share only a single edge (x, p1): if p2 ≠ p2', then z1 = z1' (else C8). -/
private lemma no_single_edge_C5_overlap
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p1 p2 p2' z1 z2 z1' z2' : V}
    (xp1 : M.Adj x p1) (p1z1 : M.Adj p1 z1) (p1z1' : M.Adj p1 z1')
    (xp2 : M.Adj x p2) (p2z2 : M.Adj p2 z2) (z1z2 : M.Adj z1 z2)
    (xp2' : M.Adj x p2') (p2'z2' : M.Adj p2' z2') (z1'z2' : M.Adj z1' z2')
    (hz2x : z2 ≠ x) (hz2'x : z2' ≠ x)
    (hp2 : p2 ≠ p2') : z1 = z1' := by
  by_contra hz1ne
  have hp12 : p1 ≠ p2 := by
    intro h; exact tri p1 z1 z2 p1z1 z1z2 (h ▸ p2z2).symm
  have hp12' : p1 ≠ p2' := by
    intro h; exact tri p1 z1' z2' p1z1' z1'z2' (h ▸ p2'z2').symm
  have hz2p1 : z2 ≠ p1 := fun h => tri x p2 p1 xp2 (h ▸ p2z2) xp1.symm
  have hz2'p1 : z2' ≠ p1 := fun h => tri x p2' p1 xp2' (h ▸ p2'z2') xp1.symm
  have hz1p2 : z1 ≠ p2 := fun h => tri x p1 p2 xp1 (h ▸ p1z1) xp2.symm
  have hz1'p2' : z1' ≠ p2' := fun h => tri x p1 p2' xp1 (h ▸ p1z1') xp2'.symm
  exact noTrace tri no4 no8
    xp2 p2z2 z1z2.symm p1z1.symm p1z1' z1'z2' p2'z2'.symm xp2'.symm
    hz2x.symm hz1p2.symm hz2p1 hz1ne hz2'p1.symm hz1'p2' hz2'x hp2.symm

/-- Bowtie-only (no Theta(2,3,3) anywhere in M) forces |E2(x)| ≤ 4 for every vertex x. -/
private lemma card_E2_le_4_of_no_theta (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (hnoTheta : ¬ ∃ x z1 z2 z3 : V,
      (∃ u, M.Adj x u ∧ M.Adj u z1 ∧ z1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z2 ∧ z2 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z3 ∧ z3 ≠ x) ∧
      M.Adj z1 z2 ∧ M.Adj z1 z3 ∧ z2 ≠ z3)
    (x : V) : (E2 M x).card ≤ 4 := by
  have hex : ∀ e ∈ E2 M x, ∃ p ∈ M.neighborFinset x, M.Adj p e.1 := by
    intro e he
    obtain ⟨⟨p, xp, pe1, _⟩, _, _⟩ := (mem_E2_iff x e).mp he
    exact ⟨p, (M.mem_neighborFinset _ _).mpr xp, pe1⟩
  let f : V × V → V := fun e => if h : e ∈ E2 M x then (hex e h).choose else x
  have hf_mem : ∀ e ∈ E2 M x, f e ∈ M.neighborFinset x := by
    intro e he; simp only [f, dif_pos he]; exact (hex e he).choose_spec.1
  have hf_adj : ∀ e ∈ E2 M x, M.Adj (f e) e.1 := by
    intro e he; simp only [f, dif_pos he]; exact (hex e he).choose_spec.2
  have hf_inj : Set.InjOn f ↑(E2 M x) := by
    intro e1 he1 e2 he2 heq
    obtain ⟨⟨p1, xp1, p1z1, hz1x⟩, ⟨p2, xp2, p2z2, hz2x⟩, z1z2⟩ := (mem_E2_iff x e1).mp he1
    obtain ⟨⟨p1', xp1', p1'z1', hz1'x⟩, ⟨p2', xp2', p2'z2', hz2'x⟩, z1'z2'⟩ := (mem_E2_iff x e2).mp he2
    have hfp1 : M.Adj x (f e1) := (M.mem_neighborFinset _ _).mp (hf_mem e1 he1)
    have hfe1 : M.Adj (f e1) e1.1 := hf_adj e1 he1
    have hfe2 : M.Adj (f e1) e2.1 := heq ▸ hf_adj e2 he2
    by_cases hp2 : p2 = p2'
    · by_cases hz1 : e1.1 = e2.1
      · by_cases hz2 : e1.2 = e2.2
        · exact Prod.ext hz1 hz2
        · exfalso
          exact no4 (shortSquare (hz1 ▸ z1z2) (hp2 ▸ p2z2).symm p2'z2' z1'z2'.symm
            (fun h => tri x (f e1) e2.1 hfp1 hfe2 (h ▸ xp2').symm) hz2)
      · -- e1.1 ≠ e2.1, same parents f e1 and p2 -> Theta(2,3,3) at (f e1) with poles (f e1, p2)!
        exfalso
        have hz2 : e1.2 ≠ e2.2 := by
          intro h
          exact no4 (shortSquare hfe1 z1z2 (h ▸ z1'z2').symm hfe2.symm
            (fun h' => tri x p2 (f e1) xp2 (h' ▸ p2z2) hfp1.symm) hz1)
        have hp12 : p2 ≠ f e1 := by
          intro h; exact tri (f e1) e1.1 e1.2 hfe1 z1z2 (h ▸ p2z2).symm
        have hz2_ne : e1.2 ≠ f e1 := fun h => tri x p2 (f e1) xp2 (h ▸ p2z2) hfp1.symm
        have hz2'_ne : e2.2 ≠ f e1 := fun h => tri x p2' (f e1) xp2' (h ▸ p2'z2') hfp1.symm
        exact hnoTheta ⟨f e1, p2, e1.2, e2.2,
          ⟨x, hfp1.symm, xp2, hp12⟩,
          ⟨e1.1, hfe1, z1z2, hz2_ne⟩,
          ⟨e2.1, hfe2, z1'z2', hz2'_ne⟩,
          p2z2, hp2 ▸ p2'z2', hz2⟩
    · -- p2 ≠ p2': by no_single_edge_C5_overlap, e1.1 = e2.1 -> Theta(2,3,3) at x!
      exfalso
      have hz1 : e1.1 = e2.1 := no_single_edge_C5_overlap tri no4 no8
        hfp1 hfe1 hfe2 xp2 p2z2 z1z2 xp2' p2'z2' z1'z2' hz2x hz2'x hp2
      have hz2 : e1.2 ≠ e2.2 := by
        intro h
        exact no4 (shortSquare xp2 p2z2 (h ▸ p2'z2').symm xp2'.symm hz2x.symm hp2)
      exact hnoTheta ⟨x, e1.1, e1.2, e2.2,
        ⟨f e1, hfp1, hfe1, hz1x⟩,
        ⟨p2, xp2, p2z2, hz2x⟩,
        ⟨p2', xp2', p2'z2', hz2'x⟩,
        z1z2, hz1 ▸ z1'z2', hz2⟩
  have hle := card_le_card_of_injOn f hf_mem hf_inj
  rw [card_neighborFinset_eq_degree, reg x] at hle
  exact hle

/-- Universal local cap: |E2(x)| ≤ 12 (at most 6 C5s through any vertex x) under 4-reg, ¬C3, ¬C4, ¬C8. -/
private lemma card_E2_le_12 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (x : V) : (E2 M x).card ≤ 12 := by
  have hsub : E2 M x ⊆ (M.neighborFinset x).biUnion fun p => (E2 M x).filter fun e => M.Adj p e.1 := by
    intro e he
    obtain ⟨⟨p, xp, pe1, _⟩, _, _⟩ := (mem_E2_iff x e).mp he
    exact mem_biUnion.mpr ⟨p, (M.mem_neighborFinset _ _).mpr xp, mem_filter.mpr ⟨he, pe1⟩⟩
  have hfib : ∀ p ∈ M.neighborFinset x, ((E2 M x).filter fun e => M.Adj p e.1).card ≤ 3 := by
    intro p hp
    have xp : M.Adj x p := (M.mem_neighborFinset _ _).mp hp
    set F := (E2 M x).filter fun e => M.Adj p e.1
    by_cases hdiff : ∃ e1 ∈ F, ∃ e2 ∈ F, e1.1 ≠ e2.1
    · -- All elements of F have distinct e.1 -> inject into (M.neighborFinset p).erase x (card 3)!
      -- Wait: first show e ↦ e.1 is injective on F!
      have hinj : Set.InjOn Prod.fst (F : Set (V × V)) := by
        intro e1 he1 e2 he2 h1eq
        by_contra hne
        have h2ne : e1.2 ≠ e2.2 := fun h => hne (Prod.ext h1eq h)
        obtain ⟨he1E, pe1⟩ := mem_filter.mp he1
        obtain ⟨he2E, pe2⟩ := mem_filter.mp he2
        obtain ⟨_, ⟨p2, xp2, p2z2, hz2x⟩, z1z2⟩ := (mem_E2_iff x e1).mp he1E
        obtain ⟨⟨_, _, _, _⟩, ⟨p2', xp2', p2'z2', hz2'x⟩, z1'z2'⟩ := (mem_E2_iff x e2).mp he2E
        -- First: p2 ≠ p2' (else C4: e1.1 - e1.2 - p2 - e2.2 - e1.1)
        have hp2ne : p2 ≠ p2' := by
          intro h
          exact no4 (shortSquare z1z2 p2z2.symm (h ▸ p2'z2') (h1eq ▸ z1'z2').symm
            (fun h' => tri x p e1.1 xp pe1 (h' ▸ xp2).symm) h2ne)
        -- Now pick e3 ∈ F with e3.1 ≠ e1.1 (from hdiff!)
        obtain ⟨a, ha, b, hb, hab⟩ := hdiff
        have hex3 : ∃ e3 ∈ F, e3.1 ≠ e1.1 := by
          by_cases ha1 : a.1 = e1.1
          · exact ⟨b, hb, fun h => hab (ha1.trans h.symm)⟩
          · exact ⟨a, ha, ha1⟩
        obtain ⟨e3, he3, he3ne⟩ := hex3
        obtain ⟨he3E, pe3⟩ := mem_filter.mp he3
        obtain ⟨_, ⟨p3, xp3, p3z3, hz3'x⟩, z3z3'⟩ := (mem_E2_iff x e3).mp he3E
        by_cases hp32 : p3 = p2
        · have hp32' : p3 ≠ p2' := hp32 ▸ hp2ne
          exact he3ne (no_single_edge_C5_overlap tri no4 no8
            xp pe3 pe2 xp3 p3z3 z3z3' xp2' p2'z2' z1'z2' hz3'x hz2'x hp32' |>.trans h1eq.symm)
        · exact he3ne (no_single_edge_C5_overlap tri no4 no8
            xp pe3 pe1 xp3 p3z3 z3z3' xp2 p2z2 z1z2 hz3'x hz2x hp32)
      have hmem : ∀ e ∈ F, e.1 ∈ (M.neighborFinset p).erase x := by
        intro e he
        obtain ⟨heE, pe1⟩ := mem_filter.mp he
        obtain ⟨⟨_, _, _, hz1x⟩, _, _⟩ := (mem_E2_iff x e).mp heE
        exact mem_erase.mpr ⟨hz1x, (M.mem_neighborFinset _ _).mpr pe1⟩
      have hle := card_le_card_of_injOn Prod.fst hmem hinj
      have hxm : x ∈ M.neighborFinset p := (M.mem_neighborFinset _ _).mpr xp.symm
      rw [card_erase_of_mem hxm, card_neighborFinset_eq_degree, reg p] at hle
      exact hle
    · -- All elements of F share the SAME e.1 = z1 -> inject e ↦ e.2 into (M.neighborFinset z1).erase p (card 3)!
      push Not at hdiff
      by_cases hne : F.Nonempty
      · obtain ⟨e0, he0⟩ := hne
        obtain ⟨he0E, pe0⟩ := mem_filter.mp he0
        have hinj : Set.InjOn Prod.snd (F : Set (V × V)) := by
          intro e1 he1 e2 he2 h2eq
          exact Prod.ext (hdiff e1 he1 e2 he2) h2eq
        have hmem : ∀ e ∈ F, e.2 ∈ (M.neighborFinset e0.1).erase p := by
          intro e he
          obtain ⟨heE, _⟩ := mem_filter.mp he
          obtain ⟨_, _, h12⟩ := (mem_E2_iff x e).mp heE
          have h1eq : e.1 = e0.1 := hdiff e he e0 he0
          refine mem_erase.mpr ⟨?_, (M.mem_neighborFinset _ _).mpr (h1eq ▸ h12)⟩
          intro hp2
          obtain ⟨_, ⟨u, xu, ue2, _⟩, _⟩ := (mem_E2_iff x e).mp heE
          exact tri x u p xu (hp2 ▸ ue2) xp.symm
        have hle := card_le_card_of_injOn Prod.snd hmem hinj
        have hpm : p ∈ M.neighborFinset e0.1 := (M.mem_neighborFinset _ _).mpr pe0.symm
        rw [card_erase_of_mem hpm, card_neighborFinset_eq_degree, reg e0.1] at hle
        exact hle
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  calc
    (E2 M x).card ≤ ∑ p ∈ M.neighborFinset x, ((E2 M x).filter fun e => M.Adj p e.1).card :=
      (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ M.neighborFinset x, (3 : ℕ) := sum_le_sum fun p hp => hfib p hp
    _ = 12 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, reg x]

end H2Split


def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    80 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    Fintype.card V * (104 - Fintype.card V) ≤ 6 * ∑ x : V,
      ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
        (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
        (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
        M.Adj p.1 p.2).card →
    (∀ x : V, ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
      M.Adj p.1 p.2).card ≤ 4) →
    (∃ x : V, ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
      M.Adj p.1 p.2).card = 4) →
    (¬ ∃ x z1 z2 z3 : V,
      (∃ u, M.Adj x u ∧ M.Adj u z1 ∧ z1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z2 ∧ z2 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z3 ∧ z3 ≠ x) ∧
      M.Adj z1 z2 ∧ M.Adj z1 z3 ∧ z2 ≠ z3) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    73 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    Fintype.card V * (104 - Fintype.card V) ≤ 6 * ∑ x : V,
      ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
        (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
        (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
        M.Adj p.1 p.2).card →
    (∀ x : V, ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
      M.Adj p.1 p.2).card ≤ 12) →
    (∃ x z1 z2 z3 : V,
      (∃ u, M.Adj x u ∧ M.Adj u z1 ∧ z1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z2 ∧ z2 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z3 ∧ z3 ≠ x) ∧
      M.Adj z1 z2 ∧ M.Adj z1 z3 ∧ z2 ≠ z3) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V _ M _ hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hov
  by_cases htheta : ∃ x z1 z2 z3 : V,
      (∃ u, M.Adj x u ∧ M.Adj u z1 ∧ z1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z2 ∧ z2 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z3 ∧ z3 ≠ x) ∧
      M.Adj z1 z2 ∧ M.Adj z1 z3 ∧ z2 ≠ z3
  · exact h2 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense
      (fun x => card_E2_le_12 hreg htri hno4 hno8 x) htheta
  · have hle4 : ∀ x : V, (E2 M x).card ≤ 4 :=
      fun x => card_E2_le_4_of_no_theta hreg htri hno4 hno8 htheta x
    have hsum_le : ∑ x : V, (E2 M x).card ≤ 4 * Fintype.card V := by
      calc
        ∑ x : V, (E2 M x).card ≤ ∑ _ : V, (4 : ℕ) := sum_le_sum fun x _ => hle4 x
        _ = 4 * Fintype.card V := by simp [mul_comm]
    have h80 : 80 ≤ Fintype.card V := by
      change Fintype.card V * (104 - Fintype.card V) ≤ 6 * ∑ x : V, (E2 M x).card at hdense
      have hpos : 0 < Fintype.card V := by omega
      have hmul : Fintype.card V * (104 - Fintype.card V) ≤ Fintype.card V * 24 := by omega
      have hsub : 104 - Fintype.card V ≤ 24 := Nat.le_of_mul_le_mul_left hmul hpos
      omega
    obtain ⟨x0, hx0⟩ := hov
    have hx0_eq : (E2 M x0).card = 4 := le_antisymm (hle4 x0) hx0
    exact h1 V M h80 hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hle4 ⟨x0, hx0_eq⟩ htheta

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
