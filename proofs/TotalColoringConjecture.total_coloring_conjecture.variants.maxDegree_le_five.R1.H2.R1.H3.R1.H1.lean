import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib

/-! A finite loopless multigraph of maximum degree two splits into disjoint paths and cycles. A doubled edge is represented by a two-vertex cycle. -/

/- Each component gets the support of a longest path through one of its vertices. The row is cyclic
when the ends of that path are joined twice, or when the path has at least two edges and its ends
are adjacent. Prior related work on simple 2-factors is in lefttosolve2/open-math-agents PR 22956. -/

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1_H3_R1.H1 := by
  classical
  intro W _ _ k hsym hloop hdeg row
  let G : SimpleGraph W :=
    ⟨fun x y => 0 < k x y, ⟨fun x y h => hsym x y ▸ h⟩, ⟨fun x h => by simp [hloop] at h⟩⟩
  have deg (a : W) (s : Finset W) : ∑ y ∈ s, k a y ≤ 2 :=
    (Finset.sum_le_sum_of_subset s.subset_univ).trans (hdeg a)
  have spread (S : Set W) (hS : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) {a b : W} (q : G.Walk a b) :
      a ∈ S → b ∈ S := by
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hS _ ha _ h)
  have each (w : W) : ∃ (l : List W) (c : Bool), l.Nodup ∧ l ≠ [] ∧
      (∀ x, x ∈ l ↔ G.Reachable w x) ∧ ∀ x ∈ l, ∀ y, k x y = row l c x y := by
    have bdd : BddAbove {n | ∃ (u v : W) (p : G.Walk u v), p.IsPath ∧ w ∈ p.support ∧ p.length = n} :=
      ⟨Fintype.card W, fun n ⟨_, _, _, hp, _, h⟩ => h ▸ hp.length_lt.le⟩
    obtain ⟨u, v, p, hp, hw, hl⟩ := Nat.sSup_mem (by exact ⟨0, w, w, .nil, .nil, by simp, rfl⟩) bdd
    have longest {a b} (q : G.Walk a b) (hq : q.IsPath) (h : w ∈ q.support) : q.length ≤ p.length :=
      hl ▸ le_csSup bdd ⟨_, _, q, hq, h, rfl⟩
    have inj {i j} (hi : i ≤ p.length) (hj : j ≤ p.length) : p.getVert i = p.getVert j → i = j :=
      hp.getVert_injOn hi hj
    have int {i y} (h0 : 0 < i) (h1 : i < p.length) (hy : G.Adj (p.getVert i) y) :
        y = p.getVert (i-1) ∨ y = p.getVert (i+1) := by
      by_contra! h
      have a : G.Adj (p.getVert i) (p.getVert (i-1)) := by
        have := (p.adj_getVert_succ (i := i-1) (by omega)).symm
        rwa [Nat.sub_add_cancel h0] at this
      have b : G.Adj (p.getVert i) (p.getVert (i+1)) := p.adj_getVert_succ h1
      have c : p.getVert (i-1) ≠ p.getVert (i+1) := fun e => by
        have := inj (by omega) (by omega) e
        omega
      have := deg (p.getVert i) {p.getVert (i-1), p.getVert (i+1), y}
      simp [Finset.sum_insert, c, h.1.symm, h.2.symm] at this
      change 0 < k _ _ at a b hy
      omega
    have closed : ∀ x ∈ p.support, ∀ y, G.Adj x y → y ∈ p.support := by
      intro x hx y hxy
      by_contra hy
      obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [p.getVert_zero] at hxy
        have := longest (.cons hxy.symm p) (hp.cons hy) (by simp [hw])
        simp at this
      rcases hi.eq_or_lt with rfl | h1
      · rw [p.getVert_length] at hxy
        have := longest (p.concat hxy) (hp.concat hy hxy) (by simp [hw])
        simp at this
      rcases int h0 h1 hxy with rfl | rfl <;> exact hy (p.getVert_mem_support _)
    have reach (x) : x ∈ p.support ↔ G.Reachable w x :=
      ⟨fun h => (p.takeUntil w hw).reachable.symm.trans (p.takeUntil x h).reachable,
        fun h => h.elim fun q => spread {x | x ∈ p.support} closed q hw⟩
    refine ⟨p.support, decide (1 < k v u ∨ 1 < p.length ∧ 0 < k v u), hp.support_nodup,
      p.support_ne_nil, reach, fun x hx y => ?_⟩
    have len := p.length_support
    have double (h : 1 < k x y) : 1 < k v u ∧ p.length = 1 := by
      have only {a a' b} (h : 1 < k a a') (hb : 0 < k a b) : b = a' := by
        by_contra hn
        have := deg a {b, a'}
        rw [Finset.sum_pair hn] at this
        omega
      have h' : 1 < k y x := hsym x y ▸ h
      have hne : x ≠ y := fun e => by simp [e, hloop] at h
      have hy : y ∈ p.support := closed x hx y (show 0 < k x y by omega)
      have all {z} (hz : z ∈ p.support) : z = x ∨ z = y := by
        refine (((reach x).1 hx).symm.trans ((reach z).1 hz)).elim fun q =>
          spread {x, y} (fun a ha b hb => ?_) q (.inl rfl)
        rcases ha with rfl | rfl
        exacts [Or.inr (only h hb), Or.inl (only h' hb)]
      have l1 := (hp.support_nodup.subperm (l₂ := [x, y]) fun z hz => by simpa using all hz).length_le
      have l2 := ((show [x, y].Nodup by simpa).subperm (l₂ := p.support) (by simp [hx, hy])).length_le
      simp at l1 l2
      have n1 : p.length = 1 := by omega
      have huv : u ≠ v := fun e => by
        have := inj (i := 0) (j := p.length) (by omega) le_rfl (by simpa using e)
        omega
      have hu := all p.start_mem_support
      have hv := all p.end_mem_support
      exact ⟨by grind, n1⟩
    have key (i j) (h : i < j) (hj : j ≤ p.length) (e : 0 < k (p.getVert i) (p.getVert j)) :
        ∃ m ≤ p.length, (m < p.length ∨ 1 < p.length ∧ 0 < k v u) ∧
          s(p.getVert i, p.getVert j) = s(p.getVert m, p.getVert ((m+1) % (p.length+1))) := by
      by_cases h1 : j = i+1
      · exact ⟨i, by omega, .inl (by omega), by rw [h1, Nat.mod_eq_of_lt (by omega)]⟩
      have h0 : i = 0 := by
        by_contra
        rcases int (i := i) (by omega) (by omega) e with h2 | h2 <;>
          have := inj hj (by omega) h2 <;> omega
      have hn : j = p.length := by
        by_contra
        rcases int (i := j) (by omega) (by omega) (G.adj_symm e) with h2 | h2 <;>
          have := inj (by omega) (by omega) h2 <;> omega
      subst h0 hn
      refine ⟨_, le_rfl, .inr ⟨by omega, by simpa [hsym u] using e⟩, ?_⟩
      simp [Sym2.eq_swap]
    dsimp only [row]
    split_ifs with h h2
    rotate_left 2
    · refine Nat.eq_zero_of_not_pos fun hxy => h ?_
      obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (closed _ hx _ hxy)
      obtain ⟨m, hm, hc, e⟩ : ∃ m ≤ p.length, (m < p.length ∨ 1 < p.length ∧ 0 < k v u) ∧
          s(p.getVert i, p.getVert j) = s(p.getVert m, p.getVert ((m+1) % (p.length+1))) := by
        rcases lt_trichotomy i j with h | rfl | h
        · exact key i j h hj hxy
        · simp [hloop] at hxy
        · rw [Sym2.eq_swap]
          exact key j i h hi (hsym _ _ ▸ hxy)
      refine ⟨⟨m, by omega⟩, ?_, by simpa [p.support_getElem_eq_getVert] using e⟩
      simp
      omega
    all_goals
      obtain ⟨i, hi, e⟩ := h
      have E := congrArg (Sym2.lift ⟨k, hsym⟩) e
      simp [p.support_getElem_eq_getVert] at E
      have le : k x y ≤ 2 := by simpa using deg x {y}
      have pos : 0 < k x y := by
        obtain h1 | h1 : i.val < p.length ∨ i.val = p.length := by omega
        · rw [E, Nat.mod_eq_of_lt (by omega)]
          exact p.adj_getVert_succ h1
        · simp [h1] at E hi
          omega
    · have n1 : p.length = 1 := by omega
      have e1 : p.getVert 1 = v := n1 ▸ p.getVert_length
      have := h2.1
      simp [n1] at this
      obtain h1 | h1 : i.val = 0 ∨ i.val = 1 := by omega
      all_goals
        simp [h1, n1, e1, hsym u v] at E
        omega
    · have : ¬1 < k x y := fun h => h2 (by simp [double h])
      omega
  choose l c hnd hne hmem hval using each
  refine ⟨(Finset.univ : Finset G.ConnectedComponent).toList.map fun C => (l C.out, c C.out), ?_,
    fun x => ?_, List.forall_mem_map.2 fun C _ => ⟨hnd _, hne _, hval _⟩⟩
  · rw [List.map_map, List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun h => Finset.disjoint_left.2 fun x hx hy => h ?_
    simp [hmem] at hx hy
    exact (Quot.out_eq _).symm.trans
      ((SimpleGraph.ConnectedComponent.sound (hx.trans hy.symm)).trans (Quot.out_eq _))
  · exact ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ (G.connectedComponentMk x))),
      (hmem _ _).2 (SimpleGraph.ConnectedComponent.exact (Quot.out_eq _))⟩
