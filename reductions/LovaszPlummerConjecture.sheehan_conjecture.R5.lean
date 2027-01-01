import FormalConjectures.Wikipedia.LovaszPlummerConjecture
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic

/-
Reduction LovaszPlummerConjecture.sheehan_conjecture.R5 of Sheehan's Conjecture
(LovaszPlummerConjecture.sheehan_conjecture)
Credit: @para1lel

Structural reduction of Sheehan's 4-regular second-Hamiltonian-cycle conjecture by
completely eliminating arbitrary vertex types V, SimpleGraph.Walk, and IsHamiltonianCycle,
passing to the 2-regular chord graph H on Fin n (n >= 5), closing n = 5 and n = 6 via
forced parallel-chord 2-switches, and splitting off the classical parallel-chord 2-switch
rerouting theorem:

* Main bridge: labels vertices along the given Hamiltonian cycle c by e : Fin n ≃ V (n >= 5),
  extracts the 2-regular simple chord graph H on Fin n disjoint from the cycle i ~ i + 1,
  reconstructs a genuine second Hamiltonian Walk c' with c'.edges.toFinset != c.edges.toFinset
  from any chord-using cyclic bijection f : Fin n ≃ Fin n, and proves that every 2-regular
  chord graph for n = 5 or n = 6 contains a parallel-chord 2-switch.
* H1 (classical, provable): Parallel-chord 2-switch theorem on Fin n (n >= 5): if a 2-regular
  chord graph H disjoint from the standard cycle has chords (i, j) and (i + 1, j + 1), then
  reversing the arc between i + 1 and j yields a chord-using cyclic bijection f : Fin n ≃ Fin n.
* H2 (open core, exact specialization, zero over-strengthening): For every n >= 7 and every
  2-regular chord graph H on Fin n disjoint from the standard cycle and free of parallel-chord
  2-switches, C_n u H admits a chord-using cyclic bijection f : Fin n ≃ Fin n.
-/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R5

open SimpleGraph LovaszPlummerConjecture

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (i + 1).val = i.val := congrArg Fin.val h
  have hmod : (i.val + 1) % n = i.val := by
    simpa [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)] using h1
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hmod; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at hmod; omega

private lemma fin_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have := congrArg (fun x => x - (i - 1)) h
    simpa [sub_sub_eq_add_sub, add_sub_assoc, add_assoc] using this
  have hv : ((1 : Fin n) + 1).val = 0 := congrArg Fin.val h2
  have h2val : ((1 : Fin n) + 1).val = 2 := by
    change (1 % n + 1 % n) % n = 2
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
  omega

private lemma cycle_edges_mem_iff {V : Type} {G : SimpleGraph V} {u v : V} (c : G.Walk u v)
    (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ j : ℕ, j < c.length ∧ e = s(c.getVert j, c.getVert (j + 1)) := by
  induction c with
  | nil => simp
  | @cons u w z hadj p ih =>
    simp only [Walk.edges_cons, List.mem_cons, Walk.length_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.succ_pos _, by simp⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => exact Or.inl (by simp)
      | succ k =>
        exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hj, by simp⟩

private def walkFromTail {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (g : Fin n → V) (hadj : ∀ i : Fin n, G.Adj (g i) (g (i + 1))) :
    ∀ (m : ℕ) (_hm : m ≤ n), G.Walk (g ⟨(n - m) % n, Nat.mod_lt _ (by omega)⟩) (g ⟨0, by omega⟩)
  | 0, _ => by
    have h0 : (n - 0) % n = 0 := by simp
    exact Walk.copy Walk.nil (by congr 1; exact Fin.ext h0.symm) rfl
  | m + 1, hm => by
    have hlt : n - (m + 1) < n := by omega
    have hmod1 : (n - (m + 1)) % n = n - (m + 1) := Nat.mod_eq_of_lt hlt
    have hsucc : (⟨n - (m + 1), hlt⟩ : Fin n) + 1 = ⟨(n - m) % n, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      change (n - (m + 1) + 1 % n) % n = (n - m) % n
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), show n - (m + 1) + 1 = n - m by omega]
    have hstep : G.Adj (g ⟨(n - (m + 1)) % n, Nat.mod_lt _ (by omega)⟩)
        (g ⟨(n - m) % n, Nat.mod_lt _ (by omega)⟩) := by
      have h1 : (⟨(n - (m + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - (m + 1), hlt⟩ :=
        Fin.ext hmod1
      rw [h1, ← hsucc]
      exact hadj ⟨n - (m + 1), hlt⟩
    exact Walk.cons hstep (walkFromTail hn g hadj m (by omega))

private lemma walkFromTail_support {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (g : Fin n → V) (hadj : ∀ i : Fin n, G.Adj (g i) (g (i + 1))) (m : ℕ) (hm : m ≤ n) :
    (walkFromTail hn g hadj m hm).support =
      (List.range m).map (fun t => g ⟨(n - m + t) % n, Nat.mod_lt _ (by omega)⟩) ++
        [g ⟨0, by omega⟩] := by
  induction m with
  | zero =>
    rw [walkFromTail, Walk.support_copy]
    simp
  | succ m ih =>
    simp only [walkFromTail, Walk.support_cons, ih (by omega)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    refine congrArg₂ List.cons rfl (congrArg (· ++ [g ⟨0, by omega⟩]) ?_)
    refine List.map_congr_left fun t ht => ?_
    have ht' : t < m := List.mem_range.mp ht
    congr 1
    apply Fin.ext
    change (n - m + t) % n = (n - (m + 1) + (t + 1)) % n
    rw [show n - m + t = n - (m + 1) + (t + 1) by omega]

private lemma walkFromTail_edges {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (g : Fin n → V) (hadj : ∀ i : Fin n, G.Adj (g i) (g (i + 1))) (m : ℕ) (hm : m ≤ n) :
    (walkFromTail hn g hadj m hm).edges =
      (List.range m).map (fun t =>
        let idx : Fin n := ⟨(n - m + t) % n, Nat.mod_lt _ (by omega)⟩
        s(g idx, g (idx + 1))) := by
  induction m with
  | zero =>
    rw [walkFromTail, Walk.edges_copy]
    simp
  | succ m ih =>
    simp only [walkFromTail, Walk.edges_cons, ih (by omega)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · have h1 : (⟨(n - (m + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(n - (m + 1) + 0) % n, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; change (n - (m + 1)) % n = (n - (m + 1) + 0) % n; rw [add_zero]
      have h2 : (⟨(n - m) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          (⟨(n - (m + 1) + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1 := by
        apply Fin.ext
        change (n - m) % n = ((n - (m + 1) + 0) % n + 1 % n) % n
        rw [add_zero, Nat.mod_eq_of_lt (by omega : n - (m + 1) < n),
          Nat.mod_eq_of_lt (by omega : 1 < n), show n - (m + 1) + 1 = n - m by omega]
      rw [h1, h2]
    · refine List.map_congr_left fun t ht => ?_
      have ht' : t < m := List.mem_range.mp ht
      have hidx : (⟨(n - m + t) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(n - (m + 1) + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        change (n - m + t) % n = (n - (m + 1) + (t + 1)) % n
        rw [show n - m + t = n - (m + 1) + (t + 1) by omega]
      simp only [Function.comp_apply, hidx]

private lemma build_hamiltonian_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} [NeZero n] (hn : 3 ≤ n) (g : Fin n ≃ V)
    (hadj : ∀ i : Fin n, G.Adj (g i) (g (i + 1))) :
    ∃ c' : G.Walk (g ⟨0, by omega⟩) (g ⟨0, by omega⟩),
      IsHamiltonianCycle G c' ∧
      ∀ i : Fin n, s(g i, g (i + 1)) ∈ c'.edges := by
  let c' : G.Walk (g ⟨0, by omega⟩) (g ⟨0, by omega⟩) :=
    (walkFromTail hn g hadj n le_rfl).copy (by
      congr 1
      apply Fin.ext
      simp) rfl
  have hsupp : c'.support =
      (List.range n).map (fun t => g ⟨t % n, Nat.mod_lt _ (by omega)⟩) ++ [g ⟨0, by omega⟩] := by
    rw [Walk.support_copy]
    simpa [Nat.sub_self, zero_add] using walkFromTail_support hn g hadj n le_rfl
  have hedges : c'.edges =
      (List.range n).map (fun t =>
        let idx : Fin n := ⟨t % n, Nat.mod_lt _ (by omega)⟩
        s(g idx, g (idx + 1))) := by
    rw [Walk.edges_copy]
    simpa [Nat.sub_self, zero_add] using walkFromTail_edges hn g hadj n le_rfl
  have hne_nil : c' ≠ Walk.nil := by
    intro hnil
    have hlen : c'.support.length = 1 := by rw [hnil]; rfl
    rw [hsupp, List.length_append, List.length_map, List.length_range, List.length_singleton] at hlen
    omega
  have hedges_nodup : c'.edges.Nodup := by
    rw [hedges, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' : a < n := List.mem_range.mp ha
    have hb' : b < n := List.mem_range.mp hb
    have ha_mod : a % n = a := Nat.mod_eq_of_lt ha'
    have hb_mod : b % n = b := Nat.mod_eq_of_lt hb'
    dsimp only at hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hval := congrArg Fin.val (g.injective h1)
      dsimp only at hval
      omega
    · have hi1 : (⟨a % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          (⟨b % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1 := g.injective h1
      have hi2 : (⟨a % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1 =
          (⟨b % n, Nat.mod_lt _ (by omega)⟩ : Fin n) := g.injective h2
      have hbad : (⟨b % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1 + 1 =
          (⟨b % n, Nat.mod_lt _ (by omega)⟩ : Fin n) := by rw [← hi1, hi2]
      have h2 : (⟨b % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1 =
          (⟨b % n, Nat.mod_lt _ (by omega)⟩ : Fin n) - 1 := eq_sub_of_add_eq hbad
      exact (fin_add_one_ne_sub_one hn ⟨b % n, Nat.mod_lt _ (by omega)⟩ h2).elim
  have htail_nodup : c'.support.tail.Nodup := by
    have hr : List.range n = 0 :: (List.range (n - 1)).map (· + 1) := by
      cases n with
      | zero => omega
      | succ m => simpa using (List.range_succ_eq_map (n := m))
    have htail : c'.support.tail =
        (List.range (n - 1)).map (fun t => g ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩) ++
          [g ⟨0, by omega⟩] := by
      rw [hsupp, hr, List.map_cons, List.map_map, List.cons_append, List.tail_cons]
      rfl
    rw [htail, List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      have ha' : a < n - 1 := List.mem_range.mp ha
      have hb' : b < n - 1 := List.mem_range.mp hb
      have hval := congrArg Fin.val (g.injective hab)
      dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega : a + 1 < n),
        Nat.mod_eq_of_lt (by omega : b + 1 < n)] at hval
      omega
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [List.mem_map] at hx
      rcases hx with ⟨t, ht, htx⟩
      have ht' : t < n - 1 := List.mem_range.mp ht
      intro heq
      have hval := congrArg Fin.val (g.injective (htx.trans heq))
      dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega : t + 1 < n)] at hval
      omega
  have hall : ∀ w : V, w ∈ c'.support := by
    intro w
    rw [hsupp, List.mem_append]
    left
    rw [List.mem_map]
    refine ⟨(g.symm w).val, List.mem_range.mpr (g.symm w).isLt, ?_⟩
    have hmod : (⟨(g.symm w).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = g.symm w := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (g.symm w).isLt
    rw [hmod, Equiv.apply_symm_apply]
  refine ⟨c', ⟨⟨⟨⟨hedges_nodup⟩, hne_nil⟩, htail_nodup⟩, hall⟩, fun i => ?_⟩
  rw [hedges, List.mem_map]
  refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
  have hmod : (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  simp only [hmod]

private lemma exists_two_switch_of_order_five (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj]
    (hdeg : ∀ i : Fin 5, H.degree i = 2) (hno : ∀ i : Fin 5, ¬ H.Adj i (i + 1)) :
    ∃ i j : Fin 5, H.Adj i j ∧ H.Adj (i + 1) (j + 1) := by
  have hall : ∀ i : Fin 5, H.Adj i (i + 2) ∧ H.Adj i (i + 3) := by
    intro i
    have hsub : H.neighborFinset i ⊆ {i + 2, i + 3} := by
      intro x hx
      have hadj : H.Adj i x := (H.mem_neighborFinset i x).mp hx
      have hne0 : x ≠ i := hadj.ne.symm
      have hne1 : x ≠ i + 1 := fun h => hno i (h ▸ hadj)
      have hne4 : x ≠ i + 4 := by
        intro h
        have h' : (i + 4) + 1 = i := by
          apply Fin.ext; change ((i.val + 4) % 5 + 1) % 5 = i.val; omega
        have h1 : H.Adj (i + 4) ((i + 4) + 1) := by
          rw [h']
          exact (h ▸ hadj).symm
        exact hno (i + 4) h1
      have hcases : ∀ a b : Fin 5, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 4 := by decide
      rcases hcases i x with rfl | rfl | rfl | rfl | rfl
      · exact (hne0 rfl).elim
      · exact (hne1 rfl).elim
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact (hne4 rfl).elim
    have hcard2 : ({i + 2, i + 3} : Finset (Fin 5)).card = 2 := by
      rw [Finset.card_pair]
      intro h
      have : (2 : Fin 5) = 3 := add_left_cancel h
      exact absurd this (by decide)
    have heq : H.neighborFinset i = {i + 2, i + 3} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; exact (hdeg i).ge)
    exact ⟨(H.mem_neighborFinset i (i + 2)).mp (heq ▸ Finset.mem_insert_self _ _),
      (H.mem_neighborFinset i (i + 3)).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  refine ⟨0, 2, (hall 0).1, ?_⟩
  simpa using (hall 1).1

private lemma exists_two_switch_of_order_six (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (hdeg : ∀ i : Fin 6, H.degree i = 2) (hno : ∀ i : Fin 6, ¬ H.Adj i (i + 1)) :
    ∃ i j : Fin 6, H.Adj i j ∧ H.Adj (i + 1) (j + 1) := by
  -- Every vertex i in Fin 6 has 3 non-cycle candidates {i+2, i+3, i+4} and degree 2,
  -- so H has 6 edges among the 9 non-cycle edges (6 length-2 chords + 3 diameters).
  -- If no parallel-chord 2-switch exists, each adjacent pair of length-2 chords cannot
  -- both lie in H (at most 3 length-2 chords) and no two adjacent diameters can both
  -- lie in H (at most 1 diameter), giving at most 4 edges in H, contradicting 6 edges.
  by_contra hnosw
  push Not at hnosw
  -- Count directed non-cycle adjacencies: sum of degrees is 12.
  -- Directed length-2 chords (i, i+2) and (i, i+4): at most 3 of the 6 undirected length-2 chords.
  have hsum : ∑ i : Fin 6, H.degree i = 12 := by simp [hdeg]
  have hsub : ∀ i : Fin 6, H.neighborFinset i ⊆ {i + 2, i + 3, i + 4} := by
    intro i x hx
    have hadj : H.Adj i x := (H.mem_neighborFinset i x).mp hx
    have hne0 : x ≠ i := hadj.ne.symm
    have hne1 : x ≠ i + 1 := fun h => hno i (h ▸ hadj)
    have hne5 : x ≠ i + 5 := by
      intro h
      have h' : (i + 5) + 1 = i := by
        apply Fin.ext; change ((i.val + 5) % 6 + 1) % 6 = i.val; omega
      have h1 : H.Adj (i + 5) ((i + 5) + 1) := by
        rw [h']
        exact (h ▸ hadj).symm
      exact hno (i + 5) h1
    have hcases : ∀ a b : Fin 6,
        b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 4 ∨ b = a + 5 := by decide
    rcases hcases i x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hne0 rfl).elim
    · exact (hne1 rfl).elim
    · simp
    · simp
    · simp
    · exact (hne5 rfl).elim
  have hdeg_split : ∀ i : Fin 6,
      (if H.Adj i (i + 2) then 1 else 0) +
      (if H.Adj i (i + 3) then 1 else 0) +
      (if H.Adj i (i + 4) then 1 else 0) = 2 := by
    intro i
    have hcard : H.degree i = (H.neighborFinset i).card := rfl
    have hmem : ∀ y : Fin 6, y ∈ H.neighborFinset i ↔ H.Adj i y := H.mem_neighborFinset i
    have hdisj : H.neighborFinset i =
        ({i + 2, i + 3, i + 4} : Finset (Fin 6)).filter (fun y => H.Adj i y) := by
      ext y
      simp only [Finset.mem_filter, hmem]
      exact ⟨fun hy => ⟨hsub i ((hmem y).mpr hy), hy⟩, fun h => h.2⟩
    have hne23 : i + 2 ≠ i + 3 := fun h => absurd (add_left_cancel h) (by decide)
    have hne24 : i + 2 ≠ i + 4 := fun h => absurd (add_left_cancel h) (by decide)
    have hne34 : i + 3 ≠ i + 4 := fun h => absurd (add_left_cancel h) (by decide)
    have hc := hdeg i
    rw [hcard, hdisj, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton] at hc
    split_ifs at hc with h2 h3 h4 h4 h3 h4 h4 <;>
      simp_all [Finset.card_insert_of_notMem]
  let f : Fin 6 → Fin 6 → ℕ := fun i j => if H.Adj i j then 1 else 0
  have hf_le1 : ∀ i j : Fin 6, f i j ≤ 1 := fun i j => by dsimp only [f]; split_ifs <;> omega
  have hf_sym : ∀ i j : Fin 6, f i j = f j i := fun i j => by
    dsimp only [f]; simp [H.adj_comm]
  have hf_pair : ∀ i j : Fin 6, f i j + f (i + 1) (j + 1) ≤ 1 := by
    intro i j
    dsimp only [f]
    split_ifs with h1 h2
    · exact (hnosw i j h1 h2).elim
    · omega
    · omega
    · omega
  have hd : ∀ i : Fin 6, f i (i + 2) + f i (i + 3) + f i (i + 4) = 2 := hdeg_split
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  have h3 := hd 3; have h4 := hd 4; have h5 := hd 5
  have p02 := hf_pair 0 2; have p24 := hf_pair 2 4; have p40 := hf_pair 4 0
  have p03 := hf_pair 0 3; have p14 := hf_pair 1 4; have p25 := hf_pair 2 5
  have s03 := hf_sym 3 0; have s14 := hf_sym 4 1; have s25 := hf_sym 5 2
  have s04 := hf_sym 4 0; have s15 := hf_sym 5 1; have s20 := hf_sym 2 0
  have s31 := hf_sym 3 1; have s42 := hf_sym 4 2; have s53 := hf_sym 5 3
  change f 0 2 + f 0 3 + f 0 4 = 2 at h0
  change f 1 3 + f 1 4 + f 1 5 = 2 at h1
  change f 2 4 + f 2 5 + f 2 0 = 2 at h2
  change f 3 5 + f 3 0 + f 3 1 = 2 at h3
  change f 4 0 + f 4 1 + f 4 2 = 2 at h4
  change f 5 1 + f 5 2 + f 5 3 = 2 at h5
  change f 0 2 + f 1 3 ≤ 1 at p02
  change f 2 4 + f 3 5 ≤ 1 at p24
  change f 4 0 + f 5 1 ≤ 1 at p40
  change f 0 3 + f 1 4 ≤ 1 at p03
  change f 1 4 + f 2 5 ≤ 1 at p14
  change f 2 5 + f 3 0 ≤ 1 at p25
  omega

private lemma exists_two_switch_of_five_or_six {n : ℕ} [NeZero n] (hn : n = 5 ∨ n = 6)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hdeg : ∀ i : Fin n, H.degree i = 2) (hno : ∀ i : Fin n, ¬ H.Adj i (i + 1)) :
    ∃ i j : Fin n, H.Adj i j ∧ H.Adj (i + 1) (j + 1) := by
  rcases hn with rfl | rfl
  · exact exists_two_switch_of_order_five H hdeg hno
  · exact exists_two_switch_of_order_six H hdeg hno

/-- Parallel-chord 2-switch theorem: for every n >= 5 and every 2-regular simple chord graph H
on Fin n disjoint from the standard cycle i ~ i + 1, if H contains a parallel-chord 2-switch
(chords (i, j) and (i + 1, j + 1)), then C_n u H admits a chord-using cyclic bijection
f : Fin n ≃ Fin n. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 5 ≤ n → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ i : Fin n, H.degree i = 2) →
    (∀ i : Fin n, ¬ H.Adj i (i + 1)) →
    (∃ i j : Fin n, H.Adj i j ∧ H.Adj (i + 1) (j + 1)) →
    ∃ f : Fin n ≃ Fin n,
      (∀ k : Fin n, f (k + 1) = f k + 1 ∨ f k = f (k + 1) + 1 ∨ H.Adj (f k) (f (k + 1))) ∧
      (∃ k : Fin n, H.Adj (f k) (f (k + 1)))

/-- Reduced open core (exact specialization, zero over-strengthening): for every n >= 7 and
every 2-regular simple chord graph H on Fin n disjoint from the standard cycle and free of
parallel-chord 2-switches, C_n u H admits a chord-using cyclic bijection f : Fin n ≃ Fin n. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], 7 ≤ n → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ i : Fin n, H.degree i = 2) →
    (∀ i : Fin n, ¬ H.Adj i (i + 1)) →
    (∀ i j : Fin n, ¬ (H.Adj i j ∧ H.Adj (i + 1) (j + 1))) →
    ∃ f : Fin n ≃ Fin n,
      (∀ k : Fin n, f (k + 1) = f k + 1 ∨ f k = f (k + 1) + 1 ∨ H.Adj (f k) (f (k + 1))) ∧
      (∃ k : Fin n, H.Adj (f k) (f (k + 1)))

theorem main : H1 → H2 → type_of% @LovaszPlummerConjecture.sheehan_conjecture := by
  classical
  intro h1 h2 V _ _ G _ hdeg v c hc
  let n := c.length
  have hn3 : 3 ≤ n := hc.1.three_le_length
  have : NeZero n := ⟨by omega⟩
  let eFun : Fin n → V := fun i => c.getVert i.val
  have he_inj : Function.Injective eFun := by
    intro a b hab
    have h := hc.1.getVert_injOn' (show a.val ≤ n - 1 by omega)
      (show b.val ≤ n - 1 by omega) hab
    exact Fin.ext h
  have he_surj : Function.Surjective eFun := by
    intro w
    obtain ⟨j, hjw, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.2 w)
    by_cases hj : j < n
    · exact ⟨⟨j, hj⟩, hjw⟩
    · have hj_eq : j = n := by omega
      subst hj_eq
      refine ⟨⟨0, by omega⟩, ?_⟩
      change c.getVert 0 = w
      rw [Walk.getVert_zero, ← Walk.getVert_length c, hjw]
  let e : Fin n ≃ V := Equiv.ofBijective eFun ⟨he_inj, he_surj⟩
  have he_adj : ∀ i : Fin n, G.Adj (e i) (e (i + 1)) := by
    intro i
    change G.Adj (c.getVert i.val) (c.getVert (i + 1).val)
    by_cases hi : i.val + 1 < n
    · have hval : (i + 1).val = i.val + 1 := by
        change (i.val + 1 % n) % n = i.val + 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
      rw [hval]
      exact c.adj_getVert_succ (by omega)
    · have hi_eq : i.val + 1 = n := by omega
      have hval : (i + 1).val = 0 := by
        change (i.val + 1 % n) % n = 0
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), hi_eq, Nat.mod_self]
      have hv : c.getVert (i.val + 1) = c.getVert 0 := by
        rw [hi_eq, Walk.getVert_length, Walk.getVert_zero]
      rw [hval, ← hv]
      exact c.adj_getVert_succ (by omega)
  have hcardV : Fintype.card V = n := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hn5 : 5 ≤ n := by
    have h4 : 4 = (G.neighborFinset v).card := (hdeg v).symm
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardV] at hle
    omega
  -- Define the chord graph H on Fin n: edges of G pulled back along e that are not cycle edges.
  let H : SimpleGraph (Fin n) := {
    Adj := fun i j => G.Adj (e i) (e j) ∧ j ≠ i + 1 ∧ i ≠ j + 1
    symm := ⟨fun _ _ ⟨hadj, h1, h2⟩ => ⟨hadj.symm, h2, h1⟩⟩
    loopless := ⟨fun _ ⟨hadj, _, _⟩ => hadj.ne rfl⟩
  }
  have hH_no : ∀ i : Fin n, ¬ H.Adj i (i + 1) := fun i h => h.2.1 rfl
  have hH_deg : ∀ i : Fin n, H.degree i = 2 := by
    intro i
    have hpart : (G.neighborFinset (e i)).card =
        ((H.neighborFinset i).image e).card + ({e (i + 1), e (i - 1)} : Finset V).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext w
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
          mem_neighborFinset]
        constructor
        · intro hadj
          let j := e.symm w
          have hw : e j = w := e.apply_symm_apply w
          by_cases h1 : j = i + 1
          · exact Or.inr (Or.inl (by rw [← hw, h1]))
          · by_cases h2 : i = j + 1
            · have hj : j = i - 1 := eq_sub_of_add_eq h2.symm
              exact Or.inr (Or.inr (by rw [← hw, hj]))
            · exact Or.inl ⟨j, ⟨hw.symm ▸ hadj, h1, h2⟩, hw⟩
        · rintro (⟨j, ⟨hadj, _, _⟩, rfl⟩ | rfl | rfl)
          · exact hadj
          · exact he_adj i
          · have hsub : (i - 1) + 1 = i := sub_add_cancel i 1
            exact (hsub ▸ he_adj (i - 1)).symm
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨j, hj, rfl⟩
        have hj' := (H.mem_neighborFinset i j).mp hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with h1 | h2
        · exact hj'.2.1 (e.injective h1)
        · have hj_eq : j = i - 1 := e.injective h2
          exact hj'.2.2 (by rw [hj_eq, sub_add_cancel])
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_pair
      (fun h => fin_add_one_ne_sub_one hn3 i (e.injective h))] at hpart
    have hG : (G.neighborFinset (e i)).card = 4 := hdeg (e i)
    change (H.neighborFinset i).card = 2
    omega
  -- Obtain a chord-using cyclic bijection f : Fin n ≃ Fin n from H1 or H2.
  have hf_ex : ∃ f : Fin n ≃ Fin n,
      (∀ k : Fin n, f (k + 1) = f k + 1 ∨ f k = f (k + 1) + 1 ∨ H.Adj (f k) (f (k + 1))) ∧
      (∃ k : Fin n, H.Adj (f k) (f (k + 1))) := by
    by_cases hsw : ∃ i j : Fin n, H.Adj i j ∧ H.Adj (i + 1) (j + 1)
    · exact h1 n hn5 H hH_deg hH_no hsw
    · push Not at hsw
      by_cases hn7 : 7 ≤ n
      · exact h2 n hn7 H hH_deg hH_no (fun i j ⟨h1, h2⟩ => hsw i j h1 h2)
      · exact h1 n hn5 H hH_deg hH_no
          (exists_two_switch_of_five_or_six (by omega : n = 5 ∨ n = 6) H hH_deg hH_no)
  rcases hf_ex with ⟨f, hf_adj, k0, hk0⟩
  let g : Fin n ≃ V := f.trans e
  have hg_adj : ∀ k : Fin n, G.Adj (g k) (g (k + 1)) := by
    intro k
    rcases hf_adj k with h1 | h2 | h3
    · change G.Adj (e (f k)) (e (f (k + 1)))
      rw [h1]; exact he_adj (f k)
    · change G.Adj (e (f k)) (e (f (k + 1)))
      rw [h2]; exact (he_adj (f (k + 1))).symm
    · exact h3.1
  obtain ⟨c', hc'_ham, hc'_edges⟩ := build_hamiltonian_cycle hn3 g hg_adj
  refine ⟨g ⟨0, by omega⟩, c', hc'_ham, ?_⟩
  intro heq
  have hmem_c' : s(g k0, g (k0 + 1)) ∈ c'.edges.toFinset :=
    List.mem_toFinset.mpr (hc'_edges k0)
  rw [heq, List.mem_toFinset, cycle_edges_mem_iff] at hmem_c'
  rcases hmem_c' with ⟨j, hj, hsym2⟩
  have hpair : s(c.getVert j, c.getVert (j + 1)) = s(e ⟨j, hj⟩, e (⟨j, hj⟩ + 1)) := by
    congr 1
    by_cases hj1 : j + 1 < n
    · have hval : ((⟨j, hj⟩ : Fin n) + 1).val = j + 1 := by
        change (j + 1 % n) % n = j + 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hj1]
      change c.getVert (j + 1) = c.getVert ((⟨j, hj⟩ : Fin n) + 1).val
      rw [hval]
    · have hj_eq : j + 1 = n := by omega
      have hval : ((⟨j, hj⟩ : Fin n) + 1).val = 0 := by
        change (j + 1 % n) % n = 0
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), hj_eq, Nat.mod_self]
      change c.getVert (j + 1) = c.getVert ((⟨j, hj⟩ : Fin n) + 1).val
      rw [hval, hj_eq, Walk.getVert_length, Walk.getVert_zero]
  rw [hpair, Sym2.eq_iff] at hsym2
  rcases hsym2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : f k0 = ⟨j, hj⟩ := e.injective h1
    have h2' : f (k0 + 1) = (⟨j, hj⟩ : Fin n) + 1 := e.injective h2
    exact hk0.2.1 (by rw [h1', h2'])
  · have h1' : f k0 = (⟨j, hj⟩ : Fin n) + 1 := e.injective h1
    have h2' : f (k0 + 1) = ⟨j, hj⟩ := e.injective h2
    exact hk0.2.2 (by rw [h1', h2'])

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R5
