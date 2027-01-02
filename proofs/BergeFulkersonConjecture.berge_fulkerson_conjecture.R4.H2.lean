import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4

/-! The classical Tait argument for Hamiltonian cubic graphs. Alternate along
the even cycle, then take the unused incident edge at every vertex. We use
the R4 reduction's cover_of_three_matchings to double the result. -/

open SimpleGraph BergeFulkersonConjecture
open OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4

namespace OMA.HamiltonianCubic

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a cubic graph, two disjoint perfect matchings leave a third. -/
private lemma complete_pair (hcub : IsCubic G) (A B : G.Subgraph)
    (ha : A.IsPerfectMatching) (hb : B.IsPerfectMatching)
    (hd : ∀ u v, ¬ (A.Adj u v ∧ B.Adj u v)) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  let C : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => G.Adj u v ∧ ¬ A.Adj u v ∧ ¬ B.Adj u v
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun a => h.2.1 a.symm, fun b => h.2.2 b.symm⟩⟩ }
  have hc : C.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨a, ha', hua⟩ := Subgraph.isPerfectMatching_iff.mp ha u
    obtain ⟨b, hb', hub⟩ := Subgraph.isPerfectMatching_iff.mp hb u
    have hne : b ≠ a := fun h => hd u b ⟨h.symm ▸ ha', hb'⟩
    have ham := (G.mem_neighborFinset u a).mpr (A.adj_sub ha')
    have hbm := Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset u b).mpr (B.adj_sub hb')⟩
    have hcard : (((G.neighborFinset u).erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem hbm, Finset.card_erase_of_mem ham,
        card_neighborFinset_eq_degree, hcub u]
    have hiff (v : V) : v ∈ ((G.neighborFinset u).erase a).erase b ↔ C.Adj u v := by
      rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
      exact ⟨fun h => ⟨h.2.2, fun hv => h.2.1 (hua _ hv), fun hv => h.1 (hub _ hv)⟩,
        fun h => ⟨fun e => h.2.2 (e.symm ▸ hb'), fun e => h.2.1 (e.symm ▸ ha'), h.1⟩⟩
    simpa only [hiff] using Finset.card_eq_one_iff_existsUnique.mp hcard
  let P : Fin 3 → G.Subgraph := ![A, B, C]
  refine cover_of_three_matchings G hcub P ?_ ?_
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i j hij u v
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd u v
    · exact fun h => h.2.2.1 h.1
    · exact fun h => hd u v ⟨h.2, h.1⟩
    · exact (hij rfl).elim
    · exact fun h => h.2.2.2 h.1
    · exact fun h => h.1.2.1 h.2
    · exact fun h => h.1.2.2 h.2
    · exact (hij rfl).elim

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Transport an involution on positions to the vertices in the supplied order. -/
private lemma from_positions {n : ℕ} (e : Fin n ≃ V)
    (f : Fin n → Fin n) (hf : Function.Involutive f)
    (h : ∀ i, G.Adj (e i) (e (f i))) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ i j, M.Adj (e i) (e j) → j = f i := by
  let m := fun x => e (f (e.symm x))
  have hm : Function.Involutive m := by
    intro x
    simp only [m, Equiv.symm_apply_apply, hf (e.symm x), Equiv.apply_symm_apply]
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun x y => y = m x
      adj_sub := fun {x y} hxy => by
        rw [hxy]
        simpa only [Equiv.apply_symm_apply, m] using h (e.symm x)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun x y hy => by rw [hy, hm x]⟩ }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr (fun x => ⟨m x, rfl, fun _ hy => hy⟩), ?_⟩
  intro i j hij
  apply e.injective
  simpa only [M, m, Equiv.symm_apply_apply] using hij

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The cyclic successor changes parity even at the last position.
Its two directions give distinct neighbors at every position. -/
private lemma alternate {n : ℕ} (hn : 6 ≤ n) (he : Even n)
    (e : Fin n ≃ V) (h : ∀ i : Fin n,
      G.Adj (e i) (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    ∃ A B : G.Subgraph, A.IsPerfectMatching ∧ B.IsPerfectMatching ∧
      ∀ u v, ¬ (A.Adj u v ∧ B.Adj u v) := by
  obtain ⟨k, hk⟩ := he
  let s : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let p : Fin n → Fin n := fun i => ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
  have hs (i : Fin n) : (s i).val = if i.val + 1 < n then i.val + 1 else 0 := by
    change (i.val + 1) % n = _
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show i.val + 1 = n by omega, Nat.mod_self]
  have hp (i : Fin n) : (p i).val = if i.val = 0 then n - 1 else i.val - 1 := rfl
  have hps (i : Fin n) : p (s i) = i := by
    apply Fin.ext
    rw [hp, hs]
    by_cases hi : i.val + 1 < n
    · rw [if_pos hi, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    · rw [if_neg hi, if_pos rfl]
      omega
  have hsp (i : Fin n) : s (p i) = i := by
    apply Fin.ext
    rw [hs, hp]
    split_ifs <;> omega
  have hne (i : Fin n) : s i ≠ p i := by
    intro heq
    have heq' := congrArg Fin.val heq
    rw [hs, hp] at heq'
    split_ifs at heq' <;> omega
  have hpar (i : Fin n) : (s i).val % 2 ≠ i.val % 2 := by
    rw [hs]
    split <;> omega
  have hprev (i : Fin n) : G.Adj (e i) (e (p i)) := by
    have h' : G.Adj (e (p i)) (e (s (p i))) := h (p i)
    rw [hsp] at h'
    exact h'.symm
  let mate := fun (r : ℕ) (i : Fin n) => if i.val % 2 = r then s i else p i
  have hi (r : ℕ) (hr : r < 2) : Function.Involutive (mate r) := by
    intro i
    by_cases hri : i.val % 2 = r
    · have hsr : (s i).val % 2 ≠ r := hri ▸ hpar i
      simp only [mate, if_pos hri, if_neg hsr, hps]
    · have hpi := hpar (p i)
      rw [hsp] at hpi
      have hpr : (p i).val % 2 = r := by omega
      simp only [mate, if_neg hri, if_pos hpr, hsp]
  have ha (r : ℕ) (i : Fin n) : G.Adj (e i) (e (mate r i)) := by
    unfold mate
    split
    · exact h i
    · exact hprev i
  obtain ⟨A, hA, ha'⟩ := from_positions G e (mate 0) (hi 0 (by decide)) (ha 0)
  obtain ⟨B, hB, hb'⟩ := from_positions G e (mate 1) (hi 1 (by decide)) (ha 1)
  refine ⟨A, B, hA, hB, ?_⟩
  intro u v
  obtain ⟨i, rfl⟩ := e.surjective u
  obtain ⟨j, rfl⟩ := e.surjective v
  rintro ⟨hu, hv⟩
  have heq := (ha' i j hu).symm.trans (hb' i j hv)
  unfold mate at heq
  split_ifs at heq <;> first | omega | exact hne i heq | exact hne i heq.symm

end OMA.HamiltonianCubic

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4.H2 := by
  intro n hn he G _ hcub _ _ hham
  obtain ⟨e, h⟩ := hham
  obtain ⟨A, B, ha, hb, hd⟩ := OMA.HamiltonianCubic.alternate G hn he e h
  exact OMA.HamiltonianCubic.complete_pair G hcub A B ha hb hd
