import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5

/-
Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R5.H2` (Tait 1880):
every finite Hamiltonian cubic graph of even order `6 ≤ n` decomposes into three pairwise
edge-disjoint perfect matchings — alternating edges of the even Hamiltonian cycle form two
perfect matchings `P_0, P_1`, and the remaining chords form the third perfect matching `P_2` —
yielding a Berge-Fulkerson 6-perfect-matching double cover.
-/

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5.H2 := by
  classical
  intro n h6 heven G _ hcub _ _ ⟨e, he⟩
  have hn_pos : 0 < n := by omega
  obtain ⟨m, hm⟩ := heven
  -- Index-space alternating involutions along the even Hamiltonian cycle
  let step0 : Fin n → Fin n := fun i =>
    if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  let step1 : Fin n → Fin n := fun i =>
    if i.val % 2 = 1 then ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
    else ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
  have hstep0_val : ∀ i : Fin n, (step0 i).val =
      if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
    intro i
    dsimp only [step0]
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte, ↓reduceIte]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
  have hstep0_invol : ∀ i : Fin n, step0 (step0 i) = i := by
    intro i
    apply Fin.ext
    rw [hstep0_val (step0 i)]
    simp only [hstep0_val]
    split_ifs <;> omega
  have hpred_val : ∀ i : Fin n, (i.val + n - 1) % n = if i.val = 0 then n - 1 else i.val - 1 := by
    intro i
    split_ifs with h0
    · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hsucc_val : ∀ i : Fin n, (i.val + 1) % n = if i.val + 1 = n then 0 else i.val + 1 := by
    intro i
    split_ifs with hlast
    · rw [hlast, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hstep1_val : ∀ i : Fin n, (step1 i).val =
      if i.val % 2 = 1 then (if i.val + 1 = n then 0 else i.val + 1)
      else (if i.val = 0 then n - 1 else i.val - 1) := by
    intro i
    dsimp only [step1]
    by_cases h1 : i.val % 2 = 1
    · simp only [h1, ↓reduceIte]; exact hsucc_val i
    · simp only [h1, ↓reduceIte]; exact hpred_val i
  have hstep1_invol : ∀ i : Fin n, step1 (step1 i) = i := by
    intro i
    have hi : i.val < n := i.isLt
    apply Fin.ext
    rw [hstep1_val (step1 i)]
    by_cases hpar : i.val % 2 = 1
    · by_cases hlast : i.val + 1 = n
      · have h1 : (step1 i).val = 0 := by rw [hstep1_val i]; simp [hpar, hlast]
        rw [h1]
        have hmod : ¬ ((0 : ℕ) % 2 = 1) := by decide
        simp only [hmod, ↓reduceIte]
        omega
      · have h1 : (step1 i).val = i.val + 1 := by rw [hstep1_val i]; simp [hpar, hlast]
        rw [h1]
        have hmod : ¬ ((i.val + 1) % 2 = 1) := by omega
        have hne0 : ¬ (i.val + 1 = 0) := by omega
        simp only [hmod, hne0, ↓reduceIte]
        omega
    · by_cases hzero : i.val = 0
      · have h1 : (step1 i).val = n - 1 := by rw [hstep1_val i]; simp [hzero]
        rw [h1]
        have hmod : (n - 1) % 2 = 1 := by omega
        have hlast : n - 1 + 1 = n := by omega
        simp only [hmod, hlast, ↓reduceIte]
        omega
      · have h1 : (step1 i).val = i.val - 1 := by rw [hstep1_val i]; simp [hpar, hzero]
        rw [h1]
        have hmod : (i.val - 1) % 2 = 1 := by omega
        have hnotlast : ¬ (i.val - 1 + 1 = n) := by omega
        simp only [hmod, hnotlast, ↓reduceIte]
        omega
  have hstep_disj : ∀ i : Fin n, step0 i ≠ step1 i := by
    intro i h
    have hval := congrArg Fin.val h
    rw [hstep0_val, hstep1_val] at hval
    split_ifs at hval <;> omega
  have hstep0_adj : ∀ i : Fin n, G.Adj (e i) (e (step0 i)) := by
    intro i
    dsimp only [step0]
    split_ifs with hpar
    · have hlt : i.val + 1 < n := by omega
      have hidx : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt).symm
      rw [hidx]
      exact he i
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hidx : (⟨(j.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = i := by
        apply Fin.ext
        dsimp only [j]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hj := he j
      rw [hidx] at hj
      exact hj.symm
  have hstep1_adj : ∀ i : Fin n, G.Adj (e i) (e (step1 i)) := by
    intro i
    dsimp only [step1]
    split_ifs with hpar
    · exact he i
    · let j : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
      have hidx : (⟨(j.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = i := by
        apply Fin.ext
        dsimp only [j]
        by_cases hzero : i.val = 0
        · rw [hzero]; simp only [zero_add]
          have hinner : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hinner]
          have hsum : n - 1 + 1 = n := by omega
          rw [hsum, Nat.mod_self]
        · have hsub : i.val + n - 1 = (i.val - 1) + n := by omega
          rw [hsub, Nat.add_mod_right]
          have hinner : (i.val - 1) % n = i.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hinner]
          have hsum : i.val - 1 + 1 = i.val := by omega
          rw [hsum, Nat.mod_eq_of_lt i.isLt]
      have hj := he j
      rw [hidx] at hj
      exact hj.symm
  -- Conjugate involutions to vertex space via e
  let σ0 : Fin n → Fin n := fun v => e (step0 (e.symm v))
  let σ1 : Fin n → Fin n := fun v => e (step1 (e.symm v))
  have hσ0_invol : ∀ v : Fin n, σ0 (σ0 v) = v := by
    intro v; simp [σ0, hstep0_invol]
  have hσ1_invol : ∀ v : Fin n, σ1 (σ1 v) = v := by
    intro v; simp [σ1, hstep1_invol]
  have hσ0_adj : ∀ v : Fin n, G.Adj v (σ0 v) := by
    intro v
    have h := hstep0_adj (e.symm v)
    simpa only [σ0, Equiv.apply_symm_apply] using h
  have hσ1_adj : ∀ v : Fin n, G.Adj v (σ1 v) := by
    intro v
    have h := hstep1_adj (e.symm v)
    simpa only [σ1, Equiv.apply_symm_apply] using h
  have hσ_disj : ∀ v : Fin n, σ0 v ≠ σ1 v := fun v h =>
    hstep_disj (e.symm v) (e.injective h)
  let P0 : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => v = σ0 u
      adj_sub := fun {u v} h => h ▸ hσ0_adj u
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v h => by rw [h, hσ0_invol u]⟩ }
  let P1 : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => v = σ1 u
      adj_sub := fun {u v} h => h ▸ hσ1_adj u
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v h => by rw [h, hσ1_invol u]⟩ }
  let P2 : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => G.Adj u v ∧ v ≠ σ0 u ∧ v ≠ σ1 u
      adj_sub := fun {u v} h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨hadj, h0, h1⟩ => by
        refine ⟨hadj.symm, ?_, ?_⟩
        · intro hu; apply h0; rw [hu, hσ0_invol]
        · intro hu; apply h1; rw [hu, hσ1_invol]⟩ }
  let P : Fin 3 → G.Subgraph
    | ⟨0, _⟩ => P0
    | ⟨1, _⟩ => P1
    | ⟨2, _⟩ => P2
  refine OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5.cover_of_three_matchings
    G hcub P ?_ ?_
  · intro k
    fin_cases k
    · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
      intro u; exact ⟨σ0 u, rfl, fun w hw => hw⟩
    · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
      intro u; exact ⟨σ1 u, rfl, fun w hw => hw⟩
    · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
      intro u
      have hm0 : σ0 u ∈ G.neighborFinset u := (G.mem_neighborFinset u (σ0 u)).mpr (hσ0_adj u)
      have hm1 : σ1 u ∈ (G.neighborFinset u).erase (σ0 u) :=
        Finset.mem_erase.mpr ⟨(hσ_disj u).symm, (G.mem_neighborFinset u (σ1 u)).mpr (hσ1_adj u)⟩
      have hcard1 : (((G.neighborFinset u).erase (σ0 u)).erase (σ1 u)).card = 1 := by
        rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hm0]
        have hdeg : (G.neighborFinset u).card = 3 := hcub u
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hw_mem : w ∈ ((G.neighborFinset u).erase (σ0 u)).erase (σ1 u) := by rw [hw]; simp
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw_mem
      refine ⟨w, ⟨hw_mem.2.2, hw_mem.2.1, hw_mem.1⟩, fun v hv => ?_⟩
      dsimp only [P, P2] at hv
      obtain ⟨hv_adj, hv0, hv1⟩ := hv
      have hv_mem : v ∈ ((G.neighborFinset u).erase (σ0 u)).erase (σ1 u) := by
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨hv1, hv0, hv_adj⟩
      rw [hw, Finset.mem_singleton] at hv_mem
      exact hv_mem
  · intro j k hjk u v ⟨hj, hk⟩
    fin_cases j <;> fin_cases k <;> dsimp only [P, P0, P1, P2] at hj hk
    · exact hjk rfl
    · exact hσ_disj u (Eq.trans (Eq.symm hj) hk)
    · exact hk.2.1 hj
    · exact hσ_disj u (Eq.trans (Eq.symm hk) hj)
    · exact hjk rfl
    · exact hk.2.2 hj
    · exact hj.2.1 hk
    · exact hj.2.2 hk
    · exact hjk rfl
