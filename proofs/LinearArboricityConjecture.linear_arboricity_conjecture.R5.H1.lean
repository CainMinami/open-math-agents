import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5

/-
# Linear Arboricity of Complete Graphs (Walecki 1892 / Akiyama-Exoo-Harary 1980)

Proves the complete-graph case (`H1`):
every complete graph `K_n` on `Fin n` (`4 ≤ n`) satisfies `linearArboricity G ≤ (G.maxDegree + 2) / 2`.

Proof: Let `m = (n + 1) / 2` and `M = 2 * m`. Decompose `K_M` on `Fin M` into `m` edge-disjoint
Walecki zigzag Hamiltonian paths `D_k` (`k : Fin m`) with edges `x + y ≡ 2k` or `2k - 1 (mod M)`.
Each `D_k` admits an explicit injective rank `r_k : Fin M → ℕ` whose values change by `± 1` along
every edge, immediately proving acyclicity and max degree `≤ 2`. Restricting to `Fin n` via
`Fin.castLE` gives a decomposition of `K_n` into `m = (G.maxDegree + 2) / 2` linear forests.
-/

open SimpleGraph LinearArboricityConjecture
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5

private lemma mod_eq_of_lt_two_mul_h1 {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma isLinearForest_of_rank_h1 {V : Type} [Fintype V] (F : SimpleGraph V)
    (r : V → ℕ) (hr_inj : Function.Injective r)
    (hr_adj : ∀ u v : V, F.Adj u v → r u + 1 = r v ∨ r v + 1 = r u) :
    IsLinearForest F := by
  classical
  constructor
  · -- Acyclic: maximum-rank vertex on any cycle cannot have two distinct neighbors
    intro v₀ c hc
    have hsup_ne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image c.support.toFinset r hsup_ne
    have hx_sup : x ∈ c.support := List.mem_toFinset.mp hx_mem
    obtain ⟨y₁, y₂, hne, hy₁s, hy₂s, hadj₁, hadj₂⟩ := exists_two_neighbors_on_cycle_r5 c hc hx_sup
    have hle₁ : r y₁ ≤ r x := hx_max y₁ (List.mem_toFinset.mpr hy₁s)
    have hle₂ : r y₂ ≤ r x := hx_max y₂ (List.mem_toFinset.mpr hy₂s)
    have h1 := hr_adj x y₁ hadj₁
    have h2 := hr_adj x y₂ hadj₂
    have heq : r y₁ = r y₂ := by omega
    exact hne (hr_inj heq)
  · -- Every vertex has at most 2 neighbors (at most one with rank r v + 1, one with r v - 1)
    intro v
    have hsub : r '' F.neighborSet v ⊆ {r v + 1, r v - 1} := by
      rintro _ ⟨w, hw, rfl⟩
      have h := hr_adj v w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    calc (F.neighborSet v).ncard
        = (r '' F.neighborSet v).ncard := (Set.ncard_image_of_injective _ hr_inj).symm
      _ ≤ ({r v + 1, r v - 1} : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
          calc ({r v + 1, r v - 1} : Set ℕ).ncard
              ≤ ({r v - 1} : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
            _ = 2 := by rw [Set.ncard_singleton]

private def waleckiGraph (m : ℕ) (k : Fin m) : SimpleGraph (Fin (2 * m)) where
  Adj x y := x ≠ y ∧
    ((x.1 + y.1) % (2 * m) = 2 * k.1 ∨ (x.1 + y.1 + 1) % (2 * m) = 2 * k.1)
  symm := ⟨fun x y ⟨hne, h⟩ => ⟨hne.symm, by rw [Nat.add_comm y.1 x.1]; exact h⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

private lemma waleckiGraph_isLinearForest (m : ℕ) (k : Fin m) :
    IsLinearForest (waleckiGraph m k) := by
  let M := 2 * m
  let shift : Fin M → ℕ := fun x => (x.1 + M - k.1) % M
  let rank : Fin M → ℕ := fun x =>
    if shift x < m then 2 * shift x else 2 * (M - shift x) - 1
  have hM_pos : 0 < M := by have := k.2; omega
  have hshift_lt : ∀ x : Fin M, shift x < M := fun x => Nat.mod_lt _ hM_pos
  have hshift_inj : Function.Injective shift := by
    intro x y hxy
    apply Fin.ext
    dsimp only [shift] at hxy
    have hx := x.2
    have hy := y.2
    have hk := k.2
    rw [mod_eq_of_lt_two_mul_h1 (by omega), mod_eq_of_lt_two_mul_h1 (by omega)] at hxy
    split_ifs at hxy <;> omega
  have hrank_inj : Function.Injective rank := by
    intro x y hxy
    apply hshift_inj
    dsimp only [rank] at hxy
    have hx := hshift_lt x
    have hy := hshift_lt y
    split_ifs at hxy <;> omega
  refine isLinearForest_of_rank_h1 (waleckiGraph m k) rank hrank_inj ?_
  intro x y ⟨hne, hmod⟩
  have hne_s : shift x ≠ shift y := fun h => hne (hshift_inj h)
  have hx_lt := hshift_lt x
  have hy_lt := hshift_lt y
  have hk := k.2
  have hx2 := x.2
  have hy2 := y.2
  have hsx_eq : shift x = if x.1 + M - k.1 < M then x.1 + M - k.1 else x.1 + M - k.1 - M :=
    mod_eq_of_lt_two_mul_h1 (by omega)
  have hsy_eq : shift y = if y.1 + M - k.1 < M then y.1 + M - k.1 else y.1 + M - k.1 - M :=
    mod_eq_of_lt_two_mul_h1 (by omega)
  rcases hmod with h0 | h1
  · rw [mod_eq_of_lt_two_mul_h1 (by omega)] at h0
    have hsum_eq : shift x + shift y = M := by
      rw [hsx_eq, hsy_eq] at hne_s ⊢
      split_ifs at h0 hne_s ⊢ <;> omega
    dsimp only [rank]
    split_ifs <;> omega
  · have h1_cases : x.1 + y.1 + 1 = 2 * k.1 ∨ x.1 + y.1 + 1 = 2 * k.1 + M := by
      by_cases hlt : x.1 + y.1 + 1 < 2 * M
      · rw [mod_eq_of_lt_two_mul_h1 hlt] at h1
        split_ifs at h1 <;> omega
      · omega
    have hsum_eq : shift x + shift y = M - 1 := by
      rw [hsx_eq, hsy_eq] at hne_s ⊢
      split_ifs at hne_s ⊢ <;> omega
    dsimp only [rank]
    split_ifs <;> omega

private lemma walecki_partition (m : ℕ) (hm : 0 < m) (x y : Fin (2 * m)) (hne : x ≠ y) :
    ∃! k : Fin m, (waleckiGraph m k).Adj x y := by
  let s := (x.1 + y.1) % (2 * m)
  have hs_lt : s < 2 * m := Nat.mod_lt _ (by omega)
  have hs1 : (x.1 + y.1 + 1) % (2 * m) = (s + 1) % (2 * m) := by
    rw [Nat.add_mod, Nat.add_mod s 1, Nat.mod_eq_of_lt hs_lt]
  have hs1_val : (s + 1) % (2 * m) = if s + 1 < 2 * m then s + 1 else 0 := by
    rw [mod_eq_of_lt_two_mul_h1 (by omega)]
    split_ifs <;> omega
  by_cases heven : s % 2 = 0
  · refine ⟨⟨s / 2, by omega⟩, ⟨hne, Or.inl (by dsimp; omega)⟩, ?_⟩
    intro j ⟨_, hj⟩
    apply Fin.ext
    dsimp only
    rcases hj with h0 | h1
    · have : s = 2 * j.1 := h0
      omega
    · rw [hs1, hs1_val] at h1
      split_ifs at h1 <;> omega
  · have hodd : s % 2 = 1 := by omega
    let k0 : Fin m := ⟨((s + 1) / 2) % m, Nat.mod_lt _ hm⟩
    have hk0_val : k0.1 = if (s + 1) / 2 < m then (s + 1) / 2 else 0 := by
      dsimp only [k0]
      rw [mod_eq_of_lt_two_mul_h1 (by omega)]
      split_ifs <;> omega
    have hk0_eq : (s + 1) % (2 * m) = 2 * k0.1 := by
      rw [hs1_val, hk0_val]
      split_ifs <;> omega
    refine ⟨k0, ⟨hne, Or.inr (by rw [hs1, hk0_eq])⟩, ?_⟩
    intro j ⟨_, hj⟩
    apply Fin.ext
    rcases hj with h0 | h1
    · have : s = 2 * j.1 := h0
      omega
    · rw [hs1, hk0_eq] at h1
      omega

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5.H1 := by
  intro n G _ hn hcomp
  -- First show G.maxDegree = n - 1
  have hdeg : ∀ v : Fin n, G.degree v = n - 1 := by
    intro v
    have hnf : G.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => (G.ne_of_adj h).symm, fun h => hcomp v w h.symm⟩
    rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hmax : G.maxDegree = n - 1 := by
    apply le_antisymm
    · exact G.maxDegree_le_of_forall_degree_le (n - 1) (fun v => by rw [hdeg v])
    · let v0 : Fin n := ⟨0, by omega⟩
      have := G.degree_le_maxDegree v0
      rw [hdeg v0] at this
      exact this
  have hk_eq : (G.maxDegree + 2) / 2 = (n + 1) / 2 := by rw [hmax]; omega
  rw [hk_eq]
  apply Nat.sInf_le
  let m := (n + 1) / 2
  have hm_pos : 0 < m := by omega
  have hn_le : n ≤ 2 * m := by omega
  let emb : Fin n ↪ Fin (2 * m) :=
    ⟨fun x => ⟨x.1, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  refine ⟨fun k => (waleckiGraph m k).comap emb, ?_, ?_⟩
  · intro k
    have hlf_full := waleckiGraph_isLinearForest m k
    refine ⟨⟨hlf_full.1.of_comap emb, ?_⟩, ?_⟩
    · intro v
      have hsub : emb '' ((waleckiGraph m k).comap emb).neighborSet v ⊆
          (waleckiGraph m k).neighborSet (emb v) := by
        rintro _ ⟨w, hw, rfl⟩
        exact hw
      calc (((waleckiGraph m k).comap emb).neighborSet v).ncard
          = (emb '' ((waleckiGraph m k).comap emb).neighborSet v).ncard :=
            (Set.ncard_image_of_injective _ emb.injective).symm
        _ ≤ ((waleckiGraph m k).neighborSet (emb v)).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := hlf_full.2 (emb v)
    · intro u v huv
      exact hcomp u v (fun h => by subst h; exact huv.1 rfl)
  · intro u v
    constructor
    · intro huv
      have hne : emb u ≠ emb v := fun h => G.ne_of_adj huv (emb.injective h)
      exact walecki_partition m hm_pos (emb u) (emb v) hne
    · rintro ⟨k, hk, -⟩
      exact hcomp u v (fun h => by subst h; exact hk.1 rfl)
