import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5

/-
Linear arboricity of complete bipartite graphs (Akiyama-Exoo-Harary 1980)

Proves the complete-bipartite case (`H2`):
every connected complete bipartite graph `K_{a, b}` on `Fin n` with `3 ≤ max a b` satisfies
`linearArboricity G ≤ (G.maxDegree + 2) / 2`.

Proof: embed `K_{a, b}` into `K_{m, m}` (`m = G.maxDegree`) and colour the edges of `K_{m, m}` with
`m / 2 + 1` colours. With `d = y - x` mod `m`, colour `i < m / 2` is the broken Hamiltonian cycle
using `d = 2i + 1` and `d = 2i + 2`, minus the edge with `x = m - 1 - i`, `y = i`. The last colour
collects the removed edges and, for odd `m`, the edges `x = y`. Every colour class is a linear forest
because an injective rank function changes by `± 1` along each of its edges.
-/

section

open SimpleGraph LinearArboricityConjecture
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5

private lemma decomposition_of_ranks {m k : ℕ} (c : Fin m → Fin m → ℕ) (hc : ∀ x y, c x y < k)
    (hr : ∀ i < k, ∃ r : Fin m ⊕ Fin m → ℕ, r.Injective ∧ ∀ x y, c x y = i →
      r (.inl x) + 1 = r (.inr y) ∨ r (.inr y) + 1 = r (.inl x)) :
    HasLinearForestDecomposition (completeBipartiteGraph (Fin m) (Fin m)) k := by
  let D : Fin k → SimpleGraph (Fin m ⊕ Fin m) := fun i =>
    .fromRel fun u v => ∃ x y, c x y = i ∧ u = .inl x ∧ v = .inr y
  refine ⟨D, fun i => ?_, ?_⟩
  · obtain ⟨r, hi, hs⟩ := hr i i.2
    have key : ∀ u v, (D i).Adj u v → r u + 1 = r v ∨ r v + 1 = r u := by
      rintro _ _ ⟨-, ⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩⟩
      exacts [hs x y h, (hs x y h).symm]
    refine ⟨⟨fun v C hC => ?_, fun v => ?_⟩, ?_⟩
    · obtain ⟨x, hx, hm⟩ := Set.exists_max_image {x | x ∈ C.support} r C.support.finite_toSet
        ⟨v, C.start_mem_support⟩
      obtain ⟨y, z, hne, hy, hz, h1, h2⟩ := exists_two_neighbors_on_cycle_r5 C hC hx
      have := hm y hy
      have := hm z hz
      have := key _ _ h1
      have := key _ _ h2
      exact hne (hi (by omega))
    · refine (Set.ncard_le_ncard_of_injOn r (t := {r v + 1, r v - 1}) (fun w hw => ?_)
        hi.injOn).trans ((Set.ncard_insert_le _ _).trans (by simp))
      have := key _ _ hw
      simp
      omega
    · rintro _ _ ⟨-, ⟨x, y, -, rfl, rfl⟩ | ⟨x, y, -, rfl, rfl⟩⟩ <;> simp
  · have e : ∀ x y, ∃! i : Fin k, c x y = i :=
      fun x y => ⟨⟨_, hc x y⟩, rfl, fun i h => Fin.ext h.symm⟩
    rintro (x | x) (y | y) <;> simp [D, e]

private lemma completeBip_decomp (m : ℕ) :
    HasLinearForestDecomposition (completeBipartiteGraph (Fin m) (Fin m)) ((m + 2) / 2) := by
  refine decomposition_of_ranks
    (fun x y => if x.1 + y.1 + 1 = m ∧ y.1 < x.1 then m / 2
      else (if x.1 < y.1 then y.1 - x.1 - 1 else y.1 + m - 1 - x.1) / 2)
    (fun x y => ?_) fun i hi => ⟨Sum.elim
      (fun x => if i < m / 2 then
          if x.1 + i + 1 < m then 2 * (x.1 + i + 1) else 2 * (x.1 + i + 1 - m)
        else if x.1 < m / 2 then 4 * x.1 else 4 * (m - 1 - x.1) + 2)
      (fun y => if i < m / 2 then
          if i < y.1 then 2 * (y.1 - i - 1) + 1 else 2 * (y.1 + m - i - 1) + 1
        else if y.1 < m / 2 then 4 * y.1 + 1 else 4 * (m - 1 - y.1) + 3),
      Function.Injective.sumElim (fun x y h => Fin.ext ?_) (fun x y h => Fin.ext ?_)
        (fun x y => ?_), fun x y h => ?_⟩
  all_goals
    have := x.2
    have := y.2
    try simp only [Sum.elim_inl, Sum.elim_inr] at *
    split_ifs at * <;> omega

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5.H2 := by
  intro n G _ _ hΔ ⟨S, hS⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b :=
    ne_bot_iff_exists_adj.1 fun h => by rw [maxDegree_eq_zero_iff.2 h] at hΔ; omega
  obtain ⟨u, w, hu, hw⟩ : ∃ u w, u ∈ S ∧ w ∉ S := by
    by_cases h : a ∈ S
    · exact ⟨a, b, h, ((hS a b).1 hab).1 h⟩
    · exact ⟨b, a, by_contra fun hb => h (((hS a b).1 hab).2 hb), h⟩
  obtain ⟨e1⟩ : Nonempty ({v // v ∈ S} ↪ Fin G.maxDegree) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact (Finset.card_le_card fun v hv => (G.mem_neighborFinset w v).2
        ((hS w v).2 (by simp [hw, hv]))).trans (G.degree_le_maxDegree w))
  obtain ⟨e2⟩ : Nonempty ({v // v ∉ S} ↪ Fin G.maxDegree) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_of_subtype Sᶜ fun _ => Finset.mem_compl, Fintype.card_fin]
      exact (Finset.card_le_card fun v hv => (G.mem_neighborFinset u v).2
        ((hS u v).2 (by simp_all))).trans (G.degree_le_maxDegree u))
  let e : Fin n ↪ Fin G.maxDegree ⊕ Fin G.maxDegree :=
    (Equiv.sumCompl (· ∈ S)).symm.toEmbedding.trans (e1.sumMap e2)
  have hadj : ∀ p q, G.Adj p q ↔ (completeBipartiteGraph _ _).Adj (e p) (e q) := by
    intro p q
    rw [hS]
    by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [e, hp, hq]
  obtain ⟨D, hD, hpart⟩ := completeBip_decomp G.maxDegree
  exact Nat.sInf_le ⟨fun i => (D i).comap e, fun i => ⟨⟨(hD i).1.1.of_comap e, fun v =>
    (Set.ncard_le_ncard_of_injOn e (fun _ h => h) e.injective.injOn).trans ((hD i).1.2 (e v))⟩,
    fun p q h => (hadj p q).2 ((hD i).2 h)⟩, fun p q => (hadj p q).trans (hpart _ _)⟩

end
