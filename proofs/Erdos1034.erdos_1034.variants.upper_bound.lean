import FormalConjectures.ErdosProblems.«1034»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Construction: Jie Ma and Quanyu Tang, On Erdős problem #1034 (2025).

/-!
Shorter proof of the upper bound of Ma and Tang, with the construction and the sizes of the accepted proof:
an independent set joined to seven disjoint cliques.

The graph is defined directly on `Fin n` from one function `k` that names the part of a vertex, so nothing has to
be carried along an isomorphism, and only the sizes of the fibres of `k` are used.
-/

open Filter Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.upper_bound := by
  classical
  refine fun ε hε => (eventually_ge_atTop 72000).mono fun n hn => ?_
  obtain ⟨b, h1, h2⟩ : ∃ b, 72 * b ≤ n ∧ n < 72 * b + 72 := ⟨n / 72, by omega, by omega⟩
  let e : Fin n ≃ Fin (n - 49 * b) ⊕ Fin 7 × Fin (7 * b) := Fintype.equivOfCardEq (by simp; omega)
  let k i := Sum.elim (fun _ => none) (fun p => some p.1) (e i)
  have C : #{i | k i = none} = n - 49 * b := by
    rw [card_filter, ← e.symm.sum_comp]
    simp [k, -sum_boole]
  have B t : #{i | k i = some t} = 7 * b := by
    rw [card_filter, ← e.symm.sum_comp]
    simp [k, Fintype.sum_prod_type_right, -sum_boole]
  let G : SimpleGraph (Fin n) := {
    Adj i j := i ≠ j ∧ (k i = k j ↔ k i ≠ none ∧ k j ≠ none)
    symm := ⟨fun i j h => ⟨h.1.symm, by rw [eq_comm, and_comm]; exact h.2⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }
  have A i j : G.Adj i j ↔ i ≠ j ∧ (k i = k j ↔ k i ≠ none ∧ k j ≠ none) := .rfl
  have c := card_filter_add_card_filter_not (s := univ) fun i => k i = none
  rw [C, card_univ, Fintype.card_fin] at c
  refine ⟨G, ?_, fun T hT Y hY => ?_⟩
  · have d u : G.degree u = if k u = none then 49 * b else n - 42 * b - 1 := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      split_ifs with h
      · rw [show univ.filter (G.Adj u) = univ.filter (¬k · = none) by ext; simp [A]; grind]
        omega
      · obtain ⟨t, h⟩ := Option.ne_none_iff_exists'.1 h
        rw [show univ.filter (G.Adj u) = (univ.filter (k · = none) ∪ univ.filter (k · = some t)).erase u by ext; simp [A]; grind, card_erase_of_mem (by simp [h]), card_union_of_disjoint (disjoint_filter.2 (by simp +contextual)), C, B]
        omega
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [d, sum_ite, sum_const, C, smul_eq_mul] at h
    rw [show #{i | ¬k i = none} = 49 * b by omega] at h
    have h := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub (by omega : 49 * b ≤ n), Nat.cast_sub (by omega : 42 * b ≤ n), Nat.cast_sub (by omega : 1 ≤ n - 42 * b)] at h
    rw [Set.ncard_eq_toFinset_card']
    change _ < (#G.edgeFinset : ℝ)
    have h1 : (72 : ℝ) * b ≤ n := by exact_mod_cast h1
    have h2 : (n : ℝ) < 72 * b + 72 := by exact_mod_cast h2
    have h3 : (72000 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ 124 * b - n), mul_nonneg b.cast_nonneg (by linarith : (0 : ℝ) ≤ b - 999)]
  · obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.1 (by rw [hT.2]; decide)
    have D {x y} (hx : x ∈ T) (hy : y ∈ T) (n : x ≠ y) := (hT.1 hx hy n).2
    obtain ⟨p, hp, t, h⟩ : ∃ p ∈ T, ∃ t, k p = some t := by
      have := D hu hv uv
      simp only [← Option.ne_none_iff_exists']
      grind
    have := card_le_card (show Y ⊆ univ.filter (k · = none) ∪ univ.filter (k · = some t) from fun y hy => by
      obtain ⟨u, hu, v, hv, uv, a, b⟩ := hY y hy
      have := D hu hv uv
      have := @D u p hu hp
      have := @D v p hv hp
      simp only [A] at a b
      simp only [mem_union, mem_filter, mem_univ, true_and]
      grind)
    have := this.trans (card_union_le ..)
    rw [C, B] at this
    have h4 : (#Y : ℝ) + 42 * b ≤ n := by exact_mod_cast (by omega : #Y + 42 * b ≤ n)
    have h5 : √(5 / 2 : ℝ) ≤ 1.582 := by rw [Real.sqrt_le_iff]; norm_num
    have h6 : (n : ℝ) < 72 * b + 72 := by exact_mod_cast h2
    have h7 : (72000 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
