import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1

-- Credit: @qwe75983 with OpenAI Codex
-- H2 of @para1lel's reduction in #331639, with credit to @aptimass.

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1.H2 := by
  intro V _ G hm
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp
    (G.edgeFinset_nonempty.mp (Finset.card_pos.mp hm))
  let : Nonempty V := ⟨a⟩
  by_contra! bad
  let d (x : V) : ℝ := G.degree x
  let S (x : V) : ℝ := ∑ y ∈ G.neighborFinset x, d y
  let T : ℝ := ∑ x, d x ^ 2
  let N : ℝ := Fintype.card V
  have worst (x y : V) (h : G.Adj x y) : N * (S x + S y) < 2 * T := by
    dsimp [N, S, T, d]
    exact_mod_cast bad x y h
  have dn (x : V) : 0 ≤ d x := Nat.cast_nonneg _
  have sn (x : V) : 0 ≤ S x := sum_nonneg (fun y _ => dn y)
  have nn : 0 ≤ N := Nat.cast_nonneg _
  have tp : 0 < 2 * T :=
    lt_of_le_of_lt (mul_nonneg nn (add_nonneg (sn a) (sn b))) (worst a b hab)
  have swap (f : V → V → ℝ) :
      (∑ x, ∑ y ∈ G.neighborFinset x, f x y) =
        ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
    simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      rw [G.adj_comm x y]
  have st : (∑ x, S x) = T := by
    refine (swap (fun _ y => d y)).trans ?_
    unfold T
    apply Finset.sum_congr rfl
    intro x _
    rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, pow_two]
  -- Average the score of the other endpoint over the edges out of x.
  let W (x : V) := ∑ y ∈ G.neighborFinset x, S y / d x
  have wt : T ≤ ∑ x, W x := by
    unfold W T
    rw [swap (fun x y => S y / d x)]
    refine Finset.sum_le_sum (fun x _ => ?_)
    -- After reversing the edges, Cauchy applies separately in each neighborhood.
    have c := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (G.neighborFinset x)
      (r := fun _ => (1 : ℝ)) (f := d) (g := fun y => (d y)⁻¹)
      (fun y _ => dn y) (fun y _ => inv_nonneg.mpr (dn y)) (by
        intro y hy
        have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
        have hpos : 0 < G.degree y := (G.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩
        have h0 : d y ≠ 0 := (show 0 < d y by unfold d; exact_mod_cast hpos).ne'
        rw [one_pow, mul_inv_cancel₀ h0])
    rw [sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree] at c
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    exact c
  have all (x : V) : N * (S x + W x) < 2 * T := by
    by_cases h : (G.neighborFinset x).Nonempty
    · have hx : 0 < d x := by
        unfold d
        exact_mod_cast (show 0 < G.degree x from Finset.card_pos.mpr h)
      have hq := Finset.sum_lt_sum_of_nonempty h
        (fun y hy => worst x y ((G.mem_neighborFinset x y).mp hy))
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at hq
      change N * (d x * S x + (∑ y ∈ G.neighborFinset x, S y)) < d x * (2 * T) at hq
      unfold W
      rw [← Finset.sum_div, show S x + (∑ y ∈ G.neighborFinset x, S y) / d x =
        (d x * S x + ∑ y ∈ G.neighborFinset x, S y) / d x by field_simp,
        ← mul_div_assoc]
      exact (div_lt_iff₀ hx).mpr (by rwa [mul_comm (2 * T)])
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simpa [S, W, he] using tp
  have total := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty) (fun x _ => all x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, st, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at total
  change N * (T + ∑ x, W x) < N * (2 * T) at total
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (by linarith : 2 * T ≤ T + ∑ x, W x) nn)) total
