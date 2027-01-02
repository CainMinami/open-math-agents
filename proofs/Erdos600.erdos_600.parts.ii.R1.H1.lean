import OMAReductions.R_Erdos600_erdos_600_parts_ii_R1

-- Credit: @Oceanswave
/-! Disjoint-triangle lower bound `m < eFunction n r`, monotonicity
`eFunction n r ≤ eFunction n (r + 1)`, and ratio-limit bridge (`Erdos600.erdos_600.parts.ii.R1.H1`). -/

section
open Filter SimpleGraph Finset Erdos600
open scoped Topology Classical

private lemma card_tri {α} [Fintype α] (G : SimpleGraph α) (u v : α) (huv : G.Adj u v) :
    #(G.trianglesContaining s(u, v)) = #{w | G.Adj u w ∧ G.Adj v w} := by
  symm
  refine card_bij (fun w _ => {u, v, w}) (fun w hw => ?_) (fun a ha b _ h => ?_) (fun t ht => ?_)
  all_goals simp only [trianglesContaining, mem_filter, mem_cliqueFinset_iff, mem_univ, true_and,
    Sym2.toFinset_mk_eq] at *
  · exact ⟨is3Clique_triple_iff.2 ⟨huv, hw⟩, by simp [insert_subset_iff]⟩
  · have : a ∈ ({u, v, b} : Finset _) := h ▸ by simp
    simpa [ha.1.ne', ha.2.ne'] using this
  · obtain ⟨w, -, rfl⟩ := exists_eq_insert_iff.2 ⟨ht.2, by rw [card_pair huv.ne, ht.1.card_eq]⟩
    have h := is3Clique_triple_iff.1 ht.1
    exact ⟨w, ⟨h.1.symm, h.2.1.symm⟩, by rw [pair_comm v, insert_comm]⟩

private lemma prop_iff (n e r : ℕ) : Erdos600Prop n e r ↔ ∀ G : SimpleGraph (Fin n), e ≤ #G.edgeFinset →
    (∀ u v, G.Adj u v → 0 < #{w | G.Adj u w ∧ G.Adj v w}) →
    ∃ u v, G.Adj u v ∧ r ≤ #{w | G.Adj u w ∧ G.Adj v w} := by
  refine forall_congr' fun G => imp_congr_right fun _ => imp_congr ?_ ?_
  · simp +contextual [Sym2.forall, ← card_pos, card_tri]
  · rw [Sym2.exists]
    exact exists₂_congr fun u v => by simp +contextual [and_congr_right_iff, card_tri]

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_ii_R1.H1 := by
  intro h2 r hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm0 : 0 < m := Nat.cast_pos.1 ((div_pos two_pos hε).trans hm)
  obtain ⟨N, hN⟩ := h2 r m hr hm0
  refine ⟨max N (3 * m + 3), fun n hn => ?_⟩
  rw [ge_iff_le, max_le_iff] at hn
  have mem (r) := (prop_iff n (eFunction n r) r).1 (Nat.sInf_mem (s := {e | Erdos600Prop n e r})
    ⟨Fintype.card (Sym2 (Fin n)) + 1, fun G hG _ => absurd (card_le_univ G.edgeFinset) (by omega)⟩)
  have hlb : m < eFunction n r := by
    by_contra hle
    obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin n), ∀ x y : Fin n,
        G.Adj x y ↔ x.1 ≠ y.1 ∧ x.1 / 3 = y.1 / 3 ∧ x.1 < 3 * m + 3 :=
      ⟨⟨fun x y => x.1 ≠ y.1 ∧ x.1 / 3 = y.1 / 3 ∧ x.1 < 3 * m + 3, ⟨fun _ _ _ => by omega⟩,
        ⟨fun _ _ => by omega⟩⟩, fun _ _ => Iff.rfl⟩
    have : m + 1 ≤ #G.edgeFinset := by
      rw [← Fintype.card_fin (m + 1), edgeFinset_card]
      refine Fintype.card_le_of_injective (fun i => ⟨s(⟨3 * i.1, by omega⟩, ⟨3 * i.1 + 1, by omega⟩),
        by simp only [mem_edgeSet, hG]; omega⟩) fun i j h => Fin.ext ?_
      simp [Fin.ext_iff] at h
      omega
    obtain ⟨u, v, huv, h⟩ := mem r G (by omega) fun u v huv => by
      rw [hG] at huv
      exact card_pos.2 ⟨⟨3 * (u.1 / 3) + (3 - u.1 % 3 - v.1 % 3), by omega⟩, by simp [hG]; omega⟩
    have : #{w | G.Adj u w ∧ G.Adj v w} ≤ 1 := card_le_one.2 fun a ha b hb => by
      simp [hG] at ha hb huv
      omega
    omega
  have hmono : eFunction n r ≤ eFunction n (r + 1) :=
    Nat.sInf_le <| (prop_iff n _ _).2 fun G hG ht => by
      obtain ⟨u, v, huv, h⟩ := mem (r + 1) G hG ht
      exact ⟨u, v, huv, by omega⟩
  have h1 := Nat.lt_mul_div_succ (eFunction n r) hm0
  have hE : eFunction n (r + 1) ≤ eFunction n r + (eFunction n r / m + 1) :=
    Nat.sInf_le <| (prop_iff n _ _).2 fun H hH =>
      hN n hn.1 _ (mem r) H (by linarith [Nat.mul_le_mul_left m hH])
  have hE' : m * eFunction n (r + 1) ≤ (m + 2) * eFunction n r := by
    linarith [Nat.mul_le_mul_left m hE, Nat.mul_div_le (eFunction n r) m]
  have ha : (0 : ℝ) < eFunction n r := Nat.cast_pos.2 (by omega)
  rw [div_lt_iff₀ hε] at hm
  rw [Real.dist_eq, div_sub_one ha.ne',
    abs_of_nonneg (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hmono)) ha.le), div_lt_iff₀ ha]
  have : (m : ℝ) * eFunction n (r + 1) ≤ (m + 2) * eFunction n r := mod_cast hE'
  exact lt_of_mul_lt_mul_left (by linarith [mul_lt_mul_of_pos_right hm ha]) m.cast_nonneg

end
