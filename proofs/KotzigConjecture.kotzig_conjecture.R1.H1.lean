import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R1

/-!
# Proof of `KotzigConjecture.kotzig_conjecture.R1.H1`

Rosa's (1967) theorem for paths, the maximum-degree-at-most-2 case of Kotzig's conjecture.

1. A longest path of such a tree visits every vertex, since otherwise a boundary edge would either
   extend it or give an interior vertex degree 3.
2. Label the path by the graceful zigzag `k ↦ if k % 2 = 0 then k / 2 else n - k / 2`. Its cyclic
   shifts give pairwise distinct edges of `K_{2n+1}`, and there are exactly as many of them as
   edges of `K_{2n+1}`.
-/

open SimpleGraph in
theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R1.H1 := by
  intro V _ T hT hdeg n hn
  have := Fintype.ofFinite V
  have := hT.connected.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  have hcov : ∀ w, w ∈ p.support := by
    by_contra! ⟨w, hw⟩
    obtain ⟨q⟩ := hT.connected.preconnected u w
    obtain ⟨⟨⟨x, y⟩, hxy⟩, -, hx, hy⟩ :=
      q.exists_boundary_dart {z | z ∈ p.support} p.start_mem_support hw
    obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.1 hx
    rcases eq_or_ne m 0 with rfl | h0
    · rw [p.getVert_zero] at hxy
      have := hmax _ _ _ (hp.cons (h := hxy.symm) hy)
      simp at this
    rcases hm.lt_or_eq with h1 | rfl
    · have := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset (p.getVert m))
        (by rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 h1]; exact hdeg _)
      exact hy (p.mem_verts_toSubgraph.1
        (p.toSubgraph.edge_vert (Subgraph.Adj.symm (this.ge hxy))))
    · rw [p.getVert_length] at hxy
      have := hmax _ _ _ (hp.concat hy hxy)
      simp at this
  have hlen : p.length = n := by
    have h1 := (isTree_iff_connected_and_card.1 hT).2
    rw [Nat.card_coe_set_eq, hn, Nat.card_eq_fintype_card] at h1
    classical
    have h2 := List.toFinset_card_of_nodup hp.support_nodup
    rw [Finset.eq_univ_of_forall fun w => List.mem_toFinset.2 (hcov w), Finset.card_univ,
      p.length_support] at h2
    omega
  let e : Fin (n + 1) ≃ V := Equiv.ofBijective (fun k => p.getVert k)
    ⟨fun a b h => Fin.ext (hp.getVert_injOn (hlen ▸ a.is_le) (hlen ▸ b.is_le) h), fun w => by
      obtain ⟨m, hm, h⟩ := Walk.mem_support_iff_exists_getVert.1 (hcov w)
      exact ⟨⟨m, by omega⟩, hm⟩⟩
  let z (k : ℕ) : ℕ := if k % 2 = 0 then k / 2 else n - k / 2
  have bd : ∀ a ≤ n, z a ≤ n := fun a _ => by simp only [z]; split_ifs <;> omega
  have key (a b : ℤ) (h : (a : ZMod (2 * n + 1)) = b) (h1 : a - b ≤ 2 * n)
      (h2 : b - a ≤ 2 * n) : a = b := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  let f (i : ZMod (2 * n + 1)) : V ↪ ZMod (2 * n + 1) :=
    ⟨fun w => z (e.symm w) + i, fun a b h => by
      have := bd (e.symm a) (e.symm a).is_le
      have := bd (e.symm b) (e.symm b).is_le
      have := key (z (e.symm a)) (z (e.symm b)) (by exact_mod_cast add_right_cancel h)
        (by omega) (by omega)
      exact e.symm.injective (Fin.ext (by simp only [z] at this; split_ifs at this <;> omega))⟩
  let F (i : ZMod (2 * n + 1)) (k : Fin n) : Sym2 (ZMod (2 * n + 1)) := s(z k + i, z (k + 1) + i)
  have hF (i j k k') (h : F i k = F j k') : i = j ∧ k = k' := by
    have := bd k (by omega)
    have := bd (k + 1) k.isLt
    have := bd k' (by omega)
    have := bd (k' + 1) k'.isLt
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := key (z (k + 1) - z k) (z (k' + 1) - z k')
        (by push_cast; linear_combination h2 - h1) (by omega) (by omega)
      obtain rfl : k = k' := Fin.ext (by simp only [z] at this; split_ifs at this <;> omega)
      exact ⟨add_left_cancel h1, rfl⟩
    · have := key (z (k + 1) - z k) (z k' - z (k' + 1))
        (by push_cast; linear_combination h2 - h1) (by omega) (by omega)
      simp only [z] at this
      split_ifs at this <;> omega
  have hE (i) : (T.map (f i)).edgeSet = Set.range (F i) := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro _ ⟨k, rfl⟩
      have h (a) : f i (e a) = z a + i :=
        show (z (e.symm (e a)) : ZMod (2 * n + 1)) + i = _ by rw [e.symm_apply_apply]
      have := (map_adj_apply (f := f i)).2
        (show T.Adj (e k.castSucc) (e k.succ) from p.adj_getVert_succ (by simp [hlen]))
      rwa [h, h] at this
    · rw [edgeSet_map, Set.ncard_image_of_injective _ (f i).sym2Map.injective, hn,
        Set.ncard_range_of_injective fun a b h => (hF i i a b h).2, Nat.card_fin]
  refine ⟨f, fun (i : ZMod (2 * n + 1)) w => (congrArg (· + i) (add_zero _)).symm,
    fun (i j : ZMod (2 * n + 1)) hij => Set.disjoint_left.2 fun s hi hj => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := (hE i).le hi
    obtain ⟨k', h⟩ := (hE j).le hj
    exact hij (hF _ _ _ _ h).1.symm
  · ext x y
    rw [iSup_adj, top_adj]
    refine ⟨fun ⟨i, h⟩ => h.ne, fun h => ?_⟩
    let G (q : ZMod (2 * n + 1) × Fin n) : {s : Sym2 (ZMod (2 * n + 1)) // ¬s.IsDiag} :=
      ⟨F q.1 q.2, (T.map (f q.1)).not_isDiag_of_mem_edgeSet (hE q.1 ▸ ⟨q.2, rfl⟩)⟩
    have : G.Bijective := (Fintype.bijective_iff_injective_and_card G).2
      ⟨fun a b h => Prod.ext_iff.2 (hF _ _ _ _ (congrArg Subtype.val h)), by
        rw [Sym2.card_subtype_not_diag, Fintype.card_prod, ZMod.card, Fintype.card_fin,
          Nat.choose_two_right, Nat.add_sub_cancel, mul_left_comm,
          Nat.mul_div_cancel_left _ two_pos]⟩
    obtain ⟨⟨i, k⟩, hq⟩ := this.2 ⟨s(x, y), h⟩
    exact ⟨i, (hE i).ge ⟨k, congrArg Subtype.val hq⟩⟩
