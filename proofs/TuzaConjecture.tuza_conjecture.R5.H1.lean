import OMAReductions.R_TuzaConjecture_tuza_conjecture_R5

/-
Proof of `TuzaConjecture.tuza_conjecture.R5.H1`:
Tuza's conjecture for graphs `G` on `Fin n` with `5 ≤ n ≤ 6`, minimum degree at
least `4`, and `2 ≤ ν(G)`.

Proof outline:
1. The edges of `G` with both endpoints on the same side of a threshold `k` form a
   triangle cover (pigeonhole on the three vertices of a triangle). This gives
   `τ(G) ≤ 4` for `n = 5`, `k = 2` and `τ(G) ≤ 6` for `n = 6`, `k = 3`.
2. For `n = 6` with `δ(G) ≥ 4`, every vertex has at most one non-neighbor, so the
   six vertices split into three pairs such that all edges between different pairs
   are present. Hence the octahedron `K_{2,2,2}` embeds into `G` and `3 ≤ ν(G)`.
-/

section

open SimpleGraph Finset TuzaConjecture
open OMA.R_TuzaConjecture_tuza_conjecture_R5

private lemma cover_card {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    triangleCoverNumber G ≤ (univ.filter fun e : Sym2 (Fin n) =>
      ¬ e.IsDiag ∧ ((∀ x ∈ e, x.1 < k) ∨ ∀ x ∈ e, k ≤ x.1)).card := by
  rw [← Set.ncard_coe_finset]
  refine (triangleCoverNumber_le_of_cover G (C := G.edgeSet ∩ _)
    ⟨Set.inter_subset_left, fun t ht => ?_⟩).trans (Set.ncard_le_ncard Set.inter_subset_right)
  obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := t) (t := univ)
    (f := fun x : Fin n => decide (x.1 < k)) (by simp [ht.card_eq]) (fun _ _ => mem_univ _)
  exact ⟨s(x, y), ⟨ht.1 hx hy hxy, by simp [hxy] at h ⊢; omega⟩, by simp [hx, hy]⟩

private lemma packing_three (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 6, 4 ≤ G.degree v) :
    3 ≤ trianglePackingNumber G := by
  classical
  have huniq : ∀ u v w, Gᶜ.Adj u v → Gᶜ.Adj u w → v = w := fun u v w hv hw => by
    have h : Gᶜ.degree u ≤ 1 := by
      rw [degree_compl, Fintype.card_fin]
      have := hdeg u
      omega
    exact card_le_one.mp h v (by simpa) w (by simpa)
  have key : ∀ S : Finset (Fin 6), 1 < #S →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ x ∈ S \ {a, b}, G.Adj a x ∧ G.Adj b x := by
    intro S hS
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, Gᶜ.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := h
      refine ⟨a, ha, b, hb, hab.ne, fun x hx => ?_⟩
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
      exact ⟨by_contra fun n => hx.2.2 (huniq a x b ⟨Ne.symm hx.2.1, n⟩ hab),
        by_contra fun n => hx.2.1 (huniq b x a ⟨Ne.symm hx.2.2, n⟩ hab.symm)⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hS
      push Not at h
      refine ⟨a, ha, b, hb, hab, fun x hx => ?_⟩
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
      exact ⟨not_not.mp fun n => h a ha x hx.1 ⟨Ne.symm hx.2.1, n⟩,
        not_not.mp fun n => h b hb x hx.1 ⟨Ne.symm hx.2.2, n⟩⟩
  obtain ⟨a, -, b, -, hab, H⟩ := key univ (by decide)
  obtain ⟨c, hc, d, hd, hcd, K⟩ := key (univ \ {a, b}) (by
    rw [card_sdiff_of_subset (subset_univ _), card_pair hab]; decide)
  obtain ⟨e, he, f, hf, hef, -⟩ := key ((univ \ {a, b}) \ {c, d}) (by
    rw [card_sdiff_of_subset (insert_subset hc (singleton_subset_iff.mpr hd)),
      card_sdiff_of_subset (subset_univ _), card_pair hab, card_pair hcd]; decide)
  obtain ⟨ac, bc⟩ := H c hc
  obtain ⟨ad, bd⟩ := H d hd
  obtain ⟨ae, be⟩ := H e (mem_sdiff.mp he).1
  obtain ⟨af, bf⟩ := H f (mem_sdiff.mp hf).1
  obtain ⟨ce, de⟩ := K e he
  obtain ⟨cf, df⟩ := K f hf
  have hg : ∀ i j : Fin 6, i.1 / 2 ≠ j.1 / 2 → G.Adj (![a,b,c,d,e,f] i) (![a,b,c,d,e,f] j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | assumption
      | (apply Adj.symm; assumption)
  have hi : Function.Injective ![a,b,c,d,e,f] := List.nodup_ofFn.mp (by
    simp [hab, hcd, hef, ac.ne, ad.ne, ae.ne, af.ne, bc.ne, bd.ne, be.ne, bf.ne,
      ce.ne, de.ne, cf.ne, df.ne])
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  let T : Finset (Finset (Fin 6)) := {{0,2,4}, {0,3,5}, {1,2,5}}
  have hT : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → #(s ∩ t) ≤ 1 := by decide
  refine le_trans ?_ ((trianglePackingNumber_mono (G := (⊤ : SimpleGraph ℕ).comap
    fun i : Fin 6 => i.1 / 2) (G' := G.comap σ) fun i j => hg i j).trans
    (trianglePackingNumber_le_of_iso (Iso.comap σ G)))
  refine le_of_eq_of_le ?_ (le_trianglePackingNumber_of_packing _ (T := T)
    ⟨show ∀ s ∈ T, _ by decide, fun s hs t ht n => by
      rw [← coe_inter, Set.ncard_coe_finset]; exact hT s hs t ht n⟩)
  rw [Set.ncard_coe_finset]; rfl

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R5.H1 := by
  intro n G _ hn5 hn6 hdeg hν2
  obtain rfl | rfl : n = 5 ∨ n = 6 := by omega
  · have h : triangleCoverNumber G ≤ 4 := (cover_card G 2).trans (by decide)
    omega
  · have h : triangleCoverNumber G ≤ 6 := (cover_card G 3).trans (by decide)
    have := packing_three G hdeg
    omega

end
