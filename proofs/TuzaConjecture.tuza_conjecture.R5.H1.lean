import OMAReductions.R_TuzaConjecture_tuza_conjecture_R5

/-
Proof of `TuzaConjecture.tuza_conjecture.R5.H1`:
Tuza's conjecture for graphs `G` on `Fin n` with `5 ≤ n ≤ 6`, minimum degree at
least `4`, and `2 ≤ ν(G)`.

Proof outline:
1. Bipartition triangle-cover bound: partitioning `Fin n` at threshold `k` gives a
   triangle cover consisting of all edges of `G` with both endpoints `< k` or both
   `≥ k`.
   - For `n = 5`, `k = 2`: at most `1 + 3 = 4` edges cover all triangles, so
     `τ(G) ≤ 4 = 2 * 2 ≤ 2 * ν(G)`.
   - For `n = 6`, `k = 3`: at most `3 + 3 = 6` edges cover all triangles, so
     `τ(G) ≤ 6`.
2. For `n = 6` with `δ(G) ≥ 4`, every vertex has at most one non-neighbor, so `Gᶜ`
   is a matching. Pairing the 6 vertices into 3 pairs `{a₀, b₀}, {a₁, b₁}, {a₂, b₂}`
   closed under non-adjacency embeds the octahedron `K_{2,2,2}` into `G`, giving
   4 pairwise edge-disjoint triangles `{a₀, a₁, a₂}`, `{a₀, b₁, b₂}`, `{b₀, a₁, b₂}`,
   `{b₀, b₁, a₂}`. Thus `4 ≤ ν(G)` and `τ(G) ≤ 6 ≤ 8 ≤ 2 * ν(G)`.
-/

open SimpleGraph Finset TuzaConjecture
open OMA.R_TuzaConjecture_tuza_conjecture_R5

private lemma bipartition_cover {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    IsTriangleCover G
      {e ∈ G.edgeSet | (∀ x ∈ e, x.1 < k) ∨ (∀ x ∈ e, k ≤ x.1)} := by
  classical
  refine ⟨fun _ h => h.1, fun t ht => ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, hab', hac', hbc', rfl⟩ := isNClique_three_iff.mp ht
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;> by_cases hc : c.1 < k
  · refine ⟨s(a, b), ⟨hab', Or.inl fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · refine ⟨s(a, b), ⟨hab', Or.inl fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · refine ⟨s(a, c), ⟨hac', Or.inl fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · refine ⟨s(b, c), ⟨hbc', Or.inr fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · refine ⟨s(b, c), ⟨hbc', Or.inl fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · refine ⟨s(a, c), ⟨hac', Or.inr fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · refine ⟨s(a, b), ⟨hab', Or.inr fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · refine ⟨s(a, b), ⟨hab', Or.inr fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp

private lemma cover_card_fin5 (G : SimpleGraph (Fin 5)) :
    triangleCoverNumber G ≤ 4 := by
  classical
  let C : Set (Sym2 (Fin 5)) :=
    {e ∈ G.edgeSet | (∀ x ∈ e, x.1 < 2) ∨ (∀ x ∈ e, 2 ≤ x.1)}
  let F : Finset (Sym2 (Fin 5)) :=
    {s(0, 1), s(2, 3), s(2, 4), s(3, 4)}
  have hsub : C ⊆ (F : Set (Sym2 (Fin 5))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj he.1
      rcases he.2 with hlt | hge
      · have hu : u.1 < 2 := hlt u (Sym2.mem_mk_left u v)
        have hv : v.1 < 2 := hlt v (Sym2.mem_mk_right u v)
        fin_cases u <;> fin_cases v <;> simp_all [F]
      · have hu : 2 ≤ u.1 := hge u (Sym2.mem_mk_left u v)
        have hv : 2 ≤ v.1 := hge v (Sym2.mem_mk_right u v)
        fin_cases u <;> fin_cases v <;> simp_all [F, Sym2.eq_swap]
  have hle : C.ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub
  have hF : F.card ≤ 4 := by
    calc F.card ≤ ({s(2, 3), s(2, 4), s(3, 4)} : Finset (Sym2 (Fin 5))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({s(2, 4), s(3, 4)} : Finset (Sym2 (Fin 5))).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({s(3, 4)} : Finset (Sym2 (Fin 5))).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  exact (triangleCoverNumber_le_of_cover G (bipartition_cover G 2)).trans (hle.trans hF)

private lemma cover_card_fin6 (G : SimpleGraph (Fin 6)) :
    triangleCoverNumber G ≤ 6 := by
  classical
  let C : Set (Sym2 (Fin 6)) :=
    {e ∈ G.edgeSet | (∀ x ∈ e, x.1 < 3) ∨ (∀ x ∈ e, 3 ≤ x.1)}
  let F : Finset (Sym2 (Fin 6)) :=
    {s(0, 1), s(0, 2), s(1, 2), s(3, 4), s(3, 5), s(4, 5)}
  have hsub : C ⊆ (F : Set (Sym2 (Fin 6))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj he.1
      rcases he.2 with hlt | hge
      · have hu : u.1 < 3 := hlt u (Sym2.mem_mk_left u v)
        have hv : v.1 < 3 := hlt v (Sym2.mem_mk_right u v)
        fin_cases u <;> fin_cases v <;> simp_all [F, Sym2.eq_swap]
      · have hu : 3 ≤ u.1 := hge u (Sym2.mem_mk_left u v)
        have hv : 3 ≤ v.1 := hge v (Sym2.mem_mk_right u v)
        fin_cases u <;> fin_cases v <;> simp_all [F, Sym2.eq_swap]
  have hle : C.ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub
  have hF : F.card ≤ 6 := by
    calc F.card ≤ ({s(0, 2), s(1, 2), s(3, 4), s(3, 5), s(4, 5)} : Finset (Sym2 (Fin 6))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({s(1, 2), s(3, 4), s(3, 5), s(4, 5)} : Finset (Sym2 (Fin 6))).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({s(3, 4), s(3, 5), s(4, 5)} : Finset (Sym2 (Fin 6))).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({s(3, 5), s(4, 5)} : Finset (Sym2 (Fin 6))).card + 1 + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({s(4, 5)} : Finset (Sym2 (Fin 6))).card + 1 + 1 + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 6 := by simp
  exact (triangleCoverNumber_le_of_cover G (bipartition_cover G 3)).trans (hle.trans hF)

private lemma packing_ge_four_fin6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 6, 4 ≤ G.degree v) :
    4 ≤ trianglePackingNumber G := by
  classical
  have huniq_non : ∀ u v w : Fin 6, u ≠ v → u ≠ w → ¬ G.Adj u v → ¬ G.Adj u w → v = w := by
    intro u v w huv huw hnv hnw
    by_contra hvw
    have hsub : G.neighborFinset u ⊆ Finset.univ \ {u, v, w} := by
      intro x hx
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hmem => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact G.loopless.irrefl x hux
      · exact hnv hux
      · exact hnw hux
    have hle := Finset.card_le_card hsub
    have h3 : ({u, v, w} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3] at hle
    have := hdeg u
    change (G.neighborFinset u).card ≥ 4 at this
    omega
  let mate : Fin 6 → Fin 6 := fun x =>
    if h : ∃ y : Fin 6, x ≠ y ∧ ¬ G.Adj x y then Classical.choose h else x
  have hmate_eq : ∀ x y : Fin 6, x ≠ y → ¬ G.Adj x y → y = mate x := by
    intro x y hxy hnot
    have hex : ∃ z : Fin 6, x ≠ z ∧ ¬ G.Adj x z := ⟨y, hxy, hnot⟩
    rw [show mate x = Classical.choose hex from dif_pos hex]
    have hspec := Classical.choose_spec hex
    exact huniq_non x y (Classical.choose hex) hxy hspec.1 hnot hspec.2
  have hmate_inv : ∀ x : Fin 6, mate (mate x) = x := by
    intro x
    by_cases hex : ∃ y : Fin 6, x ≠ y ∧ ¬ G.Adj x y
    · have hmx : mate x = Classical.choose hex := dif_pos hex
      have hspec := Classical.choose_spec hex
      rw [hmx]
      exact (hmate_eq (Classical.choose hex) x hspec.1.symm (fun h => hspec.2 h.symm)).symm
    · rw [show mate x = x from dif_neg hex]
      exact dif_neg hex
  -- Any subset `S` of size ≥ 2 closed under the involution `mate` contains a closed pair `{a, b}`
  have exists_pair_closed : ∀ S : Finset (Fin 6), 2 ≤ S.card → (∀ x ∈ S, mate x ∈ S) →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ mate a ∈ ({a, b} : Finset (Fin 6)) ∧
        mate b ∈ ({a, b} : Finset (Fin 6)) := by
    intro S hS hcl
    by_cases hmv : ∃ a ∈ S, mate a ≠ a
    · obtain ⟨a, haS, hma⟩ := hmv
      refine ⟨a, haS, mate a, hcl a haS, hma.symm, ?_, ?_⟩
      · simp
      · rw [hmate_inv]; simp
    · push Not at hmv
      obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      refine ⟨a, haS, b, hbS, hab, ?_, ?_⟩
      · rw [hmv a haS]; simp
      · rw [hmv b hbS]; simp
  have hsdiff_closed : ∀ (S : Finset (Fin 6)) (a b : Fin 6),
      (∀ x ∈ S, mate x ∈ S) →
      mate a ∈ ({a, b} : Finset (Fin 6)) → mate b ∈ ({a, b} : Finset (Fin 6)) →
      ∀ x ∈ S \ {a, b}, mate x ∈ S \ {a, b} := by
    intro S a b hcl ha hb x hx
    have ⟨hxS, hxnot⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hcl x hxS, fun hmem => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    apply hxnot
    rcases hmem with h1 | h2
    · rw [← hmate_inv x, h1]; exact ha
    · rw [← hmate_inv x, h2]; exact hb
  obtain ⟨a₀, _, b₀, _, hab₀, hma₀, hmb₀⟩ :=
    exists_pair_closed Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
  let S₁ : Finset (Fin 6) := Finset.univ \ {a₀, b₀}
  have hS₁_card : S₁.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab₀]
  have hS₁_cl : ∀ x ∈ S₁, mate x ∈ S₁ :=
    hsdiff_closed Finset.univ a₀ b₀ (fun _ _ => Finset.mem_univ _) hma₀ hmb₀
  obtain ⟨a₁, ha₁S₁, b₁, hb₁S₁, hab₁, hma₁, hmb₁⟩ :=
    exists_pair_closed S₁ (by omega) hS₁_cl
  let S₂ : Finset (Fin 6) := S₁ \ {a₁, b₁}
  have hsub₁ : ({a₁, b₁} : Finset (Fin 6)) ⊆ S₁ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS₂_card : S₂.card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub₁, hS₁_card, Finset.card_pair hab₁]
  have hS₂_cl : ∀ x ∈ S₂, mate x ∈ S₂ := hsdiff_closed S₁ a₁ b₁ hS₁_cl hma₁ hmb₁
  obtain ⟨a₂, b₂, hab₂, hS₂_eq⟩ := Finset.card_eq_two.mp hS₂_card
  have ha₂S₂ : a₂ ∈ S₂ := hS₂_eq.symm ▸ by simp
  have hb₂S₂ : b₂ ∈ S₂ := hS₂_eq.symm ▸ by simp
  have hma₂ : mate a₂ ∈ ({a₂, b₂} : Finset (Fin 6)) := hS₂_eq ▸ hS₂_cl a₂ ha₂S₂
  have hmb₂ : mate b₂ ∈ ({a₂, b₂} : Finset (Fin 6)) := hS₂_eq ▸ hS₂_cl b₂ hb₂S₂
  -- Pairwise distinctness across the 3 pairs
  have ha₁_not0 : a₁ ∉ ({a₀, b₀} : Finset (Fin 6)) := (Finset.mem_sdiff.mp ha₁S₁).2
  have hb₁_not0 : b₁ ∉ ({a₀, b₀} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hb₁S₁).2
  have ha₂_not1 : a₂ ∉ ({a₁, b₁} : Finset (Fin 6)) := (Finset.mem_sdiff.mp ha₂S₂).2
  have hb₂_not1 : b₂ ∉ ({a₁, b₁} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hb₂S₂).2
  have ha₂_not0 : a₂ ∉ ({a₀, b₀} : Finset (Fin 6)) :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha₂S₂).1).2
  have hb₂_not0 : b₂ ∉ ({a₀, b₀} : Finset (Fin 6)) :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb₂S₂).1).2
  have hadj_cross : ∀ x y : Fin 6, x ≠ y → mate x ≠ y → G.Adj x y := by
    intro x y hxy hmxy
    by_contra hnot
    exact hmxy (hmate_eq x y hxy hnot).symm
  have hne_01 : ∀ x ∈ ({a₀, b₀} : Finset (Fin 6)), ∀ y ∈ ({a₁, b₁} : Finset (Fin 6)),
      x ≠ y ∧ G.Adj x y := by
    intro x hx y hy
    have hxy : x ≠ y := by
      rintro rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ha₁_not0 hx
      · exact hb₁_not0 hx
    refine ⟨hxy, hadj_cross x y hxy ?_⟩
    intro hmxy
    have hmx0 : mate x ∈ ({a₀, b₀} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [hmxy] at hmx0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ha₁_not0 hmx0
    · exact hb₁_not0 hmx0
  have hne_02 : ∀ x ∈ ({a₀, b₀} : Finset (Fin 6)), ∀ y ∈ ({a₂, b₂} : Finset (Fin 6)),
      x ≠ y ∧ G.Adj x y := by
    intro x hx y hy
    have hxy : x ≠ y := by
      rintro rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ha₂_not0 hx
      · exact hb₂_not0 hx
    refine ⟨hxy, hadj_cross x y hxy ?_⟩
    intro hmxy
    have hmx0 : mate x ∈ ({a₀, b₀} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [hmxy] at hmx0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ha₂_not0 hmx0
    · exact hb₂_not0 hmx0
  have hne_12 : ∀ x ∈ ({a₁, b₁} : Finset (Fin 6)), ∀ y ∈ ({a₂, b₂} : Finset (Fin 6)),
      x ≠ y ∧ G.Adj x y := by
    intro x hx y hy
    have hxy : x ≠ y := by
      rintro rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ha₂_not1 hx
      · exact hb₂_not1 hx
    refine ⟨hxy, hadj_cross x y hxy ?_⟩
    intro hmxy
    have hmx1 : mate x ∈ ({a₁, b₁} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [hmxy] at hmx1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ha₂_not1 hmx1
    · exact hb₂_not1 hmx1
  let t₁ : Finset (Fin 6) := {a₀, a₁, a₂}
  let t₂ : Finset (Fin 6) := {a₀, b₁, b₂}
  let t₃ : Finset (Fin 6) := {b₀, a₁, b₂}
  let t₄ : Finset (Fin 6) := {b₀, b₁, a₂}
  have htri_mk : ∀ x y z : Fin 6,
      x ∈ ({a₀, b₀} : Finset (Fin 6)) → y ∈ ({a₁, b₁} : Finset (Fin 6)) →
      z ∈ ({a₂, b₂} : Finset (Fin 6)) → G.IsNClique 3 {x, y, z} := by
    intro x y z hx hy hz
    have hxy := hne_01 x hx y hy
    have hxz := hne_02 x hx z hz
    have hyz := hne_12 y hy z hz
    exact isNClique_three_iff.mpr ⟨x, y, z, hxy.1, hxz.1, hyz.1, hxy.2, hxz.2, hyz.2, rfl⟩
  have hdisj_pair : ∀ (x₁ x₂ : Fin 6) (y₁ y₂ : Fin 6) (z₁ z₂ : Fin 6),
      x₁ ∈ ({a₀, b₀} : Finset (Fin 6)) → x₂ ∈ ({a₀, b₀} : Finset (Fin 6)) →
      y₁ ∈ ({a₁, b₁} : Finset (Fin 6)) → y₂ ∈ ({a₁, b₁} : Finset (Fin 6)) →
      z₁ ∈ ({a₂, b₂} : Finset (Fin 6)) → z₂ ∈ ({a₂, b₂} : Finset (Fin 6)) →
      (x₁ ≠ x₂ ∧ y₁ ≠ y₂) ∨ (x₁ ≠ x₂ ∧ z₁ ≠ z₂) ∨ (y₁ ≠ y₂ ∧ z₁ ≠ z₂) →
      (({x₁, y₁, z₁} : Finset (Fin 6)) ∩ {x₂, y₂, z₂}).card ≤ 1 := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ hdiff
    have hno : ∀ u ∈ ({x₁, y₁, z₁} : Finset (Fin 6)) ∩ {x₂, y₂, z₂},
        (u = x₁ ∧ x₁ = x₂) ∨ (u = y₁ ∧ y₁ = y₂) ∨ (u = z₁ ∧ z₁ = z₂) := by
      intro u hu
      have ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with h | h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact ((hne_01 u hx₁ y₂ hy₂).1 h).elim
      · exact ((hne_02 u hx₁ z₂ hz₂).1 h).elim
      · exact ((hne_01 x₂ hx₂ u hy₁).1 h.symm).elim
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact ((hne_12 u hy₁ z₂ hz₂).1 h).elim
      · exact ((hne_02 x₂ hx₂ u hz₁).1 h.symm).elim
      · exact ((hne_12 y₂ hy₂ u hz₁).1 h.symm).elim
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    rcases hdiff with ⟨hxne, hyne⟩ | ⟨hxne, hzne⟩ | ⟨hyne, hzne⟩
    · have hsub : ({x₁, y₁, z₁} : Finset (Fin 6)) ∩ {x₂, y₂, z₂} ⊆ {z₁} := fun u hu => by
        rcases hno u hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
        · exact (hxne h).elim
        · exact (hyne h).elim
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : ({x₁, y₁, z₁} : Finset (Fin 6)) ∩ {x₂, y₂, z₂} ⊆ {y₁} := fun u hu => by
        rcases hno u hu with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
        · exact (hxne h).elim
        · simp
        · exact (hzne h).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : ({x₁, y₁, z₁} : Finset (Fin 6)) ∩ {x₂, y₂, z₂} ⊆ {x₁} := fun u hu => by
        rcases hno u hu with ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · simp
        · exact (hyne h).elim
        · exact (hzne h).elim
      exact (Finset.card_le_card hsub).trans (by simp)
  let P : Finset (Finset (Fin 6)) := {t₁, t₂, t₃, t₄}
  have hP_pack : IsTrianglePacking G (P : Set (Finset (Fin 6))) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact htri_mk a₀ a₁ a₂ (by simp) (by simp) (by simp)
      · exact htri_mk a₀ b₁ b₂ (by simp) (by simp) (by simp)
      · exact htri_mk b₀ a₁ b₂ (by simp) (by simp) (by simp)
      · exact htri_mk b₀ b₁ a₂ (by simp) (by simp) (by simp)
    · intro s₁ hs₁ s₂ hs₂ hne
      have hEq : ((s₁ : Set (Fin 6)) ∩ (s₂ : Set (Fin 6))) =
          ((s₁ ∩ s₂ : Finset (Fin 6)) : Set (Fin 6)) := by simp
      rw [hEq, Set.ncard_coe_finset]
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
      rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj_pair a₀ a₀ a₁ b₁ a₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inr ⟨hab₁, hab₂⟩))
      · exact hdisj_pair a₀ b₀ a₁ a₁ a₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨hab₀, hab₂⟩))
      · exact hdisj_pair a₀ b₀ a₁ b₁ a₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl ⟨hab₀, hab₁⟩)
      · exact hdisj_pair a₀ a₀ b₁ a₁ b₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inr ⟨hab₁.symm, hab₂.symm⟩))
      · exact (hne rfl).elim
      · exact hdisj_pair a₀ b₀ b₁ a₁ b₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl ⟨hab₀, hab₁.symm⟩)
      · exact hdisj_pair a₀ b₀ b₁ b₁ b₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨hab₀, hab₂.symm⟩))
      · exact hdisj_pair b₀ a₀ a₁ a₁ b₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨hab₀.symm, hab₂.symm⟩))
      · exact hdisj_pair b₀ a₀ a₁ b₁ b₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl ⟨hab₀.symm, hab₁⟩)
      · exact (hne rfl).elim
      · exact hdisj_pair b₀ b₀ a₁ b₁ b₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inr ⟨hab₁, hab₂.symm⟩))
      · exact hdisj_pair b₀ a₀ b₁ a₁ a₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl ⟨hab₀.symm, hab₁.symm⟩)
      · exact hdisj_pair b₀ a₀ b₁ b₁ a₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨hab₀.symm, hab₂⟩))
      · exact hdisj_pair b₀ b₀ b₁ a₁ a₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inr ⟨hab₁.symm, hab₂⟩))
      · exact (hne rfl).elim
  have hP_card : P.card = 4 := by
    have hne12 : t₁ ≠ t₂ := fun h => by
      have : (t₁ ∩ t₂).card ≤ 1 := by
        have := hP_pack.2 t₁ (by simp [P]) t₂ (by simp [P])
        exact hdisj_pair a₀ a₀ a₁ b₁ a₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inr ⟨hab₁, hab₂⟩))
      rw [h, Finset.inter_self, (htri_mk a₀ b₁ b₂ (by simp) (by simp) (by simp)).card_eq] at this
      omega
    have hne13 : t₁ ≠ t₃ := fun h => by
      have : (t₁ ∩ t₃).card ≤ 1 :=
        hdisj_pair a₀ b₀ a₁ a₁ a₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨hab₀, hab₂⟩))
      rw [h, Finset.inter_self, (htri_mk b₀ a₁ b₂ (by simp) (by simp) (by simp)).card_eq] at this
      omega
    have hne14 : t₁ ≠ t₄ := fun h => by
      have : (t₁ ∩ t₄).card ≤ 1 :=
        hdisj_pair a₀ b₀ a₁ b₁ a₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl ⟨hab₀, hab₁⟩)
      rw [h, Finset.inter_self, (htri_mk b₀ b₁ a₂ (by simp) (by simp) (by simp)).card_eq] at this
      omega
    have hne23 : t₂ ≠ t₃ := fun h => by
      have : (t₂ ∩ t₃).card ≤ 1 :=
        hdisj_pair a₀ b₀ b₁ a₁ b₂ b₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl ⟨hab₀, hab₁.symm⟩)
      rw [h, Finset.inter_self, (htri_mk b₀ a₁ b₂ (by simp) (by simp) (by simp)).card_eq] at this
      omega
    have hne24 : t₂ ≠ t₄ := fun h => by
      have : (t₂ ∩ t₄).card ≤ 1 :=
        hdisj_pair a₀ b₀ b₁ b₁ b₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨hab₀, hab₂.symm⟩))
      rw [h, Finset.inter_self, (htri_mk b₀ b₁ a₂ (by simp) (by simp) (by simp)).card_eq] at this
      omega
    have hne34 : t₃ ≠ t₄ := fun h => by
      have : (t₃ ∩ t₄).card ≤ 1 :=
        hdisj_pair b₀ b₀ a₁ b₁ b₂ a₂ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inr ⟨hab₁, hab₂.symm⟩))
      rw [h, Finset.inter_self, (htri_mk b₀ b₁ a₂ (by simp) (by simp) (by simp)).card_eq] at this
      omega
    dsimp only [P]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
      Finset.card_insert_of_notMem (by simp [hne23, hne24]),
      Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]
  have hle := le_trianglePackingNumber_of_packing G hP_pack
  rw [Set.ncard_coe_finset, hP_card] at hle
  exact hle

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R5.H1 := by
  intro n G _ hn5 hn6 hdeg hν2
  have hn : n = 5 ∨ n = 6 := by omega
  rcases hn with rfl | rfl
  · have h4 := cover_card_fin5 G
    omega
  · have h6 := cover_card_fin6 G
    have h4 := packing_ge_four_fin6 G hdeg
    omega
