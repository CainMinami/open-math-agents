import OMAStatements.S_mo_70899

namespace OMA.S_mo_70899_Proof

open SimpleGraph OMA.S_mo_70899

lemma cyc_embed_substitute {n : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {v : V}
    (hG : cycleGraph (n + 6) ↪g G → False) (hH : cycleGraph (n + 6) ↪g H → False)
    (φ : cycleGraph (n + 6) ↪g substitute G v H) : False := by
  let M : Set (Fin (n + 6)) := {u | ∃ w, φ u = .inr w}
  have hsub : ∀ x ∉ M, ∀ a ∈ M, (cycleGraph (n + 6)).Adj x a → ∀ b ∈ M, b = x - 1 ∨ b = x + 1 := by
    rintro x hx a ⟨_, ha⟩ hax b ⟨_, hb⟩
    rcases h : φ x with c | w
    · refine cycleGraph_neighborSet.subset (φ.map_adj_iff.1 ?_)
      rw [← φ.map_adj_iff, h, ha] at hax
      rwa [h, hb]
    · cases hx ⟨w, h⟩
  by_cases h1 : M.Subsingleton
  · refine hG ⟨⟨fun u => (φ u).elim Subtype.val fun _ => v, fun a b hab => ?_⟩, @fun a b => ?_⟩
    · rcases ha : φ a with c | w <;> rcases hb : φ b with d | z <;> simp [ha, hb] at hab
      · exact φ.injective (by rw [ha, hb, Subtype.ext hab])
      · cases c.2 hab
      · cases d.2 hab.symm
      · exact h1 ⟨w, ha⟩ ⟨z, hb⟩
    · show G.Adj (Sum.elim _ _ (φ a)) (Sum.elim _ _ (φ b)) ↔ _
      rw [← φ.map_adj_iff]
      rcases ha : φ a with c | w <;> rcases hb : φ b with d | z
      iterate 3 rfl
      cases h1 ⟨w, ha⟩ ⟨z, hb⟩
      simp [← ha, ← hb]
  by_cases hu : ∀ u, u ∈ M
  · choose w hw using hu
    exact hH ⟨⟨w, fun a b h => φ.injective (by rw [hw, hw, h])⟩, by
      intro a b; rw [← φ.map_adj_iff, hw, hw]; rfl⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.not_subsingleton_iff.1 h1
  obtain ⟨y, hy⟩ := not_forall.1 hu
  obtain ⟨⟨⟨a, x⟩, hax⟩, -, ha, hx⟩ :=
    (cycleGraph_preconnected p y).some.exists_boundary_dart M hp hy
  have h := hsub x hx a ha hax.symm
  have both : x - 1 ∈ M ∧ x + 1 ∈ M := by
    rcases h p hp with rfl | rfl <;> rcases h q hq with rfl | rfl <;> simp_all
  have hz : x + 1 + 1 ∉ M := fun hz => by
    rcases h _ hz with h | h <;> simp [eq_sub_iff_add_eq, add_assoc] at h <;> cases h
  rcases hsub _ hz _ both.2 (by simp [cycleGraph_adj]) _ both.1 with h | h <;>
    simp [sub_eq_iff_eq_add, add_assoc] at h <;> cases h

theorem proof :
    ∃ C : Set ℕ → GraphClass,
      (∀ S, IsClosedComplementClass (C S)) ∧
      ∀ S T : Set ℕ, ClassIncluded (C S) (C T) ↔ S ⊆ T := by
  refine ⟨fun S _ G => ∀ n ∉ S,
      (cycleGraph (n + 6) ↪g G → False) ∧ (cycleGraph (n + 6) ↪g Gᶜ → False),
    fun S => ⟨fun ψ hH n hn => ⟨(hH n hn).1 ∘ ψ.comp, (hH n hn).2 ∘ (Embedding.complEquiv ψ).comp⟩,
      fun G H v hG hH n hn => ⟨cyc_embed_substitute (hG n hn).1 (hH n hn).1, fun φ => ?_⟩,
      fun _ _ G hG n hn => by simpa using (hG n hn).symm⟩,
    fun S T => ⟨fun hinc m hm => by_contra fun hmT => ?_,
      fun hsub V _ G hG n hn => hG n (mt (@hsub _) hn)⟩⟩
  · rw [show (substitute G v H)ᶜ = substitute Gᶜ v Hᶜ by
      ext (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) <;> simp [substitute, *, Ne.symm]] at φ
    exact cyc_embed_substitute (hG n hn).2 (hH n hn).2 φ
  refine (hinc _ (cycleGraph (m + 6)) (fun n hn => ⟨fun φ => ?_, fun φ => ?_⟩) m hmT).1 .refl
  · have hsurj : Function.Surjective φ := fun y => by
      by_contra hy
      obtain ⟨⟨⟨_, b⟩, hab⟩, -, ⟨u, rfl⟩, hb⟩ :=
        (cycleGraph_preconnected (φ 0) y).some.exists_boundary_dart (Set.range φ) ⟨0, rfl⟩ hy
      obtain ⟨v, e⟩ := (φ.mapNeighborSet u).injective.surjective_of_finite (Fintype.equivOfCardEq
        (by simp only [card_neighborSet_eq_degree, cycleGraph_degree_three_le])) ⟨b, hab⟩
      exact hb ⟨v, congrArg Subtype.val e⟩
    obtain rfl : n = m := by simpa using Fintype.card_of_bijective ⟨φ.injective, hsurj⟩
    exact hn hm
  · have := (Embedding.complEquiv φ).toCopy.degree_le 0
    simp [degree_compl, cycleGraph_degree_three_le] at this

end OMA.S_mo_70899_Proof

theorem OMA.solution : type_of% @OMA.S_mo_70899.main := OMA.S_mo_70899_Proof.proof
