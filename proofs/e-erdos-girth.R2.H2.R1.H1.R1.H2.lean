-- Credit: @charlesbreeze with Gemini Neon (student proof author), checked with OpenAI GPT-6.
-- Parent: @qixingyiguan #424637. Prior reduction: @granaria #423604.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424637
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/134efb3a21389b8d4416fb4ff0890a906347af29/reductions/e-erdos-girth.R2.H2.R1.H1.R1.lean
/-
Proof of `e-erdos-girth.R2.H2.R1.H1.R1.H2` (padding a finite graph by isolated vertices)
for the Erdős girth conjecture formalization.

Credits:
- @qixingyiguan (#424637)
- @granaria (#423604)
-/

import OMAReductions.R_e_erdos_girth_R2_H2_R1_H1_R1

/-- Every walk in `G.map f` starting at `f x'` lifts to a walk in `G` with the same
length, mapped support, and mapped edges. -/
private lemma lift_walk_map {v n : ℕ} {G : SimpleGraph (Fin v)} (f : Fin v ↪ Fin n)
    {x y : Fin n} (p : (G.map f).Walk x y) :
    ∀ (x' : Fin v), f x' = x →
      ∃ (y' : Fin v) (_ : f y' = y) (q : G.Walk x' y'),
        q.length = p.length ∧
        q.support.map f = p.support ∧
        q.edges.map (Sym2.map f) = p.edges := by
  induction p with
  | nil =>
    intro x' hx'
    exact ⟨x', hx', .nil, rfl, by simp [hx'], rfl⟩
  | @cons x z y h_adj p_rest ih =>
    intro x' hx'
    rcases (SimpleGraph.map_adj f G _ _).mp h_adj with ⟨u', z', hG, hu', hz'⟩
    have hu_eq : u' = x' := f.injective (hu'.trans hx'.symm)
    subst hu_eq
    rcases ih z' hz' with ⟨y', hy', q_rest, hlen, hsupp, hedges⟩
    refine ⟨y', hy', .cons hG q_rest, ?_, ?_, ?_⟩
    · simp [hlen]
    · simp [hx', hsupp]
    · simp [hx', hz', hedges]

theorem OMA.solution : OMA.R_e_erdos_girth_R2_H2_R1_H1_R1.H2 := by
  intro k v n hvn G
  let f : Fin v ↪ Fin n := Fin.castLEEmb hvn
  let H : SimpleGraph (Fin n) := G.map f
  refine ⟨H, ?_, ?_⟩
  · -- Part 1: G.edgeSet.ncard = H.edgeSet.ncard
    have h_edgeSet : H.edgeSet = Sym2.map f '' G.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [H, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj, Set.mem_image,
          Sym2.map_pair_eq]
        constructor
        · rintro ⟨a, b, hab, rfl, rfl⟩
          exact ⟨s(a, b), hab, rfl⟩
        · rintro ⟨e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeSet, Sym2.map_pair_eq, Sym2.eq_iff] at he' hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨a, b, he', rfl, rfl⟩
            · exact ⟨b, a, he'.symm, rfl, rfl⟩
    rw [h_edgeSet, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]
  · -- Part 2: Even-cycle edge-set count in H is at most that in G
    let φ : Finset (Sym2 (Fin v)) → Finset (Sym2 (Fin n)) := Finset.image (Sym2.map f)
    have h_inj : Function.Injective φ :=
      Finset.image_injective (Sym2.map.injective f.injective)
    have h_sub :
        {F : Finset (Sym2 (Fin n)) |
          ∃ (a : Fin n) (w : H.Walk a a),
            w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F} ⊆
        φ '' {F : Finset (Sym2 (Fin v)) |
          ∃ (a : Fin v) (w : G.Walk a a),
            w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F} := by
      rintro F ⟨a, w, hw_cyc, hw_even, hw_len, hF⟩
      -- A cycle is non-nil, so its base vertex has an incident edge in H = G.map f
      have ha_mem : ∃ a' : Fin v, f a' = a := by
        cases w with
        | nil => exact False.elim (hw_cyc.ne_nil rfl)
        | cons h_adj _ =>
          rcases (SimpleGraph.map_adj f G _ _).mp h_adj with ⟨a', _, _, ha', _⟩
          exact ⟨a', ha'⟩
      rcases ha_mem with ⟨a', ha'⟩
      rcases lift_walk_map f w a' ha' with ⟨y', hy', q, hq_len, hq_supp, hq_edges⟩
      have hy_eq : y' = a' := f.injective (hy'.trans ha'.symm)
      subst hy_eq
      have hq_cyc : q.IsCycle :=
        { edges_nodup := List.Nodup.of_map (Sym2.map f) (hq_edges.symm ▸ hw_cyc.edges_nodup)
          ne_nil := by
            intro hnil
            rw [hnil] at hq_len
            cases w with
            | nil => exact hw_cyc.ne_nil rfl
            | cons _ _ => simp at hq_len
          support_nodup := by
            apply List.Nodup.of_map f
            rw [List.map_tail, hq_supp]
            exact hw_cyc.support_nodup }
      refine ⟨q.edges.toFinset, ⟨_, q, hq_cyc, ?_, ?_, rfl⟩, ?_⟩
      · rwa [hq_len]
      · rwa [hq_len]
      · ext e
        simp [φ, ← hF, ← hq_edges]
    calc
      {F : Finset (Sym2 (Fin n)) |
        ∃ (a : Fin n) (w : H.Walk a a),
          w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard
        ≤ (φ '' {F : Finset (Sym2 (Fin v)) |
            ∃ (a : Fin v) (w : G.Walk a a),
              w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}).ncard :=
          Set.ncard_le_ncard h_sub ((Set.toFinite _).image φ)
      _ = {F : Finset (Sym2 (Fin v)) |
            ∃ (a : Fin v) (w : G.Walk a a),
              w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard :=
          Set.ncard_image_of_injective _ h_inj
