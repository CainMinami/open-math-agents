import OMAStatements.S_molecular_graph_global_rigidity_conjecture

-- Reduction molecular-graph-global-rigidity-conjecture.R3 of When do bond lengths and bond angles determine a molecule's shape? The molecular global rigidity conjecture
-- Credit: @TheBeems
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_molecular_graph_global_rigidity_conjecture_R3

open OMA.S_molecular_graph_global_rigidity_conjecture
open scoped Classical

variable {n : ℕ}

private lemma square_mono {G H : SimpleGraph (Fin n)} (hle : G ≤ H) : square G ≤ square H := by
  have lift {i j : Fin n} : (G.Adj i j ∨ ∃ k, G.Adj i k ∧ G.Adj k j) →
      (H.Adj i j ∨ ∃ k, H.Adj i k ∧ H.Adj k j) := by
    rintro (h | ⟨k, h₁, h₂⟩)
    · exact Or.inl (hle h)
    · exact Or.inr ⟨k, hle h₁, hle h₂⟩
  intro i j h
  refine ⟨h.1, ?_⟩
  rcases h.2 with hf | hr
  · exact Or.inl (lift hf)
  · exact Or.inr (lift hr)

private lemma rigidity_mono {G H : SimpleGraph (Fin n)} (hle : G ≤ H)
    (hG : IsGloballyRigid G) : IsGloballyRigid H := by
  intro p q hp hlen
  exact hG p q hp fun i j h => hlen i j (hle h)

private lemma degree_mono {G H : SimpleGraph (Fin n)} (hle : G ≤ H) (v : Fin n) :
    G.degree v ≤ H.degree v := by
  change (G.neighborFinset v).card ≤ (H.neighborFinset v).card
  apply Finset.card_le_card
  intro w hw
  exact (H.mem_neighborFinset v w).mpr (hle ((G.mem_neighborFinset v w).mp hw))

private lemma edge_repr (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ G.edgeFinset ↔ G.Adj e.out.1 e.out.2 := by
  have he : s(e.out.1,e.out.2) = e := e.out_eq
  calc
    e ∈ G.edgeFinset ↔ s(e.out.1,e.out.2) ∈ G.edgeFinset := by rw [he]
    _ ↔ _ := SimpleGraph.mem_edgeFinset.trans G.mem_edgeSet

/-- Completing every part to a clique adds only edges internal to the parts. -/
private lemma clique_completion (G : SimpleGraph (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∃ H : SimpleGraph (Fin n), G ≤ H ∧
      (∀ X ∈ P.parts, ∀ u ∈ X, ∀ v ∈ X, u ≠ v → H.Adj u v) ∧
      crossingEdges H P = crossingEdges G P := by
  let R := fun u v => ∃ X ∈ P.parts, u ∈ X ∧ v ∈ X
  let H := G ⊔ SimpleGraph.fromRel R
  have hGH : G ≤ H := le_sup_left
  refine ⟨H, hGH, ?_, ?_⟩
  · intro X hX u hu v hv huv
    change G.Adj u v ∨ (SimpleGraph.fromRel R).Adj u v
    exact Or.inr ⟨huv, Or.inl ⟨X, hX, hu, hv⟩⟩
  · unfold crossingEdges
    apply le_antisymm <;> apply Finset.card_le_card
    · intro e he
      obtain ⟨hmem, hcross⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨(edge_repr G e).mpr ?_, hcross⟩
      have h := (edge_repr H e).mp hmem
      change G.Adj e.out.1 e.out.2 ∨ (SimpleGraph.fromRel R).Adj e.out.1 e.out.2 at h
      rcases h with hG | hR
      · exact hG
      · exfalso
        have hin : R e.out.1 e.out.2 := by
          rcases hR.2 with hR | ⟨X, hX, h₂, h₁⟩
          · exact hR
          · exact ⟨X, hX, h₁, h₂⟩
        obtain ⟨X, hX, h₁, h₂⟩ := hin
        refine hcross ⟨X, hX, fun v hv => ?_⟩
        have heq : s(e.out.1,e.out.2) = e := e.out_eq
        rw [← heq] at hv
        have hv' : v = e.out.1 ∨ v = e.out.2 := by simpa using hv
        rcases hv' with rfl | rfl
        · exact h₁
        · exact h₂
    · intro e he
      obtain ⟨hmem, hcross⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(edge_repr H e).mpr (hGH ((edge_repr G e).mp hmem)), hcross⟩

/-- Choose a minimal qualifying graph in the inclusion order on bonds. -/
private lemma minimal_bonds (G : SimpleGraph (Fin n)) (hδ : ∀ v, 2 ≤ G.degree v)
    (hc : IsFourConnected (square G)) (ht : IsHighlyTreeConnected G) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ v, 2 ≤ H.degree v) ∧
      IsFourConnected (square H) ∧ IsHighlyTreeConnected H ∧
      ∀ F : SimpleGraph (Fin n), (∀ v, 2 ≤ F.degree v) → IsFourConnected (square F) →
        IsHighlyTreeConnected F → F ≤ H → H ≤ F := by
  let A := (Finset.univ : Finset (SimpleGraph (Fin n))).filter fun F =>
    F ≤ G ∧ (∀ v, 2 ≤ F.degree v) ∧ IsFourConnected (square F) ∧ IsHighlyTreeConnected F
  have hg : G ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hδ, hc, ht⟩
  obtain ⟨H, hH, hmin⟩ := Finset.exists_minimalFor (fun F : SimpleGraph (Fin n) => F) A ⟨G, hg⟩
  obtain ⟨hHG, hd, hconn, htree⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H, hHG, hd, hconn, htree, fun F hfδ hfc hft hf => ?_⟩
  exact hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.trans hHG, hfδ, hfc, hft⟩) hf

/-- Four-connectivity is necessary for global rigidity in dimension three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → IsGloballyRigid G → IsFourConnected G

/-- It suffices to test the necessary partition inequality when every part
induces a clique in the bond graph. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
    IsGloballyRigid (square G) →
    ∀ P : Finpartition (Finset.univ : Finset (Fin n)), 2 ≤ P.parts.card →
      (∀ X ∈ P.parts, ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v) →
      6 * P.parts.card ≤ 5 * crossingEdges G P + 5

/-- For sufficiency, it is enough to consider inclusion-minimal bond graphs
having the degree, four-connectivity, and tree-connectivity properties. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
    IsFourConnected (square G) → IsHighlyTreeConnected G →
    (∀ F : SimpleGraph (Fin n), (∀ v, 2 ≤ F.degree v) → IsFourConnected (square F) →
      IsHighlyTreeConnected F → F ≤ G → G ≤ F) → IsGloballyRigid (square G)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_molecular_graph_global_rigidity_conjecture.main := by
  intro h₁ h₂ h₃ n G hn hd
  constructor
  · intro hr
    refine ⟨h₁ n (square G) hn hr, fun P hP => ?_⟩
    obtain ⟨H, hGH, hclique, hcross⟩ := clique_completion G P
    have hHd (v : Fin n) : 2 ≤ H.degree v := (hd v).trans (degree_mono hGH v)
    have hHr := rigidity_mono (square_mono hGH) hr
    simpa only [hcross] using h₂ n H hn hHd hHr P hP hclique
  · rintro ⟨hc, ht⟩
    obtain ⟨H, hHG, hHd, hHc, hHt, hmin⟩ := minimal_bonds G hd hc ht
    exact rigidity_mono (square_mono hHG) (h₃ n H hn hHd hHc hHt hmin)

end OMA.R_molecular_graph_global_rigidity_conjecture_R3
