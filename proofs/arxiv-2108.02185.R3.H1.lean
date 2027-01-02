import OMAReductions.R_arxiv_2108_02185_R3

/-!
Proof of `OMA.R_arxiv_2108_02185_R3.H1`.
`equalityProbability n p` is a sub-sum of the graph weights `p^e (1-p)^(C(n,2)-e)` over all
simple graphs on `n` vertices, which are nonnegative for `0 ≤ p ≤ 1`. Summing the weights over
all graphs is summing over all subsets of the `C(n,2)` off-diagonal pairs (via `edgeFinset`), and
the product expansion `∏_{x ∈ P} (p + (1 - p))` gives total weight `1`. Hence
`equalityProbability n p ≤ 1 < 1 + ε` for every `n ≥ 1`.
-/

open OMA.S_arxiv_2108_02185

namespace Aux

lemma graphWeight_nonneg {n : ℕ} (G : Graph n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ graphWeight p G := by
  unfold graphWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma sum_graphWeight (n : ℕ) (p : ℝ) :
    (∑ G : Graph n, graphWeight p G) = (p + (1 - p)) ^ (n.choose 2) := by
  classical
  let P : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hPcard : P.card = n.choose 2 := by
    dsimp only [P]
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hdiag : ∀ e ∈ P, e ∉ Sym2.diagSet := by
    intro e he
    dsimp only [P] at he
    rw [SimpleGraph.edgeFinset_top] at he
    simpa using he
  have hmemP : ∀ G : Graph n, G.edgeFinset ∈ P.powerset := by
    intro G
    rw [Finset.mem_powerset]
    dsimp only [P]
    rw [SimpleGraph.edgeFinset_subset_edgeFinset]
    exact le_top
  calc (∑ G : Graph n, graphWeight p G)
      = ∑ G : Graph n, p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card) := by
        refine Finset.sum_congr rfl (fun G _ => ?_)
        simp [graphWeight, edgeCount]
    _ = ∑ S ∈ P.powerset, p ^ S.card * (1 - p) ^ (n.choose 2 - S.card) := by
        refine Finset.sum_bij'
          (fun G _ => G.edgeFinset)
          (fun S _ => SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin n))))
          (fun G _ => hmemP G) (fun S _ => Finset.mem_univ _)
          (fun G _ => ?_) (fun S hS => ?_) (fun G _ => ?_)
        · -- left inverse: fromEdgeSet of the edge finset is the graph
          ext v w
          rw [SimpleGraph.fromEdgeSet_adj]
          constructor
          · rintro ⟨h, _⟩
            simpa using h
          · intro h
            exact ⟨by simp [SimpleGraph.mem_edgeSet, h], G.ne_of_adj h⟩
        · -- right inverse: the edge finset of fromEdgeSet S is S
          have hSP : S ⊆ P := Finset.mem_powerset.mp hS
          ext e
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
            Finset.mem_coe]
          constructor
          · intro h; exact h.1
          · intro h; exact ⟨h, hdiag e (hSP h)⟩
        · rfl
    _ = ∑ S ∈ P.powerset, (∏ _x ∈ S, p) * ∏ _x ∈ P \ S, (1 - p) := by
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hSP : S ⊆ P := Finset.mem_powerset.mp hS
        rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hSP, hPcard]
    _ = ∏ x ∈ P, (p + (1 - p)) := (Finset.prod_add (fun _ => p) (fun _ => 1 - p) P).symm
    _ = (p + (1 - p)) ^ P.card := Finset.prod_const (p + (1 - p))
    _ = (p + (1 - p)) ^ (n.choose 2) := by rw [hPcard]

end Aux

theorem OMA.solution : OMA.R_arxiv_2108_02185_R3.H1 := by
  intro c hc ε hε
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  set p : ℝ := min 1 (c / (n : ℝ)) with hpdef
  have h0 : 0 ≤ p := le_min zero_le_one (div_nonneg hc.le (Nat.cast_nonneg n))
  have h1 : p ≤ 1 := min_le_left _ _
  have hle : equalityProbability n p ≤ 1 := by
    unfold equalityProbability
    calc (∑ G : Graph n, if mlt G = gcr G then graphWeight p G else 0)
        ≤ ∑ G : Graph n, graphWeight p G := by
          refine Finset.sum_le_sum (fun G _ => ?_)
          split_ifs with h
          · exact le_rfl
          · exact Aux.graphWeight_nonneg G h0 h1
      _ = (p + (1 - p)) ^ (n.choose 2) := Aux.sum_graphWeight n p
      _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]
  linarith
