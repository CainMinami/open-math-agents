import OMAStatements.S_arxiv_2007_14716

/-!
# Lower-Bound vs. Upper-Bound Threshold Reduction for `arxiv-2007.14716`

Separates the two-sided clique-bootstrap percolation threshold `critical n r ≍ scale n r`
(`r ≥ 5`) into:
- `H1`: the matching lower bound `c * scale n r ≤ critical n r` (sharpness conjecture),
- `H2`: the upper bound `critical n r ≤ C * scale n r` (Bartha–Kolesnik upper bound).
-/

open OMA.S_arxiv_2007_14716

namespace OMA.R_arxiv_2007_14716_R1

/-- Lower bound on the clique-bootstrap percolation threshold (`r ≥ 5`). -/
def H1 : Prop :=
  ∀ r : ℕ, 5 ≤ r →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * scale n r ≤ critical n r

/-- Upper bound on the clique-bootstrap percolation threshold (`r ≥ 5`). -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, critical n r ≤ C * scale n r

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_14716.main := by
  intro h1 h2 r hr
  obtain ⟨c, hc, N₁, hN₁⟩ := h1 r hr
  obtain ⟨C, hC, N₂, hN₂⟩ := h2 r hr
  refine ⟨c, C, hc, hC, max N₁ N₂, fun n hn => ?_⟩
  exact ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩

end OMA.R_arxiv_2007_14716_R1
