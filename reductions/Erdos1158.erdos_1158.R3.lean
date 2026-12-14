import FormalConjectures.ErdosProblems.«1158»

/-!
# Reduction for Erdős Problem 1158

We split the uniformity parameter `t ≥ 2` cleanly at the bipartite graph boundary:
* `H1`: the graph case `t = 2` (Kővári–Sós–Turán / Zarankiewicz extremal number for `K_{r, r}`),
* `H2`: the higher-uniformity hypergraph regime `t ≥ 3`.
We also unconditionally record positivity of the subtracted exponent term `r ^ (1 - t)`.
-/

namespace OMA.R_Erdos1158_erdos_1158_R3

open Filter

private lemma rpow_pos_of_ge_two {r t : ℕ} (hr : 2 ≤ r) :
    0 < (r : ℝ) ^ (1 - (t : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  exact Real.rpow_pos_of_pos hr_pos _

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ ((2 : ℝ) - (r : ℝ) ^ (1 - (2 : ℝ)) - ε) ≤
      (Hypergraph.partiteExtremalNumber n 2 r : ℝ)

def H2 : Prop :=
  ∀ t r : ℕ, 3 ≤ t → 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤
      (Hypergraph.partiteExtremalNumber n t r : ℝ)

theorem main : H1 → H2 → type_of% @Erdos1158.erdos_1158 := by
  intro h1 h2 t r ht hr ε hε
  have _ := rpow_pos_of_ge_two (t := t) hr
  by_cases ht2 : t = 2
  · subst ht2
    simpa using h1 r hr ε hε
  · exact h2 t r (by omega) hr ε hε

end OMA.R_Erdos1158_erdos_1158_R3
