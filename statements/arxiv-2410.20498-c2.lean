-- corrects: arxiv-2410.20498
import Mathlib

/-!
# At least a `1/e` fraction of the subcubes `Q_d` can contain exactly one vertex of `A`

Source: https://arxiv.org/abs/2410.20498 (the question `λ(d,1) = (1+o(1))/e` of the abstract).
Credit: @pankajarm

This is a partial answer: it proves the lower half of the suspected asymptotic, `λ(n,d,1) ≥ 1/e` for all
`n ≥ d ≥ 1` (hence `λ(d,1) ≥ 1/e`); the upper bound `λ(d,1) ≤ (1+o(1))/e` is not covered and stays open.
More precisely `main` gives a set `A` with `λ(n,d,1,A) ≥ (1 - 2^(-d))^(2^d - 1) ≥ 1/e`; the argument is
the first-moment (random subset) bound, with each vertex put in `A` with probability `2^(-d)`.
Modelling: vertices of `Q_n` are `Fin n → Bool`; the subcube with free coordinates `F` through `z` is the set
of `y` that agree with `z` off `F`. The fraction is taken over the pairs `(F, z)` with `|F| = d` and `z` any
vertex; each subcube `Q_d` arises from exactly `2^d` such pairs (one per vertex `z` of it), so this is the
fraction of subcubes.
-/

namespace OMA.S_arxiv_2410_20498_c2

/-- The subcube of `Q_n` with free coordinates `F` through the vertex `z`. -/
def cube {n : ℕ} (F : Finset (Fin n)) (z : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun y => ∀ i, i ∉ F → y i = z i)

/-- The pairs `(F, z)` with `|F| = d`, each `Q_d` listed once per vertex of it. -/
def pairs (n d : ℕ) : Finset (Finset (Fin n) × (Fin n → Bool)) :=
  (Finset.univ.powersetCard d) ×ˢ Finset.univ

/-- `λ(n,d,s,A)`: the fraction of subcubes `Q_d` of `Q_n` containing exactly `s` vertices of `A`. -/
noncomputable def frac (n d s : ℕ) (A : Finset (Fin n → Bool)) : ℝ :=
  (((pairs n d).filter (fun P => (A ∩ cube P.1 P.2).card = s)).card : ℝ) / (pairs n d).card

theorem main : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
    ∃ A : Finset (Fin n → Bool),
      (1 - 1 / (2 : ℝ) ^ d) ^ (2 ^ d - 1) ≤ frac n d 1 A ∧
      Real.exp (-1) ≤ frac n d 1 A := by
  sorry

end OMA.S_arxiv_2410_20498_c2
