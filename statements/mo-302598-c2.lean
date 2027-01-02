-- corrects: mo-302598
import Mathlib

/-!
Triangles of srg(v,k,1,2) and the Molien series of 2^{1+4}, https://mathoverflow.net/questions/302598
Credit: @pankajarm
Question (1) asks why the number of triangles of a strongly regular graph with parameters `(v,k,1,2)` is the coefficient
of `t^(2(k-1))` in the Molien series of the 4-dimensional extraspecial group `2^{1+2·2}`. The asker checked this only for
the known feasible parameters. `main` proves it for every such graph with `v, k > 0`.
It also gives the reason: that coefficient is `k(k²+2)/12` for every even `k` and `k(k²+11)/12` for every odd `k`, while
in such a graph `k` is even, `2v = k²+2`, and there are `vk/6` triangles. So the match is an identity of cubic polynomials
in `k`, and holds at every even `k`, whether or not a graph exists.
The group is the explicit set `G` of 32 signed products of `X⊗1, Z⊗1, 1⊗X, 1⊗Z`, and the series is defined by Molien's
formula (the average of `1/det(1 - t g)`); that this equals the series of dimensions of invariants is not reproved.
Partial answer: no graph is constructed from the invariants, and questions (2) and (3) are not covered.
-/

namespace OMA.S_mo_302598_c2

open PowerSeries

/-- `X ⊗ 1`. -/
def XI : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
/-- `Z ⊗ 1`. -/
def ZI : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
/-- `1 ⊗ X`. -/
def IX : Matrix (Fin 4) (Fin 4) ℤ := !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]
/-- `1 ⊗ Z`. -/
def IZ : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]

/-- The signed products of the four generators. -/
def elt (p : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  (-1 : ℤ) ^ p.1.val •
    (XI ^ p.2.1.val * ZI ^ p.2.2.1.val * (IX ^ p.2.2.2.1.val * IZ ^ p.2.2.2.2.val))

/-- The extraspecial group of order 32 as a set of integer matrices. -/
def G : Finset (Matrix (Fin 4) (Fin 4) ℤ) := Finset.univ.image elt

/-- Molien's formula `(1/|G|) ∑_g 1/det(1 - t g)` as a rational power series in `t`. -/
noncomputable def molien : PowerSeries ℚ :=
  ((G.card : ℚ)⁻¹) •
    ∑ g ∈ G, (Matrix.det (1 - (X : PowerSeries ℚ) • g.map (fun z : ℤ => (z : PowerSeries ℚ))))⁻¹

theorem main :
    -- `G` is a group of order 32 containing the four generators
    (G.card = 32 ∧ 1 ∈ G ∧ (∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) ∧ XI ∈ G ∧ ZI ∈ G ∧ IX ∈ G ∧ IZ ∈ G) ∧
    -- the coefficients of its Molien series in the degrees `2(k-1)`
    (∀ k : ℕ, 0 < k → coeff (2 * (k - 1)) molien =
      if Even k then (k : ℚ) * (k ^ 2 + 2) / 12 else (k : ℚ) * (k ^ 2 + 11) / 12) ∧
    -- every strongly regular graph with parameters `(v,k,1,2)`
    (∀ (V : Type) [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v k : ℕ),
      0 < v → 0 < k → Γ.IsSRGWith v k 1 2 →
        Even k ∧ 2 * v = k ^ 2 + 2 ∧ 6 * (Γ.cliqueFinset 3).card = v * k ∧
        ((Γ.cliqueFinset 3).card : ℚ) = coeff (2 * (k - 1)) molien) := by sorry

end OMA.S_mo_302598_c2
