-- corrects: mse-1141526
import Mathlib

/-!
Are all δ-hyperbolic groups CAT(0)?, https://math.stackexchange.com/questions/1141526
Credit: @pankajarm
The question: is every (Gromov) hyperbolic group a CAT(0) group? The problem itself stays open; this is a partial
answer for the simplest class: every finite group and the infinite cyclic group are both hyperbolic and CAT(0)
(a finite group acts on a point; `ℤ`, modelled as `Multiplicative ℤ`, acts on `ℝ` by translations, and its word metric
for the generator 1 satisfies the four-point condition with δ = 0). Infinite hyperbolic groups other than `ℤ`, such as
Sapir's group from the answer of user1729, are not covered. These cases are standard.
The definitions of hyperbolic group, CAT(0) space (complete, with the Bruhat-Tits CN inequality) and CAT(0) group
(proper cocompact isometric action) are those of the parent statement. The parent stated the open claim in full.
-/

namespace OMA.S_mse_1141526_c2

/-- Word length of `g` with respect to the finite set `S`. -/
noncomputable def wordLength {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}

/-- The word metric `d(g, h) = |g⁻¹ h|_S`, as a real number. -/
noncomputable def wordDist {G : Type} [Group G] (S : Finset G) (g h : G) : ℝ :=
  (wordLength S (g⁻¹ * h) : ℝ)

/-- The Gromov product `(x|y)_w` for the word metric. -/
noncomputable def gromovProduct {G : Type} [Group G] (S : Finset G) (w x y : G) : ℝ :=
  (wordDist S x w + wordDist S y w - wordDist S x y) / 2

/-- `G` is a (Gromov) hyperbolic group. -/
def IsHyperbolicGroup (G : Type) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℝ, ∀ w x y z : G,
    min (gromovProduct S w x z) (gromovProduct S w y z) - δ ≤ gromovProduct S w x y

/-- `X` is a CAT(0) space: complete and satisfying the CN inequality. -/
def IsCAT0Space (X : Type) [MetricSpace X] : Prop :=
  CompleteSpace X ∧ ∀ x y : X, ∃ m : X, ∀ z : X,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- `G` acts properly and cocompactly by isometries on some CAT(0) space. -/
def IsCAT0Group (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : MulAction G X), IsCAT0Space X ∧
    (∀ g : G, Isometry (fun x : X => g • x)) ∧
    (∀ x : X, ∃ r > 0,
      {g : G | ∃ y ∈ Metric.ball x r, g • y ∈ Metric.ball x r}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K

theorem main :
    (∀ (G : Type) [Group G] [Finite G], IsHyperbolicGroup G ∧ IsCAT0Group G) ∧
      (IsHyperbolicGroup (Multiplicative ℤ) ∧ IsCAT0Group (Multiplicative ℤ)) := by sorry

end OMA.S_mse_1141526_c2
