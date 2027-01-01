-- corrects: mo-458119
import Mathlib
namespace OMA.S_mo_458119_c2

/-!
For arbitrary finite undirected networks, precompute a finite grid from
the capacities, threshold and index sets alone. Try all edge labellings
on this grid, reject cut or bound violations and keep the cheapest ties.
This exhaustive algorithm uses exact real arithmetic and comparisons.
It requires no LP oracle and makes no polynomial running time claim.
Source https://mathoverflow.net/questions/458119
-/

open Matrix
noncomputable section

structure Network (V E : Type) where
  a : E → V
  b : E → V

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def cut (g : Network V E) (x : E → ℝ) (q : V → Bool) : ℝ :=
  ∑ e, if q (g.a e) ≠ q (g.b e) then x e else 0

def feasible (g : Network V E) (k : ℝ) (c x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ c e) ∧
  ∀ q : V → Bool, (∃ u v, q u ≠ q v) → k ≤ cut g x q

def cost (x : E → ℝ) : ℝ := ∑ e, x e

abbrev Index (V E : Type) := E ⊕ E ⊕ (V → Bool)

def rhs (k : ℝ) (c : E → ℝ) : Index V E → ℝ
  | .inl _ => 0
  | .inr (.inl e) => -c e
  | .inr (.inr _) => k

def signRow : Index V E → ℝ
  | .inr (.inl _) => -1
  | _ => 1

def table (p : Index V E → E → Bool) : Matrix (Index V E) E ℝ :=
  Matrix.of fun i e => if p i e then signRow i else 0

def sample (k : ℝ) (c : E → ℝ) (p : Index V E → E → Bool)
    (s : Index V E → Bool) : E → ℝ :=
  let A := table p
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (fun i => if s i then rhs k c i else 0))

def grid (V : Type) [Fintype V] [DecidableEq V] (k : ℝ) (c : E → ℝ) : Finset ℝ :=
  Finset.univ.image fun t : (Index V E → E → Bool) × (Index V E → Bool) × E =>
    sample k c t.1 t.2.1 t.2.2

def candidates (g : Network V E) (k : ℝ) (c : E → ℝ) : Finset (E → ℝ) := by
  classical
  exact (Fintype.piFinset (fun _ : E => grid V k c)).filter (feasible g k c)

def solve (g : Network V E) (k : ℝ) (c : E → ℝ) : Finset (E → ℝ) :=
  let S := candidates g k c
  S.filter fun x => ∀ y ∈ S, cost x ≤ cost y

theorem main :
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (g : Network V E) (k : ℝ) (c : E → ℝ), 0 ≤ k → (∀ e, 0 ≤ c e) →
      ((solve g k c).Nonempty ↔ ∀ q : V → Bool, (∃ u v, q u ≠ q v) → k ≤ cut g c q) ∧
      (∀ x ∈ solve g k c, feasible g k c x ∧
        ∀ y, feasible g k c y → cost x ≤ cost y) := by sorry

end
end OMA.S_mo_458119_c2
