-- corrects: mo-77949
import Mathlib

/-!
An algebraic answer to https://mathoverflow.net/questions/77949.
Keep the orientation and project the unit arc weights onto the real cycle space.
Orthogonality to every potential difference expresses flow conservation, as
one sees by testing the indicator of each vertex. The resulting signed flow
is intrinsic even when the adjacency matrix has several independent stationary
vectors. For outdegree one it recovers exactly the directed cycle.
-/
namespace OMA.S_mo_77949_c2
open scoped InnerProductSpace
noncomputable section

structure KMap (V : Type) (k : ℕ) where
  targets : V → Finset V
  card_targets : ∀ v, (targets v).card = k
  no_loop : ∀ v, v ∉ targets v

variable {V : Type} {k : ℕ} (F : KMap V k)

def Connected : Prop :=
  ∀ x y, Relation.EqvGen (fun v w => w ∈ F.targets v) x y

abbrev Arc := Σ v, ↥(F.targets v)
abbrev Flow := EuclideanSpace ℝ (Arc F)

def grad : (V → ℝ) →ₗ[ℝ] Flow F where
  toFun p := WithLp.toLp 2 (fun e : Arc F => p e.2.val - p e.1)
  map_add' p q := by ext e; change (p e.2.val + q e.2.val) - (p e.1 + q e.1) = (p e.2.val - p e.1) + (q e.2.val - q e.1); ring
  map_smul' a p := by ext e; change a * _ - a * _ = a * (_ - _); ring

def cycles [Fintype V] : Submodule ℝ (Flow F) := (grad F).rangeᗮ

def unitWeights : Flow F := WithLp.toLp 2 (fun _ => 1)

open Classical in
def indicator (s : Finset V) : Flow F :=
  WithLp.toLp 2 (fun e : Arc F => if e.1 ∈ s then 1 else 0)

/-- A minimal nonempty forward-closed set is exactly a directed cycle
when each vertex has one successor. -/
def MinimalClosed (s : Finset V) : Prop :=
  s.Nonempty ∧ (∀ v ∈ s, F.targets v ⊆ s) ∧
    ∀ t : Finset V, t.Nonempty → (∀ v ∈ t, F.targets v ⊆ t) → t ⊆ s → t = s

theorem main : ∀ {V : Type} [Fintype V] [Nonempty V] {k : ℕ} (F : KMap V k),
    1 ≤ k → Connected F →
    Module.finrank ℝ (cycles F) = (k - 1) * Fintype.card V + 1 ∧
    ∃! c : Flow F, c ≠ 0 ∧ c ∈ cycles F ∧ (unitWeights F - c) ∈ (grad F).range ∧
      (k = 1 → ∃ s : Finset V, MinimalClosed F s ∧ 2 ≤ s.card ∧
        (∀ t, MinimalClosed F t → t = s) ∧ c = indicator F s) := by sorry
end
end OMA.S_mo_77949_c2
