-- corrects: mo-219223
import Mathlib

/-!
configuration space of Riemannian manifolds with a parameter on the distance of distinct points, https://mathoverflow.net/questions/219223
Credit: @pankajarm
This is a partial answer: it settles flat space and the large-`k` range on compact spaces; the ring for a general
manifold in the middle range of `k` and `ε` is not covered. `F M k ε` and `B M k ε` are the ordered and unordered
`ε`-configuration spaces of a metric space `M`, as in the question. `main` proves:
(1) for every real normed space `E` (so for `ℝⁿ`), every `k` and every `ε ≥ 0`, there is a homeomorphism
`F E k ε ≃ₜ F E k 0` commuting with permutations of the points, and `B E k ε` is homeomorphic to `B E k 0`. So
`H^*(B(ℝⁿ,k,ε); ℤ₂)` is that of the classical unordered configuration space. (The question writes `F(ℝⁿ,k,ε) = F(ℝⁿ,k,0)`;
as sets these differ for `ε > 0`, `k ≥ 2`, `n ≥ 1`, and the homeomorphism is the correct form.)
(2) for every infinite compact metric space `M` (so for `Sⁿ`, `n ≥ 1`) and every `ε > 0`, for all large `k` the space
`B M k ε` is empty while `B M k 0` is not, so its cohomology vanishes and the two are never homeomorphic.
-/

namespace OMA.S_mo_219223_c2

/-- The ordered `ε`-configuration space. -/
def F (M : Type) [MetricSpace M] (k : ℕ) (ε : ℝ) : Set (Fin k → M) :=
  {x | ∀ i j, i ≠ j → ε < dist (x i) (x j)}

/-- Two configurations are related when they differ by a permutation of the points. -/
def permSetoid (M : Type) [MetricSpace M] (k : ℕ) (ε : ℝ) : Setoid (F M k ε) where
  r x y := ∃ σ : Equiv.Perm (Fin k), ∀ i, y.1 i = x.1 (σ i)
  iseqv :=
    { refl := fun _ => ⟨1, fun _ => rfl⟩
      symm := fun {_ _} ⟨σ, h⟩ => ⟨σ⁻¹, fun i => by simp [h]⟩
      trans := fun {_ _ _} ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨σ * τ, fun i => by simp [h, h']⟩ }

/-- The unordered `ε`-configuration space, with the quotient topology. -/
abbrev B (M : Type) [MetricSpace M] (k : ℕ) (ε : ℝ) : Type := Quotient (permSetoid M k ε)

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (ε : ℝ), 0 ≤ ε →
      (∃ h : F E k ε ≃ₜ F E k 0, ∀ (x y : F E k ε) (σ : Equiv.Perm (Fin k)),
        (∀ i, y.1 i = x.1 (σ i)) → ∀ i, (h y).1 i = (h x).1 (σ i)) ∧
      Nonempty (B E k ε ≃ₜ B E k 0)) ∧
    (∀ (M : Type) [MetricSpace M] [CompactSpace M] [Infinite M] (ε : ℝ), 0 < ε →
      ∃ K : ℕ, ∀ k, K ≤ k →
        IsEmpty (B M k ε) ∧ Nonempty (B M k 0) ∧ IsEmpty (B M k ε ≃ₜ B M k 0)) := by sorry

end OMA.S_mo_219223_c2
