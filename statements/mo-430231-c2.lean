-- corrects: mo-430231
import Mathlib

/-!
MathOverflow 430231，采用原作者指定的逐点收敛拓扑。
在任意有限点集上比较两组非负权重。每次从左边取出部分质量，
右边都能取出相同质量，使各坐标的一阶矩仍占优，并且可以继续此过程。
判据只涉及权重、坐标和待检函数的有限个取值。
-/
namespace OMA.S_mo_430231_c2
open Set
abbrev Point (n : ℕ) := Fin n → ℝ
abbrev F (n : ℕ) := Point n → ℝ

structure Good (n : ℕ) (S : Set (F n)) : Prop where
  closed : IsClosed S
  const : ∀ c : ℝ, (fun _ => c) ∈ S
  coord : ∀ i : Fin n, (fun x => x i) ∈ S
  add : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S
  scale : ∀ a : ℝ, 0 ≤ a → ∀ f ∈ S, a • f ∈ S
  pos : ∀ f ∈ S, (fun x => max (f x) 0) ∈ S

structure Matching {n : ℕ} (s : Finset (Point n))
    (R : (s → ℝ) → (s → ℝ) → Prop) : Prop where
  nonneg : ∀ p q, R p q → 0 ≤ p ∧ 0 ≤ q
  mass : ∀ p q, R p q → ∑ i, p i = ∑ i, q i
  moment : ∀ p q, R p q → ∀ j : Fin n,
    p ⬝ᵥ (fun i => i.val j) ≤ q ⬝ᵥ (fun i => i.val j)
  part : ∀ p q, R p q → ∀ a, 0 ≤ a → a ≤ p → ∃ b, b ≤ q ∧ R a b

theorem main : ∀ (n : ℕ) (f : F n),
    (∀ S : Set (F n), Good n S → f ∈ S) ↔
    ∀ (s : Finset (Point n)) (R : (s → ℝ) → (s → ℝ) → Prop), Matching s R →
      ∀ p q, R p q → p ⬝ᵥ (fun i => f i.val) ≤ q ⬝ᵥ (fun i => f i.val) := by sorry
end OMA.S_mo_430231_c2
