-- corrects: mo-159296
import Mathlib

/-!
MathOverflow 159296  https://mathoverflow.net/questions/159296

取正整数输入，按不同的正整数值计数。按提问者的澄清，N₃ 不限制输入大小。
比较 X 和 X(X+1) 两个例子，后者即使在 N₁ 有正密度时也能获得幂次增益，
且距任意多项式都适用的平方自由数计数上界至多差一个值。
-/

namespace OMA.S_mo_159296_c2

open Polynomial Filter Topology
open Classical in
noncomputable def countUpTo (P : ℕ → Prop) (x : ℕ) : ℕ :=
  ((Finset.range x).filter fun i => P (i + 1)).card

noncomputable def N₁ (f : ℤ[X]) : ℕ → ℕ :=
  countUpTo fun k => Squarefree (f.eval (k : ℤ)).toNat

noncomputable def N₂ (f : ℤ[X]) : ℕ → ℕ :=
  countUpTo fun n => Squarefree n ∧ ∃ k : ℕ, 0 < k ∧ f.eval (k : ℤ) = (n : ℤ)

noncomputable def N₃ (f : ℤ[X]) : ℕ → ℕ :=
  countUpTo fun n => Squarefree n ∧ ∃ k b : ℕ, 0 < k ∧ 0 < b ∧
    f.eval (k : ℤ) = (n : ℤ) * (b : ℤ) ^ 2

theorem main :
    let f : ℤ[X] := X * (X + 1)
    (∀ g : ℤ[X], ∀ x, N₂ g x ≤ N₃ g x ∧ N₃ g x ≤ N₂ X x) ∧
    (∀ x, N₃ X x = N₂ X x) ∧
    (∀ x : ℕ, 0 < x → N₃ f x + 1 = N₂ X x) ∧
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      Tendsto (fun x : ℕ => (N₁ f x : ℝ) / x) atTop (𝓝 c) ∧
      Tendsto (fun x : ℕ => (N₂ f x : ℝ) / Real.sqrt x) atTop (𝓝 c) ∧
      Tendsto (fun x : ℕ => (N₃ f x : ℝ) / x) atTop (𝓝 δ) ∧
      Tendsto (fun x : ℕ => (N₃ f x : ℝ) / N₂ f x) atTop atTop := by
  sorry

end OMA.S_mo_159296_c2
