-- corrects: mo-198156
import Mathlib

/-!
原题 https://mathoverflow.net/questions/198156 的主要存在性问题。
在实单位球面上指定任意 m 个不同的点，要求单射多项式自映射的
不动点集恰为这些点，并在所有满足条件的表示中最小化坐标总次数的最大值。
若存在性本身失败，就不存在普遍适用的显式最小次数构造。
-/

namespace OMA.S_mo_198156_c2

abbrev Point (n : ℕ) := Fin (n + 1) → ℝ

abbrev PolyMap (n : ℕ) := Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ

def sphere (n : ℕ) : Set (Point n) := {x | ∑ j, x j ^ 2 = 1}

noncomputable def applyMap {n : ℕ} (F : PolyMap n) (x : Point n) : Point n :=
  fun j => MvPolynomial.eval x (F j)

noncomputable def degree {n : ℕ} (F : PolyMap n) : ℕ :=
  Finset.univ.sup fun j => (F j).totalDegree

def realizes {n : ℕ} (s : Finset (Point n)) (F : PolyMap n) : Prop :=
  Set.MapsTo (applyMap F) (sphere n) (sphere n) ∧
  Set.InjOn (applyMap F) (sphere n) ∧
  ∀ x ∈ sphere n, applyMap F x = x ↔ x ∈ s

theorem main : ∀ n m : ℕ, 0 < n → ∀ s : Finset (Point n),
    s.card = m → (↑s : Set (Point n)) ⊆ sphere n →
    ∃ F : PolyMap n, realizes s F ∧ ∀ G : PolyMap n, realizes s G → degree F ≤ degree G := by
  sorry

end OMA.S_mo_198156_c2
