-- corrects: mo-301329
import Mathlib

namespace OMA.S_mo_301329_c2

def realMatrix {I : Type} (A : Matrix I I ℤ) : Matrix I I ℝ :=
  fun i j => (A i j : ℝ)

/-! 只需第零列的代数余子式。将所得向量循环平移即可列出所有不等式。
第一行的值确定每个顶点对应的平移量。 -/
noncomputable def normal {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (r : Fin (n+1)) : ℝ := M.adjugate 0 r / M.det

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (t : ℤ),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = t) → (∀ j, ∑ i, A i j = t) →
    (∀ i j, ∃ s : Fin (n+1), ∀ r, A r j = A (r+s) i) →
    (∀ j, Function.Injective (fun r => A r j)) → (realMatrix A).det ≠ 0 →
    let M := realMatrix A
    ∃ e : Equiv.Perm (Fin (n+1)),
      (∀ j s, e j = s ↔ A 0 j = A s 0) ∧
      (∀ s j, (∑ r, normal M (r+s) * M r j) = if e j = s then 1 else 0) ∧
      (∀ x : Fin (n+1) → ℝ, x ∈ convexHull ℝ (Set.range M.col) ↔
        (∑ r, x r) = (t : ℝ) ∧ ∀ s, 0 ≤ ∑ r, normal M (r+s) * x r) := by sorry

end OMA.S_mo_301329_c2
