-- corrects: mo-463379
import Mathlib

/-!
MathOverflow 463379, sd24, https://mathoverflow.net/questions/463379 (CC BY-SA 4.0).

原问给出的比较基准是 1/λ₂。这里直接问，给定顶点数 n 和代数连通度 l，
是否存在严格小于该基准的统一上界，并且有图达到此界。界的公式留给证明。
-/

namespace OMA.S_mo_463379_c2

open Finset Matrix

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- 无向图中零权表示无边。每个非平凡割都有正权边穿过，等价于连通。 -/
def ConnectedGraph {n : ℕ} (w : M n) : Prop :=
  (∀ i j, w i j = w j i) ∧ (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      ∃ i ∈ S, ∃ j ∉ S, 0 < w i j

noncomputable def lap {n : ℕ} (w : M n) : M n :=
  diagonal (fun i => ∑ j, w i j) - w

/-- 常向量的正交补上 Rayleigh 商的最小值，并要求有相应的非零特征向量。 -/
def Fiedler {n : ℕ} (w : M n) (l : ℝ) : Prop :=
  (∀ x : Fin n → ℝ, (∑ i, x i) = 0 →
    l * (∑ i, x i ^ 2) ≤ ∑ i, x i * (lap w *ᵥ x) i) ∧
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ (∑ i, x i) = 0 ∧ lap w *ᵥ x = l • x

noncomputable def J (n : ℕ) : M n := fun _ _ => (n : ℝ)⁻¹

/-- 连通图 Laplacian 的 Moore–Penrose 逆，采用原帖中 a = 1 的恒等式。 -/
noncomputable def green {n : ℕ} (w : M n) : M n :=
  (lap w + J n)⁻¹ - J n

noncomputable def entryNorm {n : ℕ} (hn : 2 ≤ n) (A : M n) : ℝ :=
  let z : Fin n := ⟨0, by omega⟩
  (univ : Finset (Fin n × Fin n)).sup' ⟨(z, z), mem_univ _⟩
    (fun p => |A p.1 p.2|)

theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (l : ℝ), 0 < l →
      ∃ b : ℝ, b < 1 / l ∧
        IsGreatest {r : ℝ | ∃ w : M n, ConnectedGraph w ∧ Fiedler w l ∧
          entryNorm hn (green w) = r} b := by
  sorry

end OMA.S_mo_463379_c2
