-- corrects: opg-signing-a-graph-to-have-small-magnitude-eigenvalues
import Mathlib

/-!
# Signing a graph to have small magnitude eigenvalues

Source: https://www.openproblemgarden.org/op/signing_a_graph_to_have_small_magnitude_eigenvalues
原形式化由 @ishaanzee 给出。本版要求 d ≥ 2，排除 K₂ 造成的退化情形。

Bilu–Linial 猜想断言，每个有限 d 正则简单图都能对边赋予对称的 ±1 符号，
使带符号邻接矩阵的每个特征值的绝对值至多为 2√(d − 1)。
非边的矩阵元恒为零。特征值采用 Matrix.IsHermitian.eigenvalues。
-/

namespace OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2

/-- 按 `σ` 赋号的邻接矩阵。 -/
noncomputable def signedAdj {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then σ u v else 0

/-- Bilu–Linial 猜想。 -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 2 ≤ d → G.IsRegularOfDegree d →
      ∃ σ : V → V → ℝ, (∀ u v, σ u v = 1 ∨ σ u v = -1) ∧ (∀ u v, σ u v = σ v u) ∧
        ∃ h : (signedAdj G σ).IsHermitian, ∀ i, |h.eigenvalues i| ≤ 2 * Real.sqrt (d - 1) := by
  sorry

end OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2

