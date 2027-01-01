-- corrects: mo-198407
import Mathlib

/-!
对每个阶数只需预先按 Gram 矩阵的非零特征值个数对所有支集分组。
同组两两求和，保留两个加数可恢复所有分解。逐层合并这些和集，
首次覆盖目标组的层数给出精确上界。若始终未覆盖则取无穷大。
空的内层下确界取无穷大，空的外层上确界取零。
-/

namespace OMA.S_mo_198407_c2

open Matrix
open scoped ENat
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def binary {n : ℕ} (M : Mat n) := ∀ i j, M i j = 0 ∨ M i j = 1

def balanced {n : ℕ} (M Q : Mat n) :=
  binary Q ∧ binary (M - Q) ∧ Q.rank = (M - Q).rank

def worst (n r : ℕ) : ℕ∞ :=
  ⨆ M : Mat n, ⨆ (_ : binary M ∧ M.rank = r),
    ⨅ Q : Mat n, ⨅ (_ : balanced M Q), (Q.rank : ℕ∞)

def mask {n : ℕ} (s : Finset (Fin n × Fin n)) : Mat n :=
  Matrix.of fun i j => if (i,j) ∈ s then 1 else 0

open Classical in
def layer (n k : ℕ) : Finset (Mat n) :=
  (Finset.univ.image (@mask n)).filter fun A =>
    Fintype.card {i // (isHermitian_conjTranspose_mul_self A).eigenvalues i ≠ 0} = k

open Classical in
def covered (n b : ℕ) : Finset (Mat n) :=
  (Finset.range (b+1)).biUnion fun k => Finset.image₂ (· + ·) (layer n k) (layer n k)

open Classical in
def bound (n r : ℕ) : ℕ∞ :=
  ((Finset.range (n+1)).filter fun b => layer n r ⊆ covered n b).inf
    (fun b => (b : ℕ∞))

theorem main :
    (∀ (n : ℕ) (M Q : Mat n), binary M → (balanced M Q ↔
      ∃ k ≤ n, ∃ A ∈ layer n k, ∃ B ∈ layer n k, A + B = M ∧ A = Q)) ∧
    (∀ n r : ℕ, worst n r = bound n r) ∧
    (∀ n r : ℕ, r ≤ n → (↑((r+1) / 2) : ℕ∞) ≤ worst n r) ∧
    (∀ n r : ℕ, r ≤ n → Odd r → worst n r = ⊤) ∧
    (∀ n : ℕ, Even n → worst n n = ↑(n / 2)) := by sorry

end
end OMA.S_mo_198407_c2
