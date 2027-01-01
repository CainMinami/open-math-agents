-- corrects: mo-404602
import Mathlib

/-!
# Hadamard 最大最小值问题
https://mathoverflow.net/questions/404602

按符号行的得分从高到低加入顶点，正交的顶点间连边。
首次出现 n 阶团时，按任意顺序取该团的行即可得到最优矩阵。
-/
namespace OMA.S_mo_404602_c2

noncomputable section
variable {n : ℕ}

def signs (n : ℕ) : Finset (Fin n → ℝ) :=
  Finset.univ.image (fun b : Fin n → Bool => fun i => if b i then (1 : ℝ) else -1)

def score (w r : Fin n → ℝ) : ℝ := |∑ j, r j * w j|

def clique (w : Fin n → ℝ) (t : ℝ) (C : Finset (Fin n → ℝ)) : Prop :=
  C ⊆ (signs n).filter (fun r => t ≤ score w r) ∧ C.card = n ∧
  ∀ r ∈ C, ∀ s ∈ C, r ≠ s → ∑ j, r j * s j = 0

open Classical in
def thresholds (w : Fin n → ℝ) : Finset ℝ :=
  ((signs n).image (score w)).filter fun t =>
    ∃ C ∈ (signs n).powerset, clique w t C

def hadamard (X : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, X i j = 1 ∨ X i j = -1) ∧
  ∀ i l, i ≠ l → ∑ j, X i j * X l j = 0

def value [NeZero n] (w : Fin n → ℝ) (X : Fin n → Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => score w (X i))

theorem main :
    ∀ (k : ℕ) (w : Fin (2 ^ k) → ℝ),
    ∃ h : (thresholds w).Nonempty,
      (∃ C, clique w ((thresholds w).max' h) C) ∧
      ∀ C, clique w ((thresholds w).max' h) C →
      ∃ X, Finset.univ.image X = C ∧ hadamard X ∧
        value w X = (thresholds w).max' h ∧
        ∀ Y, hadamard Y → value w Y ≤ value w X := by sorry

end
end OMA.S_mo_404602_c2
