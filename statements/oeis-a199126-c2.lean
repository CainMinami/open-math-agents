-- corrects: oeis-a199126
import Mathlib

/-!
Mathar 在 https://oeis.org/A199126 提出的等式，以及
https://oeis.org/A190917 所列的六倍计数公式。
第二个等式将有序引入的词与 https://oeis.org/A110706 的三色排列联系起来。
一列数组按行读成词，三种颜色统一编号为 0, 1, 2。
-/
namespace OMA.S_oeis_a199126_c2

open scoped Classical
abbrev Word (m : ℕ) := Fin m → Fin 3

def occ {m : ℕ} (w : Word m) (v : Fin 3) : ℕ :=
  (Finset.univ.filter fun i => w i = v).card

def ordered {m : ℕ} (w : Word m) : Prop :=
  ∀ k, ∀ v : Fin 3, v < w k → ∃ i, i < k ∧ w i = v

def separated {m : ℕ} (w : Word m) : Prop :=
  ∀ i j : Fin m, i.val + 1 = j.val → w i ≠ w j

def exactCounts (n : ℕ) (w : Word (3*n)) : Prop :=
  (∀ v, occ w v = n) ∧ separated w

noncomputable def A199126 (m : ℕ) : ℕ :=
  Fintype.card {w : Word m // ordered w ∧
    (∀ u v, occ w u ≤ occ w v + 1) ∧ separated w}

noncomputable def A190917 (n : ℕ) : ℕ :=
  Fintype.card {w : Word (3*n) // ordered w ∧ exactCounts n w}

noncomputable def A110706 (n : ℕ) : ℕ :=
  Fintype.card {w : Word (3*n) // exactCounts n w}

theorem main : ∀ n : ℕ, 1 ≤ n →
    A199126 (3*n) = A190917 n ∧ A110706 n = 6 * A190917 n := by sorry

end OMA.S_oeis_a199126_c2
