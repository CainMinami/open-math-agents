-- corrects: oeis-a325922
import Mathlib

/-!
Mathar 在 https://oeis.org/A325922 所列的逐项等式。
A325922、A325924 和 A307557 的 OFFSET 首分量均为 0。
三个计数共用长度恰为 n 的全部步序列，每个序列按首步唯一生成。
前两项要求回到零高度，第三项允许任意非负终点。
-/
namespace OMA.S_oeis_a325922_c2

inductive Step where
  | U | H | D
  deriving DecidableEq

open Step

def walks : ℕ → List (List Step)
  | 0 => [[]]
  | n+1 => [U, H, D].flatMap fun s => (walks n).map (s :: ·)

def delta : Step → ℤ
  | U => 1
  | H => 0
  | D => -1

def legal (restricted : Bool) : ℤ → List Step → Bool
  | h, [] => decide (0 ≤ h)
  | h, s :: w => decide (0 ≤ h) &&
      (!restricted || s != H || h % 2 == 0) && legal restricted (h + delta s) w

def peaks (w : List Step) : ℕ :=
  (w.zip w.tail).count (U, D)

/-- 删去水平步后，每个相邻 UD 恰好对应原路径中的一个 U H* D。 -/
def humps (w : List Step) : ℕ :=
  peaks (w.filter (· != H))

def excursions (r n : ℕ) : ℕ :=
  ((walks n).filter fun w =>
    legal false 0 w && (w.map delta).sum == 0 &&
    peaks w % 2 == 0 && humps w % 2 == r).length

def A325922 := excursions 0
def A325924 := excursions 1

def A307557 (n : ℕ) : ℕ :=
  ((walks n).filter (legal true 0)).length

theorem main : ∀ n : ℕ, A325922 n + A325924 n = A307557 n := by sorry

end OMA.S_oeis_a325922_c2
