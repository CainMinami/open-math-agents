-- corrects: mo-302098
import Mathlib

/-!
# 按复杂度上界计数满射
https://mathoverflow.net/questions/302098

用 Fin 从零编号。对每一对值，先过滤，再将每个连续相同段压成一项。
没有可选数对时复杂度取零。右端给出从右向左读入的动态规划递推。
相同状态可共用计数，状态只需记录已见集合、各对的首项和段数。
-/

namespace OMA.S_mo_302098_c2

variable {n : ℕ}

def collapse : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs =>
    let ys := collapse xs
    if ys.head? = some x then ys else x :: ys

def reduced (w : List (Fin n)) (i j : Fin n) :=
  collapse (w.filter fun x => x = i ∨ x = j)

def complexity (w : List (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).sup
    (fun p => (reduced w p.1 p.2).length - 1)

abbrev State (n : ℕ) :=
  Finset (Fin n) × (Fin n → Fin n → Option (Fin n) × ℕ)

def initial (n : ℕ) : State n := (∅, fun _ _ => (none, 0))

def step (x : Fin n) (s : State n) : State n :=
  (insert x s.1, fun i j =>
    let r := s.2 i j
    if x = i ∨ x = j then
      if r.1 = some x then r else (some x, r.2 + 1)
    else r)

def countDP (c : ℕ) : ℕ → State n → ℕ
  | 0, s =>
    if s.1 = Finset.univ ∧ (∀ i j : Fin n, i < j → (s.2 i j).2 ≤ c + 1)
    then 1 else 0
  | m + 1, s => ∑ x : Fin n, countDP c m (step x s)

open scoped Classical in
theorem main : ∀ n k c : ℕ,
    (Finset.univ.filter (fun f : Fin (n + k) → Fin n =>
      Function.Surjective f ∧ complexity (List.ofFn f) ≤ c)).card =
    countDP c (n + k) (initial n) := by sorry

end OMA.S_mo_302098_c2
