-- corrects: mo-282979
import Mathlib

/-!
https://mathoverflow.net/questions/282979
用线性规划作子程序，按列深度优先搜索。先访问非零分支，达到配额即停止。
每次查询只有 m 个自由实变量，约束为非负、指定位置至少为一、指定位置为零。
返回值为系数列表和查询次数。复杂度按 LP 调用计。
-/
namespace OMA.S_mo_282979_c2

variable {m n : ℕ}

noncomputable def rowCombo (A : Fin m → Fin n → Bool) (c : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, c i * (if A i j then 1 else 0)

def feasible (A : Fin m → Fin n → Bool) (P Z : Finset (Fin n)) (c : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ rowCombo A c j) ∧ (∀ j ∈ P, 1 ≤ rowCombo A c j) ∧
  (∀ j ∈ Z, rowCombo A c j = 0)

abbrev Solver (m n : ℕ) := Finset (Fin n) → Finset (Fin n) → Option (Fin m → ℝ)

def correct (A : Fin m → Fin n → Bool) (lp : Solver m n) : Prop :=
  ∀ P Z, match lp P Z with
  | none => ¬ ∃ c, feasible A P Z c
  | some c => feasible A P Z c

def search (lp : Solver m n) (P Z : Finset (Fin n)) (k : ℕ)
    (js : List (Fin n)) : List (Fin m → ℝ) × ℕ :=
    if k = 0 then ([], 0) else
    match lp P Z with
    | none => ([], 1)
    | some c =>
      match js with
      | [] => ([c], 1)
      | j :: rest =>
        let a := search lp (insert j P) Z k rest
        let b := search lp P (insert j Z) (k - a.1.length) rest
        (a.1 ++ b.1, 1 + a.2 + b.2)
termination_by structural js

def supp (A : Fin m → Fin n → Bool) (c : Fin m → ℝ) : Set (Fin n) :=
  {j | rowCombo A c j ≠ 0}

theorem main : ∀ {m n : ℕ} (A : Fin m → Fin n → Bool),
    (∃ lp, correct A lp) ∧
    ∀ (lp : Solver m n), correct A lp → ∀ k : ℕ,
      let out := search lp ∅ ∅ k (List.finRange n)
      out.2 ≤ 1 + 2 * n * k ∧ out.1.length ≤ k ∧
      (∀ c ∈ out.1, ∀ j, 0 ≤ rowCombo A c j) ∧
      (out.1.map (supp A)).Nodup ∧
      (out.1.length < k → ∀ c, (∀ j, 0 ≤ rowCombo A c j) →
        supp A c ∈ out.1.map (supp A)) := by sorry

end OMA.S_mo_282979_c2
