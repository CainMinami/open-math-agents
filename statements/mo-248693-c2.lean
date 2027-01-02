-- corrects: mo-248693
import Mathlib

/-!
# 任意实方阵的 Hadamard 乘积方程

R. Ho, https://mathoverflow.net/questions/248693 (CC BY-SA 3.0).

将未知量写成 X = Y / t，在单位立方体内同时搜索 t 和 Y。
none 表示 t，some (i,j) 表示 Y 的元素。先求 t 的最大值，再逐项固定 Y。
每一步均取有限网格最大值的极限，容差覆盖向下取整造成的误差。
正的首个极限是可解的充要条件。该方法使用精确实数极限，
不声称可以在有限步内区分零与任意小的正数。
-/

namespace OMA.S_mo_248693_c2
open Matrix Filter
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Key (n : ℕ) := Option (Fin n × Fin n)
abbrev Vec (n : ℕ) := Key n → ℝ
abbrev Grid (n m : ℕ) := Key n → Fin (2 * (m + 1) + 1)

variable {n : ℕ}

def mesh (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

def point (m : ℕ) (g : Grid n m) : Vec n :=
  fun k => ((g k).val : ℝ) / ((m : ℝ) + 1) - 1

def gap (A B : Mat n) (x : Vec n) (i j : Fin n) : ℝ :=
  (∑ k, (A i k + A k j) * (x (some (i,k)) * x (some (j,k)))) -
    B i j * (x none * x none)

def weight (A B : Mat n) (i j : Fin n) : ℝ :=
  (∑ k, |A i k + A k j|) + |B i j|

def samples (A B : Mat n) (s : List (Key n)) (v : Vec n) (m : ℕ) : Set (Grid n m) :=
  {g | (∀ i j, |gap A B (point m g) i j| ≤ weight A B i j * (2 * mesh m)) ∧
       ∀ k ∈ s, |point m g k - v k| ≤ mesh m}

def peak (A B : Mat n) (s : List (Key n)) (v : Vec n) (k : Key n) (m : ℕ) : ℝ :=
  sSup ((fun g => point m g k) '' samples A B s v m)

def nextVal (A B : Mat n) (s : List (Key n)) (v : Vec n) (k : Key n) : ℝ :=
  limUnder atTop (peak A B s v k)

def fill (A B : Mat n) (s : List (Key n)) (v : Vec n) : List (Key n) → Vec n
  | [] => v
  | k :: ks => fill A B (k :: s) (Function.update v k (nextVal A B s v k)) ks

def scale (A B : Mat n) : ℝ := nextVal A B [] 0 none

def entries (n : ℕ) : List (Key n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => some (i,j)

def solve (A B : Mat n) : Mat n :=
  let y := fill A B [none] (fun _ => scale A B) (entries n)
  Matrix.of fun i j => y (some (i,j)) / scale A B

theorem main :
    ∀ n : ℕ, ∀ A B : Mat n,
      (∀ (s : List (Key n)) (v : Vec n) (k : Key n),
        (∃ x : Vec n, (∀ a, |x a| ≤ 1) ∧ (∀ i j, gap A B x i j = 0) ∧
          ∀ a ∈ s, x a = v a) →
        Tendsto (peak A B s v k) atTop (nhds (nextVal A B s v k))) ∧
      ((∃ X : Mat n, X * (Xᵀ.hadamard A) + (X.hadamard A) * Xᵀ = B) ↔
        0 < scale A B) ∧
      (0 < scale A B → let X := solve A B
        X * (Xᵀ.hadamard A) + (X.hadamard A) * Xᵀ = B) := by sorry

end
end OMA.S_mo_248693_c2
