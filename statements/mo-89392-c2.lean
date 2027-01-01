-- corrects: mo-89392
import Mathlib

/-!
令 S 为各块维数的平方和（cost）。最差方向得分至少为 1/√S，
且至少达到任意竞争布局保证值的 √(2/S) 倍。

在互相正交的坐标块中分别放正单形。每增加一维，加入北极，
并把原有顶点缩放到同一纬度。只需按公式计算坐标，无需求解优化问题。
https://mathoverflow.net/questions/89392
-/
namespace OMA.S_mo_89392_c2
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ
def dot {d : ℕ} (x y : Vec d) := ∑ i, x i * y i
def covers {d n : ℕ} (p : Fin n → Vec d) (t : ℝ) : Prop :=
  ∀ x : Vec d, dot x x = 1 → ∃ i, t ≤ dot x (p i)

def latitude (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
def radius (m : ℕ) : ℝ := Real.sqrt (1 - latitude m ^ 2)

def simplex : (m : ℕ) → Fin (m+1) → Vec m
  | 0 => fun _ _ => 0
  | m+1 => Fin.cons (Fin.cons 1 (fun _ => 0) : Vec (m+1))
      (fun i => Fin.cons (-latitude m) (fun j => radius m * simplex m i j))

structure Layout where
  dim : ℕ
  count : ℕ
  cost : ℕ
  points : Fin count → Vec dim

def block (m : ℕ) : Layout := ⟨m, m+1, m^2, simplex m⟩

def join (a b : Layout) : Layout :=
  ⟨a.dim + b.dim, a.count + b.count, a.cost + b.cost,
    Fin.addCases (fun i => Fin.append (a.points i) (fun _ : Fin b.dim => (0 : ℝ)))
      (fun j => Fin.append (fun _ : Fin a.dim => (0 : ℝ)) (b.points j))⟩

/-- 第二参数是块数减一。每次取剩余平均维数的下整。 -/
def build (d : ℕ) : ℕ → Layout
  | 0 => block d
  | k+1 => join (block (d / (k+2))) (build (d - d / (k+2)) k)

def design (d n : ℕ) := build d (n-d-1)

theorem main : ∀ d n : ℕ, 3 ≤ d → d ≤ 10 → d+1 ≤ n → n < 2*d →
    let a := design d n
    a.dim = d ∧ a.count = n ∧ 4 ≤ a.count ∧ a.count < 20 ∧
    0 < a.cost ∧ a.cost ≤ 100 ∧
    (∀ i, dot (a.points i) (a.points i) = 1) ∧
    covers a.points (1 / Real.sqrt a.cost) ∧
    ∀ (q : Fin n → Vec d) (t : ℝ), (∀ i, dot (q i) (q i) = 1) →
      covers q t → covers a.points (Real.sqrt (2 / (a.cost : ℝ)) * t) := by sorry
end
end OMA.S_mo_89392_c2
