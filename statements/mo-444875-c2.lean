-- corrects: mo-444875
import Mathlib

/-!
https://mathoverflow.net/questions/444875

布尔值编码正负一。搜索逐位分支，左子树达到零损失时跳过右子树。
最坏情形有 2^n 个叶子。对任意实数矩阵，唯一需要的实数接口是行内积
与零的精确比较。搜索和整数计分均可独立执行。
-/

namespace OMA.S_mo_444875_c2

variable {n : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else -1

noncomputable def sign0 (v : ℝ) : ℝ :=
  if 0 < v then 1 else if v < 0 then -1 else 0

noncomputable def loss (W : Matrix (Fin n) (Fin n) ℝ) (y x : Fin n → Bool) : ℝ :=
  ∑ i, (sign0 (W.mulVec (bit ∘ x) i) - bit (y i)) ^ 2

noncomputable def signs (W : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) (i : Fin n) : Ordering :=
  let v := W.mulVec (bit ∘ x) i
  if 0 < v then .gt else if v < 0 then .lt else .eq

def penalty (s : Ordering) (b : Bool) : ℕ :=
  match s with
  | .eq => 1
  | .gt => if b then 0 else 4
  | .lt => if b then 4 else 0

def cost (oracle : (Fin n → Bool) → Fin n → Ordering) (y x : Fin n → Bool) : ℕ :=
  ∑ i, penalty (oracle x i) (y i)

def search (f : (Fin n → Bool) → ℕ) :
    List (Fin n) → (Fin n → Bool) → (Fin n → Bool)
  | [], x => x
  | i :: is, x =>
    let a := search f is (Function.update x i false)
    if f a = 0 then a else
      let b := search f is (Function.update x i true)
      if f a ≤ f b then a else b

def solve (oracle : (Fin n → Bool) → Fin n → Ordering) (y : Fin n → Bool) :=
  search (cost oracle y) (List.finRange n) (fun _ => false)

theorem main : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (y z : Fin n → Bool),
    loss W y (solve (signs W) y) ≤ loss W y z := by sorry

end OMA.S_mo_444875_c2
