-- corrects: oeis-a140427
import Mathlib

/-!
# OEIS A140427 与 A169675 的部分和

取长度为 n 的所有双偶二元线性码，要求每个码字的 Hamming 重量都是 4 的倍数。
IsGreatest 同时断言维数的上界和可达性。A169675 取字典序最小的 de Bruijn
循环，部分和从下标 0 开始，恰好计入前 n 位。

https://oeis.org/A140427
https://oeis.org/A169675
https://arxiv.org/abs/0806.0051
-/

namespace OMA.S_oeis_a140427_c2

/-- 每个坐标的代表元为 0 或 1，求和即得 Hamming 重量。 -/
def weight {n : ℕ} (x : Fin n → ZMod 2) : ℕ := ∑ j, (x j).val

def DoublyEven {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ C, 4 ∣ weight x

/-- 按最高位在前的顺序循环读取八位二进制字。 -/
def digit (word i : ℕ) : ℕ :=
  (word / 2 ^ (7 - i % 8)) % 2

/-- 八个循环窗口中，每种二进制三元组恰好出现一次。 -/
def isDeBruijn (word : ℕ) : Bool :=
  let windows := (List.range 8).map fun i =>
    4 * digit word i + 2 * digit word (i+1) + digit word (i+2)
  decide windows.Nodup

theorem main : ∃ word : ℕ,
    (List.range 256).find? isDeBruijn = some word ∧
    ∀ n : ℕ, IsGreatest
      {k : ℕ | ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
        DoublyEven C ∧ Module.finrank (ZMod 2) C = k}
      (∑ i ∈ Finset.range n, digit word i) := by sorry

end OMA.S_oeis_a140427_c2
