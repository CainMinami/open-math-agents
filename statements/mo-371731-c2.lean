-- corrects: mo-371731
import Mathlib

/-!
# 哪些四维有理格能实现所有正平方指数？

原题 https://mathoverflow.net/questions/371731

格基按列组成矩阵。取所有坐标的公分母，将格整体放大后得到整数基矩阵 B。
整体缩放既不改变格基下的整矩阵 X，也不改变环境空间中的映射 B X B⁻¹，
因此下述量化覆盖所有满秩有理格。对正整数 n，Gram 等式表示该映射是
正交变换的 √n 倍。行列式等式选出保向情形，此时子格的指数为 n²。

判据只涉及有限族附带线性同余条件的四元二次型。令 C = 16 det(B)²。
在左侧或右侧固定一个平方范数整除 C 的整数四元数，因而该因子只有有限种选择。
另一侧的四个整数坐标满足模 4 det(B)² 的线性同余式。将它们的平方和乘以
固定因子的平方范数再除以 C，所得各值集的并须包含每一个素数。
-/

namespace OMA.S_mo_371731_c2

open Matrix

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ
abbrev Vec := Fin 4 → ℤ

def norm4 (a : Vec) : ℤ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2

def leftQ (a : Vec) : Mat :=
  !![a 0, -a 1, -a 2, -a 3;
     a 1,  a 0, -a 3,  a 2;
     a 2,  a 3,  a 0, -a 1;
     a 3, -a 2,  a 1,  a 0]

def rightQ (b : Vec) : Mat :=
  !![b 0, -b 1, -b 2, -b 3;
     b 1,  b 0,  b 3, -b 2;
     b 2, -b 3,  b 0,  b 1;
     b 3,  b 2, -b 1,  b 0]

def realizes (B : Mat) (n : ℕ) : Prop :=
  ∃ X : Mat, Xᵀ * (Bᵀ * B) * X = (n : ℤ) • (Bᵀ * B) ∧ X.det = (n : ℤ) ^ 2

def coversPrimes (B : Mat) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a b : Vec,
    (norm4 a ∣ 16 * B.det ^ 2 ∨ norm4 b ∣ 16 * B.det ^ 2) ∧
    norm4 a * norm4 b = 16 * B.det ^ 2 * (p : ℤ) ∧
    ∀ i j, 4 * B.det ^ 2 ∣ (B.adjugate * (leftQ a * rightQ b) * B) i j

theorem main : ∀ B : Mat, B.det ≠ 0 →
    ((∀ n : ℕ, 0 < n → realizes B n) ↔ coversPrimes B) := by sorry

end OMA.S_mo_371731_c2
