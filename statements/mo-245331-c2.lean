-- corrects: mo-245331
import Mathlib

/-!
# Bott 型矩阵的 K₀ 类

原题 https://mathoverflow.net/questions/245331 。沿用 David Handelman 评论中的行向量。
采用含幺代数 K₀ 的幂等矩阵表示（Matthes–Szymański, Example 3.3.20）。
取所有有限阶幂等元为生成元，施加矩形矩阵等价关系及正交和的可加性。
这也给出直和关系，因为两个对角块分别与未补零的矩阵等价。
-/

namespace OMA.S_mo_245331_c2

noncomputable section

abbrev Mat (A : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) A

abbrev Generators (A : Type) [Ring A] :=
  FreeAbelianGroup (Σ n : ℕ, {p : Mat A n n // p * p = p})

variable {A : Type} [Ring A]

def gen {n : ℕ} (p : Mat A n n) (hp : p * p = p) : Generators A :=
  FreeAbelianGroup.of ⟨n, p, hp⟩

def relations (A : Type) [Ring A] : Set (Generators A) :=
  {z | (∃ (m n : ℕ) (x : Mat A m n) (y : Mat A n m)
          (h : x * y * (x * y) = x * y) (k : y * x * (y * x) = y * x),
          z = gen (x * y) h - gen (y * x) k) ∨
       (∃ (n : ℕ) (p q : Mat A n n) (hp : p * p = p) (hq : q * q = q)
          (hs : (p + q) * (p + q) = p + q),
          p * q = 0 ∧ q * p = 0 ∧ z = gen (p + q) hs - gen p hp - gen q hq)}

abbrev K₀ (A : Type) [Ring A] := Generators A ⧸ AddSubgroup.closure (relations A)

def kClass {n : ℕ} (p : Mat A n n) (hp : p * p = p) : K₀ A :=
  QuotientAddGroup.mk (gen p hp)

def unitClass (A : Type) [Ring A] : K₀ A :=
  kClass (1 : Mat A 1 1) (one_mul _)

variable [StarRing A]

/-- b 是 aa* + 1 的逆，按原题从左侧乘每个条目。 -/
def beta (a b : A) : Mat A 2 2 :=
  !![b * (a * star a), b * a; b * star a, b]

/-- 列向量 (a,1) 的图投影，右下角为 (1 + a*a) 的逆。 -/
def graph (a b : A) : Mat A 2 2 :=
  !![b * (a * star a), b * a; star a * b, 1 - star a * b * a]

theorem main : ∀ (A : Type) [CStarAlgebra A] (a : A) (u : IsUnit (a * star a + 1)),
    let b : A := ↑(u.unit⁻¹)
    (beta a b * beta a b = beta a b ↔ a * star a = star a * a) ∧
    (∀ h : beta a b * beta a b = beta a b,
      beta a b = graph a b ∧ kClass (beta a b) h = unitClass A) ∧
    (∃ h : graph a b * graph a b = graph a b,
      (graph a b).conjTranspose = graph a b ∧ kClass (graph a b) h = unitClass A) := by
  sorry

end
end OMA.S_mo_245331_c2
