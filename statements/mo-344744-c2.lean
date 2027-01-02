-- corrects: mo-344744
import Mathlib

/-!
MathOverflow 344744。将辛基的后半部分反序，配对矩阵即为 J = [0 I; -I 0]。
原题中的 GL 因子取 Siegel Levi 中乘子为 1 的部分，群均取 ℚ 有理点。

采用首要子式的乘积生成循环表示，参见 Artamonov 的
Models of representations for classical series of Lie algebras，§3 公式 (3.6)。
以 d r 表示高度为 r+1 的列数，下标从 0 开始。各行长度 k_i = ∑_{r ≥ i} d_r
遍历所有 k₁ ≥ ⋯ ≥ k_g ≥ 0，对应 GSp 的支配权 (k,0)。
右平移下，最高权向量只使用左上块，故乘子指数为 0。
GL 上取逆转置会交换上下三角 Borel 并将权取负，故扭转后的最高权为
(-k_g,...,-k₁)。下文要求证明这些特征标、有限维性、不可约性及两次重数一结论。
-/

namespace OMA.S_mo_344744_c2

open Matrix
noncomputable section

abbrev Mat (g : ℕ) := Matrix (Fin g) (Fin g) ℚ
abbrev Ix (g : ℕ) := Fin g ⊕ Fin g
abbrev Big (g : ℕ) := Matrix (Ix g) (Ix g) ℚ

def J (g : ℕ) : Big g := fromBlocks 0 1 (-1) 0

/-- 用乘子非零的模拟辛方程定义矩阵集合，可逆性在主结论中证明。 -/
def GSp (g : ℕ) : Submonoid (Big g) where
  carrier := {A | ∃ c : ℚ, c ≠ 0 ∧ Aᵀ * J g * A = c • J g}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro A B ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
    rw [transpose_mul, mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc Bᵀ, mul_assoc Bᵀ (Aᵀ * J g),
      ea, Matrix.mul_smul, Matrix.smul_mul, eb, mul_smul]

variable {g : ℕ}

def contr (a : (Mat g)ˣ) : Mat g := (a⁻¹.val)ᵀ

def levi (a : (Mat g)ˣ) : GSp g :=
  ⟨fromBlocks a.val 0 0 (contr a), 1, one_ne_zero, by
    have h : a.valᵀ * contr a = 1 := by
      rw [contr, ← transpose_mul, Units.inv_mul, transpose_one]
    simp only [J, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, zero_mul,
      mul_zero, add_zero, zero_add, neg_zero, mul_one, h, one_smul, mul_neg, neg_mul]
    rw [contr, transpose_transpose, Units.inv_mul]⟩

abbrev Cut (r : Fin g) := {i : Fin g // i ≤ r}

def minor (r : Fin g) (A : Mat g) : ℚ :=
  (A.submatrix (Subtype.val : Cut r → _) (Subtype.val : Cut r → _)).det

def flag (d : Fin g → ℕ) (A : Mat g) : ℚ := ∏ r, minor r A ^ d r

def topBlock (x : GSp g) : Mat g := x.val.submatrix Sum.inl Sum.inl

def highest (d : Fin g → ℕ) (x : GSp g) : ℚ := flag d (topBlock x)

def shift {M : Type} [Mul M] (a : M) (f : M → ℚ) : M → ℚ := fun x => f (x*a)

def rho (d : Fin g → ℕ) : Submodule ℚ (Mat g → ℚ) :=
  Submodule.span ℚ (Set.range fun a : (Mat g)ˣ => shift a.val (flag d))

def V (d : Fin g → ℕ) : Submodule ℚ (GSp g → ℚ) :=
  Submodule.span ℚ (Set.range fun a : GSp g => shift a (highest d))

/-- 每个非零向量都生成整个表示空间。 -/
def Simple {M H : Type} [Mul M] (act : H → M) (W : Submodule ℚ (M → ℚ)) : Prop :=
  W ≠ ⊥ ∧ ∀ f ∈ W, f ≠ 0 →
    Submodule.span ℚ (Set.range fun a => shift (act a) f) = W

/-- 等变性与映射的相等性都只在 rho d 上检验。域上的子空间线性映射
总能延拓至整个向量空间，因此可直接用环境空间的线性映射表述。 -/
def Intertwines (d : Fin g → ℕ) (act : (Mat g)ˣ → Mat g)
    (F : (Mat g → ℚ) →ₗ[ℚ] (GSp g → ℚ)) : Prop :=
  ∀ f ∈ rho d, F f ∈ V d ∧ ∀ a, F (shift (act a) f) = shift (levi a) (F f)

def OccursOnce (d : Fin g → ℕ) (act : (Mat g)ˣ → Mat g) : Prop :=
  ∃ F, Intertwines d act F ∧ Set.InjOn F (rho d) ∧
    ∀ T, Intertwines d act T → ∃ c : ℚ, ∀ f ∈ rho d, T f = c • F f

/-- 分拆的行长，其中高度为 r+1 的列有 d r 个。 -/
def weight (d : Fin g → ℕ) (i : Fin g) : ℕ := ∑ r, if i ≤ r then d r else 0

def character (d : Fin g → ℕ) (u : Fin g → ℚ) : ℚ := ∏ i, u i ^ weight d i

/-- 用 Borel 特征向量直接识别三个最高权。 -/
def HighestWeights (d : Fin g → ℕ) : Prop :=
  (highest d ∈ V d ∧ highest d ≠ 0 ∧ ∀ b : GSp g,
    b.val.toBlocks₂₁ = 0 → (topBlock b).IsUpperTriangular →
    shift b (highest d) = character d (topBlock b).diag • highest d) ∧
  (flag d ∈ rho d ∧ flag d ≠ 0 ∧ ∀ a : (Mat g)ˣ, a.val.IsUpperTriangular →
    shift a.val (flag d) = character d a.val.diag • flag d) ∧
  (∃ v ∈ rho d, v ≠ 0 ∧ ∀ a : (Mat g)ˣ, a.val.IsUpperTriangular →
    shift (contr a) v = character d (fun i => (a.val i.rev i.rev)⁻¹) • v)

/-- 验证矩阵集合构成群，Levi 映射为单同态，逆转置保持乘法。 -/
def GroupModel (g : ℕ) : Prop :=
  (∀ x : GSp g, IsUnit x) ∧ Function.Injective (levi (g := g)) ∧
  levi (1 : (Mat g)ˣ) = 1 ∧ contr (1 : (Mat g)ˣ) = 1 ∧
  ∀ a b : (Mat g)ˣ, levi (a*b) = levi a * levi b ∧ contr (a*b) = contr a * contr b

theorem main : ∀ (g : ℕ), 0 < g → GroupModel g ∧ ∀ d : Fin g → ℕ,
    FiniteDimensional ℚ (V d) ∧ FiniteDimensional ℚ (rho d) ∧ HighestWeights d ∧
    Simple id (V d) ∧ Simple (fun a : (Mat g)ˣ => a.val) (rho d) ∧
    Simple contr (rho d) ∧ OccursOnce d (fun a => a.val) ∧ OccursOnce d contr := by sorry

end
end OMA.S_mo_344744_c2
