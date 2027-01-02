-- corrects: mo-402350
import Mathlib

/-!
# 极化收缩在半标准杨表基下的矩阵
https://mathoverflow.net/questions/402350

取 V = ℂⁿ，分拆用含末尾零的 n 个行长表示。用全张量空间中的 Young
对称化子像实现 Schur 模，先列交替再行对称，不除钩长积。原题给出的
半标准基事实只需在目标端使用，写成线性无关性与维数。符号从 0 编号。

给定收缩可以在张量槽位上描述。每个嵌入 e 指定目标各格保留的源槽，
其余 d 个槽送入对称多线性型 f，保留的槽送入目标 Young 对称化子。权重 w 允许任意线性组合和归一化。
这保留了给定映射的数据，仅凭两个形状和 f 无法指定标量归一化。
一般展开式也适用于直接给出映射的情形，无须先找出嵌入权重。
-/

namespace OMA.S_mo_402350_c2

noncomputable section
open Matrix

abbrev Shape (n : ℕ) := {a : Fin n → ℕ // Antitone a}

variable {n d : ℕ}

abbrev Cell (a : Shape n) := (i : Fin n) × Fin (a.val i)
abbrev Filling (a : Shape n) := Cell a → Fin n
abbrev TensorSpace (a : Shape n) := Filling a → ℂ

abbrev SSYT (a : Shape n) := {T : Filling a //
  (∀ p q : Cell a, p.1 = q.1 → p.2.val < q.2.val → T p ≤ T q) ∧
  (∀ p q : Cell a, p.2.val = q.2.val → p.1 < q.1 → T p < T q)}

/-- 列置换带符号，行置换不带符号。列 T 是填表 T 所代表的张量。 -/
def young (a : Shape n) : Matrix (Filling a) (Filling a) ℂ :=
  Matrix.of fun U T =>
    ∑ σ : Equiv.Perm (Cell a) with ∀ p, (σ p).2.val = p.2.val,
      ∑ ρ : Equiv.Perm (Cell a) with ∀ p, (ρ p).1 = p.1,
        if U = fun p => T (σ (ρ p)) then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0

def schur (a : Shape n) : Submodule ℂ (TensorSpace a) :=
  Submodule.span ℂ (Set.range (young a).col)

def tab (a : Shape n) (T : Filling a) : schur a :=
  ⟨(young a).col T, Submodule.subset_span (Set.mem_range_self T)⟩

def columns (a : Shape n) : Matrix (Filling a) (SSYT a) ℂ :=
  Matrix.of fun U T => young a U T.val

def gram (a : Shape n) := (columns a)ᴴ * columns a

def extract (a : Shape n) := (gram a)⁻¹ * (columns a)ᴴ

/-- 任意填表到半标准杨表的变换矩阵，只由形状及字母表决定。 -/
def straighten (a : Shape n) := extract a * young a

abbrev Polar (n d : ℕ) :=
  {f : MultilinearMap ℂ (fun _ : Fin d => Fin n → ℂ) ℂ //
    ∀ (σ : Equiv.Perm (Fin d)) v, f (v ∘ σ) = f v}

abbrev Retain (a b : Shape n) := Cell b ↪ Cell a

/-- 对每个嵌入，将未被保留的格子编号。 -/
abbrev Orders (a b : Shape n) (d : ℕ) :=
  (e : Retain a b) → (Fin d ≃ ↥((Set.range e)ᶜ : Set (Cell a)))

variable {a b : Shape n}

def evaluate (f : Polar n d) (o : Orders a b d) (e : Retain a b) (U : Filling a) : ℂ :=
  f.val (fun i => Pi.single (U (o e i).val) (1 : ℂ))

/-- 在源张量的纯张量坐标上收缩，保留所有剩余填表，包括非半标准项。 -/
def contract (f : Polar n d) (o : Orders a b d) (w : Retain a b → ℂ) : schur a →ₗ[ℂ] schur b :=
  ∑ U : Filling a, ∑ e : Retain a b,
    ((LinearMap.proj U : TensorSpace a →ₗ[ℂ] ℂ).comp (schur a).subtype).smulRight
      ((w e * evaluate f o e U) • tab b (U ∘ e))

/-- 只用置换、极化值与形状矩阵计算一列，不引用目标基的坐标函数。 -/
def coefficients (f : Polar n d) (o : Orders a b d) (w : Retain a b → ℂ) (T : SSYT a) : SSYT b → ℂ :=
  ∑ U : Filling a, ∑ e : Retain a b,
    (young a U T.val * (w e * evaluate f o e U)) • (straighten b).col (U ∘ e)

theorem main : ∀ {n d : ℕ} (a b : Shape n),
    (∑ i, a.val i) = d + ∑ i, b.val i →
    LinearIndependent ℂ (columns b).col →
    Module.finrank ℂ (schur b) = Fintype.card (SSYT b) →
    Nonempty (Retain a b) ∧ Nonempty (Orders a b d) ∧
    (∀ (f : Polar n d) (o o' : Orders a b d) (w : Retain a b → ℂ),
      contract f o w = contract f o' w) ∧
    IsUnit (gram b).det ∧
    (∀ U : Filling b, ∀ c : SSYT b → ℂ,
      tab b U = ∑ S : SSYT b, c S • tab b S.val ↔ c = (straighten b).col U) ∧
    (∀ (φ : schur a →ₗ[ℂ] schur b) (T : SSYT a) (c : SSYT b → ℂ),
      φ (tab a T.val) = ∑ S : SSYT b, c S • tab b S.val ↔
        c = extract b *ᵥ (φ (tab a T.val)).val) ∧
    (∀ (f : Polar n d) (o : Orders a b d) (w : Retain a b → ℂ) (T : SSYT a) (c : SSYT b → ℂ),
      contract f o w (tab a T.val) = ∑ S : SSYT b, c S • tab b S.val ↔
        c = coefficients f o w T) := by sorry

end
end OMA.S_mo_402350_c2
