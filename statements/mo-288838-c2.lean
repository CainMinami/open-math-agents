-- corrects: mo-288838
import Mathlib

/-!
# 有限域上 Kronecker 箭图的不可分解表示
原题 https://mathoverflow.net/questions/288838

原帖征询已知的分类与计数。这里给出一种有限算法意义下的分类和通式。
三箭头例子中把一对任意方阵送到 (I, X, Y)，态射恰由同时交织两矩阵的
一个映射给出。该嵌入逐顶点复制向量空间，因而保持正合性。下面还验证
它保持并反映不可分解性，且同构恰好对应同时相似。这给出一个野型例子。

固定维数向量后，用带核约束的态射空间的解数表作完整数值不变量。
逐个维数向量生成这些表即可无重复地列出所有不可分解同构类。
计数另用一个不枚举表示的公式。对每一对换基矩阵及每一组非平凡直和分拆，
只需求出单箭头满足相应线性方程的空间维数。箭头数 n 只出现在指数中。
统计的是在 K 上不可分解的表示，涵盖总维数 s 的全部向量，包括两个端点。
-/

namespace OMA.S_mo_288838_c2

noncomputable section

abbrev V (K : Type) (d : ℕ) := Fin d → K
abbrev Arrow (K : Type) [Field K] (a b : ℕ) := V K a →ₗ[K] V K b
abbrev Rep (K : Type) [Field K] (n a b : ℕ) := Fin n → Arrow K a b
abbrev Base (K : Type) [Field K] (a b : ℕ) :=
  (V K a ≃ₗ[K] V K a) × (V K b ≃ₗ[K] V K b)

variable {K : Type} [Field K] {n a b : ℕ}

def Iso (A B : Rep K n a b) : Prop :=
  ∃ g : Base K a b, ∀ i x, g.2 (A i x) = B i (g.1 x)

/-- 两顶点各自的直和分解，两个表示直和项都须非零。 -/
abbrev Split (K : Type) [Field K] (a b : ℕ) :=
  {d : (Submodule K (V K a) × Submodule K (V K b)) ×
       (Submodule K (V K a) × Submodule K (V K b)) //
    IsCompl d.1.1 d.2.1 ∧ IsCompl d.1.2 d.2.2 ∧ d.1 ≠ ⊥ ∧ d.2 ≠ ⊥}

def Respects (d : Split K a b) (f : Arrow K a b) : Prop :=
  (∀ x ∈ d.val.1.1, f x ∈ d.val.1.2) ∧ (∀ x ∈ d.val.2.1, f x ∈ d.val.2.2)

def Indecomp (A : Rep K n a b) : Prop :=
  0 < a + b ∧ ∀ d : Split K a b, ¬ ∀ i, Respects d (A i)

abbrev IndecRep (K : Type) [Field K] (n a b : ℕ) :=
  {A : Rep K n a b // Indecomp A}

def Classes (K : Type) [Field K] (n a b : ℕ) :=
  Quot (fun A B : IndecRep K n a b => Iso B.val A.val)

def classOf (A : IndecRep K n a b) : Classes K n a b :=
  Quot.mk (fun C D : IndecRep K n a b => Iso D.val C.val) A

/-- 核约束的索引。向量对属于源空间与靶空间的直和。 -/
abbrev Mark (K : Type) [Field K] (a b : ℕ) := {z : V K a × V K b // z ≠ 0}

abbrev Maps (K : Type) [Field K] (a b : ℕ) := Arrow K a a × Arrow K b b

def Intertwines (T A : Rep K n a b) (p : Maps K a b) : Prop :=
  ∀ i x, p.2 (T i x) = A i (p.1 x)

def Kills (z : Mark K a b) (p : Maps K a b) : Prop :=
  p.1 z.val.1 = 0 ∧ p.2 z.val.2 = 0

/-- 每一项只需计算齐次线性方程组的解数，无可逆性条件。 -/
def profile (A T : Rep K n a b) (D : Finset (Mark K a b)) : ℕ :=
  Nat.card {p : Maps K a b // Intertwines T A p ∧ ∀ z ∈ D, Kills z p}

open Classical in
def labels (K : Type) [Field K] [Fintype K] (n a b : ℕ) :
    Finset (Rep K n a b → Finset (Mark K a b) → ℕ) :=
  letI : Fintype (Arrow K a b) := FunLike.fintype _
  (Finset.univ.filter (Indecomp (K := K) (n := n) (a := a) (b := b))).image profile

def triple (X Y : Arrow K a a) : Rep K 3 a a :=
  ![LinearMap.id, X, Y]

/-- 两算子没有共同的非平凡不变直和分解，即相应的自由代数模不可分解。 -/
def PairIndecomp (X Y : Arrow K a a) : Prop :=
  0 < a ∧ ∀ L M : Submodule K (V K a), IsCompl L M →
    (∀ x ∈ L, X x ∈ L ∧ Y x ∈ L) → (∀ x ∈ M, X x ∈ M ∧ Y x ∈ M) →
    L = ⊥ ∨ M = ⊥

/-- 固定换基与分拆后，单个箭头可取值的线性空间。 -/
def constraints (g : Base K a b) (D : Finset (Split K a b)) :
    Submodule K (Arrow K a b) where
  carrier := {f | (∀ x, g.2 (f x) = f (g.1 x)) ∧ ∀ d ∈ D, Respects d f}
  zero_mem' := by
    simp [Respects]
  add_mem' := by
    rintro f h ⟨hf, df⟩ ⟨hh, dh⟩
    refine ⟨fun x => ?_, fun d hd => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · simp only [LinearMap.add_apply, map_add, hf, hh]
    · exact d.val.1.2.add_mem ((df d hd).1 x hx) ((dh d hd).1 x hx)
    · exact d.val.2.2.add_mem ((df d hd).2 x hx) ((dh d hd).2 x hx)
  smul_mem' := by
    rintro c f ⟨hf, df⟩
    refine ⟨fun x => ?_, fun d hd => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · simp only [LinearMap.smul_apply, map_smul, hf]
    · exact d.val.1.2.smul_mem c ((df d hd).1 x hx)
    · exact d.val.2.2.smul_mem c ((df d hd).2 x hx)

open Classical in
/-- Burnside 平均与容斥。分子只用两顶点的可逆矩阵、分拆、单箭头线性方程。 -/
def contribution (K : Type) [Field K] [Fintype K] (n a b : ℕ) : ℤ :=
  letI : Fintype (V K a ≃ₗ[K] V K a) := FunLike.fintype _
  letI : Fintype (V K b ≃ₗ[K] V K b) := FunLike.fintype _
  if 0 < a + b then
    (∑ g : Base K a b, ∑ D ∈ (Finset.univ : Finset (Split K a b)).powerset,
      (-1 : ℤ) ^ D.card * (Fintype.card K : ℤ) ^ (Module.finrank K (constraints g D) * n))
        / (Nat.card (Base K a b) : ℤ)
  else 0

def total (K : Type) [Field K] (n s : ℕ) : ℕ :=
  Nat.card (Σ i : Fin (s + 1), Classes K n i.val (s - i.val))

theorem main : ∀ (K : Type) [Field K] [Fintype K],
    (∀ (a b : ℕ) (X Y : Arrow K a a) (U W : Arrow K b b) (p r : Arrow K a b),
      (∀ i x, r (triple X Y i x) = triple U W i (p x)) ↔
        r = p ∧ (∀ x, p (X x) = U (p x)) ∧ (∀ x, p (Y x) = W (p x))) ∧
    (∀ (a : ℕ) (X Y U W : Arrow K a a),
      Iso (triple X Y) (triple U W) ↔
        ∃ e : V K a ≃ₗ[K] V K a, (∀ x, e (X x) = U (e x)) ∧ (∀ x, e (Y x) = W (e x))) ∧
    (∀ (a : ℕ) (X Y : Arrow K a a), Indecomp (triple X Y) ↔ PairIndecomp X Y) ∧
    ∀ n : ℕ, 2 ≤ n →
      (∀ (a b : ℕ) (A B : Rep K n a b), profile A = profile B ↔ Iso A B) ∧
      (∀ a b : ℕ, ∃ e : Classes K n a b ≃ ↥(labels K n a b),
        ∀ A : IndecRep K n a b, (e (classOf A)).val = profile A.val) ∧
      ∀ s : ℕ, Finite (Σ i : Fin (s + 1), Classes K n i.val (s - i.val)) ∧
        (total K n s : ℤ) = ∑ i : Fin (s + 1), contribution K n i.val (s - i.val) := by
  sorry

end

end OMA.S_mo_288838_c2
