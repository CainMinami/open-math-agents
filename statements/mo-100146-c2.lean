-- corrects: mo-100146
import Mathlib

/-!
原题见 https://mathoverflow.net/questions/100146 （Mark Grant）。
采用未正规化奇异链。零次边界取值于零次链群并恒为零，因此零次余边界群为零。
将积空间的奇异单形沿两个连续投影分别投到 X，再取前面与后面。
用 Alexander–Whitney 公式在积空间上取值，无需假设 Künneth 外积单射。

令 w 是外积上链，B = A ⊗[ℤ] A，D 是低一维的整数链群。
把 B 和 D 直和后加上关系 (w(c), -∂c) = 0 得到 E。
若所有整数闭链的取值为零，则 B 嵌入 E，商为 D/im ∂。
这时仍须检验 B 是否为直和因子，才能检测整数闭链看不到的扩张障碍。
-/

noncomputable section
namespace OMA.S_mo_100146_c2

open CategoryTheory TensorProduct
open scoped Simplicial

abbrev sing (X : Type) [TopologicalSpace X] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

abbrev Chains (S : SSet.{0}) (n : ℕ) := S _⦋n⦌ →₀ ℤ
abbrev Cochains (S : SSet.{0}) (A : Type) [AddCommGroup A] (n : ℕ) :=
  Chains S n →ₗ[ℤ] A

def boundary (S : SSet.{0}) (n : ℕ) : Chains S n →ₗ[ℤ] Chains S (n - 1) :=
  match n with
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ fun s : S _⦋n+1⦌ =>
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • Finsupp.single (S.δ i s) (1 : ℤ)

variable {S : SSet.{0}} {A : Type} [AddCommGroup A] {p q n : ℕ}

def diff (f : Cochains S A n) : Cochains S A (n+1) :=
  f.comp (boundary S (n+1))

def cocycles (S : SSet.{0}) (A : Type) [AddCommGroup A] (n : ℕ) :
    Submodule ℤ (Cochains S A n) :=
  LinearMap.ker (LinearMap.lcomp ℤ A (boundary S (n+1)))

def coboundaries (S : SSet.{0}) (A : Type) [AddCommGroup A] (n : ℕ) :
    Submodule ℤ (Cochains S A n) :=
  LinearMap.range (LinearMap.lcomp ℤ A (boundary S n))

/-- 闭上链群对余边界取商。S = sing X 时得到 X 的奇异上同调。 -/
abbrev H (S : SSet.{0}) (A : Type) [AddCommGroup A] (n : ℕ) :=
  (cocycles S A n) ⧸ ((coboundaries S A n).comap (cocycles S A n).subtype)

def cl (f : Cochains S A n) (hf : diff f = 0) : H S A n :=
  Submodule.Quotient.mk (⟨f, hf⟩ : cocycles S A n)

/-- 连续顶点段，起点 a，终点 a + p。 -/
def segment (a p n : ℕ) (h : a + p ≤ n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨a + i.val, by omega⟩,
    fun _ _ hij => Nat.add_le_add_left hij a⟩

def cross {T : SSet.{0}} (π₁ π₂ : T ⟶ S) (f : Cochains S A p) (g : Cochains S A q)
    (h : p + q = n) :
    Cochains T (A ⊗[ℤ] A) n :=
  Finsupp.linearCombination ℤ fun s : T _⦋n⦌ =>
    f (Finsupp.single (S.map (segment 0 p n (by omega)).op (π₁.app _ s)) 1) ⊗ₜ[ℤ]
    g (Finsupp.single (S.map (segment p q n h.le).op (π₂.app _ s)) 1)

def square {X : Type} [TopologicalSpace X] (f : Cochains (sing X) A n) :
    Cochains (sing (X × X)) (A ⊗[ℤ] A) (n+n) :=
  cross (TopCat.toSSet.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩))
    (TopCat.toSSet.map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)) f f rfl

def relations (w : Cochains S A n) : Submodule ℤ (A × Chains S (n-1)) :=
  LinearMap.range (w.prod (-boundary S n))

def coeffMap (w : Cochains S A n) : A →ₗ[ℤ] (A × Chains S (n-1)) ⧸ relations w :=
  (relations w).mkQ.comp (LinearMap.inl ℤ A (Chains S (n-1)))

/-- 对任一非零类的代表元给出充要判据，同时断言外积为闭上链且所得类与代表无关。
最后一项给出可用单条模 m 闭链验证的充分条件。 -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
      [Topology.CWComplex.Finite (Set.univ : Set X)] (A : Type) [AddCommGroup A]
      (k : ℕ) (f : Cochains (sing X) A k) (hf : diff f = 0), cl f hf ≠ 0 →
    ∃ hw : diff (square f) = 0,
      (∀ (g : Cochains (sing X) A k) (hg : diff g = 0), cl g hg = cl f hf →
        ∃ hv : diff (square g) = 0, cl (square g) hv = cl (square f) hw) ∧
      (cl (square f) hw ≠ 0 ↔
        (∃ c, boundary (sing (X × X)) (k+k) c = 0 ∧ square f c ≠ 0) ∨
        ¬ ∃ U, IsCompl (LinearMap.range (coeffMap (square f))) U) ∧
      (∀ (m : ℕ) (c : Chains (sing (X × X)) (k+k)),
        (∃ b : Chains (sing (X × X)) (k+k-1), boundary (sing (X × X)) (k+k) c = m • b) →
        (¬ ∃ a : A ⊗[ℤ] A, square f c = m • a) → cl (square f) hw ≠ 0) := by
  sorry

end OMA.S_mo_100146_c2
