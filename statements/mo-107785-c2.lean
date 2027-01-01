-- corrects: mo-107785
import Mathlib

/-!
# ZF 中可度量空间的拓扑和
https://mathoverflow.net/questions/107785/in-zf-when-is-a-disjoint-union-of-metrizable-spaces-metrizable

1. 任意族的和可度量化，当且仅当能同时给出各分支的开覆盖列，
使每点的星组成邻域基，且下一级的三个连续步可缩为本级的一步。
由有限链定义的距离使所有保持各级同属关系的自映射都不扩张。
2. 对同一模型空间的任意多个副本，给出仅涉及开覆盖和自同胚的充分条件。
无需指定各副本到模型的同胚，所得度量使分支间的每个同胚都是等距映射。
3. 对原题的可数离散集单点紧化，准确条件是能同时给出递增有限穷尽。
只有这一部分显式传入 ZF 的排中律。

距离用非负 Dedekind 实数的二进有理数严格上切表示。这样可以直接用关系
定义链长的下确界，也能在 Lean 中检查整份证明不依赖选择公理。
-/

namespace OMA.S_mo_107785_c2

/-- d x y n k 表示距离严格小于 k / 2^n。scale 保证同一二进有理数的
不同表示等价，rounded 排除上切有最小元。单位分子的球构成邻域基。 -/
structure Compatible {A : Type} (O : Set A → Prop) (d : A → A → ℕ → ℕ → Prop) : Prop where
  positive : ∀ x y n k, d x y n k → 0 < k
  finite : ∀ x y, ∃ k, d x y 0 k
  up : ∀ x y n k l, d x y n k → k ≤ l → d x y n l
  scale : ∀ x y n k, d x y n k ↔ d x y (n+1) (k+k)
  rounded : ∀ x y n k, d x y n k →
    ∃ j m, m < k * 2^j ∧ d x y (n+j) m
  diag : ∀ x n, d x x n 1
  sep : ∀ x y, (∀ n, d x y n 1) → x = y
  symm : ∀ x y n k, d x y n k → d y x n k
  triangle : ∀ x y z n k l, d x y n k → d y z n l → d x z n (k+l)
  topology : ∀ U, O U ↔ ∀ x ∈ U, ∃ n, ∀ y, d x y n 1 → y ∈ U

def Metrizable {A : Type} (O : Set A → Prop) : Prop :=
  ∃ d, Compatible O d

/-- 拓扑和的开集由它在各分支上的截面决定。 -/
def SumOpen {I : Type} {X : I → Type} (O : ∀ i, Set (X i) → Prop)
    (U : Set (Σ i, X i)) : Prop :=
  ∀ i, O i {x | (⟨i, x⟩ : Σ i, X i) ∈ U}

def Together {A : Type} (V : Set (Set A)) (x y : A) : Prop :=
  ∃ U ∈ V, x ∈ U ∧ y ∈ U

structure Towers {A : Type} (O : Set A → Prop) (C : ℕ → Set (Set A)) : Prop where
  opened : ∀ n U, U ∈ C n → O U
  cover : ∀ n x, ∃ U ∈ C n, x ∈ U
  refine : ∀ n x y z w, Together (C (n+1)) x y → Together (C (n+1)) y z →
    Together (C (n+1)) z w → Together (C n) x w
  basis : ∀ U, O U → ∀ x ∈ U, ∃ n, ∀ y, Together (C n) x y → y ∈ U

def SameMember {I : Type} {X : I → Type} (C : ∀ i, ℕ → Set (Set (X i)))
    (n : ℕ) (p q : Σ i, X i) : Prop :=
  ∃ (i : I) (x y : X i), p = ⟨i,x⟩ ∧ q = ⟨i,y⟩ ∧ Together (C i n) x y

/-- 双射 f 沿原像精确传递开集，即为同胚。 -/
def IsCopy {A B : Type} (s : TopologicalSpace A) (t : TopologicalSpace B) (f : A ≃ B) : Prop :=
  ∀ U, t.IsOpen U ↔ s.IsOpen {x | f x ∈ U}

/-- 纯拓扑充分条件。对任意开覆盖，每点都有一个邻域，使任意自同胚
把该点和邻域中任一点送到某个共同的覆盖元中。这里没有指定距离。 -/
def EquicontinuousAction {A : Type} (t : TopologicalSpace A) : Prop :=
  ∀ V : Set (Set A), (∀ U ∈ V, t.IsOpen U) → (∀ x, ∃ U ∈ V, x ∈ U) →
    ∀ x, ∃ W, t.IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ∀ f : A ≃ A, IsCopy t t f → Together V (f x) (f y)

/-- none 是无穷远点。有限性写作包含于某个有限列表中。
列表始终在各自的存在量词内，不要求同时列举各有限集。 -/
def PlusOpen {S : Type} (U : Set (Option S)) : Prop :=
  none ∈ U → ∃ l : List S, ∀ x, some x ∉ U → x ∈ l

def Exhausts {S : Type} (F : ℕ → Set S) : Prop :=
  (∀ n, ∃ l : List S, ∀ x ∈ F n, x ∈ l) ∧
  (∀ n x, x ∈ F n → x ∈ F (n+1)) ∧
  (∀ x, ∃ n, x ∈ F n)

theorem main :
    (∀ (I : Type) (X : I → Type) (T : ∀ i, TopologicalSpace (X i)),
      (∀ i, Metrizable (T i).IsOpen) →
      ((Metrizable (SumOpen fun i => (T i).IsOpen) ↔
        ∃ C : ∀ i, ℕ → Set (Set (X i)), ∀ i, Towers (T i).IsOpen (C i)) ∧
       ∀ C : ∀ i, ℕ → Set (Set (X i)), (∀ i, Towers (T i).IsOpen (C i)) →
         ∃ d, Compatible (SumOpen fun i => (T i).IsOpen) d ∧
           ∀ f : (Σ i, X i) → (Σ i, X i),
             (∀ n x y, SameMember C n x y → SameMember C n (f x) (f y)) →
             ∀ x y n k, d x y n k → d (f x) (f y) n k)) ∧
    (∀ (M : Type) (t : TopologicalSpace M), Metrizable t.IsOpen → EquicontinuousAction t →
      ∀ (I : Type) (X : I → Type) (T : ∀ i, TopologicalSpace (X i)),
        (∀ i, ∃ f : X i ≃ M, IsCopy (T i) t f) →
        ∃ d, Compatible (SumOpen fun i => (T i).IsOpen) d ∧
          ∀ (i j : I) (f : X i ≃ X j), IsCopy (T i) (T j) f →
            ∀ x y n k, d ⟨i,x⟩ ⟨i,y⟩ n k ↔ d ⟨j,f x⟩ ⟨j,f y⟩ n k) ∧
    ((∀ P : Prop, P ∨ ¬P) →
     ∀ (I : Type) (S : I → Type), (∀ i, ∃ f : S i → ℕ, Function.Injective f) →
      (∀ i, Metrizable (PlusOpen (S := S i))) ∧
      (Metrizable (SumOpen (X := fun i => Option (S i)) fun _ => PlusOpen) ↔
        ∃ F : ∀ i, ℕ → Set (S i), ∀ i, Exhausts (F i))) := by sorry

end OMA.S_mo_107785_c2
