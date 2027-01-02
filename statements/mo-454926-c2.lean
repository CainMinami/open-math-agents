-- corrects: mo-454926
import Mathlib

/-!
# 平坦丛何时能由上方空间的上链实现？

https://mathoverflow.net/questions/454926/differential-graded-modules-and-the-serre-swan-theorem

取 CW 空间的单纯模型。任意单纯集的几何实现是 CW 复形，也可代入空间及连续
映射的奇异单纯集。平坦实向量丛用有限秩局部系统描述，在顶点选取标架。
采用非正规化上链、Alexander–Whitney 右作用
以及右 DG 模的链同伦。允许上方任意单纯映射，不预设其上链模投射或有限生成。

第一部分给出 Serre–Swan 型的全忠实性。平行丛映射与系数上链的 DG 模映射
一一对应，取模同伦后仍如此。第二部分回答原帖末段的实现问题。
实现的充要条件是对偶纤维有一族被平行移动置换的基。充分性由这些基组成的
覆盖给出。必要性即使在允许 DG 模同伦时也成立。
-/

namespace OMA.S_mo_454926_c2
open CategoryTheory Simplicial
noncomputable section

abbrev Cell (X : SSet.{0}) (n : ℕ) := X _⦋n⦌

variable {X Y Z : SSet.{0}} {m n : ℕ}

def cut (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Cell X n) : Cell X m :=
  X.map f.op s

def vertex (s : Cell X n) (i : Fin (n + 1)) : Cell X 0 :=
  cut (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) s

/-- 单形内从顶点 j 到顶点 i 的平行移动。限制相容性与三角形等式表达平坦性。 -/
structure Flat (X : SSet.{0}) (V : Type) [AddCommGroup V] [Module ℝ V] where
  tr : ∀ {n : ℕ}, Cell X n → Fin (n + 1) → Fin (n + 1) → V ≃ₗ[ℝ] V
  refl : ∀ {n : ℕ} (s : Cell X n) i (v : V), tr s i i v = v
  comp : ∀ {n : ℕ} (s : Cell X n) i j k (v : V), tr s i j (tr s j k v) = tr s i k v
  res : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Cell X n) i j,
    tr (cut f s) i j = tr s (f.toOrderHom i) (f.toOrderHom j)

def scalar (X : SSet.{0}) : Flat X ℝ where
  tr _ _ _ := LinearEquiv.refl ℝ ℝ
  refl _ _ _ := rfl
  comp _ _ _ _ _ := rfl
  res _ _ _ _ := rfl

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- 系数放在首顶点，因此第零面项需要平行移动。 -/
def d (L : Flat Y V) (n : ℕ) (b : Cell Y n → V) (s : Cell Y (n+1)) : V :=
  L.tr s 0 1 (b (cut (SimplexCategory.δ 0) s)) +
    ∑ i : Fin (n+1), (-1 : ℝ) ^ (i.val + 1) • b (cut (SimplexCategory.δ i.succ) s)

def front (n m : ℕ) : ⦋n⦌ ⟶ ⦋n+m⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩

def back (n m : ℕ) : ⦋m⦌ ⟶ ⦋n+m⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨n + i.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h n⟩

def cup (p : Y ⟶ X) (n m : ℕ) (b : Cell Y n → V) (a : Cell X m → ℝ)
    (s : Cell Y (n+m)) : V :=
  a (p.app _ (cut (back n m) s)) • b (cut (front n m) s)

/-- 上方空间的系数上链之间的 C*(X;ℝ) 右 DG 模映射。 -/
structure DGMap (p : Y ⟶ X) (L : Flat Y V) (q : Z ⟶ X) (K : Flat Z W) where
  f : ∀ n, (Cell Y n → V) →ₗ[ℝ] (Cell Z n → W)
  chain : ∀ n b, f (n+1) (d L n b) = d K n (f n b)
  act : ∀ n m b a, f (n+m) (cup p n m b a) = cup q n m (f n b) a

def reindex {i j : ℕ} (e : i = j) (b : Cell Y i → V) : Cell Y j → V :=
  e ▸ b

/-- 两个映射之间的右 DG 模同伦。次数为负一，在零次上为零。 -/
def Homotopic (p : Y ⟶ X) (L : Flat Y V) (q : Z ⟶ X) (K : Flat Z W)
    (f g : ∀ n, (Cell Y n → V) → (Cell Z n → W)) : Prop :=
  ∃ h : ∀ n, (Cell Y (n+1) → V) →ₗ[ℝ] (Cell Z n → W),
    (∀ m b a, h m (reindex (Nat.zero_add (m+1)) (cup p 0 (m+1) b a)) = 0) ∧
    (∀ n m b a, h (n+m) (reindex (Nat.succ_add n m) (cup p (n+1) m b a)) = cup q n m (h n b) a) ∧
    (∀ b, f 0 b = g 0 b + h 0 (d L 0 b)) ∧
    (∀ n b, f (n+1) b = g (n+1) b + d K n (h n b) + h (n+1) (d L (n+1) b))

def Retracts {p : Y ⟶ X} {L : Flat Y V} {q : Z ⟶ X} {K : Flat Z W}
    (F : DGMap p L q K) (G : DGMap q K p L) : Prop :=
  Homotopic p L p L (fun n b => G.f n (F.f n b)) (fun _ b => b)

def Parallel (L : Flat X V) (K : Flat X W) (u : Cell X 0 → V →ₗ[ℝ] W) : Prop :=
  ∀ (e : Cell X 1) (v : V),
    u (vertex e 0) (L.tr e 0 1 v) = K.tr e 0 1 (u (vertex e 1) v)

def Correspondence (L : Flat X V) (K : Flat X W) : Prop :=
  (∃ Φ : {u // Parallel L K u} ≃ DGMap (𝟙 X) L (𝟙 X) K,
    ∀ u n b (s : Cell X n), (Φ u).f n b s = u.val (vertex s 0) (b s)) ∧
  (∀ F G : DGMap (𝟙 X) L (𝟙 X) K,
    Homotopic (𝟙 X) L (𝟙 X) K (fun n => F.f n) (fun n => G.f n) ↔ F = G)

def Realized (L : Flat X V) : Prop :=
  ∃ (Y : SSet.{0}) (p : Y ⟶ X) (F : DGMap (𝟙 X) L p (scalar Y))
    (G : DGMap p (scalar Y) (𝟙 X) L), Retracts F G ∧ Retracts G F

/-- 用对偶基的坐标映射表述置换局部系统，不预先指定覆盖。 -/
def Permutation (L : Flat X V) : Prop :=
  ∃ B : Cell X 0 → Set (V →ₗ[ℝ] ℝ),
    (∀ x, Function.Bijective (fun v : V => fun w : B x => w.val v)) ∧
    (∀ (e : Cell X 1) (w : V →ₗ[ℝ] ℝ),
      w ∈ B (vertex e 0) ↔ w.comp (L.tr e 0 1).toLinearMap ∈ B (vertex e 1))

theorem main : ∀ (X : SSet.{0}) (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : Flat X V),
    (∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (K : Flat X W), Correspondence L K) ∧
    (Realized L ↔ Permutation L) := by
  sorry

end
end OMA.S_mo_454926_c2
