-- corrects: mo-356405
import Mathlib

/-!
# 余单纯空间塔的全化与 Mittag-Leffler 判据

https://mathoverflow.net/questions/356405

回答原题所问的充分条件。用拓扑单形上的自然映射族表示 Tot，直接在
基点回路空间中用路径表示同伦，因而无需选取同伦群的加法，也包含 π₀。
显式列出所用的两种 Reedy 提升性质，即逐维延拓和部分匹配映射的相对方形提升。
收敛方面仅用每一层骨架过滤的分离性，允许无限过滤。
有限截断的消去不需要像稳定性。整个塔的消去则恰好等价于像稳定性。
-/

namespace OMA.S_mo_356405_c2
open CategoryTheory SimplexCategory
open scoped Simplicial unitInterval

structure Tower where
  X : ℕᵒᵖ ⥤ CosimplicialObject TopCat.{0}
  pt : ∀ s : ℕ, ∀ n : ℕ, (X.obj (.op s)).obj ⦋n⦌
  natural : ∀ (s m n : ℕ) (a : ⦋m⦌ ⟶ ⦋n⦌),
    (X.obj (.op s)).map a (pt s m) = pt s n
  based : ∀ {s t : ℕ} (h : s ≤ t) (n : ℕ),
    (X.map (homOfLE h).op).app ⦋n⦌ (pt t n) = pt s n

variable (T : Tower)

abbrev space (s n : ℕ) := (T.X.obj (.op s)).obj ⦋n⦌
abbrev down {s t : ℕ} (h : s ≤ t) (n : ℕ) : C(space T t n, space T s n) :=
  ((T.X.map (homOfLE h).op).app ⦋n⦌).hom

abbrev Disk (d n : ℕ) := (Fin d → I) × toTop₀.obj ⦋n⦌
abbrev Family (s d : ℕ) := ∀ n : ℕ, C(Disk d n, space T s n)

def BasedAt (s d n : ℕ) (f : C(Disk d n, space T s n)) : Prop :=
  ∀ z : Disk d n, z.1 ∈ Cube.boundary (Fin d) → f z = T.pt s n

def Commutes (s d i j : ℕ) (f : C(Disk d i, space T s i))
    (g : C(Disk d j, space T s j)) : Prop :=
  ∀ (a : ⦋i⦌ ⟶ ⦋j⦌) (z : Disk d i),
    (T.X.obj (.op s)).map a (f z) = g (z.1, toTop₀.map a z.2)

/-- 与所有低维的映射交换即足够，非恒等的同维自映射都经过低维分解。 -/
def Coherent (s d : ℕ) (f : Family T s d) (n : ℕ) : Prop :=
  BasedAt T s d n (f n) ∧ ∀ i < n,
    Commutes T s d i n (f i) (f n) ∧ Commutes T s d n i (f n) (f i)

/-- Ωᵈ Tot 的伴随模型，使用紧开拓扑的乘积子空间。 -/
abbrev TotLoops (s d : ℕ) := {f : Family T s d // ∀ n, Coherent T s d f n}

noncomputable def center (s d : ℕ) : TotLoops T s d :=
  ⟨fun n => ContinuousMap.const _ (T.pt s n), fun n =>
    ⟨fun _ _ => rfl, fun i _ =>
      ⟨fun a _ => T.natural s i n a, fun a _ => T.natural s n i a⟩⟩⟩

noncomputable def push (d : ℕ) {s t : ℕ} (h : s ≤ t) (f : TotLoops T t d) : TotLoops T s d :=
  ⟨fun n => (down T h n).comp (f.val n), by
    intro n
    constructor
    · intro z hz
      exact (congrArg (down T h n) ((f.property n).1 z hz)).trans (T.based h n)
    · intro i hi
      constructor
      · intro a z
        exact ((T.X.map (homOfLE h).op).naturality_apply a (f.val i z)).symm.trans
          (congrArg (down T h n) (((f.property n).2 i hi).1 a z))
      · intro a z
        exact ((T.X.map (homOfLE h).op).naturality_apply a (f.val n z)).symm.trans
          (congrArg (down T h i) (((f.property n).2 i hi).2 a z))⟩

/-- 通过前 n 个余单纯维度的基点同伦。 -/
def Through (s d : ℕ) (f : TotLoops T s d) (n : ℕ) (H : I → Family T s d) : Prop :=
  ∀ i < n, Continuous (fun u => H u i) ∧ H 0 i = f.val i ∧ ∀ u, Coherent T s d (H u) i

/-- Reedy 提升条件在本题所需的形式。给定低维同伦和初始提升，
沿下一维的匹配映射作相对盘的同伦提升，保留已经指定的所有面。 -/
def ReedyLifting (s : ℕ) : Prop :=
  ∀ (d n : ℕ) (f : TotLoops T s d) (H : I → Family T s d),
    Through T s d f n H → ∃ K : I → Family T s d,
      Through T s d f (n+1) K ∧ ∀ i < n, ∀ u, K u i = H u i

def Normal (s n : ℕ) (x : space T s n) : Prop :=
  ∀ i < n, ∀ a : ⦋n⦌ ⟶ ⦋i⦌, (T.X.obj (.op s)).map a x = T.pt s i

/-- Iᵈ × Δⁿ 的边界由立方体边界和所有低维面组成。 -/
def Rim (d n : ℕ) (z : Disk d n) : Prop :=
  z.1 ∈ Cube.boundary (Fin d) ∨
    ∃ i < n, ∃ (a : ⦋i⦌ ⟶ ⦋n⦌) (y : toTop₀.obj ⦋i⦌), toTop₀.map a y = z.2

/-- 前 k 个余退化映射的值相同，即在部分匹配对象中有相同的像。 -/
def Agree (s n k : ℕ) (x y : space T s (n+1)) : Prop :=
  ∀ j : Fin (n+1), j.val < k →
    (T.X.obj (.op s)).map (SimplexCategory.σ j) x =
    (T.X.obj (.op s)).map (SimplexCategory.σ j) y

abbrev Cell (s d n : ℕ) := C(Disk d n, space T s n)

def Rel (s d n : ℕ) (x : Cell T s d n) : Prop :=
  ∀ z, Rim d n z → x z = T.pt s n

/-- 部分匹配映射的相对提升性质。W 给出底空间中方形的匹配数据，
要求把三条边上的指定提升延拓到方形，始终固定盘的边界。
只需底空间方形本身已有某个提升 W 的情形。 -/
def MatchingLifting (s : ℕ) : Prop :=
  ∀ (d n k : ℕ), k ≤ n+1 →
    ∀ (W : C(I × I, Cell T s d (n+1))) (a b c : C(I, Cell T s d (n+1))),
    a 0 = b 1 → a 1 = c 1 →
    (∀ q, Rel T s d (n+1) (W q)) →
    (∀ v, Rel T s d (n+1) (a v)) → (∀ v, Rel T s d (n+1) (b v)) →
    (∀ v, Rel T s d (n+1) (c v)) →
    (∀ v z, Agree T s n k (a v z) (W (1,v) z)) →
    (∀ v z, Agree T s n k (b v z) (W (v,0) z)) →
    (∀ v z, Agree T s n k (c v z) (W (v,1) z)) →
    ∃ L : C(I × I, Cell T s d (n+1)),
      (∀ v, L (1,v) = a v) ∧ (∀ v, L (v,0) = b v) ∧ (∀ v, L (v,1) = c v) ∧
      (∀ q, Rel T s d (n+1) (L q)) ∧ ∀ q z, Agree T s n k (L q z) (W q z)

/-- 用盘对 (Iᵈ × Δⁿ, ∂) 表示 π_{d+n}。只需原题逐维假设中的这条对角线。 -/
def LevelProTrivial (d : ℕ) : Prop :=
  ∀ n s : ℕ, ∃ t : ℕ, ∃ h : s ≤ t, ∀ f : C(Disk d n, space T t n),
    (∀ z, Rim d n z → f z = T.pt t n) →
    ∃ H : C(I, C(Disk d n, space T s n)), H 0 = (down T h n).comp f ∧
      H 1 = ContinuousMap.const _ (T.pt s n) ∧ ∀ u z, Rim d n z → H u z = T.pt s n

/-- 骨架过滤，取可在所有低于 p 的维度严格为基点的代表元。 -/
def Filtration (s d p : ℕ) (f : TotLoops T s d) : Prop :=
  ∃ g : TotLoops T s d, Joined f g ∧ ∀ i < p, g.val i = (center T s d).val i

def Separated (d : ℕ) : Prop :=
  ∀ s (f : TotLoops T s d), (∀ p, Filtration T s d p f) → Joined f (center T s d)

/-- 在同伦类上比较像，塔的复合律自动给出反向包含。 -/
def MittagLeffler (d : ℕ) : Prop :=
  ∀ s : ℕ, ∃ t : ℕ, ∃ h : s ≤ t, ∀ u : ℕ, ∀ k : t ≤ u,
    ∀ f : TotLoops T t d, ∃ g : TotLoops T u d,
      Joined (push T d h f) (push T d (h.trans k) g)

def TotProTrivial (d : ℕ) : Prop :=
  ∀ s : ℕ, ∃ t : ℕ, ∃ h : s ≤ t, ∀ f : TotLoops T t d,
    Joined (push T d h f) (center T s d)

theorem main :
    ∀ (A : Tower) (d : ℕ), (∀ s, ReedyLifting A s) → (∀ s, MatchingLifting A s) →
      LevelProTrivial A d →
      (∀ p s : ℕ, ∃ t : ℕ, ∃ h : s ≤ t, ∀ f : TotLoops A t d,
        Filtration A s d p (push A d h f)) ∧
      (Separated A d → (TotProTrivial A d ↔ MittagLeffler A d)) := by sorry

end OMA.S_mo_356405_c2
