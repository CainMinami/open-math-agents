-- corrects: mo-510071
import Mathlib

/-!
# MO 510071，Borel 纤维化的 Serre 谱序列

采用题目评审指定的奇异上同调。原帖把常系数消失当作已知的一般事实，
并没有另加有理无环的假设。这里把 q = 0 也包括在问题中。

使用 Milnor 的可数重 join 模型。BG 与 XG 分别是 EG 和 EG × X 的轨道空间。
在 BG 的奇异单形上用提升到 EG 的标架写局部系数。单形可缩，拉回的主丛平凡，
故可取提升。两个提升相差一个到 G 的连续映射，由全不连通性它为常值。
因此在同一提升中取各个面，已经包括了第零面所需的平行移动。

用 X 上的有理奇异余循环代表纤维上同调类。更换提升时，要求代表元
按 Borel 纤维的坐标变换拉回后只差余边界。所有消失与相等均在相应的
商空间中表达，不要求存在严格等变的余循环代表元。
-/

namespace OMA.S_mo_510071_c2

noncomputable section

structure Weights where
  w : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∃ s : Finset ℕ, (∀ i ∉ s, w i = 0) ∧ ∑ i ∈ s, w i = 1

structure EG (G : Type) where
  t : Weights
  label : ∀ i, 0 < t.w i → G

variable {G X : Type}

def subbasis (G : Type) [TopologicalSpace G] : Set (Set (EG G)) :=
  {s | (∃ (i : ℕ) (U : Set ℝ), IsOpen U ∧ s = {e | e.t.w i ∈ U}) ∨
       (∃ (i : ℕ) (U : Set G), IsOpen U ∧ s = {e | ∃ h, e.label i h ∈ U})}

instance [TopologicalSpace G] : TopologicalSpace (EG G) :=
  TopologicalSpace.generateFrom (subbasis G)

instance [Group G] : MulAction G (EG G) where
  smul g e := ⟨e.t, fun i h => g * e.label i h⟩
  one_smul e := by
    change EG.mk e.t (fun i h => 1 * e.label i h) = e
    simp
  mul_smul g k e := by
    change EG.mk e.t (fun i h => (g * k) * e.label i h) =
      EG.mk e.t (fun i h => g * (k * e.label i h))
    simp only [mul_assoc]

abbrev BG (G : Type) [Group G] := MulAction.orbitRel.Quotient G (EG G)
abbrev XG (G X : Type) [Group G] [MulAction G X] :=
  MulAction.orbitRel.Quotient G (EG G × X)

def base [Group G] (e : EG G) : BG G := Quotient.mk _ e

def borel [Group G] [MulAction G X] : XG G X → BG G :=
  Quotient.lift (fun a : EG G × X => base a.1) (by
    rintro a b ⟨g, rfl⟩
    exact Quotient.sound ⟨g, rfl⟩)

def frame [Group G] [MulAction G X] (e : EG G) (x : X) :
    {z : XG G X // borel z = base e} := ⟨Quotient.mk _ (e, x), rfl⟩

abbrev Simplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))
abbrev Sing (Y : Type) [TopologicalSpace Y] (n : ℕ) := C(Simplex n, Y)

variable [TopologicalSpace X]

def face {n : ℕ} (s : Sing X (n+1)) (i : Fin (n+2)) : Sing X n :=
  s.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

def d {n : ℕ} (a : Sing X n → ℚ) (s : Sing X (n+1)) : ℚ :=
  ∑ i : Fin (n+2), (-1 : ℚ) ^ i.val * a (face s i)

def boundary : (q : ℕ) → (Sing X q → ℚ) → Prop
  | 0, a => ∀ u, a u = 0
  | q+1, a => ∃ b : Sing X q → ℚ, ∀ u, d b u = a u

variable [Group G] [TopologicalSpace G] [MulAction G X]

/-- 将带标架的奇异单形投影到底空间。 -/
def project {n : ℕ} (s : Sing (EG G) n) : Sing (BG G) n :=
  ⟨fun z => base (s z), continuous_quotient_mk'.comp s.continuous⟩

abbrev Representatives (G X : Type) [TopologicalSpace G] [TopologicalSpace X]
    (p q : ℕ) := Sing (EG G) p → Sing X q → ℚ

/-- 在同一底单形上，f 将第一套纤维坐标换成第二套。 -/
def localCochain {p q : ℕ} (a : Representatives G X p q) : Prop :=
  (∀ s u, d (a s) u = 0) ∧
  ∀ s t : Sing (EG G) p, project s = project t →
    ∀ f : C(X, X),
      (∀ x, (frame (t (stdSimplex.vertex 0)) (f x)).val =
            (frame (s (stdSimplex.vertex 0)) x).val) →
      boundary q (fun u => a t (f.comp u) - a s u)

/-- 水平方向是 BG 上带局部系数的奇异余微分。 -/
def horizontal {p q : ℕ} (a : Representatives G X p q) : Representatives G X (p+1) q :=
  fun s u => d (fun t => a t u) s

def vanishes (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] (n q : ℕ) : Prop :=
  ∀ a : Representatives G X (n+1) q, localCochain a →
    (∀ s, boundary q (horizontal a s)) →
    ∃ b : Representatives G X n q, localCochain b ∧
      ∀ s, boundary q (fun u => horizontal b s u - a s u)

/-- 对所有 p = n+1 和 q，E₂^{p,q} = H^p(BG; 𝓗^q(X; ℚ)) 是否为零？ -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [TotallyDisconnectedSpace G]
      (X : Type) [TopologicalSpace X] [ParacompactSpace X]
      [MulAction G X] [ContinuousSMul G X] (n q : ℕ), vanishes G X n q := by
  sorry

end

end OMA.S_mo_510071_c2
