-- corrects: mo-337009
import Mathlib

namespace OMA.S_mo_337009_c2

/-!
原题见 https://mathoverflow.net/questions/337009 。

采用约化拟射影簇的经典复点描述。齐次坐标代表不必连续，但在覆盖 X 的标准
射影开集上，归一化坐标给出通常拓扑下的嵌入，像为 Zariski 局部闭集，
D 的像在其中为 Zariski 闭集。局部全纯参数及其可延拓到环境开集的全纯逆映射
刻画光滑性。对光滑复代数簇，通常拓扑下的连通性等价于代数不可约性。
-/

noncomputable section

variable {X : Type} [TopologicalSpace X] {m : ℕ}

def patch (v : X → Fin m → ℂ) (i : Fin m) : Set X := {x | v x i ≠ 0}

def coord (v : X → Fin m → ℂ) (i : Fin m) (x : X) : Fin m → ℂ :=
  fun j => v x j / v x i

def algebraic (S : Set (Fin m → ℂ)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin m) ℂ), ∀ w, w ∈ S ↔ ∀ p ∈ P, MvPolynomial.eval w p = 0

def projectiveChart (v : X → Fin m → ℂ) (D : Set X) (i : Fin m) : Prop :=
  IsOpen (patch v i) ∧
  Topology.IsEmbedding (fun x : patch v i => coord v i x.val) ∧
  ∃ A B C : Set (Fin m → ℂ), algebraic A ∧ algebraic B ∧ algebraic C ∧
    coord v i '' patch v i = A \ B ∧
    ∀ x ∈ patch v i, x ∈ D ↔ coord v i x ∈ C

abbrev Model (n : ℕ) := ℂ × (Fin n → ℂ)

/-- 复维数为 n + 1。在 D 上各点附近，第一个复参数的零集恰好给出 D。
在其余点附近，选取与 D 不交的坐标邻域。 -/
def adapted (v : X → Fin m → ℂ) (D : Set X) (n : ℕ) (x : X) (i : Fin m)
    (U : Set (Model n)) (f : Model n → Fin m → ℂ) : Prop :=
  x ∈ patch v i ∧ IsOpen U ∧ 0 ∈ U ∧ f 0 = coord v i x ∧ DifferentiableOn ℂ f U ∧
  ∃ (V : Set (Fin m → ℂ)) (g : (Fin m → ℂ) → Model n),
    IsOpen V ∧ DifferentiableOn ℂ g V ∧
    Set.MapsTo f U (V ∩ coord v i '' patch v i) ∧
    Set.MapsTo g (V ∩ coord v i '' patch v i) U ∧
    Set.LeftInvOn g f U ∧ Set.LeftInvOn f g (V ∩ coord v i '' patch v i) ∧
    ∀ u ∈ U, f u ∈ coord v i '' (patch v i ∩ D) ↔ x ∈ D ∧ u.1 = 0

def logSmoothPair (v : X → Fin m → ℂ) (D : Set X) (n : ℕ) : Prop :=
  ConnectedSpace X ∧ IsConnected D ∧
  ∀ x : X, ∃ i U f, projectiveChart v D i ∧ adapted v D n x i U f

def inclusion (D : Set X) : C(↥(Dᶜ), X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- 从基点走到横截圆盘的边界，沿正向绕行一周，再原路返回。 -/
def meridian (v : X → Fin m → ℂ) (D : Set X) (n : ℕ) (b : ↥(Dᶜ))
    (a : FundamentalGroup ↥(Dᶜ) b) : Prop :=
  ∃ (x : X) (i : Fin m) (U : Set (Model n)) (f : Model n → Fin m → ℂ)
    (r : ℝ) (y : ↥(Dᶜ)) (p : Path b y) (q : Path y y),
    x ∈ D ∧ projectiveChart v D i ∧ adapted v D n x i U f ∧ 0 < r ∧
    (∀ z : ℂ, ‖z‖ ≤ r → (z, 0) ∈ U) ∧
    (∀ t, (q t).val ∈ patch v i ∧ coord v i (q t).val =
      f (r * Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ)), 0)) ∧
    a = FundamentalGroup.fromPath (.mk ((p.trans q).trans p.symm))

/-- 包含映射诱导的基本群同态是否为满射，且其核是否恰为绕行环路生成的循环子群？ -/
theorem main : ∀ (X : Type) [TopologicalSpace X] (m n : ℕ) (v : X → Fin m → ℂ)
    (D : Set X), logSmoothPair v D n → ∀ b : ↥(Dᶜ),
    Function.Surjective (FundamentalGroup.map (inclusion D) b) ∧
    ∃ h : Multiplicative ℤ →* FundamentalGroup ↥(Dᶜ) b,
      meridian v D n b (h (Multiplicative.ofAdd 1)) ∧
      (FundamentalGroup.map (inclusion D) b).ker = h.range := by sorry

end
end OMA.S_mo_337009_c2
