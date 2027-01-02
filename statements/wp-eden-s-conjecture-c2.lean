-- corrects: wp-eden-s-conjecture
import Mathlib

/-!
Eden 猜想的全实时间自治流版本。
https://lefttosolve.com/p/wp-eden-s-conjecture
沿用 MarcoPacheco05 的局部维数约定，即有限时间 Kaplan–Yorke 维数的上极限。

坐标同构 e 把相空间标识为实 n 维空间，并指定计算奇异值的欧氏度量。
辅助范数只用于微分、拓扑、有界性和稳定性，这些概念在有限维等价范数下不变。
用右奇异向量坐标 c 表达奇异值分解，避免对重根选取指定的基。
全实时间 C¹ 向量场的流映射可逆且导数可逆，所以正时间的奇异值均为正。
全局吸引子明确非空，吸引性直接要求存在靠近轨迹的吸引子内点。
-/

namespace OMA.S_wp_eden_s_conjecture_c2

open Filter Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

noncomputable def sqLen (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (v : E) : ℝ :=
  ∑ i, (e v i)^2

/-- c 保持欧氏长度，在其坐标下 D 的伸缩因子依次是 exp(t λᵢ)。 -/
def Spectrum (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (D : E →L[ℝ] E) (t : ℝ) (lam : Fin n → ℝ) : Prop :=
  Antitone lam ∧ ∃ c : E ≃ₗ[ℝ] (Fin n → ℝ),
    (∀ v, sqLen e v = sqLen c v) ∧
    ∀ v, sqLen e (D v) = ∑ i, Real.exp (2 * t * lam i) * (c v i)^2

/-- 对降序有限时间指数的部分和作分段线性插值，取非负部分的最右端。 -/
noncomputable def finiteDim (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (D : E →L[ℝ] E) (t : ℝ) : ℝ :=
  sSup (insert 0 {d : ℝ | d ∈ Icc (0 : ℝ) n ∧ ∃ lam : Fin n → ℝ, Spectrum e D t lam ∧
    0 ≤ ∑ i, min 1 (max 0 (d - (i.val : ℝ))) * lam i})

noncomputable def localLyapunovDim (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (φ : ℝ → E → E) (x : E) : ℝ :=
  limsup (fun t : ℝ => finiteDim e (fderiv ℝ (φ t) x) t) atTop

def IsGlobalAttractor (φ : ℝ → E → E) (K : Set E) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ (∀ t : ℝ, 0 ≤ t → φ t '' K = K) ∧
    ∀ B : Set E, Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ y ∈ B, ∃ z ∈ K, dist (φ t y) z < ε

/-- 轨道作为集合的 Lyapunov 稳定性，以到轨道上某点的距离表述。 -/
def Stable (φ : ℝ → E → E) (x : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, (∃ s, dist y (φ s x) < δ) →
    ∀ t : ℝ, 0 ≤ t → ∃ u, dist (φ t y) (φ u x) < ε

def OnUnstablePeriodicOrbit (f : E → E) (φ : ℝ → E → E) (x : E) : Prop :=
  f x ≠ 0 ∧ (∃ T : ℝ, 0 < T ∧ φ T x = x) ∧ ¬ Stable φ x

theorem main :
    ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (f : E → E) (φ : ℝ → E → E) (K : Set E),
      ContDiff ℝ 1 f →
      (∀ x, φ 0 x = x) →
      (∀ s t x, φ (s + t) x = φ s (φ t x)) →
      (∀ t x, HasDerivAt (fun s => φ s x) (f (φ t x)) t) →
      IsGlobalAttractor φ K →
      ∃ x ∈ K, (f x = 0 ∨ OnUnstablePeriodicOrbit f φ x) ∧
        localLyapunovDim e φ x = sSup (localLyapunovDim e φ '' K) := by sorry

end OMA.S_wp_eden_s_conjecture_c2
