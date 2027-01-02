-- corrects: mo-391422
import Mathlib

/-!
MathOverflow 391422，奇数维 GSpin 的 spin 参数纤维。

取 K = ℚ̄_ℓ，S = K^(2^n)。采用 Clifford 矩阵模型。正交单位向量在 S 上
给出两两反交换的对合矩阵。它们张成的子空间 W 是向量表示在 End(S)
中的实现。奇数维时，乘以中心体积元把向量嵌入偶 Clifford 代数，
在不可约模上只差一个非零标量。偶 Clifford 代数在 S 上即全矩阵代数，
故保持 W 的可逆矩阵群就是 GSpin，spin 是其自然包含。

固定 GL 参数 ρ 后，分类数据是 End(S) 内由上述矩阵关系刻画、且在
ρ 共轭下稳定的子空间，等价关系为 ρ 的中心化子作用。以下用代表元
表述双射的两侧满射性和等价关系。按原帖允许任意连续映射。
-/

namespace OMA.S_mo_391422_c2

noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

def Frame (A : J → Matrix I I K) : Prop :=
  (∀ i, A i * A i = 1) ∧ (∀ i j, i ≠ j → A i * A j = -(A j * A i))

def CliffordPlane (n : ℕ) (W : Submodule K (Matrix I I K)) : Prop :=
  ∃ A : Fin (2*n+1) → Matrix I I K, Frame A ∧ W = Submodule.span K (Set.range A)

def move (g : (Matrix I I K)ˣ) (W : Submodule K (Matrix I I K)) :=
  W.map (LinearMap.mulLeftRight K (g.val, (g⁻¹).val))

abbrev planeAction (K I : Type) [Field K] [Fintype I] [DecidableEq I] :
    MulAction (Matrix I I K)ˣ (Submodule K (Matrix I I K)) where
  smul := move
  one_smul W := by
    have he : LinearMap.mulLeftRight K ((1 : Matrix I I K), (1 : Matrix I I K)) =
        LinearMap.id := by ext X : 1; simp
    change move 1 W = W
    simp [move, he]
  mul_smul a b W := by
    change move (a*b) W = move a (move b W)
    unfold move
    rw [← Submodule.map_comp]
    congr 1
    ext X : 1
    simp [LinearMap.mulLeftRight_apply, mul_assoc]

/-- W 是 Clifford 子空间时，这是奇数维一般旋量群的矩阵模型。 -/
def GSpin (W : Submodule K (Matrix I I K)) : Subgroup (Matrix I I K)ˣ :=
  letI := planeAction K I
  MulAction.stabilizer (Matrix I I K)ˣ W

def spin (W : Submodule K (Matrix I I K)) : GSpin W →* (Matrix I I K)ˣ :=
  (GSpin W).subtype

variable {Γ : Type}

def Conjugates {G : Type} [Group G] (a : G) (φ ρ : Γ → G) : Prop :=
  ∀ γ, ρ γ = a * φ γ * a⁻¹

def Matches (W : Submodule K (Matrix I I K)) (ρ φ : Γ → (Matrix I I K)ˣ)
    (U : Submodule K (Matrix I I K)) : Prop :=
  ∃ a, Conjugates a φ ρ ∧ move a W = U

def StablePlane (n : ℕ) (ρ : Γ → (Matrix I I K)ˣ)
    (U : Submodule K (Matrix I I K)) : Prop :=
  CliffordPlane n U ∧ ∀ γ, move (ρ γ) U = U

def SpinLift [TopologicalSpace Γ] [TopologicalSpace K]
    (W : Submodule K (Matrix I I K)) (ρ : Γ → (Matrix I I K)ˣ) (φ : Γ → GSpin W) : Prop :=
  Continuous φ ∧ ∃ a, Conjugates a (spin W ∘ φ) ρ

theorem main : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), 1 ≤ n →
    (∃ W : Submodule (PadicAlgCl ℓ) (Matrix (Fin (2^n)) (Fin (2^n)) (PadicAlgCl ℓ)),
      CliffordPlane n W) ∧
    ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (ρ : Γ → (Matrix (Fin (2^n)) (Fin (2^n)) (PadicAlgCl ℓ))ˣ), Continuous ρ →
    ∀ W, CliffordPlane n W →
      Module.finrank (PadicAlgCl ℓ) W = 2*n+1 ∧
      (∀ φ, SpinLift W ρ φ → ∃ U, StablePlane n ρ U ∧ Matches W ρ (spin W ∘ φ) U) ∧
      (∀ U, StablePlane n ρ U → ∃ φ, SpinLift W ρ φ ∧ Matches W ρ (spin W ∘ φ) U) ∧
      (∀ φ ψ U V, SpinLift W ρ φ → SpinLift W ρ ψ →
        Matches W ρ (spin W ∘ φ) U → Matches W ρ (spin W ∘ ψ) V →
        ((∃ h : GSpin W, Conjugates h φ ψ) ↔
         ∃ c, (∀ γ, c * ρ γ = ρ γ * c) ∧ move c U = V)) := by sorry

end
end OMA.S_mo_391422_c2
