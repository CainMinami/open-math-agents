-- corrects: mo-289096
import Mathlib

/-!
MathOverflow 289096（含第二次编辑） https://mathoverflow.net/questions/289096

交替多线性映射表示外幂上的线性映射。商空间只取向量空间商，微分在原 Lie 代数上
按首个变量递归展开。插入条件同时约束上链和它的微分，给出的无穷小等变性对应
所有变量上的对角作用。各情形得到的复形 K 在次数 q 的上同调为 cohomology K q。

群版本分别给出两组充分条件。代数版本使用有限维轨道坐标和代数对偶测试，
无须在系数空间上指定拓扑。赋范版本使用连续上链和轨道导数，不要求在自同构群上
选取流形结构。两者都明确指定 Lie(H) 在原 Lie 代数中的嵌入，并要求群作用延拓
伴随作用。最后的矩阵例子单独回答原帖关于单个括号关系的追问。
-/

open scoped Manifold Matrix.Norms.Operator
open Function

namespace OMA.S_mo_289096_c2

noncomputable section

abbrev Raw (V M : Type) (n : ℕ) := (Fin n → V) → M
abbrev Alt (V M : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]
    (n : ℕ) := V [⋀^Fin n]→ₗ[ℝ] M

variable {L M : Type} [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] {n : ℕ}

def form (f : Raw L M n) : Prop := ∃ a : Alt L M n, ⇑a = f

def ins (x : L) (f : Raw L M (n+1)) : Raw L M n := fun v => f (Matrix.vecCons x v)

def act (x : L) (f : Raw L M n) : Raw L M n := fun v =>
  ⁅x, f v⁆ - ∑ i, f (update v i ⁅x, v i⁆)

def d : (q : ℕ) → Raw L M q → Raw L M (q+1)
  | 0, f => fun v => ⁅v 0, f (Fin.tail v)⁆
  | q+1, f => fun v => act (v 0) f (Fin.tail v) - d q (ins (v 0) f) (Fin.tail v)

abbrev Q (k : LieSubalgebra ℝ L) := L ⧸ k.toSubmodule

def horizontal (k : LieSubalgebra ℝ L) (f : Raw L M n) : Prop :=
  ∀ (v : Fin n → L) (i : Fin n), v i ∈ k → f v = 0

def basic (k : LieSubalgebra ℝ L) (f : Raw L M n) : Prop :=
  form f ∧ horizontal k f ∧ horizontal k (d n f)

def diagonal (k : LieSubalgebra ℝ L) (b : k → Module.End ℝ (Q k))
    (a : Alt (Q k) M n) : Prop :=
  ∀ (y : k) (v : Fin n → Q k), ⁅(y : L), a v⁆ = ∑ i, a (update v i (b y (v i)))

def equivariant {H V : Type} [Group H] [AddCommGroup V] [Module ℝ V]
    (A : H →* Module.End ℝ V) (B : H →* Module.End ℝ M) (f : Raw V M n) : Prop :=
  ∀ (g : H) (v : Fin n → V), f (A g ∘ v) = B g (f v)

/-- 上链子空间及其微分，要求微分等于 Chevalley–Eilenberg 微分的限制。 -/
structure Complex (L M : Type) [LieRing L] [AddCommGroup M] [Module ℝ M]
    [LieRingModule L M] where
  C : ∀ q : ℕ, Submodule ℝ (Raw L M q)
  δ : ∀ q, C q →ₗ[ℝ] C (q+1)
  restrict : ∀ q (f : C q), (δ q f).val = d q f.val
  square : ∀ q (f : C q), δ (q+1) (δ q f) = 0

def cyclesModulo {X : Type} [AddCommGroup X] [Module ℝ X] (Z B : Submodule ℝ X) :=
  (↥Z) ⧸ (B.comap Z.subtype)

def cohomology (K : Complex L M) : ℕ → Type
  | 0 => LinearMap.ker (K.δ 0)
  | q+1 => cyclesModulo (LinearMap.ker (K.δ (q+1))) (LinearMap.range (K.δ q))

class NormedLie (V : Type) extends LieRing V, NormedAddCommGroup V, LieAlgebra ℝ V,
    NormedSpace ℝ V

section GroupCase
variable {V W E H : Type} [NormedLie V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [LieRingModule V W] [LieModule ℝ V W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ⊤ H]

/-- 通过单位元的曲线实现每个切向量，两种轨道导数分别给出括号作用和系数作用。 -/
structure Compatible (k : LieSubalgebra ℝ V)
    (e : GroupLieAlgebra 𝓘(ℝ, E) H ≃ₗ⁅ℝ⁆ k)
    (A : H →* Module.End ℝ V) (B : H →* Module.End ℝ W) : Prop where
  bracket : ∀ g x y, A g ⁅x,y⁆ = ⁅A g x, A g y⁆
  intertwine : ∀ g x m, B g ⁅x,m⁆ = ⁅A g x, B g m⁆
  adjoint : ∀ g y, A g (e y : V) =
    (e (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : H => g * h * g⁻¹) 1 y) : V)
  orbits : ∀ y, ∃ c : ℝ → H, c 0 = 1 ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = y ∧
    (∀ x, HasDerivAt (fun t => A (c t) x) ⁅(e y : V), x⁆ 0) ∧
    (∀ m, HasDerivAt (fun t => B (c t) m) ⁅(e y : V), m⁆ 0)
  continuousBracket : Continuous (fun z : V × V => ⁅z.1,z.2⁆)
  continuousAction : Continuous (fun z : V × W => ⁅z.1,z.2⁆)

def groupBasic (k : LieSubalgebra ℝ V) (A : H →* Module.End ℝ V)
    (B : H →* Module.End ℝ W) (f : Raw V W n) : Prop :=
  form f ∧ Continuous f ∧ horizontal k f ∧ equivariant A B f

/-- 每个切方向上，Lie 代数元素的轨道沿所选曲线有可微的有限维坐标。
对系数轨道只需逐个检验线性泛函的导数。 -/
structure AlgebraicActions (k : LieSubalgebra ℝ L)
    (e : GroupLieAlgebra 𝓘(ℝ, E) H ≃ₗ⁅ℝ⁆ k)
    (A : H →* Module.End ℝ L) (B : H →* Module.End ℝ M) : Prop where
  bracket : ∀ g x y, A g ⁅x,y⁆ = ⁅A g x, A g y⁆
  intertwine : ∀ g x m, B g ⁅x,m⁆ = ⁅A g x, B g m⁆
  adjoint : ∀ g y, A g (e y : L) =
    (e (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : H => g * h * g⁻¹) 1 y) : L)
  orbits : ∀ y, ∃ c : ℝ → H, c 0 = 1 ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = y ∧
    (∀ x, ∃ (r : ℕ) (u : (Fin r → ℝ) →ₗ[ℝ] L)
      (p : ℝ → Fin r → ℝ) (w : Fin r → ℝ), HasDerivAt p w 0 ∧
        (∀ t, u (p t) = A (c t) x) ∧ u w = ⁅(e y : L), x⁆) ∧
    (∀ m (ℓ : Module.Dual ℝ M), HasDerivAt (fun t => ℓ (B (c t) m)) (ℓ ⁅(e y : L), m⁆) 0)

def algebraicBasic (k : LieSubalgebra ℝ L) (A : H →* Module.End ℝ L)
    (B : H →* Module.End ℝ M) (f : Raw L M n) : Prop :=
  form f ∧ horizontal k f ∧ equivariant A B f

end GroupCase

scoped instance (X : Type) [AddCommGroup X] [Module ℝ X] :
    LieRing (Module.End ℝ X) := LieRing.ofAssociativeRing

abbrev MatrixLie := Matrix (Fin 5) (Fin 5) ℝ

scoped instance : LieRing MatrixLie := LieRing.ofAssociativeRing
scoped instance : LieAlgebra ℝ MatrixLie := LieAlgebra.ofAssociativeAlgebra
private abbrev normedTopology (E : Type) [NormedAddCommGroup E] : TopologicalSpace E :=
  inferInstance

scoped instance (priority := 2000) : TopologicalSpace MatrixLie :=
  normedTopology MatrixLie
scoped instance (priority := 2000) (h : LieSubalgebra ℝ MatrixLie) : TopologicalSpace h :=
  normedTopology h

theorem main :
    (∀ (L M : Type) [LieRing L] [LieAlgebra ℝ L] [AddCommGroup M] [Module ℝ M]
      [LieRingModule L M] [LieModule ℝ L M] (k : LieSubalgebra ℝ L),
      (∀ x y, k.toSubmodule.mkQ x = k.toSubmodule.mkQ y ↔ x - y ∈ k) ∧
      (∃ b : k →ₗ⁅ℝ⁆ Module.End ℝ (Q k),
        (∀ y x, b y (k.toSubmodule.mkQ x) = k.toSubmodule.mkQ ⁅(y : L), x⁆) ∧
        ∀ n (f : Raw L M n), basic k f ↔
          ∃! a : Alt (Q k) M n, ⇑(a.compLinearMap k.toSubmodule.mkQ) = f ∧ diagonal k b a) ∧
      ∃ K : Complex L M, ∀ n (f : Raw L M n), f ∈ K.C n ↔ basic k f) ∧
    (∀ (L M E H : Type) [LieRing L] [LieAlgebra ℝ L] [AddCommGroup M] [Module ℝ M]
      [LieRingModule L M] [LieModule ℝ L M]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ⊤ H]
      (k : LieSubalgebra ℝ L) (e : GroupLieAlgebra 𝓘(ℝ, E) H ≃ₗ⁅ℝ⁆ k)
      (A : H →* Module.End ℝ L) (B : H →* Module.End ℝ M), AlgebraicActions k e A B →
      (∃ R : H →* Module.End ℝ (Q k),
        (∀ g x, R g (k.toSubmodule.mkQ x) = k.toSubmodule.mkQ (A g x)) ∧
        ∀ n (f : Raw L M n), algebraicBasic k A B f ↔
          ∃! a : Alt (Q k) M n, ⇑(a.compLinearMap k.toSubmodule.mkQ) = f ∧ equivariant R B a) ∧
      (∀ n (f : Raw L M n), algebraicBasic k A B f → basic k f) ∧
      ∃ K : Complex L M, ∀ n (f : Raw L M n), f ∈ K.C n ↔ algebraicBasic k A B f) ∧
    (∀ (V W E H : Type) [NormedLie V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [LieRingModule V W] [LieModule ℝ V W]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ⊤ H]
      (k : LieSubalgebra ℝ V) (e : GroupLieAlgebra 𝓘(ℝ, E) H ≃ₗ⁅ℝ⁆ k)
      (A : H →* Module.End ℝ V) (B : H →* Module.End ℝ W), Compatible k e A B →
      (∃ R : H →* Module.End ℝ (Q k),
        (∀ g x, R g (k.toSubmodule.mkQ x) = k.toSubmodule.mkQ (A g x)) ∧
        ∀ n (f : Raw V W n), groupBasic k A B f ↔ Continuous f ∧
          ∃! a : Alt (Q k) W n, ⇑(a.compLinearMap k.toSubmodule.mkQ) = f ∧ equivariant R B a) ∧
      (∀ n (f : Raw V W n), groupBasic k A B f → basic k f) ∧
      ∃ K : Complex V W, ∀ n (f : Raw V W n), f ∈ K.C n ↔ groupBasic k A B f) ∧
    (∃ (h : LieSubalgebra ℝ MatrixLie)
      (ρ : h → MatrixLie ≃ₗ⁅ℝ⁆ MatrixLie)
      (e : AddGroupLieAlgebra 𝓘(ℝ, h) h ≃ₗ⁅ℝ⁆ h),
      FiniteDimensional ℝ h ∧
      (∀ v, e v = NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : h) v) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ a b x, ρ (a + b) x = ρ a (ρ b x)) ∧
      (∀ a (b : h), ρ a (b : MatrixLie) = (b : MatrixLie)) ∧
      ContDiff ℝ ⊤ (fun p : h × MatrixLie => ρ p.1 p.2) ∧
      (∀ (x : MatrixLie) (v : AddGroupLieAlgebra 𝓘(ℝ, h) h),
        mfderiv 𝓘(ℝ, h) 𝓘(ℝ, MatrixLie) (fun a => ρ a x) 0 v =
          ⁅(e v : MatrixLie), x⁆) ∧
      ¬ IsTrans MatrixLie (fun x y : MatrixLie => ∃ a : h, ∃ z : MatrixLie,
        x - y = ⁅(a : MatrixLie), z⁆)) := by
  sorry

end
end OMA.S_mo_289096_c2
