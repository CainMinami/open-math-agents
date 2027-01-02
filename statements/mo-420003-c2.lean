-- corrects: mo-420003
import Mathlib

/-!
https://mathoverflow.net/questions/420003

采用复代数簇的齐次坐标描述。用非零锥向量表示射影点，允许任意非零倍数。
底空间为不可约射影簇中有限个标准开集 D₊(fᵢ) 的并。各 fᵢ 次数为正，故这些开集
避开锥顶。光滑性用去顶锥上的 Jacobian 判据表示，即局部定义方程的梯度线性无关。
可将标准开覆盖同时细化到满足此判据且给定向量丛有局部标架。

标准开集的坐标环为齐次局部化的零次部分，故正则函数写作 p / f^k，
其中 p 齐次且次数为 k deg f。交集使用 fᵢ fⱼ。这样的分式与射影点代表元的选取无关。
函数只在相应开集上取值和比较，开集外的值不影响任何条件。

局部自由层以正则过渡矩阵给出，恒等式与余循环条件保证矩阵可逆。
全局截面由满足粘合条件的正则列向量给出。由 Nakayama 引理及凝聚余核的闭点判据，
全局生成性和楔积映射的满射性都可在所有复点的纤维上检验。
秩写为 r + 1，因此选取 r 个全局截面。局部行列式是最高外积在 det E 的诱导标架
下的坐标，更换标架时按 det gᵢⱼ 变换。
-/

namespace OMA.S_mo_420003_c2

open MvPolynomial
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

def cone {n : ℕ} (eqs : Set (Poly n)) (x : Vec n) : Prop :=
  ∀ p ∈ eqs, eval x p = 0

structure SmoothQP (n m : ℕ) where
  eqs : Set (Poly n)
  homogeneous : ∀ p ∈ eqs, ∃ d, p.IsHomogeneous d
  irreducible : ∀ p q : Poly n, (∀ x, cone eqs x → eval x (p * q) = 0) →
    (∀ x, cone eqs x → eval x p = 0) ∨ (∀ x, cone eqs x → eval x q = 0)
  f : Fin m → Poly n
  deg : Fin m → ℕ
  positive : ∀ i, 0 < deg i
  basic : ∀ i, (f i).IsHomogeneous (deg i)
  inhabited : ∃ i x, cone eqs x ∧ eval x (f i) ≠ 0
  smooth : ∀ i, ∃ (c : ℕ) (g : Fin c → Poly n),
    (∀ x, eval x (f i) ≠ 0 → (cone eqs x ↔ ∀ j, eval x (g j) = 0)) ∧
    ∀ x, cone eqs x → eval x (f i) ≠ 0 →
      LinearIndependent ℂ (fun j k => eval x (pderiv k (g j)))

variable {n m r : ℕ}

def chart (B : SmoothQP n m) (i : Fin m) (x : Vec n) : Prop :=
  cone B.eqs x ∧ eval x (B.f i) ≠ 0

def RegularOn (U : Vec n → Prop) (f : Poly n) (d : ℕ) (u : Vec n → ℂ) : Prop :=
  ∃ (k : ℕ) (p : Poly n), p.IsHomogeneous (k * d) ∧
    ∀ x, U x → u x = eval x p / eval x f ^ k

/-- g i j 将标架 j 中的坐标变换到标架 i。 -/
structure BundleData (B : SmoothQP n m) (r : ℕ) where
  g : Fin m → Fin m → Vec n → Matrix (Fin r) (Fin r) ℂ
  regular : ∀ i j a b, RegularOn (fun x => chart B i x ∧ chart B j x)
    (B.f i * B.f j) (B.deg i + B.deg j) (fun x => g i j x a b)
  identity : ∀ i x, chart B i x → g i i x = 1
  cocycle : ∀ i j k x, chart B i x → chart B j x → chart B k x →
    g i j x * g j k x = g i k x

variable {B : SmoothQP n m}

structure H0 (E : BundleData B r) where
  val : Fin m → Vec n → Vec r
  regular : ∀ i a, RegularOn (chart B i) (B.f i) (B.deg i) (fun x => val i x a)
  glue : ∀ i j x, chart B i x → chart B j x →
    val i x = (E.g i j x).mulVec (val j x)

def GloballyGenerated (E : BundleData B r) : Prop :=
  ∀ i x, chart B i x → ∀ v : Vec r, ∃ s : H0 E, s.val i x = v

def wedgeMap {E : BundleData B (r + 1)} (s : Fin r → H0 E)
    (i : Fin m) (x : Vec n) (v : Vec (r + 1)) : ℂ :=
  Matrix.det (Matrix.of (Fin.cons v (fun j => (s j).val i x)))

theorem main : ∀ (n m r : ℕ) (B : SmoothQP n m) (E : BundleData B (r + 1)),
    GloballyGenerated E → ∃ s : Fin r → H0 E,
      ∀ i x, chart B i x → Function.Surjective (wedgeMap s i x) := by sorry

end
end OMA.S_mo_420003_c2
