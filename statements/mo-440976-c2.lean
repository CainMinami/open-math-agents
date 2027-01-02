-- corrects: mo-440976
import Mathlib

namespace OMA.S_mo_440976_c2

noncomputable section

abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev G := Mˣ
abbrev A := ℂˣ

def J : M := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

def s : G :=
  ⟨J, J, by ext i j; fin_cases i <;> fin_cases j <;>
              norm_num [J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply],
           by ext i j; fin_cases i <;> fin_cases j <;>
              norm_num [J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]⟩

def θ : MulAut G := MulAut.conj s

def D (z : A) : M := Matrix.diagonal ![(z : ℂ), (↑z⁻¹ : ℂ), 1]

def a (z : A) : G :=
  ⟨D z, D z⁻¹, by
    rw [D, D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp,
   by
    rw [D, D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp⟩

/-!
采用 Cartan 嵌入 gH ↦ gθ(g)⁻¹，其中 H = G^θ。在分裂环面上这是平方映射，
故 A/(A ∩ H) 的坐标 z 对应原环面参数 t 的平方。特征函数按左乘自变量
的约定记权，改用逆元作用只会反转符号。这里检验的是原题所说的特征函数本身，
同时给出最高权与单一权的区别。参见 MathOverflow 440976 和 Richardson §11。
-/

/-- 对任意环面和有限群，考虑 Cartan 坐标下所有可能的特征函数限制。
甚至允许任意抽象特征和任意函数，故包含所有正则的 Borel 特征函数限制。 -/
def NoEigenGeneration : Prop :=
  ∀ (T W : Type) [CommGroup T] [Group W] [Fintype W] [MulDistribMulAction W T]
    (R : Subalgebra ℂ (T → ℂ)),
    (∀ x : T, ∃ y : T, y ^ 2 = x) →
    (∀ x : T, x ≠ 1 → ∃ p ∈ R, p x ≠ p 1) →
    (∀ w : W, ∀ p ∈ R, (fun x : T => p (w • x)) ∈ R) →
    (∃ (w : W) (x : T), w • x ≠ x) →
    ∀ S : Set (T → ℂ),
      (∀ r ∈ S, ∃ χ : T →* ℂˣ, ∀ t : T, r (t ^ 2) = (χ t : ℂ) * r 1) →
      (↑(Algebra.adjoin ℂ S) : Set (T → ℂ)) ≠
        {p | p ∈ R ∧ ∀ (w : W) (x : T), p (w • x) = p x}

/-- 强于极大性所需的条件。复环面的点群交换，且平方映射满射。 -/
def MaxSplit : Prop :=
  Function.Injective a ∧ a 1 = 1 ∧ (∀ t u, a (t * u) = a t * a u) ∧
  (∀ t, θ (a t) = (a t)⁻¹) ∧
  ∀ B : Subgroup G, (∀ t, a t ∈ B) →
    (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
    (∀ x ∈ B, θ x = x⁻¹) → (∀ x ∈ B, ∃ y ∈ B, y ^ 2 = x) →
    ∀ x ∈ B, ∃ t, a t = x

/-- 限制根由 gl₃ 上的共轭作用定义。 -/
def Root (n : ℤ) : Prop :=
  n ≠ 0 ∧ ∃ X : M, X ≠ 0 ∧ ∀ t : A, D t * X * D t⁻¹ = ((t : ℂ) ^ n) • X

def cartan (g : G) : G := g * (θ g)⁻¹

def entry (i j : Fin 3) (g : G) : ℂ := (cartan g).val i j

/-- Cartan 模型的多项式坐标函数，沿商映射拉回到 GL₃。 -/
def regular : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ {f | ∃ i j, f = entry i j}

def restricts (f : G → ℂ) (r : A → ℂ) : Prop := ∀ t, f (a t) = r (t ^ 2)

def eigen (f : G → ℂ) (n : ℤ) : Prop :=
  ∀ (t : A) (g : G), f (a t * g) = (t : ℂ) ^ n * f g

def littleOrbit (z u : A) : Prop :=
  ∃ h : G, θ h = h ∧ (∀ v, ∃ w, h * a v * h⁻¹ = a w) ∧ h * a z * h⁻¹ = a u

def coord (t : A) : ℂ := t
def recip (t : A) : ℂ := ↑t⁻¹
def laurent : Subalgebra ℂ (A → ℂ) := Algebra.adjoin ℂ {coord, recip}
def invRing : Set (A → ℂ) :=
  {r | r ∈ laurent ∧ ∀ z u, littleOrbit z u → r z = r u}

def orbitSum : A → ℂ := coord + recip
def traceGen (g : G) : ℂ := (cartan g).val.trace - 1

def substitute (r : A → ℂ) (p : Polynomial ℂ) : A → ℂ := fun z => p.eval (r z)

/-- 取 BCₙ 的标准整权格。在对称空间应用中取 Cartan 环面坐标。
各坐标可独立反演，并允许任意置换。 -/
abbrev Torus (n : ℕ) := Fin n → A

def positive {n : ℕ} (i : Fin n) (z : Torus n) : ℂ := z i
def negative {n : ℕ} (i : Fin n) (z : Torus n) : ℂ := ↑(z i)⁻¹
def sums {n : ℕ} (z : Torus n) (i : Fin n) := orbitSum (z i)

def LaurentN (n : ℕ) : Subalgebra ℂ (Torus n → ℂ) :=
  Algebra.adjoin ℂ (Set.range positive ∪ Set.range negative)

def flipAt {n : ℕ} (i : Fin n) (z : Torus n) : Torus n :=
  fun j => if j = i then (z j)⁻¹ else z j

def fixedN (n : ℕ) : Set (Torus n → ℂ) :=
  {f | f ∈ LaurentN n ∧ (∀ i z, f (flipAt i z) = f z) ∧
    ∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z}

/-- 第 k 个基本权 e₁ + ⋯ + eₖ 的轨道和，指标从 0 起算。 -/
def fundamental {n : ℕ} (i : Fin n) (z : Torus n) : ℂ :=
  MvPolynomial.eval (sums z) (MvPolynomial.esymm (Fin n) ℂ (i.val + 1))

def evaluateN {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (z : Torus n) : ℂ :=
  MvPolynomial.eval (fun i => fundamental i z) p

end

/-- 一般障碍及非约化对称空间 GL₃ / (GL₂ × GL₁) 的完整反例。
任意秩的 BCₙ 在标准权格上由基本权轨道和自由生成不变环。
在下面的对称空间中，轨道和能提升成 H 不变的迹函数。
按基的次序 (0, 2, 1) 取下三角 Borel。基本球面权 b₀₀/b₁₁ 在 A 上是 2，
在 Cartan 坐标下对应 1。最后一项排除了所有权的非常数不变限制。 -/
theorem main :
    (∀ n : ℕ, Function.Injective (evaluateN (n := n)) ∧
      Set.range (evaluateN (n := n)) = fixedN n) ∧
    NoEigenGeneration ∧
    Function.Involutive θ ∧ MaxSplit ∧
    (∀ n : ℤ, Root n ↔ n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2) ∧
    (∀ g h, cartan g = cartan h ↔ θ (g⁻¹ * h) = g⁻¹ * h) ∧
    (∀ t, cartan (a t) = a (t ^ 2)) ∧
    (∀ f ∈ regular, ∃ r ∈ laurent, restricts f r) ∧
    (∀ z u, littleOrbit z u ↔ u = z ∨ u = z⁻¹) ∧
    (∀ n : ℤ, (fun z : A => (z : ℂ)^n) ∈ laurent) ∧
    (∀ χ : A →* ℂ, (fun z => χ z) ∈ laurent → ∃! n : ℤ, ∀ z : A, χ z = (z : ℂ)^n) ∧
    (∀ n : ℤ, (∃ f ∈ regular, eigen f n ∧ f 1 ≠ 0) ↔ Even n) ∧
    (entry 0 0 ∈ regular ∧ eigen (entry 0 0) 2 ∧ restricts (entry 0 0) coord) ∧
    (∀ b : G, b.val 0 1 = 0 → b.val 0 2 = 0 → b.val 2 1 = 0 →
      ∀ g, entry 0 0 (b*g) = b.val 0 0 / b.val 1 1 * entry 0 0 g) ∧
    (traceGen ∈ regular ∧ (∀ h, θ h = h → ∀ g, traceGen (h * g) = traceGen g) ∧
      restricts traceGen orbitSum) ∧
    (∀ r, r ∈ invRing ↔
      ∃ f ∈ regular, (∀ h, θ h = h → ∀ g, f (h * g) = f g) ∧ restricts f r) ∧
    Function.Injective (substitute orbitSum) ∧ Set.range (substitute orbitSum) = invRing ∧
    (∀ (f : G → ℂ) (r : A → ℂ) (n : ℤ), eigen f n → restricts f r → r ∈ invRing →
      (∀ z, r z = r 1) ∧ (n ≠ 0 → r = 0)) := by sorry

end OMA.S_mo_440976_c2
