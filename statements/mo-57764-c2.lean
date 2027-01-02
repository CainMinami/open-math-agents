-- corrects: mo-57764
import Mathlib

/-!
# MathOverflow 57764 — 用分类空间上的幺幂局部系统重建分次 Lie 函子

把幺半群看成单对象范畴。其神经的几何实现 BG 上的局部系统可用
边的可逆平行移动描述，三角形给出乘法律。这里用这一单值表示模型，
允许任意维纤维。长度至多 n 的幺幂条件是任意 n 个平行移动与恒等之差
的乘积消失。定理也证明该条件自动保证可逆性。

每一阶截断代数恰好作用为这些局部系统的纤维函子的全部自然自同态。
所有长度间也要求自然性就得到完备化。次数 d 的 Lie 部分用生成元和
全部齐次关系表示。按原题在特征零下给出的描述，它是关联分次代数
中由一次部分生成的 Lie 子代数。因此只需在 I^d / I^(d+1) 中计算
所有次数 d 的 Lie 式。几何一侧在长度至多 d+1 的局部系统上直接对
单值作用的增量作同样的括号运算。定理给出像的精确相等和关系的双向
判据。次数相加的括号由式子的 bracket 构造给出，没有奇偶符号，
并证明它与代表元的选择无关。最后，幺半群同态在每阶诱导的
代数映射唯一，几何上对应沿分类空间映射拉回局部系统。
-/

namespace OMA.S_mo_57764_c2

noncomputable section

variable (k G : Type) [Field k] [Monoid G]

abbrev A := MonoidAlgebra k G

def aug : A k G →ₐ[k] k := MonoidAlgebra.lift k k G 1

abbrev I := RingHom.ker (aug k G)

abbrev Jet (n : ℕ) := A k G ⧸ (I k G ^ n)

abbrev proj (n : ℕ) : A k G →ₐ[k] Jet k G n :=
  Ideal.Quotient.mkₐ k (I k G ^ n)

def Compatible (s : ∀ n, Jet k G n) : Prop :=
  ∀ m n (h : m ≤ n), Ideal.Quotient.factorₐ k
    (Ideal.pow_le_pow_right (I := I k G) h) (s n) = s m

variable {k G}

/-- T 右乘任意 n 个单值增量，所得复合为零。 -/
def Vanish {V : Type} [AddCommGroup V] [Module k V]
    (ρ : G →* Module.End k V) : ℕ → Module.End k V → Prop
  | 0, T => T = 0
  | n + 1, T => ∀ g, Vanish ρ n (T * (ρ g - 1))

structure System (k G : Type) [Field k] [Monoid G] (n : ℕ) where
  V : ModuleCat.{0} k
  hol : G →* Module.End k V
  unipotent : Vanish hol n 1

abbrev Family (k G : Type) [Field k] [Monoid G] (n : ℕ) :=
  (X : System k G n) → Module.End k X.V

def Intertwines {m n : ℕ} (X : System k G m) (Y : System k G n)
    (T : Module.End k X.V) (U : Module.End k Y.V) : Prop :=
  ∀ f : X.V →ₗ[k] Y.V, (∀ g v, f (X.hol g v) = Y.hol g (f v)) →
    ∀ v, f (T v) = U (f v)

def NaturalAt {n : ℕ} (T : Family k G n) : Prop :=
  ∀ X Y, Intertwines X Y (T X) (T Y)

def NaturalAll (T : ∀ n, Family k G n) : Prop :=
  ∀ m n X Y, Intertwines X Y (T m X) (T n Y)

/-- 齐次 Lie 式，允许线性组合和任意括号。 -/
inductive Expr (k G : Type) : ℕ → Type
  | zero (n : ℕ) : Expr k G n
  | gen (g : G) : Expr k G 1
  | add {n} (p q : Expr k G n) : Expr k G n
  | scale {n} (c : k) (p : Expr k G n) : Expr k G n
  | bracket {m n} (p : Expr k G m) (q : Expr k G n) : Expr k G (m + n)

def eval {R : Type} [Ring R] [Algebra k R] (x : G → R) :
    {n : ℕ} → Expr k G n → R
  | _, .zero _ => 0
  | _, .gen g => x g
  | _, .add p q => eval x p + eval x q
  | _, .scale c p => c • eval x p
  | _, .bracket p q => eval x p * eval x q - eval x q * eval x p

def symbolRep {n : ℕ} (p : Expr k G n) : A k G :=
  eval (fun g => MonoidAlgebra.of k G g - 1) p

def transport {n : ℕ} (p : Expr k G n) : Family k G (n + 1) :=
  fun X => eval (fun g => X.hol g - 1) p

theorem main : ∀ (k : Type) [Field k] [CharZero k],
    ∃ Φ : ∀ (G : Type) [Monoid G] (n : ℕ), Jet k G n →ₐ[k] Family k G n,
    (∀ (G : Type) [Monoid G],
      (∀ n (X : System k G n) g, IsUnit (X.hol g)) ∧
      (∀ n, Function.Injective (Φ G n)) ∧
      (∀ n g X, Φ G n (proj k G n (MonoidAlgebra.of k G g)) X = X.hol g) ∧
      (∀ n T, NaturalAt T ↔ ∃ a, Φ G n a = T) ∧
      (∀ T, NaturalAll T ↔ ∃! s, Compatible k G s ∧ ∀ n, Φ G n (s n) = T n) ∧
      (∀ n (p : Expr k G n), symbolRep p ∈ I k G ^ n ∧
        Φ G (n + 1) (proj k G (n + 1) (symbolRep p)) = transport p) ∧
      (∀ n (p q : Expr k G n),
        symbolRep p - symbolRep q ∈ I k G ^ (n + 1) ↔ transport p = transport q) ∧
      (∀ n, Φ G (n + 1) '' Set.range (fun p : Expr k G n => proj k G (n + 1) (symbolRep p))
          = Set.range (fun p : Expr k G n => transport p)) ∧
      (∀ m n (p q : Expr k G m) (r s : Expr k G n),
        transport p = transport q → transport r = transport s →
        transport (.bracket p r) = transport (.bracket q s))) ∧
    (∀ (G H : Type) [Monoid G] [Monoid H] (f : G →* H) (n : ℕ),
      ∃! J : Jet k G n →ₐ[k] Jet k H n,
        (∀ g, J (proj k G n (MonoidAlgebra.of k G g)) =
          proj k H n (MonoidAlgebra.of k H (f g))) ∧
        (∀ Y : System k H n, ∃ h : Vanish (Y.hol.comp f) n 1,
          ∀ a, Φ H n (J a) Y = Φ G n a ⟨Y.V, Y.hol.comp f, h⟩)) := by sorry

end
end OMA.S_mo_57764_c2
