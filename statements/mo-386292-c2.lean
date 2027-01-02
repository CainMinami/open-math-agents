-- corrects: mo-386292
import Mathlib

/-!
# K-theory of a coconnective DGA

原题由 Let 提出，见 https://mathoverflow.net/questions/386292 。
问题是两个 Grothendieck 群是否抽象同构。采用上同调分次，负次上同调消失，
允许负次分量非零。正交投影及有限分解条件刻画内部直和。
PresentsHZero 要求从零次闭元环到 R 的满同态恰好以零次边界为核。

用有限半自由右 dg 模的同伦范畴的 Karoubi 包络表示 Perf(A)。
在齐次基下，微分由带符号的逐项微分和严格上三角矩阵 tw 给出。
Perfect 表示同伦幂等元的像。若 gf 和 fg 分别同伦于两个投影，
将 f 和 g 限制到投影的像便得到互逆同构。

Extension 要求微分和投影同时呈分块上三角形，因此给出分次分裂三角的直和项。
反过来，两个直和项之间的态射可在补项上延拓为零。它与两端投影在同伦意义下
交换，用这个同伦可在映射锥上构造分块上三角链映射 x，其对角块为两端投影。
x² − x 的对角块均零伦，故模去上三角同伦后，(x² − x)² 为零。
将 x 换成 3x² − 2x³ 即得到同伦幂等元，且对角块的同伦类不变。
所以这里的关系涵盖幂等完备化中的所有锥三角。

普通环一侧使用有限生成投射右模，直和关系中的线性等价以整个乘积模为定义域。
-/

namespace OMA.S_mo_386292_c2

def signed {G : Type} [AddCommGroup G] (n : ℤ) (x : G) : G :=
  if n % 2 = 0 then x else -x

structure DGA where
  carrier : Type
  [ring : Ring carrier]
  proj : ℤ → carrier →+ carrier
  idempotent : ∀ i x, proj i (proj i x) = proj i x
  orthogonal : ∀ i j, i ≠ j → ∀ x, proj i (proj j x) = 0
  decompose : ∀ x, ∃ s : Finset ℤ, ∑ i ∈ s, proj i x = x
  one_mem : proj 0 1 = 1
  mul_mem : ∀ i j a b, proj i a = a → proj j b = b → proj (i+j) (a*b) = a*b
  d : carrier →+ carrier
  d_mem : ∀ i a, proj i a = a → proj (i+1) (d a) = d a
  d_sq : ∀ a, d (d a) = 0
  leibniz : ∀ i a b, proj i a = a → d (a*b) = d a * b + signed i (a * d b)

instance (A : DGA) : Ring A.carrier := A.ring

def Coconnective (A : DGA) : Prop :=
  ∀ i : ℤ, i < 0 → ∀ a, A.proj i a = a → A.d a = 0 →
    ∃ b, A.proj (i-1) b = b ∧ A.d b = a

def zeroCycles (A : DGA) : Subring A.carrier where
  carrier := {a | A.proj 0 a = a ∧ A.d a = 0}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  one_mem' := ⟨A.one_mem, by simpa [signed] using A.leibniz 0 1 1 A.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨by rw [map_add, ha, hb], by simp [da, db]⟩
  neg_mem' := by
    rintro a ⟨ha, da⟩
    exact ⟨by rw [map_neg, ha], by simp [da]⟩
  mul_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨by simpa using A.mul_mem 0 0 a b ha hb,
      by simp [A.leibniz 0 a b ha, da, db, signed]⟩

def PresentsHZero (A : DGA) (R : Type) [Ring R] : Prop :=
  ∃ q : zeroCycles A →+* R, Function.Surjective q ∧
    ∀ x, q x = 0 ↔ ∃ y, A.proj (-1) y = y ∧ A.d y = x.val

def entryD (A : DGA) {I J : Type} (deg : I → ℤ)
    (f : Matrix I J A.carrier) : Matrix I J A.carrier :=
  Matrix.of fun i j => signed (deg i) (A.d (f i j))

structure Cell (A : DGA) where
  ι : Type
  [finite : Fintype ι]
  deg : ι → ℤ
  order : ι → ℕ
  tw : Matrix ι ι A.carrier
  triangular : ∀ i j, tw i j ≠ 0 → order i < order j
  homogeneous : ∀ i j, A.proj (deg j + 1 - deg i) (tw i j) = tw i j
  square : entryD A deg tw + tw * tw = 0

instance {A : DGA} (X : Cell A) : Fintype X.ι := X.finite

variable {A : DGA}

def HasDegree (X Y : Cell A) (k : ℤ) (f : Matrix Y.ι X.ι A.carrier) : Prop :=
  ∀ i j, A.proj (X.deg j + k - Y.deg i) (f i j) = f i j

def Closed (X Y : Cell A) (f : Matrix Y.ι X.ι A.carrier) : Prop :=
  HasDegree X Y 0 f ∧ entryD A Y.deg f + Y.tw * f = f * X.tw

def Homotopic (X Y : Cell A) (f g : Matrix Y.ι X.ι A.carrier) : Prop :=
  ∃ h : Matrix Y.ι X.ι A.carrier, HasDegree X Y (-1) h ∧
    f - g = entryD A Y.deg h + Y.tw * h + h * X.tw

structure Perfect (A : DGA) where
  X : Cell A
  p : Matrix X.ι X.ι A.carrier
  closed : Closed X X p
  idem : Homotopic X X (p * p) p

def Isomorphic (P Q : Perfect A) : Prop :=
  ∃ (f : Matrix Q.X.ι P.X.ι A.carrier) (g : Matrix P.X.ι Q.X.ι A.carrier),
    Closed P.X Q.X f ∧ Closed Q.X P.X g ∧
    Homotopic P.X P.X (g * f) P.p ∧ Homotopic Q.X Q.X (f * g) Q.p

def Extension (L M N : Perfect A) : Prop :=
  ∃ e : (L.X.ι ⊕ N.X.ι) ≃ M.X.ι,
    (∀ i, M.X.deg (e (.inl i)) = L.X.deg i) ∧
    (∀ j, M.X.deg (e (.inr j)) = N.X.deg j) ∧
    (∀ i j, M.X.tw (e (.inl i)) (e (.inl j)) = L.X.tw i j) ∧
    (∀ i j, M.X.tw (e (.inr i)) (e (.inr j)) = N.X.tw i j) ∧
    (∀ i j, M.X.tw (e (.inr i)) (e (.inl j)) = 0) ∧
    (∀ i j, M.p (e (.inl i)) (e (.inl j)) = L.p i j) ∧
    (∀ i j, M.p (e (.inr i)) (e (.inr j)) = N.p i j) ∧
    (∀ i j, M.p (e (.inr i)) (e (.inl j)) = 0)

open FreeAbelianGroup

inductive DgaRelation (A : DGA) : FreeAbelianGroup (Perfect A) → Prop where
  | equiv (P Q : Perfect A) (h : Isomorphic P Q) : DgaRelation A (of P - of Q)
  | triangle (L M N : Perfect A) (h : Extension L M N) :
      DgaRelation A (of M - of L - of N)

abbrev DgaKzero (A : DGA) :=
  FreeAbelianGroup (Perfect A) ⧸ AddSubgroup.closure {x | DgaRelation A x}

structure FiniteProjective (R : Type) [Ring R] where
  carrier : Type
  [addGroup : AddCommGroup carrier]
  [module : Module Rᵐᵒᵖ carrier]
  [finite : Module.Finite Rᵐᵒᵖ carrier]
  [projective : Module.Projective Rᵐᵒᵖ carrier]

instance {R : Type} [Ring R] (P : FiniteProjective R) : AddCommGroup P.carrier :=
  P.addGroup

instance {R : Type} [Ring R] (P : FiniteProjective R) : Module Rᵐᵒᵖ P.carrier :=
  P.module

instance {R : Type} [Ring R] (P : FiniteProjective R) : Module.Finite Rᵐᵒᵖ P.carrier :=
  P.finite

instance {R : Type} [Ring R] (P : FiniteProjective R) : Module.Projective Rᵐᵒᵖ P.carrier :=
  P.projective

inductive RingRelation (R : Type) [Ring R] : FreeAbelianGroup (FiniteProjective R) → Prop where
  | equiv (P Q : FiniteProjective R) (e : P.carrier ≃ₗ[Rᵐᵒᵖ] Q.carrier) :
      RingRelation R (of P - of Q)
  | sum (P Q S : FiniteProjective R) (e : (P.carrier × Q.carrier) ≃ₗ[Rᵐᵒᵖ] S.carrier) :
      RingRelation R (of S - of P - of Q)

abbrev RingKzero (R : Type) [Ring R] :=
  FreeAbelianGroup (FiniteProjective R) ⧸ AddSubgroup.closure {x | RingRelation R x}

theorem main : ∀ A : DGA, Coconnective A → ∀ (R : Type) [Ring R],
    PresentsHZero A R → Nonempty (DgaKzero A ≃+ RingKzero R) := by sorry

end OMA.S_mo_386292_c2
