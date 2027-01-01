-- corrects: mo-241877
import Mathlib

/-!
原题 https://mathoverflow.net/questions/241877 的提问者在评论中明确要求一点的同调。
用增广的正合性表示这一条件。各次自由作用取群环自由模的意义，即存在
一组被对称群自由置换的基。原题没有指定不同次数的群作用之间的关系。
用总模的子模族表示分次，投影在本次为恒等并消去其他次，保证和为直和。
-/
namespace OMA.S_mo_241877_c2

variable (k : Type) [CommRing k]

structure Grading (V : Type) [AddCommGroup V] [Module k V] where
  part : ℤ → Submodule k V
  span : (⨆ i, part i) = ⊤
  split : ∀ i, ∃ p : V →ₗ[k] V, (∀ x ∈ part i, p x = x) ∧
    ∀ j, j ≠ i → ∀ x ∈ part j, p x = 0
  d : V →ₗ[k] V
  lower : ∀ i, ∀ x ∈ part i, d x ∈ part (i - 1)
  square : ∀ x, d (d x) = 0

def sign (i : ℤ) : k := if Even i then 1 else -1

variable (A : Type) [Ring A] [Algebra k A]

structure DGA extends Grading k A where
  unit_mem : (1 : A) ∈ part 0
  mul_mem : ∀ i j, ∀ a ∈ part i, ∀ b ∈ part j, a * b ∈ part (i + j)
  rule : ∀ i, ∀ a ∈ part i, ∀ b, d (a * b) = d a * b + sign k i • (a * d b)

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

structure FreeSym (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] where
  act : Sym n →* (V ≃ₗ[k] V)
  free : ∃ (I : Type) (b : Module.Basis I k V),
    (∀ g i, ∃ j, act g (b i) = b j) ∧ (∀ g i, act g (b i) = b i → g = 1)

variable {k A} (R : DGA k A)

structure DG (V : Type) [AddCommGroup V] [Module k V] [Module A V]
    extends Grading k V where
  positive : ∀ i, i < 0 → part i = ⊥
  sym : ∀ n : ℕ, FreeSym k n (part n)
  action : ∀ i j, ∀ a ∈ R.part i, ∀ x ∈ part j, a • x ∈ part (i + j)
  rule : ∀ i, ∀ a ∈ R.part i, ∀ x, d (a • x) = R.d a • x + sign k i • (a • d x)

variable {R} {V W : Type} [AddCommGroup V] [Module k V] [Module A V]
  [AddCommGroup W] [Module k W] [Module A W]

def PointHomology (N : DG R W) : Prop :=
  (∃ ε : W →ₗ[k] k, (∀ t, ∃ y ∈ N.part 0, ε y = t) ∧
    ∀ y ∈ N.part 0, ε y = 0 ↔ ∃ z ∈ N.part 1, N.d z = y) ∧
  ∀ i : ℤ, 0 < i → ∀ y ∈ N.part i, N.d y = 0 ↔ ∃ z ∈ N.part (i+1), N.d z = y

structure Extension (M : DG R V) (N : DG R W) where
  f : V →ₗ[k] W
  inj : Function.Injective f
  linear : ∀ a : A, ∀ x, f (a • x) = a • f x
  chain : ∀ x, N.d (f x) = f (M.d x)
  graded : ∀ i, ∀ x ∈ M.part i, f x ∈ N.part i
  ontoZero : ∀ y ∈ N.part 0, ∃ x ∈ M.part 0, f x = y
  equivariant : ∀ (n : ℕ) (g : Sym n) (x : M.part n),
    f ((M.sym n).act g x) = ((N.sym n).act g ⟨f x, graded n x x.property⟩ : N.part n).val

theorem main : ∀ (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]
    (R : DGA k A) (V : Type) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] (M : DG R V),
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : Module A W)
      (_ : IsScalarTower k A W) (N : DG R W), Nonempty (Extension M N) ∧ PointHomology N := by sorry

end OMA.S_mo_241877_c2
