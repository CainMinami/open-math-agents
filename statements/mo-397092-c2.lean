-- corrects: mo-397092
import Mathlib

namespace OMA.S_mo_397092_c2

/-!
# 扩张语言的 Birkhoff 刻画

对应 https://mathoverflow.net/questions/397092 中要求保留底集和原运算的版本。
采用单类、有限元的等式代数，允许零元运算，也允许在语言许可时出现空代数。
按 Adámek、Lawvere、Rosický 的 On the duality between varieties and algebraic
theories (2003), Remark 1.2(2) 的用法，这里的遗忘函子是 fully faithful algebraic
functor。FullExpansion 描述它的像，未假定该像另有通用专名。

判据只考察原语言的代数和同态。自然运算指与 W 中全部同态交换的运算族。
对反射满子范畴，判据为任意小积封闭、对自然运算封闭的子代数仍在 W 中、
与自然运算相容的同余所给的商仍在 W 中。另一个等价判据将反射性换为
每个元数的自然运算组成一个小集。
-/

abbrev Sig := ℕ → Type

structure Alg (L : Sig) where
  T : Type
  op : ∀ {n : ℕ}, L n → (Fin n → T) → T

def Hom {L : Sig} (A B : Alg L) (f : A.T → B.T) : Prop :=
  ∀ ⦃n : ℕ⦄ (s : L n) (x : Fin n → A.T), f (A.op s x) = B.op s (f ∘ x)

inductive Term (L : Sig) (X : Type) : Type where
  | var (x : X)
  | app {n : ℕ} (s : L n) (args : Fin n → Term L X)

def eval {L : Sig} {X : Type} (A : Alg L) (x : X → A.T) : Term L X → A.T
  | .var i => x i
  | .app s t => A.op s (fun i => eval A x (t i))

abbrev Theory (L : Sig) := ∀ n : ℕ, Term L (Fin n) → Term L (Fin n) → Prop

def Models {L : Sig} (E : Theory L) (A : Alg L) : Prop :=
  ∀ n t u, E n t u → ∀ x : Fin n → A.T, eval A x t = eval A x u

def joinSig (L K : Sig) : Sig := fun n => L n ⊕ K n

def red {L K : Sig} (A : Alg (joinSig L K)) : Alg L :=
  ⟨A.T, fun s => A.op (.inl s)⟩

/-- 可任意增加一族运算，方程可以混用新旧符号。满性要求每个原同态都保持扩张。
同一底代数上的两个扩张之间取恒等同态，即得扩张的唯一性。 -/
def FullExpansion {L : Sig} (W : Alg L → Prop) : Prop :=
  ∃ (K : Sig) (E : Theory (joinSig L K)),
    (∀ A, W A ↔ ∃ B, Models E B ∧ red B = A) ∧
    ∀ B C, Models E B → Models E C →
      ∀ f : B.T → C.T, Hom (red B) (red C) f → Hom B C f

/-- 满子范畴的反射由单位的泛性质给出。 -/
def Reflective {L : Sig} (V W : Alg L → Prop) : Prop :=
  ∀ A, V A → ∃ B, W B ∧ ∃ η : A.T → B.T, Hom A B η ∧
    ∀ C, W C → ∀ f : A.T → C.T, Hom A C f →
      ∃! g : B.T → C.T, Hom B C g ∧ g ∘ η = f

structure NatOp {L : Sig} (W : Alg L → Prop) (n : ℕ) where
  act : ∀ A, W A → (Fin n → A.T) → A.T
  natural : ∀ A B hA hB (f : A.T → B.T), Hom A B f →
    ∀ x, f (act A hA x) = act B hB (f ∘ x)

def SmallOps {L : Sig} (W : Alg L → Prop) : Prop :=
  ∀ n, Small.{0} (NatOp W n)

def productAlg {L : Sig} {I : Type} (F : I → Alg L) : Alg L :=
  ⟨∀ i, (F i).T, fun s x i => (F i).op s (fun j => x j i)⟩

def ClosedP {L : Sig} (W : Alg L → Prop) : Prop :=
  ∀ (I : Type) (F : I → Alg L), (∀ i, W (F i)) → W (productAlg F)

/-- 子代数的像在所有自然运算下封闭。 -/
def ClosedS {L : Sig} (W : Alg L → Prop) : Prop :=
  ∀ A B (hB : W B) (f : A.T → B.T), Hom A B f → Function.Injective f →
    (∀ n (p : NatOp W n) (x : Fin n → A.T), ∃ a, f a = p.act B hB (f ∘ x)) → W A

/-- 商映射的核与所有自然运算相容。 -/
def ClosedH {L : Sig} (W : Alg L → Prop) : Prop :=
  ∀ A B (hA : W A) (f : A.T → B.T), Hom A B f → Function.Surjective f →
    (∀ n (p : NatOp W n) (x y : Fin n → A.T), f ∘ x = f ∘ y →
      f (p.act A hA x) = f (p.act A hA y)) → W B

def Closure {L : Sig} (W : Alg L → Prop) : Prop :=
  ClosedH W ∧ ClosedS W ∧ ClosedP W

/-- 一族例子。任意非空指标集标记的自映射，要求每个自映射可逆。 -/
inductive Unary (I : Type) : ℕ → Type where
  | gen (i : I) : Unary I 1

def Permutations {I : Type} (A : Alg (Unary I)) : Prop :=
  ∀ i : I, Function.Bijective (fun a : A.T => A.op (.gen i) (fun _ => a))

theorem main :
    (∀ (L : Sig) (E : Theory L) (W : Alg L → Prop), (∀ A, W A → Models E A) →
      (FullExpansion W ↔ Reflective (Models E) W ∧ Closure W) ∧
      (FullExpansion W ↔ SmallOps W ∧ Closure W)) ∧
    (∀ (I : Type) [Nonempty I], FullExpansion (Permutations (I := I)) ∧
      ¬ ∃ E : Theory (Unary I), ∀ A, Permutations A ↔ Models E A) := by sorry

end OMA.S_mo_397092_c2
