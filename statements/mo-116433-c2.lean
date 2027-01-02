-- corrects: mo-116433
import Mathlib

/-!
# Nagata 反例开头的换元与多项式环、函数域的相等判据

原题 https://mathoverflow.net/questions/116433
完整题面 https://lefttosolve.com/p/mo-116433

原题的两问涉及从环等式推出域等式，以及两种相等判据之间的差别。
这里将 16 个下标分为前 3 个与后 13 个，保留全部 48 个系数的联合代数独立性。
同时刻画不变量环为多项式环与 k(y,t) 的交，并给出有限生成的准确判据。
有限生成要求所有生成元都是不变量。作为题目背景的 Nagata 非有限生成定理
本身不在这两问之内。
-/

namespace OMA.S_mo_116433_c2

open MvPolynomial Set

noncomputable section

variable {σ ι k : Type} [Field k]

/-- 将多项式放入它的分式域。 -/
def embed (k σ : Type) [Field k] :
    MvPolynomial σ k →ₐ[k] FractionRing (MvPolynomial σ k) :=
  IsScalarTower.toAlgHom k _ _

/-- 在同一分式域内由一组多项式生成的中间域。 -/
def genField (S : Set (MvPolynomial σ k)) : IntermediateField k (FractionRing (MvPolynomial σ k)) :=
  IntermediateField.adjoin k (embed k σ '' S)

/-- 每个 f 都能写成 g 的多项式。 -/
def polyIn {ρ : Type} (f : ι → MvPolynomial σ k) (g : ρ → MvPolynomial σ k) : Prop :=
  ∀ i, ∃ p : MvPolynomial ρ k, aeval g p = f i

/-- 每个 f 都能写成 g 的有理式，且分母代入后非零。 -/
def ratIn {ρ : Type} (f : ι → MvPolynomial σ k) (g : ρ → MvPolynomial σ k) : Prop :=
  ∀ i, ∃ p q : MvPolynomial ρ k, aeval g q ≠ 0 ∧ f i * aeval g q = aeval g p

abbrev J := Fin 3 ⊕ Fin 13
abbrev Indet := J ⊕ J
abbrev NagataPoly (k : Type) [Field k] := MvPolynomial Indet k

def x (k : Type) [Field k] (j : J) : NagataPoly k := X (Sum.inl j)
def t (k : Type) [Field k] (j : J) : NagataPoly k := X (Sum.inr j)
def v (k : Type) [Field k] (j : J) : NagataPoly k := ∏ l ∈ Finset.univ.erase j, t k l
def w (k : Type) [Field k] (j : J) : NagataPoly k := v k j * x k j
def y (a : Fin 3 → J → k) (i : Fin 3) : NagataPoly k := ∑ j, C (a i j) * w k j

def U (a : Fin 3 → J → k) : Set (J → k) := {b | ∀ i, ∑ j, a i j * b j = 0}

def act (b : J → k) : NagataPoly k →ₐ[k] NagataPoly k :=
  aeval (Sum.elim (fun j => x k j + C (b j) * t k j) (t k))

def invariant (a : Fin 3 → J → k) (p : NagataPoly k) : Prop :=
  ∀ b ∈ U a, act b p = p

def invariantRing (a : Fin 3 → J → k) : Subalgebra k (NagataPoly k) :=
  ⨅ b ∈ U a, (act b).equalizer (AlgHom.id k (NagataPoly k))

/-- 第一问包括两次换元、平移参数的自由度和固定环的描述。
第二问给出双向表达判据，并用 k[X,XY] 和 k[X,Y] 区分这两个判据。 -/
theorem main :
    (∀ (F k : Type) [Field F] [Subsingleton (Subfield F)] [Field k] [Algebra F k]
      (a : Fin 3 → J → k),
      AlgebraicIndependent F (fun ij : Fin 3 × J => a ij.1 ij.2) →
      Algebra.adjoin k (range (w k)) =
        Algebra.adjoin k (range (y a) ∪ range (w k ∘ Sum.inr)) ∧
      genField (range (x k) ∪ range (t k)) =
        genField ((range (y a) ∪ range (x k ∘ Sum.inr)) ∪ range (t k)) ∧
      (∀ c : Fin 13 → k, ∃! b : J → k, b ∈ U a ∧ ∀ l, b (.inr l) = c l) ∧
      (∀ b ∈ U a, (∀ i, act b (y a i) = y a i) ∧ (∀ j, act b (t k j) = t k j) ∧
        ∀ j, act b (x k j) = x k j + C (b j) * t k j) ∧
      (∀ p : NagataPoly k, invariant a p ↔ embed k Indet p ∈ genField (range (y a) ∪ range (t k))) ∧
      ((invariantRing a).FG ↔ ∃ s : Finset (NagataPoly k),
        (∀ p ∈ s, invariant a p) ∧ ∀ p, invariant a p → p ∈ Algebra.adjoin k (s : Set (NagataPoly k)))) ∧
    (∀ (k : Type) [Field k] (n r s : ℕ)
      (f : Fin r → MvPolynomial (Fin n) k) (g : Fin s → MvPolynomial (Fin n) k),
      (Algebra.adjoin k (range f) = Algebra.adjoin k (range g) ↔ polyIn f g ∧ polyIn g f) ∧
      (genField (range f) = genField (range g) ↔ ratIn f g ∧ ratIn g f)) ∧
    (∀ (k : Type) [Field k],
      let X₀ : MvPolynomial (Fin 2) k := X 0
      let X₁ : MvPolynomial (Fin 2) k := X 1
      genField {X₀, X₀ * X₁} = genField {X₀, X₁} ∧
        Algebra.adjoin k ({X₀, X₀ * X₁} : Set _) ≠ Algebra.adjoin k ({X₀, X₁} : Set _)) := by
  sorry

end

end OMA.S_mo_116433_c2
