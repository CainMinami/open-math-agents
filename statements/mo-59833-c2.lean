-- corrects: mo-59833
import Mathlib

/-!
# Behaviour of Hilbert functions
https://mathoverflow.net/questions/59833/behaviour-of-hilbert-functions

按原题作者的补充，有限生成指在 R 上作为代数有限生成。有限截断本身是多项式。
这里研究截断的逐系数极限，并区分形式级数的有理性和重数比的收敛性。

在复约化群的有理表示中，Borel 子群 B 的权为 λ 的半不变量就是 U 不变量中
权为 λ 的向量，每个最高权为 λ 的不可约分量贡献一条直线。重数比较对任意
群及指定的 B 和特征标都成立。若子模的复余维有限且不同权在 B 上可区分，
则两重数只在有限个权上有差别。分母最终非零时，重数比趋于 1。

两个反例都取 SL₂(ℂ) 和上三角 B，特征标为 b ↦ b₀₀ⁿ。证明同时验证各次二元
齐次形式表示的不可约性，并将相应等变映射空间与上述最高权空间显式同构。
当 R = ℂ 时，平面多项式环及其偶次子代数的级数都有理，但重数比交替取 0 和 1。
一般底环的例子取 R = ℂ ⊕ W，其中 W² = 0，W 由次数为 2ᵏ 的线性形式幂张成。
沿对角映射构成的有限型 R-代数 R × R 的级数非有理。此例不涉及另加 R 在 ℂ
上有限生成假设时的有理性定理。
-/

namespace OMA.S_mo_59833_c2

open Filter
open scoped MatrixGroups

abbrev Action (G A : Type) [Group G] [CommRing A] [Algebra ℂ A] :=
  G →* (A →ₐ[ℂ] A)

noncomputable def weight {G A : Type} [Group G] [CommRing A] [Algebra ℂ A]
    (ρ : Action G A) (B : Set G) (χ : G → ℂ) : Submodule ℂ A where
  carrier := {a | ∀ g ∈ B, ρ g a = χ g • a}
  zero_mem' := by intro g _; simp
  add_mem' := by
    intro a b ha hb g hg
    rw [map_add, ha g hg, hb g hg, smul_add]
  smul_mem' := by
    intro c a ha g hg
    rw [map_smul, ha g hg, smul_comm]

abbrev Index (l : ℕ) := Fin l →₀ ℕ

noncomputable def hilbert {G A : Type} [Group G] [CommRing A] [Algebra ℂ A]
    {l : ℕ} (ρ : Action G A) (B : Set G) (χ : Index l → G → ℂ) (n : Index l) :=
  Module.finrank ℂ (weight ρ B (χ n))

noncomputable def trunc {l : ℕ} (h : Index l → ℕ) (D : Finset (Index l)) :
    MvPolynomial (Fin l) ℂ :=
  ∑ n ∈ D, MvPolynomial.monomial n (h n : ℂ)

abbrev G₂ := SL(2, ℂ)
abbrev Pt := Fin 2 → ℂ
abbrev Func := Pt → ℂ

def upperB : Set G₂ := {g | g.val 1 0 = 0}
noncomputable def charOf (n : ℕ) (g : G₂) := g.val 0 0 ^ n

noncomputable def h {A : Type} [CommRing A] [Algebra ℂ A] (ρ : Action G₂ A) (n : ℕ) :=
  Module.finrank ℂ (weight ρ upperB (charOf n))

def finiteMult {A : Type} [CommRing A] [Algebra ℂ A] (ρ : Action G₂ A) : Prop :=
  ∀ n, FiniteDimensional ℂ (weight ρ upperB (charOf n))

noncomputable def series (a : ℕ → ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (a n : ℂ)

def rational (a : ℕ → ℕ) : Prop :=
  ∃ p q : Polynomial ℂ, q.coeff 0 ≠ 0 ∧ (q : PowerSeries ℂ) * series a = p

def x : Func := fun v => v 0
def y : Func := fun v => v 1
noncomputable def plane := Algebra.adjoin ℂ ({x, y} : Set Func)
noncomputable def veronese := Algebra.adjoin ℂ ({x^2, x*y, y^2} : Set Func)

def naturalOn (S : Subalgebra ℂ Func) (ρ : Action G₂ S) : Prop :=
  ∀ g (f : S) v, (ρ g f).val v = f.val (Matrix.vecMul v g.val)

noncomputable def forms : Submodule ℂ Func :=
  Submodule.span ℂ {f | ∃ (a b : ℂ) (k : ℕ), f = (a • x + b • y) ^ (2^k : ℕ)}

abbrev Base := TrivSqZeroExt ℂ forms

/-- 由最高权向量的轨道张成的 n 次二元齐次形式表示。 -/
noncomputable def binary (n : ℕ) : Submodule ℂ Func :=
  Submodule.span ℂ (Set.range fun g : G₂ => fun v : Pt => (Matrix.vecMul v g.val 0)^n)

noncomputable def rep {A : Type} [CommRing A] [Algebra ℂ A] (ρ : Action G₂ A) :
    Representation ℂ G₂ A := (AlgHom.toEnd (R := ℂ) (A := A)).comp ρ

/-- 在最高权向量上取值给出等变映射空间与重数空间的线性同构。 -/
def realizes (π : ∀ n, Representation ℂ G₂ (binary n))
    {A : Type} [CommRing A] [Algebra ℂ A] (ρ : Action G₂ A) : Prop :=
  ∀ n, ∃ e : (π n).IntertwiningMap (rep ρ) ≃ₗ[ℂ] weight ρ upperB (charOf n),
    ∀ F (p : binary n), p.val = x^n → (e F).val = F p

open Classical in
theorem main :
    (∀ (G R A A' : Type) [Group G] [CommRing R] [CommRing A] [CommRing A']
      [Algebra ℂ R] [Algebra ℂ A] [Algebra ℂ A'] [Algebra R A] [Algebra R A']
      [IsScalarTower ℂ R A] [IsScalarTower ℂ R A']
      (τ : Action G R) (ρ : Action G A) (σ : Action G A')
      (_ : ∀ g r, ρ g (algebraMap R A r) = algebraMap R A (τ g r))
      (_ : ∀ g r, σ g (algebraMap R A' r) = algebraMap R A' (τ g r))
      (i : A' →ₗ[ℂ] A) (_ : Function.Injective i)
      (_ : ∀ r : R, ∀ a, i (r • a) = r • i a) (_ : ∀ g a, i (σ g a) = ρ g (i a))
      (l : ℕ) (B : Set G) (χ : Index l → G → ℂ)
      (_ : ∀ n, FiniteDimensional ℂ (weight ρ B (χ n))),
      (∀ n, FiniteDimensional ℂ (weight σ B (χ n)) ∧
        hilbert σ B χ n ≤ hilbert ρ B χ n) ∧
      (∀ n, ∀ᶠ D in atTop, MvPolynomial.coeff n (trunc (hilbert ρ B χ) D) =
        (hilbert ρ B χ n : ℂ)) ∧
      (FiniteDimensional ℂ (A ⧸ LinearMap.range i) →
        (∀ n m, n ≠ m → ∃ g ∈ B, χ n g ≠ χ m g) →
        (∀ᶠ n in cofinite, hilbert σ B χ n = hilbert ρ B χ n) ∧
        ((∀ᶠ n in cofinite, hilbert ρ B χ n ≠ 0) →
          Tendsto (fun n => (hilbert σ B χ n : ℝ) / hilbert ρ B χ n)
            cofinite (nhds 1)))) ∧
    (∃ π : ∀ n, Representation ℂ G₂ (binary n),
      (∀ n, FiniteDimensional ℂ (binary n) ∧ (π n).IsIrreducible ∧ x^n ∈ binary n ∧
        ∀ g (p : binary n) v, (π n g p).val v = p.val (Matrix.vecMul v g.val)) ∧
      (∃ (ρ : Action G₂ plane) (σ : Action G₂ veronese) (i : veronese →ₐ[ℂ] plane),
        naturalOn plane ρ ∧ naturalOn veronese σ ∧
        (∀ f, (i f).val = f.val) ∧ Function.Injective i ∧ (∀ g f, i (σ g f) = ρ g (i f)) ∧
        Algebra.FiniteType ℂ plane ∧ Algebra.FiniteType ℂ veronese ∧
        realizes π ρ ∧ realizes π σ ∧ finiteMult ρ ∧ finiteMult σ ∧ (∀ n, h ρ n = 1) ∧
        (∀ n, h σ n = if Even n then 1 else 0) ∧ rational (h ρ) ∧ rational (h σ) ∧
        ¬ ∃ L : ℝ, Tendsto (fun n => (h σ n : ℝ) / h ρ n) atTop (nhds L)) ∧
      (∃ (τ : Action G₂ Base) (ρ : Action G₂ (Base × Base)),
        (∀ g a, (τ g a).fst = a.fst ∧
          ∀ v, (τ g a).snd.val v = a.snd.val (Matrix.vecMul v g.val)) ∧
        (∀ g a, ρ g a = (τ g a.1, τ g a.2)) ∧
        (∀ g r, ρ g (algebraMap Base (Base × Base) r) =
          algebraMap Base (Base × Base) (τ g r)) ∧
        Algebra.FiniteType Base (Base × Base) ∧ realizes π ρ ∧ finiteMult ρ ∧
        (∀ n : ℕ, 0 < n → h ρ n = if ∃ k : ℕ, n = 2^k then 2 else 0) ∧
        ¬ rational (h ρ))) := by sorry

end OMA.S_mo_59833_c2
