-- corrects: mo-100854
import Mathlib

/-!
# 相对 jet 代数的对角理想构造

https://mathoverflow.net/questions/100854 末段的仿射问题。

令 I 为对角理想，P = Sym_A(I)，S = Sym_A(I^⊕n)。将 P 到 A ⊗[R] A
的自然映射的核沿正次幂展开延拓到 S[X]，再取第 n 次系数的像 L。
这是 S 的理想，因为取系数是 S 线性的。乘以 X 的幂可将所有低阶
系数移到第 n 次。所得 S/L 只用到对角、对称代数、核与线性像。

比较对象 HS 采用原题的符号与关系，其中 h₀ 已吸收到 A 的结构映射中。
定理要求 A-代数同构将对角差的每个正阶分量送到对应的 hᵢ。
-/

namespace OMA.S_mo_100854_c2
open scoped TensorProduct
noncomputable section

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

abbrev Diag := KaehlerDifferential.ideal R A
abbrev P := SymmetricAlgebra A (Diag R A)
abbrev S := SymmetricAlgebra A (Fin n → Diag R A)

def diagonal : P R A →ₐ[A] A ⊗[R] A :=
  SymmetricAlgebra.lift ((Diag R A).restrictScalars A).subtype

def slot (i : Fin n) : Diag R A →ₗ[A] S R A n :=
  (SymmetricAlgebra.ι A _).comp (LinearMap.single A (fun _ => Diag R A) i)

def expand : P R A →ₐ[A] Polynomial (S R A n) :=
  SymmetricAlgebra.lift (∑ i : Fin n,
    ((Polynomial.monomial (i.val + 1)).restrictScalars A).comp (slot R A n i))

def topImage : Ideal (S R A n) :=
  Submodule.map (Polynomial.lcoeff (S R A n) n)
    (((RingHom.ker (diagonal R A)).map (expand R A n)).restrictScalars (S R A n))

abbrev Jet := S R A n ⧸ topImage R A n

def delta (a : A) : Diag R A :=
  ⟨1 ⊗ₜ[R] a - a ⊗ₜ[R] 1, KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R a⟩

def component (i : Fin n) (a : A) : Jet R A n :=
  Ideal.Quotient.mkₐ A (topImage R A n) (slot R A n i (delta R A a))

/- 以下单独定义要比较的经典 Hasse–Schmidt 代数。 -/
abbrev Symbols := MvPolynomial (Fin n × A) A

def h : ℕ → A → Symbols A n
  | 0, a => algebraMap A (Symbols A n) a
  | k + 1, a => if hk : k < n then MvPolynomial.X (⟨k, hk⟩, a) else 0

def equations : Ideal (Symbols A n) :=
  Ideal.span (⋃ k : Fin (n+1),
    {h A n k 1 - (if k.val = 0 then 1 else 0)} ∪
    (Set.range (fun ab : A × A => h A n k (ab.1 + ab.2) - (h A n k ab.1 + h A n k ab.2)) ∪
    (Set.range (fun ra : R × A => h A n k (ra.1 • ra.2) -
      algebraMap A (Symbols A n) (algebraMap R A ra.1) * h A n k ra.2) ∪
    Set.range (fun ab : A × A => h A n k (ab.1 * ab.2) -
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k.val, h A n p.1 ab.1 * h A n p.2 ab.2))))

abbrev HS := Symbols A n ⧸ equations R A n

def standard (k : ℕ) (a : A) : HS R A n :=
  Ideal.Quotient.mkₐ A (equations R A n) (h A n k a)

theorem main : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ),
    ∃ e : Jet R A n ≃ₐ[A] HS R A n,
      ∀ (i : Fin n) (a : A), e (component R A n i a) = standard R A n (i.val + 1) a := by sorry

end
end OMA.S_mo_100854_c2
