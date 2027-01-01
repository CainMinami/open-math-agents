-- corrects: mo-382202
import Mathlib

/-!
https://mathoverflow.net/questions/382202
使用齐次 bar 复形。把群上函数的所有右平移放在一起计算秩。
第一部分给出任意正次数的充要条件，完全在原系数空间内检验。
第二部分只需检验给定余循环沿陪集代表插入首顶点后所得的函数。
这里 g * r(g) 是右乘 N 的轨道的代表。第三部分给出一次情形的群论条件，
允许 N 为无限群，例如有限指数的自由阿贝尔子群。
-/
namespace OMA.S_mo_382202_c2

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

def Equivariant (ρ : Representation k G V) {r : ℕ} (f : (Fin r → G) → V) : Prop :=
  ∀ g x, f (fun i => g * x i) = ρ g (f x)

def differential {K A : Type} [AddCommGroup A] {r : ℕ}
    (f : (Fin (r+1) → K) → A) (x : Fin (r+2) → K) : A :=
  ∑ i : Fin (r+2), (-1 : ℤ)^i.val • f (x ∘ i.succAbove)

def FiniteTranslates (k : Type) [Field k] {A I : Type} [AddCommGroup A] [Module k A]
    (b : I → G → A) : Prop :=
  FiniteDimensional k (Submodule.span k (Set.range
    (fun p : G × I => fun g => b p.2 (g * p.1))))

def Effaceable (N : Subgroup G) (ρ : Representation k G V) {m : ℕ}
    (a : (Fin (m+2) → N) → V) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
    (σ : Representation k G W) (j : V →ₗ[k] W), Function.Injective j ∧
    (∀ g v, j (ρ g v) = σ g (j v)) ∧
    ∃ b : (Fin (m+1) → N) → W, Equivariant (σ.comp N.subtype) b ∧
      ∀ x, differential b x = j (a x)

theorem main :
    ∀ {k G V : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (N : Subgroup G) [N.Normal]
      (ρ : Representation k G V) (m : ℕ) (a : (Fin (m+2) → N) → V),
    Equivariant (ρ.comp N.subtype) a → differential a = 0 →
    (Effaceable N ρ a ↔
      ∃ b : (Fin (m+1) → N) → G → V, FiniteTranslates k b ∧
        (∀ n : N, ∀ x g, b (fun i => n * x i) g = b x (g * n.val)) ∧
        ∀ x g, differential (fun y => b y g) x = ρ g (a x)) ∧
    (∀ r : G → N, (∀ g (n : N), r (g * n.val) = n⁻¹ * r g) →
      FiniteTranslates k (fun (x : Fin (m+1) → N) g =>
        ρ g (a (Fin.cons (r g) x))) → Effaceable N ρ a) ∧
    (m = 0 → N.FiniteIndex → Effaceable N ρ a) := by sorry

end OMA.S_mo_382202_c2
