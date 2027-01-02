-- corrects: mo-158596
import Mathlib

/-!
MathOverflow 158596 的否定答案。取五进辛平面和核为 ℤ₅ 的加性特征。
采用光滑复表示。固定 Heisenberg 中心特征，并要求双覆盖的核按符号作用。
Weil 表示限制到 Heisenberg 群不可约，故只需构造限制可约的联合不可约表示。

以下用带整数结构的群表示法描述 Jacobi 群。M 是 SL₂ 的双覆盖，
h 是 Heisenberg 坐标，乘积给出半直积。论证对有如下整数结构的任一
双覆盖都成立，特别包括 Mp₂。取 Mp₂ 在 SL₂(ℤ₅) 上的标准分裂，
K 是主同余子群的提升与 H(ℤ₅) 的半直积，a、b 是该分裂下的
上幺幂元及对角元。只列出证明所需的整数子群关系。
-/
namespace OMA.S_mo_158596_c2

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ℚ_[5]
abbrev Mat := Matrix.SpecialLinearGroup (Fin 2) F

structure Jacobi (G : Type) [Group G] [TopologicalSpace G] where
  M : Subgroup G
  π : G →* Mat
  ε : G
  cover : ∀ A : Mat, ∃ m ∈ M, π m = A
  kernel : ∀ m ∈ M, π m = 1 ↔ m = 1 ∨ m = ε
  eps_mem : ε ∈ M
  eps_ne : ε ≠ 1
  eps_sq : ε * ε = 1
  eps_comm : ∀ g, ε * g = g * ε
  h : F → F → F → G
  coords : Function.Bijective (fun p : M × F × F × F =>
    p.1.val * h p.2.1 p.2.2.1 p.2.2.2)
  h_one : h 0 0 0 = 1
  h_mul : ∀ x y t u v s, h x y t * h u v s =
    h (x + u) (y + v) (t + s + (x*v - y*u)/2)
  h_proj : ∀ x y t, π (h x y t) = 1
  action : ∀ m ∈ M, ∀ x y t, m * h x y t =
    h ((π m).1 0 0*x + (π m).1 0 1*y) ((π m).1 1 0*x + (π m).1 1 1*y) t * m
  central : ∀ g t, h 0 0 t * g = g * h 0 0 t
  K : OpenSubgroup G
  lattice : ∀ x y t, h x y t ∈ K ↔ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖t‖ ≤ 1
  separated : ∀ t, ε * h 0 0 t ∉ K
  level : ∀ k ∈ K, ‖(π k).1 0 1‖ < 1
  a : G
  b : G
  a_mem : a ∈ M
  b_mem : b ∈ M
  unipotent : (π a).1 = !![1, 1; 0, 1]
  diagonal : (π b).1 = !![2, 0; 0, (2:F)⁻¹]
  a_normalizes : ∀ k ∈ K, a⁻¹ * k * a ∈ K
  b_normalizes : ∀ k ∈ K, b⁻¹ * k * b ∈ K
  level_pow : a ^ 5 ∈ K
  conjugacy : b * a = a ^ 4 * b

def Smooth {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ v, ∀ᶠ g in nhds (1 : G), ρ g v = v

def HIrreducible {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℂ V] (J : Jacobi G) (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ S : Submodule ℂ V,
    (∀ x y t, ∀ v ∈ S, ρ (J.h x y t) v ∈ S) → S = ⊥ ∨ S = ⊤

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (J : Jacobi G) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
    (∀ t : F, ψ t = 1 ↔ ‖t‖ ≤ 1) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ G V),
      Smooth ρ ∧ ρ.IsIrreducible ∧
      (∀ t v, ρ (J.h 0 0 t) v = ψ t • v) ∧ (∀ v, ρ J.ε v = -v) ∧
      ¬ HIrreducible J ρ := by sorry

end OMA.S_mo_158596_c2
