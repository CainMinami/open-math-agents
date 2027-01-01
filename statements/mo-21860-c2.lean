-- corrects: mo-21860
import Mathlib

/-!
原题 https://mathoverflow.net/questions/21860

固定阶时，在同构类上按自同构群阶的倒数加权，允许附加任意同构不变条件。
幂零类有正上界时，先按几何分布选择阶的指数，再在相应的阶内归一化。
这一构造无需假设未分层的 Cohen–Lenstra 权重在非交换群上可求和。
-/
namespace OMA.S_mo_21860_c2
open scoped ENNReal
noncomputable section

structure Rep (p n : ℕ) where
  carrier : Type
  [grp : Group carrier]
  [fin : Finite carrier]
  order_eq : Nat.card carrier = p ^ n
  pg : IsPGroup p carrier

variable {p n : ℕ}

instance (G : Rep p n) : Group G.carrier := G.grp
instance (G : Rep p n) : Finite G.carrier := G.fin

def iso (p n : ℕ) : Setoid (Rep p n) where
  r G H := Nonempty (G.carrier ≃* H.carrier)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Classes (p n : ℕ) := Quotient (iso p n)

def weight (x : Classes p n) : ℝ≥0∞ :=
  (Nat.card (x.out.carrier ≃* x.out.carrier) : ℝ≥0∞)⁻¹

def bounded (c : ℕ) (x : Classes p n) : Prop :=
  ∃ G : Rep p n, Quotient.mk (iso p n) G = x ∧
    Group.IsNilpotent G.carrier ∧ Group.nilpotencyClass G.carrier ≤ c

abbrev Layer (p c n : ℕ) := {x : Classes p n // bounded c x}

def inverseLaw (P : Classes p n → Prop) (μ : PMF (Subtype P)) : Prop :=
  ∀ x, 0 < μ x ∧ μ x = weight x.val * (∑' y : Subtype P, weight y.val)⁻¹

def prior (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n * 2⁻¹

theorem main : ∀ p : ℕ, Nat.Prime p →
    (∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      ∃! n : ℕ, Nat.card G = p ^ n) ∧
    (∀ n (G : Rep p n), weight (Quotient.mk (iso p n) G) =
      (Nat.card (G.carrier ≃* G.carrier) : ℝ≥0∞)⁻¹) ∧
    (∀ n, ∃ μ : PMF (Classes p n), ∀ x, 0 < μ x ∧
      μ x = weight x * (∑' y : Classes p n, weight y)⁻¹) ∧
    (∀ n (P : Classes p n → Prop), (∃ x, P x) →
      ∃ μ : PMF (Subtype P), inverseLaw P μ) ∧
    (∃ μ : PMF (Σ n, Layer p 0 n), ∀ x, μ x = 1) ∧
    (∀ c : ℕ, 0 < c →
      ∃ (ν : ∀ n, PMF (Layer p c n)) (μ : PMF (Σ n, Layer p c n)),
        (∀ n, inverseLaw (bounded c) (ν n)) ∧
        (∀ n, (∑' x : Layer p c n, μ ⟨n, x⟩) = prior n) ∧
        (∀ n (x : Layer p c n), 0 < μ ⟨n, x⟩ ∧ μ ⟨n, x⟩ = prior n * ν n x)) := by sorry
end
end OMA.S_mo_21860_c2
