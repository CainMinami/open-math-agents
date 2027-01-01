-- corrects: mo-472679
import Mathlib

namespace OMA.S_mo_472679_c2

abbrev L (n : ℕ) := Fin n → ℤ

def residue {n : ℕ} (d : ℕ) : L n →ₗ[ℤ] (Fin n → ZMod d) :=
  LinearMap.pi fun i => (Int.castRingHom (ZMod d)).toIntLinearMap.comp
    (LinearMap.proj i)

/-!
原题 https://mathoverflow.net/questions/472679

用格的饱和化 S、最小正模数 d 和有限剩余子群 C 分类。
P 除以群阶后是有理等变投影。C 的稳定性用 S 中的代表元表述。
-/

def Projected {G : Type} [Group G] [Finite G] {n : ℕ}
    (ρ : G →* L n ≃ₗ[ℤ] L n) (S : Submodule ℤ (L n)) : Prop :=
  ∃ P : L n →ₗ[ℤ] L n,
    (∀ g x, P (ρ g x) = ρ g (P x)) ∧
    (∀ x, P x ∈ S) ∧
    (∀ x, x ∈ S ↔ P x = (Nat.card G : ℤ) • x)

def Code {G : Type} [Group G] {n : ℕ} (ρ : G →* L n ≃ₗ[ℤ] L n)
    (S : Submodule ℤ (L n)) (d : ℕ) (C : Submodule ℤ (Fin n → ZMod d)) : Prop :=
  C ≤ S.map (residue d) ∧
  ∀ g : G, ∀ x ∈ S, residue d x ∈ C → residue d (ρ g x) ∈ C

theorem main : ∀ (G : Type) [Group G] [Finite G] (n : ℕ)
    (ρ : G →* L n ≃ₗ[ℤ] L n) (H : Submodule ℤ (L n)),
    (∀ g : G, ∀ x ∈ H, ρ g x ∈ H) ↔
    ∃! S : Submodule ℤ (L n), Projected ρ S ∧
      ∃ d : ℕ, IsLeast {k : ℕ | 0 < k ∧ ∀ x ∈ S, (k : ℤ) • x ∈ H} d ∧
        ∃! C : Submodule ℤ (Fin n → ZMod d), Code ρ S d C ∧
          ∀ x, x ∈ H ↔ x ∈ S ∧ residue d x ∈ C := by sorry

end OMA.S_mo_472679_c2
