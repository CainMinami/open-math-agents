-- corrects: mo-407051
import Mathlib

/-!
MathOverflow 407051. A group-theoretic classification by factorizations.
Remove the symmetric direct factor from isolated points. For the remaining
group D, look for a core-free subgroup H and a self-inverse nonidentity
double coset HtH. The obstruction is a proper core-free factorization
K = f(D)L extending H to L without enlarging the trace of that double
coset. This test involves only abstract groups, subgroups and multiplication.
For finite D it suffices to test K of order at most [D:H]!, since K acts
faithfully on K/L. No finiteness or connectivity is assumed.
-/

namespace OMA.S_mo_407051_c2

def autos {V : Type} (A : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ x y, A.Adj (σ x) (σ y) ↔ A.Adj x y}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x y
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a.symm x) (a.symm y)).symm

def arcTransitive {V : Type} (A : SimpleGraph V) : Prop :=
  ∀ x y u v, A.Adj x y → A.Adj u v → ∃ σ : autos A, σ.val x = u ∧ σ.val y = v

def coreFree {D : Type} [Group D] (H : Subgroup D) : Prop :=
  ∀ g : D, (∀ x : D, x⁻¹ * g * x ∈ H) → g = 1

def dc {D : Type} [Group D] (H : Subgroup D) (t g : D) : Prop :=
  ∃ h ∈ H, ∃ j ∈ H, g = h * t * j

def maximalPair {D : Type} [Group D] (H : Subgroup D) (t : D) : Prop :=
  ∀ (K : Type) [Group K] (f : D →* K) (L : Subgroup K),
    Function.Injective f → coreFree L →
    (∀ k : K, ∃ d : D, (f d)⁻¹ * k ∈ L) →
    (∀ d : D, f d ∈ L ↔ d ∈ H) →
    (∀ d : D, dc L (f t) (f d) ↔ dc H t d) →
    Function.Surjective f

theorem main : ∀ (G : Type) [Group G],
    (∃ (V : Type) (A : SimpleGraph V), arcTransitive A ∧ Nonempty (G ≃* autos A)) ↔
    (∃ I : Type, Nonempty (G ≃* Equiv.Perm I)) ∨
    ∃ (I D : Type) (_ : Group D), Nonempty (G ≃* (D × Equiv.Perm I)) ∧
      ∃ (H : Subgroup D) (t : D), coreFree H ∧ t ∉ H ∧
        dc H t t⁻¹ ∧ maximalPair H t := by sorry

end OMA.S_mo_407051_c2
