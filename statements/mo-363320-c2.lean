-- corrects: mo-363320
import Mathlib

/-!
MathOverflow 363320, on Bounded Approximate Identities in Ternary Banach
Algebras, Theorem 2.2. The proof uses binary products as entries of the
ternary operation. Does the given structure supply such a multiplication
on A? We test compatibility by requiring both bracketings to recover the
given triple product. Even existence can fail with bounded left and right
approximate identities. Even when possible, the value on an identity pair
need not be determined. This concerns internal multiplication only.
-/
namespace OMA.S_mo_363320_c2

open Filter Topology

def Ternary {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    (T : A → A → A → A) : Prop :=
  (∀ x y z w, T (x + w) y z = T x y z + T w y z ∧
    T x (y + w) z = T x y z + T x w z ∧ T x y (z + w) = T x y z + T x y w) ∧
  (∀ (r : ℂ) x y z, T (r • x) y z = r • T x y z ∧
    T x (r • y) z = r • T x y z ∧ T x y (r • z) = r • T x y z) ∧
  (∀ x y z, ‖T x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖) ∧
  (∀ x y z u v, T (T x y z) u v = T x (T y z u) v ∧
    T x (T y z u) v = T x y (T z u v))

def Compatible {A : Type} (T : A → A → A → A) (m : A → A → A) : Prop :=
  ∀ x y z, m (m x y) z = T x y z ∧ m x (m y z) = T x y z

def ContractiveProduct (m : ℂ → ℂ → ℂ) : Prop :=
  ∀ x y z : ℂ, m (x + y) z = m x z + m y z ∧ m x (y + z) = m x y + m x z ∧
    m (x * y) z = x * m y z ∧ m x (y * z) = y * m x z ∧ ‖m x y‖ ≤ ‖x‖ * ‖y‖

theorem main :
    (∀ {A ι : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
      [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (e f : ι → A),
      Bornology.IsBounded (Set.range fun i => (e i, f i)) ↔
        ∃ M : ℝ, ∀ i, ‖e i‖ ≤ M ∧ ‖f i‖ ≤ M) ∧
    (∃ (T : (ℂ × ℂ) → (ℂ × ℂ) → (ℂ × ℂ) → (ℂ × ℂ)) (e f : ℕ → ℂ × ℂ),
      Ternary T ∧ Bornology.IsBounded (Set.range fun i => (e i, f i)) ∧
      (∀ x, Tendsto (fun i => T (e i) (f i) x) atTop (𝓝 x) ∧
        Tendsto (fun i => T x (e i) (f i)) atTop (𝓝 x)) ∧
      ¬ ∃ m, Compatible T m) ∧
    (∃ (T : ℂ → ℂ → ℂ → ℂ) (m n : ℂ → ℂ → ℂ), Ternary T ∧
      (∀ x, T 1 1 x = x ∧ T x 1 1 = x) ∧
      ContractiveProduct m ∧ ContractiveProduct n ∧
      Compatible T m ∧ Compatible T n ∧ m 1 1 ≠ n 1 1) := by sorry

end OMA.S_mo_363320_c2
