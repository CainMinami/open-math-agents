-- corrects: mo-162241
import Mathlib

/-!
MathOverflow 162241. A finite necessary and sufficient test for arbitrary costs
and supports. Homogenize the right hand side with coordinate none. Starting
with coordinate rays, cut by both sides of each row equation. Each cut keeps
the nonpositive rays and cancels opposite signs in pairs. All generated
coordinates are computed from integers using only addition and multiplication
with signs. The test enumerates binary exact covers and compares their values
against this finite list, without a real optimization oracle.
-/
namespace OMA.S_mo_162241_c2

abbrev Col (m k : ℕ) := Fin m ⊕ Fin k
abbrev Vec (m k : ℕ) := Option (Col m k) → ℝ
abbrev Form (m k : ℕ) := Vec m k →ₗ[ℝ] ℝ

variable {m k : ℕ}

def cover (B : Fin k → Finset (Fin m)) (x : Col m k → ℝ) (i : Fin m) : ℝ :=
  x (.inl i) + ∑ j ∈ Finset.univ.filter (fun j => i ∈ B j), x (.inr j)

def value (c : Col m k → ℕ) (x : Col m k → ℝ) : ℝ :=
  ∑ j, (c j : ℝ) * x j

def feasible (B : Fin k → Finset (Fin m)) (x : Col m k → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, cover B x i = 1

def binary (b : Col m k → Bool) : Col m k → ℝ :=
  fun j => if b j then 1 else 0

noncomputable section

def row (B : Fin k → Finset (Fin m)) (i : Fin m) : Form m k :=
  (LinearMap.proj (some (Sum.inl i)) : Form m k) +
    (∑ j ∈ Finset.univ.filter (fun j => i ∈ B j), (LinearMap.proj (some (Sum.inr j)) : Form m k)) -
    (LinearMap.proj none : Form m k)

def cut (g : Form m k) (R : Finset (Vec m k)) : Finset (Vec m k) := by
  classical
  exact R.filter (fun u => g u ≤ 0) ∪
    ((R.filter (fun u => 0 < g u)) ×ˢ (R.filter (fun v => g v < 0))).image
      (fun p => (-g p.2) • p.1 + g p.1 • p.2)

def rays (B : Fin k → Finset (Fin m)) : Finset (Vec m k) := by
  classical
  exact (Finset.univ : Finset (Fin m)).toList.foldl
    (fun R i => cut (-row B i) (cut (row B i) R))
    (Finset.univ.image fun j => Pi.single j (1 : ℝ))

def passes (B : Fin k → Finset (Fin m)) (c : Col m k → ℕ) : Prop :=
  ∃ b : Col m k → Bool, (∀ i, cover B (binary b) i = 1) ∧
    ∀ v ∈ rays B, value c (fun j => v (some j)) ≤ value c (binary b) * v none

theorem main :
    ∀ (m k : ℕ) (B : Fin k → Finset (Fin m)) (c : Col m k → ℕ),
      (∀ j, 2 ≤ (B j).card) → (∀ j, 0 < c j) →
      ((∃ x : Col m k → ℝ, feasible B x ∧ (∀ j, x j = 0 ∨ x j = 1) ∧
        ∀ y, feasible B y → value c y ≤ value c x) ↔ passes B c) := by sorry

end
end OMA.S_mo_162241_c2
