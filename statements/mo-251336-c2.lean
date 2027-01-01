-- corrects: mo-251336
import Mathlib

/-!
MathOverflow 251336. The measurable region may in particular be a trace window.
Block a has dimension d a + 1. The coefficient at (a,i,j) multiplies ρᵃᵢⱼ,
so it is the (j,i) entry of the unknown matrix in the trace convention.

For N coefficients, tabulate unordered pairs once, omitting the entire
column-zero principal block of each representation. This leaves
N(N+1)/2 - ∑ₐ (d a + 1)(d a + 2)/2 product integrals, plus the region mass.
Only the N right-hand-side integrals depend on the target.
-/
namespace OMA.S_mo_251336_c2
open MeasureTheory
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] {ℓ : ℕ}
variable {d : Fin (ℓ + 1) → ℕ}

abbrev Idx (d : Fin (ℓ + 1) → ℕ) :=
  Σ a, Fin (d a + 1) × Fin (d a + 1)

structure Band (G : Type) [Group G] [TopologicalSpace G] (d : Fin (ℓ + 1) → ℕ) where
  ρ : ∀ a, G →* Matrix (Fin (d a + 1)) (Fin (d a + 1)) ℝ
  cont : ∀ a i j, Continuous fun g => ρ a g i j
  orth : ∀ a g i j, (∑ k, ρ a g i k * ρ a g j k) = if i = j then 1 else 0
  irred : ∀ a (W : Submodule ℝ (Fin (d a + 1) → ℝ)),
    (∀ g v, v ∈ W → (ρ a g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

def entry (R : Band G d) (x : Idx d) : C(G, ℝ) :=
  ⟨fun g => R.ρ x.1 g x.2.1 x.2.2, R.cont _ _ _⟩

variable [MeasurableSpace G]

def table (R : Band G d) (ν : Measure G) : Sym2 (Idx d) → ℝ :=
  Sym2.lift ⟨fun x y =>
    if x.1 = y.1 ∧ x.2.2 = 0 ∧ y.2.2 = 0 then 0
    else ∫ g, entry R x g * entry R y g ∂ν, by
      intro x y
      simp only [eq_comm (a := y.1) (b := x.1), and_comm (a := y.2.2 = 0) (b := x.2.2 = 0),
        mul_comm (entry R y _) (entry R x _)]⟩

def rebuild (m : ℝ) (T : Sym2 (Idx d) → ℝ) : Matrix (Idx d) (Idx d) ℝ :=
  fun x y =>
    if h : x.1 = y.1 ∧ x.2.2 = 0 ∧ y.2.2 = 0 then
      let j : Fin (d x.1 + 1) := Fin.cast (congrArg (fun a => d a + 1) h.1.symm) y.2.1
      (if x.2.1 = j then m else 0) -
        ∑ k : Fin (d x.1), T s(⟨x.1, x.2.1, k.succ⟩, ⟨x.1, j, k.succ⟩)
    else T s(x, y)

def loss (R : Band G d) (ν : Measure G) (f : Lp ℝ 2 ν) (c : Idx d → ℝ) :=
  ∫ g, (f g - ∑ x, c x * entry R x g) ^ 2 ∂ν

theorem main : ∀ [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (R : Band G d) (S : Set G) (_hS : MeasurableSet S),
    let ν := μ.restrict S
    let A := rebuild (ν.real Set.univ) (table R ν)
    (∀ x y, A x y = ∫ g, entry R x g * entry R y g ∂ν) ∧
    ∀ f : Lp ℝ 2 ν,
      let b := fun x => ∫ g, entry R x g * f g ∂ν
      (∃ c, A.mulVec c = b) ∧
      ∀ c, A.mulVec c = b → ∀ a, loss R ν f c ≤ loss R ν f a := by sorry

end
end OMA.S_mo_251336_c2
