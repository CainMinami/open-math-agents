-- corrects: mo-184657
import Mathlib

/-!
MathOverflow 184657. We use K = ℚ_p as allowed in the question.
In Definition 2.5.1 of Kedlaya, write b = p^(-r) and ρ = p^(-s).
The stages have all interior Gauss seminorms with b ≤ ρ < 1.
We work in coefficient coordinates. Products are specified by their
convergent convolution sums, so the ideal absorption law can be stated
without a bundled ring instance.
-/

namespace OMA.S_mo_184657_c2

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

def Stage (b : ℝ) (f : ℤ → ℚ_[p]) : Prop :=
  0 < b ∧ b < 1 ∧ ∀ ρ : ℝ, b ≤ ρ → ρ < 1 →
    Tendsto (fun i : ℤ => ‖f i‖ * ρ ^ i) atTop (𝓝 0) ∧
    Tendsto (fun i : ℤ => ‖f i‖ * ρ ^ i) atBot (𝓝 0)

def Robba (f : ℤ → ℚ_[p]) : Prop := ∃ b, Stage b f

def IsIntegralSeries (f : ℤ → ℚ_[p]) : Prop := Robba f ∧ ∀ i, ‖f i‖ ≤ 1

/-- Final topology in ambient coordinates, restricted to Robba series when
testing powers. Each stage uses finite intersections of Gauss balls.
Strict bounds on all coefficients are equivalent to a strict bound on
their supremum since the weighted coefficients vanish at both ends. -/
def robbaTopology (p : ℕ) [Fact p.Prime] : TopologicalSpace (ℤ → ℚ_[p]) where
  IsOpen U := ∀ b f, Stage b f → f ∈ U →
    ∃ S : Finset ℝ, (∀ ρ ∈ S, b ≤ ρ ∧ ρ < 1) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ g, Stage b g → (∀ ρ ∈ S, ∀ i : ℤ, ‖g i - f i‖ * ρ ^ i < ε) → g ∈ U
  isOpen_univ := by
    intro b f _ _
    exact ⟨∅, by simp, 1, one_pos, fun _ _ _ => trivial⟩
  isOpen_inter := by
    classical
    intro U V hU hV b f hf h
    obtain ⟨S, hS, ε, he, hu⟩ := hU b f hf h.1
    obtain ⟨T, hT, δ, hd, hv⟩ := hV b f hf h.2
    refine ⟨S ∪ T, ?_, min ε δ, lt_min he hd, ?_⟩
    · intro ρ hρ
      exact (Finset.mem_union.mp hρ).elim (hS ρ) (hT ρ)
    · intro g hg H
      exact ⟨hu g hg fun ρ hr i => lt_of_lt_of_le
        (H ρ (Finset.mem_union_left _ hr) i) (min_le_left _ _),
        hv g hg fun ρ hr i => lt_of_lt_of_le
        (H ρ (Finset.mem_union_right _ hr) i) (min_le_right _ _)⟩
  isOpen_sUnion := by
    rintro D hD b f hf ⟨U, hU, hu⟩
    obtain ⟨S, hS, ε, he, H⟩ := hD U hU b f hf hu
    exact ⟨S, hS, ε, he, fun g hg h => ⟨U, hU, H g hg h⟩⟩

noncomputable def monomial (p : ℕ) [Fact p.Prime] (k : ℤ) : ℤ → ℚ_[p] :=
  fun i => if i = k then 1 else 0

def Product (f g h : ℤ → ℚ_[p]) : Prop :=
  ∀ i, HasSum (fun j : ℤ => f j * g (i - j)) (h i)

def NilpotentInTopology (f : ℤ → ℚ_[p]) : Prop :=
  ∃ u : ℕ → ℤ → ℚ_[p], u 0 = monomial p 0 ∧ (∀ n, Robba (u n)) ∧
    (∀ n, Product f (u n) (u (n+1))) ∧
    Tendsto u atTop (@nhds _ (robbaTopology p) 0)

/-- The ideal assertion in Definition 2.5.10 fails even over ℚ_p. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    IsIntegralSeries (monomial p 1) ∧ IsIntegralSeries (monomial p (-1)) ∧
    Product (monomial p 1) (monomial p (-1)) (monomial p 0) ∧
    NilpotentInTopology (monomial p 1) ∧
    ¬ NilpotentInTopology (monomial p 0) ∧
    ¬ (∀ f g h : ℤ → ℚ_[p], IsIntegralSeries f → IsIntegralSeries g →
      IsIntegralSeries h → Product f g h → NilpotentInTopology f →
      NilpotentInTopology h) := by sorry

end OMA.S_mo_184657_c2
