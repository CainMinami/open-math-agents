import OMAReductions.R_oeis_a256963_R1_H3_R1
import Mathlib

/- Pair indices with opposite initial signs and nearby states just after
the fold in the recurrence. The bound in H2 controls the propagation of
a state error E for any fixed number of steps. Away from the fold this
identifies all subsequent signs in the block. Exchange the two ends
of the resulting prediction problem by splitting on the first sign. -/

namespace OMA.R_oeis_a256963_R1_H3_R1_H2_R2
open Filter Finset OMA.S_oeis_a256963
open scoped Topology

def H1 : Prop :=
  ∀ s : ℕ → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
    (∀ (d : ℕ) (u : ℕ → ℝ),
      (∀ i j : ℕ, (∀ a : ℕ, a < d → s (i+1+a) = s (j+1+a)) → u i = u j) →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, s i * u i) / (n:ℝ)) atTop (𝓝 0)) →
    ∀ (d : ℕ) (u : ℕ → ℝ),
      (∀ i j : ℕ, (∀ a : ℕ, a < d → s (i+a) = s (j+a)) → u i = u j) →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, s (i+d) * u i) / (n:ℝ)) atTop (𝓝 0)

def H2 : Prop :=
  ∀ g : ℕ → ℤ, (∀ i : ℕ, g (i+2) = |g (i+1) + 2*g i - ((i:ℤ)+3)|) →
    let s := fun i : ℕ => if 0 ≤ g (i+1) + 2*g i - ((i:ℤ)+3) then (1:ℝ) else -1
    ∀ (i j d : ℕ) (E : ℤ), |(i:ℤ) - j| ≤ E →
      |g (i+1) - g (j+1)| ≤ E → |g (i+2) - g (j+2)| ≤ E →
      (∀ a : ℕ, a < d → 4^(a+1)*E < g (i+a+3)) →
      ∀ a : ℕ, a < d → s (i+1+a) = s (j+1+a)

def H3 : Prop :=
  ∀ (s : ℕ → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
    ∀ (d : ℕ) (u : ℕ → ℝ),
    (∀ i j : ℕ, (∀ a : ℕ, a < d → s (i+1+a) = s (j+1+a)) → u i = u j) →
    ∀ bad : ℕ → Finset ℕ,
    Tendsto (fun n => ((bad n).card : ℝ) / n) atTop (𝓝 0) →
    (∀ n : ℕ, ∃ σ : ℕ → ℕ, Set.BijOn σ (range n) (range n) ∧
      ∀ i ∈ range n, i ∉ bad n →
        s i = -s (σ i) ∧ ∀ a : ℕ, a < d → s (i+1+a) = s (σ i+1+a)) →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, s i * u i) / (n:ℝ)) atTop (𝓝 0)

def H4 : Prop :=
  let s := fun i : ℕ => if 0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3) then (1:ℝ) else -1
  ∀ d : ℕ, ∃ bad : ℕ → Finset ℕ,
    Tendsto (fun n => ((bad n).card : ℝ) / n) atTop (𝓝 0) ∧
    ∀ n : ℕ, ∃ σ : ℕ → ℕ, Set.BijOn σ (range n) (range n) ∧
      ∀ i ∈ range n, i ∉ bad n →
        s i = -s (σ i) ∧ ∃ E : ℤ, |(i:ℤ) - σ i| ≤ E ∧
          |f (i+1) - f (σ i+1)| ≤ E ∧ |f (i+2) - f (σ i+2)| ≤ E ∧
          ∀ a : ℕ, a < d → 4^(a+1)*E < f (i+a+3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a256963_R1_H3_R1.H2 := by
  intro reverse close cancel pairing
  let s := fun i : ℕ => if 0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3) then (1:ℝ) else -1
  have sign (i : ℕ) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  apply reverse s sign
  intro d u mem
  obtain ⟨bad, rare, pairs⟩ := pairing d
  apply cancel s sign d u mem bad rare
  intro n
  obtain ⟨σ,perm,h⟩ := pairs n
  refine ⟨σ,perm,?_⟩
  intro i hi ok
  obtain ⟨hs,E,ht,h1,h2,margin⟩ := h i hi ok
  exact ⟨hs, close f (fun t => f.eq_3 t) i (σ i) d E ht h1 h2 margin⟩

end OMA.R_oeis_a256963_R1_H3_R1_H2_R2

