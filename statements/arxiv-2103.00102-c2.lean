-- corrects: arxiv-2103.00102
import Mathlib

/-!
A characterization of the product of the rational numbers and complete Erdős space,
https://arxiv.org/abs/2103.00102 (Rodrigo Hernández-Gutiérrez and Alfredo Zaragoza)

Question. "An interesting open question that is left open is whether σ𝔈_c^ω, the σ-product of
countably many copies of 𝔈_c, is homeomorphic to ℚ × 𝔈_c."

Background result (a necessary condition). `main` proves that neither σ𝔈_c^ω nor ℚ × 𝔈_c is a
Baire space: each is a countable union of closed sets with empty interior (the sets of points
vanishing from coordinate N on, resp. the slices {q} × 𝔈_c). So both are meagre in themselves
and, by the Baire category theorem, neither is completely metrizable. This property does not
tell the two spaces apart; whether they are homeomorphic is not covered and stays open.
This is a standard fact.

Model. 𝔈_c = {x ∈ ℓ² : x_n ∈ {0} ∪ {1/(m+1) : m ∈ ℕ} for all n}, as a subspace of ℓ²;
σ𝔈_c^ω is the set of sequences in 𝔈_c that are eventually 0, with the product topology.
The parent stated Lemma 4.7 of the paper, a continuity lemma. Credit: @pankajarm
-/

namespace OMA.S_arxiv_2103_00102_c2

/-- Complete Erdős space. -/
abbrev Ec : Type :=
  {x : lp (fun _ : ℕ => ℝ) 2 // ∀ n, x n = 0 ∨ ∃ m : ℕ, x n = 1 / ((m : ℝ) + 1)}

/-- The point 0 of `Ec`. -/
noncomputable def Ec.zero : Ec := ⟨0, fun _ => Or.inl rfl⟩

/-- The σ-product: sequences in `Ec` that are eventually `0`. -/
abbrev SigmaEc : Type := {x : ℕ → Ec // ∃ N, ∀ n, N ≤ n → x n = Ec.zero}

theorem main : ¬ BaireSpace SigmaEc ∧ ¬ BaireSpace (ℚ × Ec) := by sorry

end OMA.S_arxiv_2103_00102_c2
