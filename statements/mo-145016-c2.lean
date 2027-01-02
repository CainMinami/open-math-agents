-- corrects: mo-145016
import Mathlib

/-!
Henrique de Oliveira, https://mathoverflow.net/questions/145016

We use Volterra convolution and the partial law on nonzero real L² classes.
Even two nonzero factors can have zero product after truncation. The law
therefore applies precisely to triples of nonzero classes related by convolution.
The characterization gives free real parameters on a family of actual inputs
and a fixed finite rational reconstruction formula at every other input.
-/
namespace OMA.S_mo_145016_c2
open MeasureTheory

noncomputable abbrev μ := volume.restrict (Set.Icc (0 : ℝ) 1)
abbrev X := {f : Lp ℝ 2 μ // f ≠ 0}

def ProductAt (f g h : X) : Prop :=
  ∀ᵐ x ∂μ, h.val x = ∫ t in (0 : ℝ)..x, f.val t * g.val (x - t)

def Solution (H : X → ℝ) : Prop :=
  ∀ f g h, ProductAt f g h → H h = H f + H g

theorem main : ∃ (ι : Type) (u : ι → X) (c : X → (ι →₀ ℚ)), Function.Injective u ∧
    (∀ i : ι, c (u i) = Finsupp.single i 1) ∧
    ∀ H : X → ℝ, Solution H ↔
      ∃ a : ι → ℝ, ∀ f, H f = (c f).sum (fun i q => q • a i) := by
  sorry
end OMA.S_mo_145016_c2
