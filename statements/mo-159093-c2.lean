-- corrects: mo-159093
import Mathlib

/-!
# Weak convergence in the space of Lipschitz functions
MathOverflow 159093, yhay81. https://mathoverflow.net/questions/159093

We represent g by its bounded array of divided differences, zero on the diagonal.
Its infinity norm is precisely the Lipschitz constant. Anchoring at zero makes
the representation injective, with inverse given by value below.
Reindex the uniformly convergent subsequence as u. The criterion asks for
arbitrarily good Lipschitz-norm approximation by finite convex combinations
from EVERY further subsequence. It uses no dual functionals on the right.
-/

namespace OMA.S_mo_159093_c2
open Filter Topology

abbrev I := Set.Icc (0 : ℝ) 1
abbrev D := lp (fun _ : I × I => ℝ) ⊤

def X : Submodule ℝ D where
  carrier := {d | ∃ g : I → ℝ, g 0 = 0 ∧ ∀ x y : I,
    d (x,y) = (g x - g y) / dist x y}
  zero_mem' := by
    refine ⟨fun _ => 0, rfl, fun x y => ?_⟩
    simp
  add_mem' := by
    rintro a b ⟨g,hg,ha⟩ ⟨f,hf,hb⟩
    refine ⟨fun x => g x + f x, by simp [hg,hf], fun x y => ?_⟩
    change a (x,y) + b (x,y) = _
    rw [ha,hb,← add_div]
    congr 1
    ring
  smul_mem' := by
    rintro c a ⟨g,hg,ha⟩
    refine ⟨fun x => c * g x, by simp [hg], fun x y => ?_⟩
    change c * a (x,y) = _
    rw [ha, ← mul_div_assoc, mul_sub]

def value (f : X) (x : I) : ℝ := f.val (x,0) * dist x 0

theorem main :
    ∀ (K : ℝ) (u : ℕ → X) (f : X),
      (∀ n, ‖u n‖ ≤ K) →
      TendstoUniformly (fun n => value (u n)) (value f) atTop →
      ((∀ L : X →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L f))) ↔
        ∀ s : ℕ → ℕ, StrictMono s →
          f ∈ closure (convexHull ℝ (Set.range (fun n => u (s n))))) := by
  sorry

end OMA.S_mo_159093_c2
