-- corrects: mo-296239
import Mathlib

/-!
MathOverflow 296239. Count the starting vertex. The first-step expectation
with t remaining draws gives one for stopping (including at an isolate),
and the additional expectation only on fresh draws. The denominator counts
all neighbors. On a finite graph the Green operator is a single inverse
on functions of the visited set and current vertex, shared by all starts.
-/
namespace OMA.S_mo_296239_c2
open scoped ENNReal
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

noncomputable def visits : ℕ → Finset V → V → ℝ
  | 0, _, _ => 1
  | t+1, S, v => 1 + ∑ u ∈ G.neighborFinset v \ S,
      (G.degree v : ℝ)⁻¹ * visits t (insert u S) u

abbrev Values (V : Type) := Finset V × V → ℝ

noncomputable def Q : Module.End ℝ (Values V) where
  toFun f p := ∑ u ∈ G.neighborFinset p.2 \ p.1,
    (G.degree p.2 : ℝ)⁻¹ * f (insert u p.1, u)
  map_add' f g := by ext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    ext p
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def mean (v : V) : ℝ≥0∞ :=
  ⨆ t : ℕ, ENNReal.ofReal (visits G t {v} v)

noncomputable def closed (v : V) : ℝ :=
  Ring.inverse (1 - Q G) (1 : Values V) ({v}, v)

theorem main : ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite],
    (∀ v : V, mean G v = ⨆ t : ℕ, ENNReal.ofReal
      ((∑ i ∈ Finset.range (t+1), Q G ^ i) (1 : Values V) ({v}, v))) ∧
    ∀ [Fintype V],
      Q G ^ (Fintype.card V + 1) = 0 ∧
      Ring.inverse (1 - Q G) = ∑ i ∈ Finset.range (Fintype.card V + 1), Q G ^ i ∧
      (∀ v, mean G v = ENNReal.ofReal (closed G v)) ∧
      ∀ t, Fintype.card V ≤ t →
        (∀ v, visits G t {v} v = closed G v) ∧
        (Fintype.card V : ℝ)⁻¹ * (∑ v, visits G t {v} v) =
          (Fintype.card V : ℝ)⁻¹ * ∑ v, closed G v := by sorry
end OMA.S_mo_296239_c2
