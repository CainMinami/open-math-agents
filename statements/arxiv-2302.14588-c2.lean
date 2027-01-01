-- corrects: arxiv-2302.14588
import Mathlib

/-!
Fractional Korn's inequalities without boundary conditions, https://arxiv.org/abs/2302.14588
(D. Harutyunyan, T. Mengesha, H. Mikayelyan, J. M. Scott)

Question. Korn's first and second inequality are proved there in the fractional Sobolev space
W^{s,p}(Ω; ℝⁿ) for bounded domains with small Lipschitz constant. "We conjecture that the
inequalities remain valid for vector fields defined over any Lipschitz domain." The second one is
|u|_{W^{s,p}(Ω)}^p ≤ C ([u]_{X^{s,p}(Ω)}^p + ‖u‖_{L^p(Ω)}^p), with C depending on Ω, s, p, where
[u]_{X^{s,p}} only sees the component of u(x) - u(y) along x - y.

Background result (a reduction). `main` proves that the second inequality is a local property of the
closure: for every bounded set D ⊆ ℝⁿ, 0 < s < 1, 1 ≤ p, it holds on D if and only if every point of
the closure of D has an open neighbourhood U such that it holds on D ∩ U. It also proves the
reverse bound [u]_{X^{s,p}(D)}^p ≤ |u|_{W^{s,p}(D)}^p. So for the second inequality the conjecture
only has to be checked on small pieces of Ω around each point of the closure, each with its own
constant; at interior points the piece can be a ball, which the theorem of the paper covers.
No new Lipschitz domain is settled here, and the first inequality (modulo rigid motions) is not
treated. The proof is the usual localization by cut-off functions, which the
paper also uses; we did not check whether this reduction is stated in the literature.

Model. Both p-th powers of seminorms are double integrals over D × D with values in [0, ∞]; the
inequality is required for all measurable u with finite W^{s,p}(D) norm. The parent statement was a
lemma on reflections across a Lipschitz graph. Credit: @pankajarm
-/

namespace OMA.S_arxiv_2302_14588_c2

open MeasureTheory
open scoped ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `∫_D |u|^p`. -/
noncomputable def normP {n : ℕ} (p : ℝ) (D : Set (E n)) (u : E n → E n) : ℝ≥0∞ :=
  ∫⁻ x in D, ENNReal.ofReal (‖u x‖ ^ p)

/-- `|u|_{W^{s,p}(D)}^p = ∫_D ∫_D |u(x) - u(y)|^p / |x - y|^{n + s p}`. -/
noncomputable def semiW {n : ℕ} (s p : ℝ) (D : Set (E n)) (u : E n → E n) : ℝ≥0∞ :=
  ∫⁻ z in D ×ˢ D, ENNReal.ofReal (‖u z.1 - u z.2‖ ^ p / ‖z.1 - z.2‖ ^ (n + s * p))
    ∂(volume.prod volume)

/-- `[u]_{X^{s,p}(D)}^p`: as before, with the difference replaced by its component along `x - y`. -/
noncomputable def semiX {n : ℕ} (s p : ℝ) (D : Set (E n)) (u : E n → E n) : ℝ≥0∞ :=
  ∫⁻ z in D ×ˢ D, ENNReal.ofReal
    ((|inner ℝ (u z.1 - u z.2) (z.1 - z.2)| / ‖z.1 - z.2‖) ^ p / ‖z.1 - z.2‖ ^ (n + s * p))
    ∂(volume.prod volume)

/-- The second fractional Korn inequality on `D`, for all `u` in `W^{s,p}(D)`. -/
def KornSecond {n : ℕ} (s p : ℝ) (D : Set (E n)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : E n → E n, Measurable u → semiW s p D u ≠ ∞ → normP p D u ≠ ∞ →
    semiW s p D u ≤ C * (semiX s p D u + normP p D u)

theorem main : ∀ (n : ℕ) (s p : ℝ), 0 < s → s < 1 → 1 ≤ p → ∀ D : Set (E n),
    Bornology.IsBounded D →
    (KornSecond s p D ↔ ∀ x ∈ closure D, ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧
      KornSecond s p (D ∩ U)) ∧
    (∀ u : E n → E n, semiX s p D u ≤ semiW s p D u) := by sorry

end OMA.S_arxiv_2302_14588_c2
