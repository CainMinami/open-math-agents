-- corrects: wp-berry-tabor-conjecture-in-quantum-chaos
import Mathlib

/-!
Berry-Tabor conjecture in quantum chaos, https://en.wikipedia.org/wiki/Quantum_chaos#Berry–Tabor_conjecture
Credit: @Harry-Jing

What the source asks. In the generic case, for the quantum dynamics of a geodesic flow on a compact surface, the
energy eigenvalues behave like a sequence of independent random variables (Poisson statistics) provided that the
classical dynamics is completely integrable. The source calls this still open, and it is NOT proved here.

What this edition states (a PARTIAL answer). It settles, for the basic integrable family of the subject, the flat tori
R^2/L, what the word generic can mean: for topologically generic (Baire-generic) lattices L the eigenvalues do NOT
behave like independent random variables. This is the statement recorded in the survey that the source cites for the
conjecture, J. Marklof, The Berry-Tabor conjecture, Proc. 3rd European Congress of Mathematics (2001), section Pair
correlation (http://www.maths.bris.ac.uk/~majm/bib/3ecm.pdf), and credited there to P. Sarnak, Values at integers of
binary quadratic forms (1997): there is a set of flat tori, generic in the topological sense, whose pair correlation
density does not converge; generic tori in the measure-theoretic sense follow the Berry-Tabor prediction for the pair
correlation, topologically generic tori do not. We state it for the pair correlation and, in addition, for the consecutive
level spacing distribution P(s, N) of that survey, where the limit density predicted by Berry and Tabor is exp(-s); this
addition follows from the same argument, because the survey records (from a theorem of Landau) that P(s, N) tends to the
Dirac mass at 0 for the square torus and the tori commensurable with it.

What is NOT covered. The conjecture itself (Poisson statistics for generic integrable systems) is untouched: nothing is
said here about metrics other than flat ones, about genericity in the sense of Lebesgue measure, or about Sarnak's
positive theorem that the pair correlation is Poissonian for almost every flat torus. That the geodesic flow of a flat
torus is completely integrable (the momentum is conserved) is well known and is not part of the formal statement.

What the earlier statement got wrong: its counting function, its geodesics and its spectrum were not the real ones
(the spectrum was an unconstrained record unrelated to the metric), so it was not a statement about Laplace eigenvalues.
Here the spectrum is the actual spectrum of the Laplacian on the torus, with multiplicity.

Conventions. A lattice is given by a basis b 0, b 1 of the Euclidean plane; the pairs of vectors form the Baire space
Fin 2 → Plane, in which the bases are open and dense, and generic means for all b in a residual set (one containing a
countable intersection of dense open sets). The area is not fixed: after the rescaling below nothing depends on it. Functions on
the torus are functions on the plane invariant under translation by b 0 and b 1. The levels ev 0 ≤ ev 1 ≤ ... list the
eigenvalues of minus the Laplacian, repeated according to multiplicity; this property determines ev, and the theorem asserts that such a list exists and speaks about it. They are rescaled
by area / (4 pi), so that the mean spacing is 1 by Weyl's law. Every nonzero eigenvalue of a flat torus has even
multiplicity because of the symmetry x ↦ -x, so that the bare failure of the law exp(-s) for the full spectrum would be
cheap. The theorem therefore states the strong form, which is insensitive to this symmetry (it persists when each pair
of equal levels is counted once): along a sequence of N tending to infinity the spacing distribution collapses
to the Dirac mass at 0, and the number of pairs of levels at distance at most s, per level, tends to infinity.
-/

namespace OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2

open Filter Topology

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The eigenspace, for the eigenvalue `lam`, of minus the Laplacian on the flat torus `ℝ² / (ℤ b₀ + ℤ b₁)`: the
complex-valued `C²` functions `f` on the plane that are invariant under translation by `b 0` and `b 1` and satisfy
`-Δ f = lam f`. -/
def eigenspace (b : Fin 2 → Plane) (lam : ℝ) : Submodule ℂ (Plane → ℂ) where
  carrier := {f | ContDiff ℝ 2 f ∧ (∀ i x, f (x + b i) = f x) ∧
    ∀ x, -(Laplacian.laplacian f x) = (lam : ℂ) * f x}
  add_mem' := by
    rintro f g ⟨hf, hf', hf''⟩ ⟨hg, hg', hg''⟩
    refine ⟨hf.add hg, fun i x => by simp [hf', hg'], fun x => ?_⟩
    rw [hf.contDiffAt.laplacian_add hg.contDiffAt, neg_add, hf'', hg'', Pi.add_apply, mul_add]
  zero_mem' := by
    refine ⟨contDiff_const, fun i x => rfl, fun x => ?_⟩
    have h : Laplacian.laplacian (0 : Plane → ℂ) = (0 : Plane → ℂ) :=
      InnerProductSpace.laplacian_const (c := (0 : ℂ))
    simp [h]
  smul_mem' := by
    rintro c f ⟨hf, hf', hf''⟩
    refine ⟨contDiff_const.smul hf, fun i x => by simp [hf'], fun x => ?_⟩
    have h : Laplacian.laplacian (c • f) x = c • Laplacian.laplacian f x :=
      InnerProductSpace.laplacian_smul c hf.contDiffAt
    rw [h, ← smul_neg, hf'', Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- `ev` lists the spectrum of minus the Laplacian on the flat torus `ℝ² / (ℤ b₀ + ℤ b₁)` in increasing order and with
multiplicity: every real number `lam` occurs in the sequence exactly as many times as the dimension of its
eigenspace (so a number that is not an eigenvalue does not occur). -/
def IsSpectrum (b : Fin 2 → Plane) (ev : ℕ → ℝ) : Prop :=
  Monotone ev ∧ ∀ lam : ℝ, Cardinal.mk {j : ℕ // ev j = lam} = Module.rank ℂ (eigenspace b lam)

/-- The area of the flat torus `ℝ² / (ℤ b₀ + ℤ b₁)`. -/
noncomputable def area (b : Fin 2 → Plane) : ℝ := |b 0 0 * b 1 1 - b 0 1 * b 1 0|

/-- The `j`-th level rescaled to mean spacing one: by Weyl's law the mean spacing of the eigenvalues is
`4 π / area`. -/
noncomputable def level (b : Fin 2 → Plane) (ev : ℕ → ℝ) (j : ℕ) : ℝ := area b / (4 * Real.pi) * ev j

/-- The distribution function of the consecutive level spacings: the proportion of the indices `j < N` for which the
spacing between the levels `j` and `j + 1` is at most `s`. -/
noncomputable def spacingCDF (b : Fin 2 → Plane) (ev : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (((Finset.range N).filter (fun j => level b ev (j + 1) - level b ev j ≤ s)).card : ℝ) / N

/-- The pair correlation function: the number, divided by `N`, of ordered pairs of different indices `j, k < N` whose
levels are at distance at most `s`. For a Poisson process of intensity one it tends to `2 s`. -/
noncomputable def pairCorrelation (b : Fin 2 → Plane) (ev : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (((Finset.range N ×ˢ Finset.range N).filter
    (fun p => p.1 ≠ p.2 ∧ |level b ev p.1 - level b ev p.2| ≤ s)).card : ℝ) / N

/-- Topologically generic flat tori violate the Berry-Tabor prediction. For all `b` in a residual subset of the space of
pairs of plane vectors, `b` is a basis, the eigenvalues of the flat torus with period lattice `ℤ b₀ + ℤ b₁` can be
listed in increasing order with multiplicity, and the list `ev` has these properties: there is a sequence of integers
`N` tending to infinity along which the consecutive spacing distribution tends to the Dirac mass at `0` and the pair
correlation function tends to infinity at every `s > 0`; in particular the spacing distribution does not converge to
the exponential law `1 - exp (-s)`, and the pair correlation function does not converge at all. -/
theorem main :
    ∀ᶠ b : Fin 2 → Plane in residual (Fin 2 → Plane),
      LinearIndependent ℝ b ∧
      (∃ ev : ℕ → ℝ, IsSpectrum b ev) ∧
      ∀ ev : ℕ → ℝ, IsSpectrum b ev →
        (∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
          (∀ s : ℝ, 0 < s → Tendsto (fun k => spacingCDF b ev (N k) s) atTop (𝓝 1)) ∧
          (∀ s : ℝ, 0 < s → Tendsto (fun k => pairCorrelation b ev (N k) s) atTop atTop)) ∧
        (∀ s : ℝ, 0 < s →
          ¬ Tendsto (fun n => spacingCDF b ev n s) atTop (𝓝 (1 - Real.exp (-s)))) ∧
        (∀ s : ℝ, 0 < s →
          ¬ ∃ L : ℝ, Tendsto (fun n => pairCorrelation b ev n s) atTop (𝓝 L)) := by sorry

end OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2
