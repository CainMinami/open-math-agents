-- corrects: arxiv-1804.03438
import Mathlib

/-!
Frame Properties of Operator Orbits, https://arxiv.org/abs/1804.03438
Authors: Ole Christensen, Marzieh Hasannasab, Friedrich Philipp

Question (Section 1.2): "it is still an open problem whether there exist overcomplete Gabor frames or
wavelet frames that can be represented in the form (T^n f_0), n in Z, with a bounded operator T".

Partial answer: `main` excludes such a representation for every enumeration of the frame that contains
arbitrarily long runs of consecutive translates, in either direction (every rectangular spiral through the
index lattice does). Let F be a Gabor system `e^{2 pi i m b x} g(x - n a)` or a wavelet system
`a^{j/2} psi(a^j x - k b)` which is an overcomplete frame of L^2(R), and suppose the pure translates
`g(x - n a)`, n in Z (respectively `psi(x - k b)`, k in Z) satisfy no nonzero square-summable linear
relation (for a Gaussian window g with ab < 1 both hypotheses hold). Then no bijection `σ : Z -> Z x Z` with such
runs, no bounded bijective operator T with bounded inverse and no vector f satisfy `F (σ n) = T^n f` for all n.
What stays open: enumerations without long translate runs, and generators whose translates are dependent.

Modelling: L^2(R) is `Lp ℂ 2 volume`; `IsGabor`, `IsWavelet` describe the system up to null sets. For a frame,
"overcomplete" (not a Riesz basis) means that a nonzero square-summable family c satisfies sum c_p F_p = 0.
The parent statement was Corollary 4.5 of the paper, which mentions neither Gabor nor wavelet frames.
Known later: R. Corso (arXiv:2004.02152) excludes every enumeration of a Gabor frame when ab is irrational or when g
has support in an interval of length a. We did not check whether the remaining cases of `main` are in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1804_03438_c2

open MeasureTheory

/-- The Hilbert space `L²(ℝ)`. -/
abbrev L2 : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- `F (m, n)` is the function `e^{2πi m b x} g(x - n a)`. -/
def IsGabor (a b : ℝ) (g : ℝ → ℂ) (F : ℤ × ℤ → L2) : Prop :=
  ∀ m n : ℤ, (F (m, n) : ℝ → ℂ) =ᵐ[volume]
    fun x => Complex.exp (2 * Real.pi * Complex.I * (m * b * x : ℝ)) * g (x - n * a)

/-- `F (j, k)` is the function `a^{j/2} ψ(a^j x - k b)`. -/
def IsWavelet (a b : ℝ) (ψ : ℝ → ℂ) (F : ℤ × ℤ → L2) : Prop :=
  ∀ j k : ℤ, (F (j, k) : ℝ → ℂ) =ᵐ[volume]
    fun x => ((Real.sqrt (a ^ j) : ℝ) : ℂ) * ψ (a ^ j * x - k * b)

/-- The frame inequalities `A ‖h‖² ≤ ∑ |⟨F p, h⟩|² ≤ B ‖h‖²`. -/
def IsFrame (F : ℤ × ℤ → L2) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h : L2,
    Summable (fun p => ‖inner ℂ (F p) h‖ ^ 2) ∧
    A * ‖h‖ ^ 2 ≤ ∑' p, ‖inner ℂ (F p) h‖ ^ 2 ∧ ∑' p, ‖inner ℂ (F p) h‖ ^ 2 ≤ B * ‖h‖ ^ 2

/-- The family `v` has a nonzero square-summable linear relation. -/
def HasRelation {ι : Type} (v : ι → L2) : Prop :=
  ∃ c : ι → ℂ, c ≠ 0 ∧ Summable (fun i => ‖c i‖ ^ 2) ∧ HasSum (fun i => c i • v i) 0

/-- The enumeration `σ` has arbitrarily long runs of consecutive translates, in one of the two
directions `s = 1` or `s = -1`. -/
def HasLongTranslateRuns (σ : ℤ ≃ ℤ × ℤ) : Prop :=
  ∀ L : ℕ, ∃ q m n s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ i : ℤ, |i| ≤ L → σ (q + i) = (m, n + s * i)

theorem main : ∀ (a b : ℝ) (g : ℝ → ℂ) (F : ℤ × ℤ → L2), 0 < a → 0 < b →
    (IsGabor a b g F ∨ IsWavelet a b g F) → IsFrame F → HasRelation F →
    ¬ HasRelation (fun n : ℤ => F (0, n)) →
    ∀ σ : ℤ ≃ ℤ × ℤ, HasLongTranslateRuns σ →
      ¬ ∃ (T : L2 ≃L[ℂ] L2) (f : L2), ∀ n : ℤ, F (σ n) = (T ^ n) f := by sorry

end OMA.S_arxiv_1804_03438_c2
