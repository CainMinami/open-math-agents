-- corrects: arxiv-2010.09708
import Mathlib

/-!
Planar kinematics: the biadjoint amplitude is a Catalan number (the case k = 2), https://arxiv.org/abs/2010.09708
Credit: @Harry-Jing

Freddy Cachazo and Nick Early, Planar Kinematics: Cyclic Fixed Points, Mirror Superpotential, k-Dimensional
Catalan Numbers, and Root Polytopes. The problem of the paper is the conjecture that the generalized biadjoint
amplitude m_n^(k)(I,I), a sum over the solutions of the scattering equations on the configuration space of n points
of CP^(k-1), takes on planar kinematics the value of the k-dimensional Catalan number C^(k)_(n-k). The paper checks
it for finitely many pairs (k,n) with k at least 3, and records (Section 7.1, Explicit Results) that it is a theorem
for k = 2 and every n.

This edition is a PARTIAL ANSWER: it states that settled case, the conjecture for k = 2 and all n at least 4, where
C^(2)_(n-2) is the ordinary Catalan number. The value was conjectured by Cachazo, He and Yuan (2013,
https://arxiv.org/abs/1306.6575 and https://arxiv.org/abs/1309.0885) and follows from the theorem of Dolan and Goddard
(https://arxiv.org/abs/1311.5200) that the sum over solutions equals the sum over planar cubic Feynman diagrams, each
of which is 1 on planar kinematics. NOT covered: the conjecture for k at least 3, which the paper leaves open.

The earlier statement only said that a sum of roots of unity over a shift-invariant set of exponents vanishes, one
elementary step of the proof of another theorem of the paper; it mentioned neither amplitudes nor Catalan numbers.

Conventions. The labels 1, ..., n are the elements of ZMod n, so that indices are cyclic. A configuration of n points
of CP^1 is given by inhomogeneous coordinates z : ZMod n -> C; every configuration has such a representative, since a
Moebius transformation moves n given points away from infinity. As in the paper, only the minors that enter the
potential have to be nonzero (points of the extended space), so that two labels with vanishing kinematic invariant may
sit at the same point. The sum over solutions is a sum over configurations, that is over classes modulo Moebius
transformations: it is written as a sum over any finite set R with exactly one representative of each class, and the
theorem holds for every such R and for every choice of the frames in the reduced determinants. The paper fixes the
reduced determinant up to sign; the overall sign (-1)^(n-3) is the one of Cachazo, He and Yuan, for which every
planar Feynman diagram contributes positively.
-/

namespace OMA.S_arxiv_2010_09708_c2

/-- Planar kinematics for `k = 2`: the coefficients `s a b` of the potential
`∑ i, log (p (i, i+1) / p (i, i+2)) = ∑_{a < b} s a b * log (p (a, b))`, indices modulo `n`. So `s (i, i+1) = 1`,
`s (i, i+2) = -1` and all others vanish when `5 ≤ n`; for `n = 4` the pair `{i, i+2}` occurs twice and gets `-2`. -/
def planarKinematics (n : ℕ) (a b : ZMod n) : ℂ :=
  (if b = a + 1 then 1 else 0) + (if a = b + 1 then 1 else 0)
    - (if b = a + 2 then 1 else 0) - (if a = b + 2 then 1 else 0)

/-- `z` solves the scattering equations of the kinematics `s`: the minors `p (a, b) = z b - z a` that enter the
potential `∑_{a < b} s a b * log (p (a, b))` are nonzero, and all its first derivatives
`∑ b, s a b / (z a - z b)` vanish (terms with `s a b = 0` are absent). -/
def IsSolution {n : ℕ} [NeZero n] (s : ZMod n → ZMod n → ℂ) (z : ZMod n → ℂ) : Prop :=
  (∀ a b, s a b ≠ 0 → z a ≠ z b) ∧ ∀ a, ∑ b, s a b / (z a - z b) = 0

/-- `z` and `w` represent the same configuration of points of the projective line: some invertible Moebius
transformation maps every `z i` to `w i`. -/
def SameConfiguration {n : ℕ} (z w : ZMod n → ℂ) : Prop :=
  ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
    ∀ i, γ * z i + δ ≠ 0 ∧ w i = (α * z i + β) / (γ * z i + δ)

/-- `R` consists of solutions and contains exactly one representative of every solution configuration. -/
def IsSolutionSet {n : ℕ} [NeZero n] (s : ZMod n → ZMod n → ℂ) (R : Finset (ZMod n → ℂ)) : Prop :=
  (∀ z ∈ R, IsSolution s z) ∧ ∀ z, IsSolution s z → ∃! r, r ∈ R ∧ SameConfiguration z r

/-- The Hessian matrix of the potential, which is the Jacobian matrix of the scattering equations: the entry
`(a, b)` is the second derivative with respect to `z a` and `z b`. -/
noncomputable def hessian {n : ℕ} [NeZero n] (s : ZMod n → ZMod n → ℂ) (z : ZMod n → ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun a b => if a = b then -∑ c, s a c / (z a - z c) ^ 2 else s a b / (z a - z b) ^ 2

/-- The product `p (t 0, t 1) * p (t 0, t 2) * p (t 1, t 2)` of the three minors on the labels `t 0, t 1, t 2`.
These labels are a frame for `z` when it is nonzero. -/
def frameVandermonde {n : ℕ} (z : ZMod n → ℂ) (t : Fin 3 → ZMod n) : ℂ :=
  (z (t 1) - z (t 0)) * (z (t 2) - z (t 0)) * (z (t 2) - z (t 1))

/-- The reduced determinant of the Hessian with respect to the frame `t`: delete the three rows and the three columns
with labels in `t`, take the determinant, and divide by the square of `frameVandermonde z t`. -/
noncomputable def reducedDet {n : ℕ} [NeZero n] (s : ZMod n → ZMod n → ℂ) (z : ZMod n → ℂ)
    (t : Fin 3 → ZMod n) : ℂ :=
  ((hessian s z).submatrix (Subtype.val : {i // i ∉ Finset.univ.image t} → ZMod n)
    (Subtype.val : {i // i ∉ Finset.univ.image t} → ZMod n)).det / frameVandermonde z t ^ 2

/-- The Parke-Taylor factor `1 / (p (1, 2) * p (2, 3) * ... * p (n, 1))`. -/
noncomputable def parkeTaylor {n : ℕ} [NeZero n] (z : ZMod n → ℂ) : ℂ :=
  (∏ i, (z (i + 1) - z i))⁻¹

/-- The biadjoint amplitude `m_n(I, I)` in the Cachazo-He-Yuan form: the sum over the solutions of the scattering
equations of the squared Parke-Taylor factor divided by the reduced determinant, computed with the representatives
`R` and with the frame `t z` at the solution `z`. -/
noncomputable def biadjointAmplitude {n : ℕ} [NeZero n] (s : ZMod n → ZMod n → ℂ)
    (R : Finset (ZMod n → ℂ)) (t : (ZMod n → ℂ) → Fin 3 → ZMod n) : ℂ :=
  (-1) ^ (n - 3) * ∑ z ∈ R, parkeTaylor z ^ 2 / reducedDet s z (t z)

/-- For every `n ≥ 4`: on planar kinematics the scattering equations have finitely many solution configurations, and
the labels `0, 1, 2` are a frame for each of them; and for every choice of representatives and of frames all reduced
determinants are nonzero and the biadjoint amplitude is the Catalan number `C_(n-2)`. -/
theorem main : ∀ (n : ℕ) [NeZero n], 4 ≤ n →
    (∃ R, IsSolutionSet (planarKinematics n) R ∧ ∀ z ∈ R, frameVandermonde z ![0, 1, 2] ≠ 0) ∧
    ∀ R, IsSolutionSet (planarKinematics n) R →
      ∀ t : (ZMod n → ℂ) → Fin 3 → ZMod n, (∀ z ∈ R, frameVandermonde z (t z) ≠ 0) →
        (∀ z ∈ R, reducedDet (planarKinematics n) z (t z) ≠ 0) ∧
        biadjointAmplitude (planarKinematics n) R t = (catalan (n - 2) : ℂ) := by sorry

end OMA.S_arxiv_2010_09708_c2
