-- corrects: mo-179125
import Mathlib

/-!
# Drawing the three-site open Toda flow
https://mathoverflow.net/questions/179125/toda-flow-embeddings

Use the difference of the first and last spectral measures. For eigenvalue i
the projector is (L - jI)(L - kI)/((i-j)(i-k)), so its two endpoint
diagonal entries are the squares of the corresponding components of a
unit eigenvector. This formula needs no choices of signs, or ratios of
couplings. The target is the regular permutahedron of (1,0,-1) in the
sum-zero plane. Ordinary Euclidean distance there gives the requested
distance. The two face tests and velocity formula apply to each coordinate
by relabeling the three distinct eigenvalues. Membership at any one
time suffices to draw the whole trajectory, including boundary orbits.
-/

namespace OMA.S_mo_179125_c2

abbrev State := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Point := ℝ × ℝ × ℝ

/-- Entries in path order (a,x,c,y,b), with diagonal (a,c,b) and
off-diagonal (x,y). Match all three non-leading coefficients of
det(zI-L) with those of (z-i)(z-j)(z-k). Include the split blocks
on the boundary and allow any real diagonal, including positive ones. -/
def leaf (i j k : ℝ) : Set State :=
  {s | 0 ≤ s.2.1 ∧ 0 ≤ s.2.2.2.1 ∧
    s.1 + s.2.2.1 + s.2.2.2.2 = i + j + k ∧
    s.1 * s.2.2.1 + s.1 * s.2.2.2.2 + s.2.2.1 * s.2.2.2.2 -
      s.2.1 ^ 2 - s.2.2.2.1 ^ 2 = i*j + i*k + j*k ∧
    s.1 * s.2.2.1 * s.2.2.2.2 - s.2.1 ^ 2 * s.2.2.2.2 -
      s.1 * s.2.2.2.1 ^ 2 = i*j*k}

def hexagon : Set Point :=
  {z | z.1 + z.2.1 + z.2.2 = 0 ∧
    |z.1| ≤ 1 ∧ |z.2.1| ≤ 1 ∧ |z.2.2| ≤ 1}

noncomputable def weight (i j k a x : ℝ) : ℝ :=
  ((a-j)*(a-k) + x^2) / ((i-j)*(i-k))

noncomputable def coord (i j k : ℝ) (s : State) : ℝ :=
  weight i j k s.1 s.2.1 - weight i j k s.2.2.2.2 s.2.2.2.1

noncomputable def plot (i j k : ℝ) (s : State) : Point :=
  (coord i j k s, coord j k i s, coord k i j s)

def Toda (s : ℝ → State) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun u => (s u).1) (2 * (s t).2.1^2) t ∧
    HasDerivAt (fun u => (s u).2.1) ((s t).2.1 * ((s t).2.2.1 - (s t).1)) t ∧
    HasDerivAt (fun u => (s u).2.2.1) (2 * ((s t).2.2.2.1^2 - (s t).2.1^2)) t ∧
    HasDerivAt (fun u => (s u).2.2.2.1)
      ((s t).2.2.2.1 * ((s t).2.2.2.2 - (s t).2.2.1)) t ∧
    HasDerivAt (fun u => (s u).2.2.2.2) (-(2 * (s t).2.2.2.1^2)) t

theorem main :
    ∀ i j k : ℝ, i ≠ j → j ≠ k → k ≠ i →
    (∃ h : (leaf i j k) ≃ₜ hexagon, ∀ s, (h s).val = plot i j k s.val) ∧
    (∀ s ∈ leaf i j k,
      (coord i j k s = 1 ↔ s.2.1 = 0 ∧ s.1 = i) ∧
      (coord i j k s = -1 ↔ s.2.2.2.1 = 0 ∧ s.2.2.2.2 = i)) ∧
    (∀ s : ℝ → State, Toda s → ∀ t₀, s t₀ ∈ leaf i j k → ∀ t,
      s t ∈ leaf i j k ∧ plot i j k (s t) ∈ hexagon ∧
      HasDerivAt (fun u => coord i j k (s u))
        (2 * (i - (s t).1) * weight i j k (s t).1 (s t).2.1 +
         2 * (i - (s t).2.2.2.2) * weight i j k (s t).2.2.2.2 (s t).2.2.2.1) t) := by
  sorry

end OMA.S_mo_179125_c2
