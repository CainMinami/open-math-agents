-- corrects: mo-207060
import Mathlib

namespace OMA.S_mo_207060_c2

/-!
https://mathoverflow.net/questions/207060

Rolling a trefoil without slipping, by quadratures. Use the ideal curve as the
body set K, with body coordinates c of its centre of mass. The construction
works for any compact body with the stated two-point supports. In particular
no knot invariant or choice of density is required once K and c are given.

The roll parameter runs along the locus of double supports in body coordinates.
For a parametrized knot γ, take the unit normals n for which the global minimum
of n · γ(s) occurs at two distinct points. Follow the desired branch at any
chosen speed. The no-slip law alone does not set a clock. Work on a smooth
arc (one can reparametrize an open interval by ℝ). Complete n by any smooth
right-handed frame e,f,n, for instance by projecting a fixed nonparallel axis
and normalizing. This frame is auxiliary and need not itself roll.

The formulas below use just that static support geometry. They integrate the
yaw correction and the two horizontal displacements, starting with zero yaw
and displacement in this frame. Contact tracks are unordered to allow the two
contacts to exchange labels. No slip differentiates a *fixed material point*
at its contact time, not the varying point of the track.
-/

abbrev Point := ℝ × ℝ × ℝ

def dot (p q : Point) : ℝ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def sqDist (p q : Point) : ℝ := dot (p - q) (p - q)

structure Frame where
  e : ℝ → Point
  f : ℝ → Point
  n : ℝ → Point
  de : ℝ → Point
  df : ℝ → Point
  he : ∀ t, HasDerivAt e (de t) t
  hf : ∀ t, HasDerivAt f (df t) t
  hn : Differentiable ℝ n
  cde : Continuous de
  cdf : Continuous df
  ee : ∀ t, dot (e t) (e t) = 1
  ff : ∀ t, dot (f t) (f t) = 1
  ef : ∀ t, dot (e t) (f t) = 0
  handed : ∀ t, n t =
    ((e t).2.1*(f t).2.2 - (e t).2.2*(f t).2.1,
     (e t).2.2*(f t).1 - (e t).1*(f t).2.2,
     (e t).1*(f t).2.1 - (e t).2.1*(f t).1)

noncomputable def level (K : Set Point) (F : Frame) (t : ℝ) : ℝ :=
  sInf ((fun p => dot (F.n t) p) '' K)

def face (K : Set Point) (F : Frame) (t : ℝ) : Set Point :=
  {p | p ∈ K ∧ dot (F.n t) p = level K F t}

def spin (F : Frame) (t : ℝ) := dot (F.de t) (F.f t)

noncomputable def yaw (F : Frame) (t : ℝ) := ∫ s in (0 : ℝ)..t, spin F s

noncomputable def rx (a x y : ℝ) := Real.cos a * x - Real.sin a * y
noncomputable def ry (a x y : ℝ) := Real.sin a * x + Real.cos a * y

noncomputable def vx (K : Set Point) (F : Frame) (t : ℝ) :=
  -level K F t * rx (yaw F t) (dot (F.de t) (F.n t)) (dot (F.df t) (F.n t))

noncomputable def vy (K : Set Point) (F : Frame) (t : ℝ) :=
  -level K F t * ry (yaw F t) (dot (F.de t) (F.n t)) (dot (F.df t) (F.n t))

structure Motion where
  angle : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ

noncomputable def integrateRoll (K : Set Point) (F : Frame) : Motion where
  angle := yaw F
  u t := ∫ s in (0 : ℝ)..t, vx K F s
  v t := ∫ s in (0 : ℝ)..t, vy K F s

/-- All placements aligned with this supporting plane, in yaw and translation coordinates. -/
noncomputable def place (K : Set Point) (F : Frame) (g : Motion) (t : ℝ) (p : Point) : Point :=
  (g.u t + rx (g.angle t) (dot (F.e t) p) (dot (F.f t) p),
   g.v t + ry (g.angle t) (dot (F.e t) p) (dot (F.f t) p),
   dot (F.n t) p - level K F t)

def Rolls (K : Set Point) (F : Frame) (g : Motion) : Prop :=
  g.angle 0 = 0 ∧ g.u 0 = 0 ∧ g.v 0 = 0 ∧
  Differentiable ℝ g.angle ∧ Differentiable ℝ g.u ∧ Differentiable ℝ g.v ∧
  ∀ t, ∀ p ∈ face K F t, HasDerivAt (fun s => place K F g s p) 0 t

def ground (K : Set Point) (F : Frame) (g : Motion) (t : ℝ) : Set Point :=
  {r | r ∈ place K F g t '' K ∧ r.2.2 = 0}

/-- The quadratures give a rigid, nonpenetrating no-slip motion. They determine
both ground tracks and the entire centre-of-mass path for every such roll.
Differentiability of the support height is necessary and sufficient along
the chosen branch. Neither the contact labels nor their derivatives are inputs. -/
theorem main : ∀ (K : Set Point) (c : Point) (F : Frame),
    IsCompact K →
    (∀ t, ∃ p q : Point, p ≠ q ∧ face K F t = {p, q}) →
    ((∃ g, Rolls K F g) ↔ Differentiable ℝ (level K F)) ∧
    (Differentiable ℝ (level K F) → Rolls K F (integrateRoll K F)) ∧
    (∀ t p q, sqDist (place K F (integrateRoll K F) t p)
        (place K F (integrateRoll K F) t q) = sqDist p q) ∧
    (∀ t, ∀ p ∈ K, 0 ≤ (place K F (integrateRoll K F) t p).2.2) ∧
    ∀ g, Rolls K F g →
      g = integrateRoll K F ∧
      (fun t => place K F g t c) = (fun t => place K F (integrateRoll K F) t c) ∧
      ∀ t, ground K F g t = place K F (integrateRoll K F) t '' face K F t ∧
        ∃ a b : Point, a ≠ b ∧ ground K F g t = {a, b} := by
  sorry

end OMA.S_mo_207060_c2
