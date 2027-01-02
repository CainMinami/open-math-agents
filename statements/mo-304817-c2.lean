-- corrects: mo-304817
import Mathlib

/-!
Source https://mathoverflow.net/questions/304817

The CDF is a finite alternating sum of spherical halfspace intersection
areas, divided by total surface area. This is an exact formula, potentially
exponential. The separate pointwise optimization uses dynamic programming.
With B = floor(r²), each row extends at most B+1 representatives by
2B+1 integers each, then scans these candidates once per energy.
The bound is pseudo-polynomial in the real arithmetic model. Any maximizer
in a finite scan works, including when several points give the same ray.
-/
namespace OMA.S_mo_304817_c2
open MeasureTheory Finset
noncomputable section

abbrev Grid (n : ℕ) := Fin n → ℤ
abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

def energy {n : ℕ} (z : Grid n) := ∑ i, (z i).natAbs ^ 2

def dot {n : ℕ} (x : Fin n → ℝ) (z : Grid n) : ℝ := ∑ i, x i * (z i : ℝ)

def loss {n : ℕ} (x : Fin n → ℝ) (z : Grid n) : ℝ :=
  ∑ i, (x i - (z i : ℝ) / Real.sqrt (energy z)) ^ 2

def feasible {n : ℕ} (r : ℝ) (z : Grid n) : Prop :=
  0 < energy z ∧ (energy z : ℝ) ≤ r ^ 2

def points (n B : ℕ) : Finset (Grid n) :=
  (Icc (fun _ => -(B : ℤ) : Grid n) (fun _ => (B : ℤ))).filter
    (fun z => 0 < energy z ∧ energy z ≤ B)

def cap {n : ℕ} (t : ℝ) (z : Grid n) : Set (Sphere n) :=
  {x | (1 - t / 2) * Real.sqrt (energy z) ≤ dot x.val z}

def area (n : ℕ) : Measure (Sphere n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

def minimumLoss {n : ℕ} (r : ℝ) (x : Sphere n) : ℝ :=
  sInf (loss x.val '' {z | feasible r z})

def pick {n : ℕ} (f : Grid n → ℝ) (s : Finset (Grid n)) : Finset (Grid n) :=
  if h : s.Nonempty then {(s.exists_max_image f h).choose} else ∅

def extend {n : ℕ} (B : ℕ) (s : Finset (Grid n)) : Finset (Grid (n+1)) :=
  ((Icc (-(B : ℤ)) B) ×ˢ s).image (fun p => Fin.cons p.1 p.2)

def row (B : ℕ) : {n : ℕ} → (Fin n → ℝ) → Finset (Grid n)
  | 0, _ => {0}
  | n+1, x =>
    let pool := extend B (row B (fun i : Fin n => x i.succ))
    (range (B+1)).biUnion fun k => pick (dot x) (pool.filter fun z => energy z = k)

def solve {n : ℕ} (B : ℕ) (x : Fin n → ℝ) :=
  pick (fun z => -loss x z) ((row B x).filter fun z => 0 < energy z)

theorem main : ∀ (n : ℕ) [NeZero n] (r : ℝ), 0 < r →
    (r < 1 → ¬ ∃ z : Grid n, feasible r z) ∧
    (1 ≤ r →
      (∀ t : ℝ,
        (area n).real {x : Sphere n | minimumLoss r x ≤ t} / (area n).real Set.univ =
        (∑ u ∈ (points n ⌊r^2⌋₊).powerset with u.Nonempty,
          (-1 : ℝ) ^ (u.card + 1) * (area n).real (⋂ z ∈ u, cap t z)) /
            (area n).real Set.univ) ∧
      (∀ x : Sphere n, ∃ y ∈ solve ⌊r^2⌋₊ x.val, feasible r y ∧
        ∀ z, feasible r z → loss x.val y ≤ loss x.val z)) ∧
    (∀ (m : ℕ) (x : Fin m → ℝ),
      (row ⌊r^2⌋₊ x).card ≤ ⌊r^2⌋₊ + 1 ∧
      (extend ⌊r^2⌋₊ (row ⌊r^2⌋₊ x)).card ≤ (2 * ⌊r^2⌋₊ + 1) * (⌊r^2⌋₊ + 1)) := by sorry

end
end OMA.S_mo_304817_c2
