-- corrects: mo-391823
import Mathlib

/-!
MathOverflow 391823. We use the integral Jack normalization Z = J(2).
Profiles are coefficients of power sums in the stable symmetric function ring.
The construction below is reverse lexicographic Gram orthogonalization of the
products of the one-row functions g_r with generating series
exp(∑ p_i t^i/(2i)). These products are dual to monomials for the Jack
scalar product, so this is the dual version of the triangular definition
of Jack functions. Reverse lexicographic order here means visiting the
lexicographically largest decreasing list first. Normalize at p₁^n.

The determinant is indexed by partitions, not by boxes or rows of the shape.
The basis witness in main supplies ordinary multiplication coordinates only
on the left. Every entry on the right is specified by finite arithmetic.
-/

namespace OMA.S_mo_391823_c2
noncomputable section
open Finset
abbrev P := Nat.Partition
abbrev Profile (n : ℕ) := P n → ℚ
variable {n m d : ℕ}

def shape (a : P n) := a.parts.sort (· ≥ ·)

/-- Squared norm of p_a at Jack parameter two. -/
def mass (a : P n) : ℚ :=
  2 ^ a.parts.card * ∏ i ∈ a.parts.toFinset,
    (i : ℚ) ^ a.parts.count i * (Nat.factorial (a.parts.count i) : ℚ)

/-- Assign the labelled factors of p_t to rows with prescribed sums.
Dividing the number of assignments by the power-sum norm gives [p_t] g_a. -/
def rowProduct (a : P n) : Profile n := fun t =>
  ((univ.filter (fun f : Fin (shape t).length → Fin (shape a).length =>
    ∀ i, (∑ j, if f j = i then (shape t).get j else 0) = (shape a).get i)).card : ℚ)
    / mass t

def eval (f w : Profile n) : ℚ := ∑ t, f t * w t

def dual (f : Profile n) : Profile n := fun t => mass t * f t

abbrev Ix (a : P n) := Option {b : P n // shape a < shape b}

def row (a : P n) (i : Ix a) : Profile n :=
  rowProduct (i.elim a Subtype.val)

def gram (a : P n) : Matrix (Ix a) (Ix a) ℚ :=
  fun i j => eval (row a j) (dual (row a i))

def border (a : P n) (w : Profile n) : ℚ :=
  ((gram a).updateRow none (fun j => eval (row a j) w)).det

def point (t : P n) : Profile n := fun u => if u = t then 1 else 0

def scale (a : P n) : ℚ := border a (fun t => if t.parts.card = n then 1 else 0)

def zonal (a : P n) : Profile n := fun t => border a (point t) / scale a

def product (f : Profile m) (g : Profile d) : Profile (m+d) :=
  fun q => ∑ a : P m, ∑ b : P d,
    if a.parts + b.parts = q.parts then f a * g b else 0

def skew (B : Module.Basis (P (m+d)) ℚ (Profile (m+d)))
    (l : P (m+d)) (u : P m) : Profile d :=
  ∑ j : P d, B.repr (product (zonal u) (zonal j)) l • zonal j

def kernelProduct (u : P m) (w : Profile d) : Profile (m+d) :=
  ∑ j : P d, eval (zonal j) w • product (zonal u) (zonal j)

def formula (l : P (m+d)) (u : P m) (w : Profile d) : ℚ :=
  border l (dual (kernelProduct u w)) / border l (dual (zonal l))

def ones (N : ℕ) : Profile d := fun t => (N : ℚ) ^ t.parts.card

theorem main : ∀ {m d : ℕ} (B : Module.Basis (P (m+d)) ℚ (Profile (m+d))),
    (∀ a, B a = zonal a) → ∀ (l : P (m+d)) (u : P m),
    border l (dual (zonal l)) ≠ 0 ∧
    (∀ w : Profile d, eval (skew B l u) w = formula l u w) ∧
    (∀ t : P d, skew B l u t = formula l u (point t)) ∧
    (∀ N : ℕ, eval (skew B l u) (ones N) = formula l u (ones (d := d) N)) := by
  sorry

end
end OMA.S_mo_391823_c2
